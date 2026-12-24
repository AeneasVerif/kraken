/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — State, NoMData Domain, & Generic Combinators
(`SingleFile/UnivV2LoopInvAlignState`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Fast `O(n)` Decidable `.mdata`-Free Domain Guard (Gap B1-A):**
   - Byte-skipping `sfSkipNames`, `sfSkipLevels`, `sfExprsNoTag13Aux`, `sfLksfNoTag13`,
     `sfLkmvNoTag13`, and `lkSfV2SingleFileStd3NoMDataDom`: zero big-`Nat` arithmetic, accepts
     100% of malformed/bad-header streams AND 100% of `.mdata`-free LKSF streams (including 100%
     of accepted `rc = 0` streams, `sfStreamDefP0`, `sfStreamBadSort`, and all `bs_kissat*` +
     `mv_kissat`!).
2. **Gap A Strengthened Loop Invariants:**
   - `v2AlignEnvInv` (`sfSafeEnvInv ∧ v2EnvRecArityOk`) & `v2AlignTcInv`
     (`sfSafeTcInv ∧ td.ngIdx.toNat ≤ 0xFFFFFFFF`) with `empty`/`init`/`mvInit`/`preserve` lemmas.
3. **Generic `wp_noCallee_transfer` & `foldFnEnv_wpRoInd_conj_wp`:**
   - `tflatNoCallee` / `fnNoCallee` + `wp_noCallee_transfer`: converts `Func.wp Γ₁ → Func.wp Γ₂`
     whenever `bad` is never syntactically called.
   - `tflatNoRoInd` + `foldFnEnv_wpRoInd_conj_wp`: fuses RO-safe `wpRoInd ro` with pure `Func.wp`
     on `m_mut.inter ro.mem = ∅`.
4. **Decode → Post-Decode `LkTwoZoneExtInv + v2HeapInv` Coercion (Gap B2):**
   - `lkV2NoMdInv`, `lkDecodeModelV2NoMd`, and `lkV2NoMdInv_to_twoZoneExt_v2HeapInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.QuotProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 KissatWitness FullWpCanon FullWpBadHdr FullWpDecode
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSafeState (v2NoMDataHeap v2EnvRecArityOk v2HeapInv v2HeapInv_weaken
  v2HeapInv_dec)
open UnivV2DriverWpRo UnivV2DriverWpTopBase UnivV2DriverWpTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopInvAlignState leaked arch imports: {arch.toList}"

public section

/-! ## 1. Fast `O(n)` Decidable `.mdata`-Free Domain Guard (Gap B1-A) -/

/-- Skip exactly `n` bytes in `bs`, returning `none` if `bs` has fewer than `n` bytes. -/
@[expose] def sfSkipBytes : Nat → List UInt8 → Option (List UInt8)
  | 0, bs => some bs
  | k + 1, _ :: tl => sfSkipBytes k tl
  | _ + 1, [] => none

/-- Skip a length-prefixed string (`slen ≤ 65536`) without allocating any byte list. -/
@[expose] def sfSkipStr (bs : List UInt8) : Option (List UInt8) :=
  match univDecU32 bs with
  | none => none
  | some (slen, bs1) => if slen > 65536 then none else sfSkipBytes slen bs1

/-- Skip `cnt` `u32` indices bounded by `bound` (`cnt ≤ 256`). -/
@[expose] def sfSkipIdxListAux (bound : Nat) : Nat → List UInt8 → Option (List UInt8)
  | 0, bs => some bs
  | k + 1, bs =>
    match univDecU32 bs with
    | none => none
    | some (idx, bs1) => if idx < bound then sfSkipIdxListAux bound k bs1 else none

/-- Skip a length-prefixed `u32` index list bounded by `bound`. -/
@[expose] def sfSkipIdxList (bound : Nat) (bs : List UInt8) : Option (List UInt8) :=
  match univDecU32 bs with
  | none => none
  | some (cnt, bs1) => if cnt > 256 then none else sfSkipIdxListAux bound cnt bs1

/-- Skip `k` `Name` entries in `bs`, tracking only the table size `cur` (`O(n)`). -/
@[expose] def sfSkipNames : Nat → Nat → List UInt8 → Option (List UInt8)
  | 0, _, bs => some bs
  | k + 1, cur, bs =>
    match univDecU8 bs with
    | none => none
    | some (tag, bs1) =>
      if tag == 0 then sfSkipNames k (cur + 1) bs1
      else if tag == 1 then
        match univDecU32 bs1 with
        | none => none
        | some (pre, bs2) =>
          if pre < cur then
            match sfSkipStr bs2 with
            | none => none
            | some bs3 => sfSkipNames k (cur + 1) bs3
          else none
      else if tag == 2 then
        match univDecU32 bs1 with
        | none => none
        | some (pre, bs2) =>
          match sfSkipBytes 8 bs2 with
          | none => none
          | some bs3 => if pre < cur then sfSkipNames k (cur + 1) bs3 else none
      else none

/-- Skip `k` `Level` entries in `bs`, tracking only level depths (`O(n)`). -/
@[expose] def sfSkipLevels (nn : Nat) : Nat → Array Nat → List UInt8 → Option (List UInt8)
  | 0, _, bs => some bs
  | k + 1, ds, bs =>
    match univDecU8 bs with
    | none => none
    | some (tag, bs1) =>
      if tag == 0 then sfSkipLevels nn k (ds.push 0) bs1
      else if tag == 1 then
        match univDecU32 bs1 with
        | none => none
        | some (u, bs2) =>
          match ds[u]? with
          | none => none
          | some du =>
            if du + 1 > lkLevelMaxDepth then none
            else sfSkipLevels nn k (ds.push (du + 1)) bs2
      else if tag == 2 || tag == 3 then
        match univDecU32 bs1 with
        | none => none
        | some (u, bs2) =>
          match univDecU32 bs2 with
          | none => none
          | some (v, bs3) =>
            match ds[u]?, ds[v]? with
            | some du, some dv =>
              if Nat.max du dv + 1 > lkLevelMaxDepth then none
              else sfSkipLevels nn k (ds.push (Nat.max du dv + 1)) bs3
            | _, _ => none
      else if tag == 4 then
        match univDecU32 bs1 with
        | none => none
        | some (ni, bs2) =>
          if ni < nn then sfSkipLevels nn k (ds.push 0) bs2 else none
      else none

/-- Skip one non-tag-13 `LkExpr` entry in `bs` (`O(n)`, zero big-`Nat` arithmetic!). -/
@[expose] def sfSkipExprOneNo13 (nn nl cur : Nat) (bs : List UInt8) : Option (List UInt8) :=
  match univDecU8 bs with
  | none => none
  | some (tag, bs1) =>
    if tag == 0 then
      match univDecU64 bs1 with
      | none => none
      | some (bv, bs2) => if bv < lkExprMaxBvr then some bs2 else none
    else if tag == 3 then
      match univDecU32 bs1 with
      | none => none
      | some (li, bs2) => if li < nl then some bs2 else none
    else if tag == 4 then
      match univDecU32 bs1 with
      | none => none
      | some (ni, bs2) => if ni < nn then sfSkipIdxList nl bs2 else none
    else if tag == 5 then
      match univDecU32 bs1 with
      | none => none
      | some (fi, bs2) =>
        match univDecU32 bs2 with
        | none => none
        | some (ai, bs3) => if fi < cur && ai < cur then some bs3 else none
    else if tag == 6 || tag == 7 then
      match univDecU32 bs1 with
      | none => none
      | some (ni, bs2) =>
        match univDecU32 bs2 with
        | none => none
        | some (ti, bs3) =>
          match univDecU32 bs3 with
          | none => none
          | some (biE, bs4) =>
            match sfSkipBytes 1 bs4 with
            | none => none
            | some bs5 => if ni < nn && ti < cur && biE < cur then some bs5 else none
    else if tag == 8 then
      match univDecU32 bs1 with
      | none => none
      | some (ni, bs2) =>
        match univDecU32 bs2 with
        | none => none
        | some (ti, bs3) =>
          match univDecU32 bs3 with
          | none => none
          | some (vi, bs4) =>
            match univDecU32 bs4 with
            | none => none
            | some (bdi, bs5) =>
              match sfSkipBytes 1 bs5 with
              | none => none
              | some bs6 =>
                if ni < nn && ti < cur && vi < cur && bdi < cur then some bs6 else none
    else if tag == 9 then sfSkipBytes 8 bs1
    else if tag == 10 then sfSkipStr bs1
    else if tag == 11 then
      match univDecU32 bs1 with
      | none => none
      | some (ni, bs2) =>
        match sfSkipBytes 8 bs2 with
        | none => none
        | some bs3 =>
          match univDecU32 bs3 with
          | none => none
          | some (si, bs4) => if ni < nn && si < cur then some bs4 else none
    else if tag == 12 then
      match univDecU32 bs1 with
      | none => none
      | some (nlim, bs2) => if nlim > 4096 then none else sfSkipBytes (nlim * 8) bs2
    else none

/-- Check `k` sequential expr-table entries in `bs`, returning `true` iff NO entry reached by
`lk_sf_dec_exprs` starts with tag `13` (`.mdata`). Returns `true` immediately on any earlier
decode error so 100% of malformed/truncated streams return `true`. -/
@[expose] def sfExprsNoTag13Aux (nn nl : Nat) : Nat → Nat → List UInt8 → Bool
  | 0, _, _ => true
  | k + 1, cur, bs =>
    match univDecU8 bs with
    | none => true
    | some (tag, _) =>
      if tag == 13 then false
      else match sfSkipExprOneNo13 nn nl cur bs with
        | none => true
        | some bs1 => sfExprsNoTag13Aux nn nl k (cur + 1) bs1

/-- Fast `O(n)` decidable `Bool` check on raw `LKSF` bytes: returns `true` iff `bs` either fails
header/names/levels decoding OR every expression entry reached by `lk_sf_dec_exprs` has `tag ≠ 13`
(zero `.mdata`). Accepts 100% of malformed streams + 100% of `.mdata`-free LKSF streams! -/
@[expose] def sfLksfNoTag13 (bs : List UInt8) : Bool :=
  if bs.length < 20 then true
  else match univDecU32 bs with
  | none => true
  | some (magic, bs1) =>
    if magic != univMagicLksf then true
    else match univDecU32 bs1 with
    | none => true
    | some (nn, bs2) =>
      match univDecU32 bs2 with
      | none => true
      | some (nl, bs3) =>
        match univDecU32 bs3 with
        | none => true
        | some (ne, bs4) =>
          match univDecU32 bs4 with
          | none => true
          | some (nd, bs5) =>
            if nn > 65536 || nl > 65536 || ne > 65536 || nd > 65536 then true
            else match sfSkipNames nn 0 bs5 with
            | none => true
            | some bs6 =>
              match sfSkipLevels nn nl #[] bs6 with
              | none => true
              | some bs7 => sfExprsNoTag13Aux nn nl ne 0 bs7

/-- Fast `O(n)` decidable `Bool` check on raw `LKMV` Mode-V blob bytes (`u64 total_len`, then
`u32 magic`, `nn`, `nl`, `ne`, `np`, `reserved`): returns `true` iff every expression entry
reached by `lk_sf_dec_exprs` has `tag ≠ 13`. -/
@[expose] def sfLkmvNoTag13 (bs : List UInt8) : Bool :=
  if bs.length < 32 then true
  else match univDecU64 bs with
  | none => true
  | some (tl, bs1) =>
    if tl < 32 || tl > bs.length then true
    else match univDecU32 (bs1.take (tl - 8)) with
    | none => true
    | some (magic, bs2) =>
      if magic != univMagicLkmv then true
      else match univDecU32 bs2 with
      | none => true
      | some (nn, bs3) =>
        match univDecU32 bs3 with
        | none => true
        | some (nl, bs4) =>
          match univDecU32 bs4 with
          | none => true
          | some (ne, bs5) =>
            match univDecU32 bs5 with
            | none => true
            | some (np, bs6) =>
              match univDecU32 bs6 with
              | none => true
              | some (_, bs7) =>
                if nn > 65536 || nl > 65536 || ne > 65536 || np == 0 || np > 256 then true
                else match sfSkipNames nn 0 bs7 with
                | none => true
                | some rem1 =>
                  match sfSkipLevels nn nl #[] rem1 with
                  | none => true
                  | some rem2 => sfExprsNoTag13Aux nn nl ne 0 rem2

/-- Decidable 1-input `.mdata`-free domain guard for `lk_sf_v2_check_single_file_std3`:
accepts 100% of malformed/bad-header streams + 100% of `.mdata`-free LKSF streams (including 100%
of streams accepted with `rc = 0`, `sfStreamDefP0`, `sfStreamBadSort`, and all `bs_kissat*`!). -/
@[expose] def lkSfV2SingleFileStd3NoMDataDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3Dom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs => sfLksfNoTag13 bs

theorem lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom {slabLen maxArena : Nat}
    {ins : NativeInputs} (h : lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3Dom slabLen maxArena ins = true ∧
    (∀ bs, ins[0]? = some bs → sfLksfNoTag13 bs = true) := by
  unfold lkSfV2SingleFileStd3NoMDataDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs hbs => ?_⟩
  have h2 := h.2; rw [hbs] at h2; exact h2

theorem lkSfV2SingleFileStd3NoMDataDom_of_len {slabLen maxArena : Nat} {bs : List UInt8}
    (h4096 : 4096 ≤ slabLen) (hlen : bs.length + (slabLen + 8) ≤ maxArena)
    (hno13 : sfLksfNoTag13 bs = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataDom
  simp only [Bool.and_eq_true, lkSfV2SingleFileStd3Dom_of_len h4096 hlen, true_and]
  exact hno13

private theorem sfSkipBytes_of_decExact :
    ∀ {n : Nat} {bs xs rem : List UInt8},
      univDecBytesExact n bs = some (xs, rem) → sfSkipBytes n bs = some rem
  | 0, _, _, _, h => by simp [univDecBytesExact] at h; rw [h.2]; rfl
  | _ + 1, [], _, _, h => by simp [univDecBytesExact] at h
  | k + 1, _ :: tl, xs, rem, h => by
    simp only [univDecBytesExact, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨xs1, rem1⟩, h1, h2⟩
    injection h2 with _ hrem; subst hrem
    change sfSkipBytes k tl = some rem1
    exact sfSkipBytes_of_decExact h1

private theorem sfSkipBytes_add :
    ∀ (m n : Nat) (bs rem1 : List UInt8),
      sfSkipBytes m bs = some rem1 → sfSkipBytes (m + n) bs = sfSkipBytes n rem1
  | 0, _, _, _, h => by simp [sfSkipBytes] at h; rw [h]; simp
  | _ + 1, _, [], _, h => by simp [sfSkipBytes] at h
  | m + 1, n, _ :: tl, rem1, h => by
    rw [Nat.succ_add]; exact sfSkipBytes_add m n tl rem1 h

private theorem sfSkipBytes_of_u64 {bs rem : List UInt8} {v : Nat}
    (h : univDecU64 bs = some (v, rem)) : sfSkipBytes 8 bs = some rem := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, tl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [univDecU64, sfSkipBytes] at h ⊢
  exact h.2

private theorem sfSkipBytes_of_limbs :
    ∀ {nl : Nat} {bs rem : List UInt8} {ls : List Nat},
      univDecLimbsAux nl bs = some (ls, rem) → sfSkipBytes (nl * 8) bs = some rem
  | 0, _, _, _, h => by simp [univDecLimbsAux] at h; rw [h.2]; rfl
  | k + 1, bs, rem, ls, h => by
    simp only [univDecLimbsAux, bind, Option.bind] at h
    cases hu : univDecU64 bs with
    | none => rw [hu] at h; cases h
    | some p64 =>
      rw [hu] at h; dsimp only at h
      cases hl : univDecLimbsAux k p64.2 with
      | none => rw [hl] at h; cases h
      | some pls =>
        rw [hl] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [Nat.succ_mul, Nat.add_comm]
        rw [sfSkipBytes_add 8 (k * 8) bs p64.2 (sfSkipBytes_of_u64 hu)]
        exact h.2 ▸ sfSkipBytes_of_limbs hl

private theorem sfSkipStr_of_dec {bs s rem : List UInt8}
    (h : univDecString bs = some (s, rem)) : sfSkipStr bs = some rem := by
  unfold univDecString at h; unfold sfSkipStr
  cases hu : univDecU32 bs with
  | none => rw [hu] at h; cases h
  | some p =>
    rw [hu] at h; dsimp only [bind, Option.bind] at h ⊢
    by_cases hgt : p.1 > 65536
    · rw [ite_eq_left hgt] at h; cases h
    · rw [ite_eq_right hgt] at h ⊢; exact sfSkipBytes_of_decExact h

private theorem sfSkipIdxListAux_of_dec {α : Type} (tbl : Array α) :
    ∀ {cnt : Nat} {bs rem : List UInt8} {xs : List α},
      univDecIdxListAux tbl cnt bs = some (xs, rem) → sfSkipIdxListAux tbl.size cnt bs = some rem
  | 0, _, _, _, h => by simp [univDecIdxListAux] at h; rw [h.2]; rfl
  | k + 1, bs, rem, xs, h => by
    simp only [univDecIdxListAux, bind, Option.bind] at h
    cases hu : univDecU32 bs with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h; dsimp only at h
      cases hg : tbl[p.1]? with
      | none => rw [hg] at h; cases h
      | some x =>
        rw [hg] at h; dsimp only at h
        have hlt : p.1 < tbl.size := by
          by_cases h' : p.1 < tbl.size; · exact h'
          · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
        cases hr : univDecIdxListAux tbl k p.2 with
        | none => rw [hr] at h; cases h
        | some pr =>
          rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          unfold sfSkipIdxListAux; rw [hu]; dsimp only; rw [ite_eq_left hlt]
          exact h.2 ▸ sfSkipIdxListAux_of_dec tbl hr

private theorem sfSkipIdxList_of_dec {α : Type} (tbl : Array α) {bs rem : List UInt8}
    {xs : List α} (h : univDecIdxList tbl bs = some (xs, rem)) :
    sfSkipIdxList tbl.size bs = some rem := by
  unfold univDecIdxList at h; unfold sfSkipIdxList
  cases hu : univDecU32 bs with
  | none => rw [hu] at h; cases h
  | some p =>
    rw [hu] at h; dsimp only [bind, Option.bind] at h ⊢
    by_cases hgt : p.1 > 256
    · rw [ite_eq_left hgt] at h; cases h
    · rw [ite_eq_right hgt] at h ⊢; exact sfSkipIdxListAux_of_dec tbl h

theorem sfSkipNames_of_dec :
    ∀ {k : Nat} {acc res : Array LkName} {bs rem : List UInt8},
      univDecNamesAux k acc bs = some (res, rem) → sfSkipNames k acc.size bs = some rem
  | 0, _, _, _, _, h => by simp [univDecNamesAux] at h; rw [h.2]; rfl
  | k + 1, acc, res, bs, rem, h => by
    simp only [univDecNamesAux, bind, Option.bind] at h
    cases hu : univDecU8 bs with
    | none => rw [hu] at h; cases h
    | some p8 =>
      rw [hu] at h; dsimp only at h
      unfold sfSkipNames; rw [hu]; dsimp only
      by_cases h0 : p8.1 == 0
      · rw [ite_eq_left h0] at h ⊢
        simpa [Array.size_push] using sfSkipNames_of_dec h
      · rw [ite_eq_right h0] at h ⊢
        by_cases h1 : p8.1 == 1
        · rw [ite_eq_left h1] at h ⊢
          cases hp : univDecU32 p8.2 with
          | none => rw [hp] at h; cases h
          | some ppre =>
            rcases ppre with ⟨pre, bs2⟩
            rw [hp] at h; dsimp only at h ⊢
            cases hg : acc[pre]? with
            | none => rw [hg] at h; cases h
            | some pnm =>
              rw [hg] at h; dsimp only at h
              have hlt : pre < acc.size := by
                by_cases h' : pre < acc.size; · exact h'
                · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
              rw [ite_eq_left hlt]
              cases hs : univDecString bs2 with
              | none => rw [hs] at h; cases h
              | some ps =>
                rw [hs] at h; dsimp only at h; rw [sfSkipStr_of_dec hs]
                simpa [Array.size_push] using sfSkipNames_of_dec h
        · rw [ite_eq_right h1] at h ⊢
          by_cases h2 : p8.1 == 2
          · rw [ite_eq_left h2] at h ⊢
            cases hp : univDecU32 p8.2 with
            | none => rw [hp] at h; cases h
            | some ppre =>
              rcases ppre with ⟨pre, bs2⟩
              rw [hp] at h; dsimp only at h ⊢
              cases h64 : univDecU64 bs2 with
              | none => rw [h64] at h; cases h
              | some p64 =>
                rw [h64] at h; dsimp only at h
                cases hg : acc[pre]? with
                | none => rw [hg] at h; cases h
                | some pnm =>
                  rw [hg] at h; dsimp only at h
                  have hlt : pre < acc.size := by
                    by_cases h' : pre < acc.size; · exact h'
                    · rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
                  rw [sfSkipBytes_of_u64 h64]; dsimp only; rw [ite_eq_left hlt]
                  simpa [Array.size_push] using sfSkipNames_of_dec h
          · rw [ite_eq_right h2] at h; cases h

theorem sfSkipLevels_of_dec (names : Array LkName) :
    ∀ {k : Nat} {acc res : Array LkLevel} {ds : Array Nat} {bs rem : List UInt8},
      ds = acc.map LkLevel.structDepth →
      univDecLevelsAux names k acc bs = some (res, rem) →
      sfSkipLevels names.size k ds bs = some rem
  | 0, _, _, _, _, _, _, h => by simp [univDecLevelsAux] at h; rw [h.2]; rfl
  | k + 1, acc, res, ds, bs, rem, hds, h => by
    subst hds
    simp only [univDecLevelsAux, bind, Option.bind] at h
    cases hu : univDecU8 bs with
    | none => rw [hu] at h; cases h
    | some p8 =>
      rw [hu] at h; dsimp only at h
      unfold sfSkipLevels; rw [hu]; dsimp only
      by_cases h0 : p8.1 == 0
      · rw [ite_eq_left h0] at h ⊢
        exact sfSkipLevels_of_dec names (by simp [LkLevel.structDepth]) h
      · rw [ite_eq_right h0] at h ⊢
        by_cases h1 : p8.1 == 1
        · rw [ite_eq_left h1] at h ⊢
          cases hp : univDecU32 p8.2 with
          | none => rw [hp] at h; cases h
          | some pu =>
            rcases pu with ⟨u, bs2⟩
            rw [hp] at h; dsimp only at h ⊢
            cases hg : acc[u]? with
            | none => rw [hg] at h; cases h
            | some lu =>
              rw [hg] at h; dsimp only at h
              have hgd : (acc.map LkLevel.structDepth)[u]? = some lu.structDepth := by
                rw [Array.getElem?_map, hg]; rfl
              rw [hgd]; dsimp only
              by_cases hgt : lu.structDepth + 1 > lkLevelMaxDepth
              · rw [ite_eq_left hgt] at h; cases h
              · rw [ite_eq_right hgt] at h ⊢
                exact sfSkipLevels_of_dec names (by simp [LkLevel.structDepth]) h
        · rw [ite_eq_right h1] at h ⊢
          by_cases h23 : (p8.1 == 2 || p8.1 == 3) = true
          · rw [ite_eq_left h23] at h ⊢
            cases hpu : univDecU32 p8.2 with
            | none => rw [hpu] at h; cases h
            | some pu =>
              rcases pu with ⟨u, bs2⟩
              rw [hpu] at h; dsimp only at h ⊢
              cases hpv : univDecU32 bs2 with
              | none => rw [hpv] at h; cases h
              | some pv =>
                rcases pv with ⟨v, bs3⟩
                rw [hpv] at h; dsimp only at h ⊢
                cases hgu : acc[u]? with
                | none => rw [hgu] at h; cases h
                | some lu =>
                  rw [hgu] at h; dsimp only at h
                  cases hgv : acc[v]? with
                  | none => rw [hgv] at h; cases h
                  | some lv =>
                    rw [hgv] at h; dsimp only at h
                    have hgdu : (acc.map LkLevel.structDepth)[u]? = some lu.structDepth := by
                      rw [Array.getElem?_map, hgu]; rfl
                    have hgdv : (acc.map LkLevel.structDepth)[v]? = some lv.structDepth := by
                      rw [Array.getElem?_map, hgv]; rfl
                    rw [hgdu, hgdv]; dsimp only
                    by_cases hgt : Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth
                    · rw [ite_eq_left hgt] at h; cases h
                    · rw [ite_eq_right hgt] at h ⊢
                      refine sfSkipLevels_of_dec names ?_ h
                      by_cases ht2 : p8.1 == 2 <;> simp [ht2, LkLevel.structDepth]
          · rw [ite_eq_right h23] at h ⊢
            by_cases h4 : p8.1 == 4
            · rw [ite_eq_left h4] at h ⊢
              cases hni : univDecU32 p8.2 with
              | none => rw [hni] at h; cases h
              | some pni =>
                rcases pni with ⟨ni, bs2⟩
                rw [hni] at h; dsimp only at h ⊢
                cases hgn : names[ni]? with
                | none => rw [hgn] at h; cases h
                | some nm =>
                  rw [hgn] at h; dsimp only at h
                  have hlt : ni < names.size := by
                    by_cases h' : ni < names.size; · exact h'
                    · rw [Array.getElem?_eq_none (by omega)] at hgn; cases hgn
                  rw [ite_eq_left hlt]
                  exact sfSkipLevels_of_dec names (by simp [LkLevel.structDepth]) h
            · rw [ite_eq_right h4] at h; cases h

private theorem sfSkipExprOneNo13_of_dec {names : Array LkName} {levels : Array LkLevel}
    {acc : Array LkExpr} {bs rem : List UInt8} {ex : LkExpr}
    (h13 : ∀ tag tl, univDecU8 bs = some (tag, tl) → tag ≠ 13)
    (h : univDecExprOne names levels acc bs = some (ex, rem)) :
    sfSkipExprOneNo13 names.size levels.size acc.size bs = some rem := by
  have hltOf : ∀ {α : Type} {a : Array α} {i : Nat} {x : α}, a[i]? = some x → i < a.size := by
    intro α a i x hx; by_cases h' : i < a.size; · exact h'
    · rw [Array.getElem?_eq_none (by omega)] at hx; cases hx
  unfold univDecExprOne at h; unfold sfSkipExprOneNo13
  cases hu : univDecU8 bs with
  | none => rw [hu] at h; cases h
  | some p8 =>
    rw [hu] at h; dsimp only [bind, Option.bind] at h ⊢
    by_cases h0 : p8.1 == 0
    · rw [ite_eq_left h0] at h ⊢
      cases h64 : univDecU64 p8.2 with
      | none => rw [h64] at h; cases h
      | some p64 =>
        rcases p64 with ⟨bv, bs2⟩
        rw [h64] at h; dsimp only at h ⊢
        by_cases hbv : bv < lkExprMaxBvr
        · rw [ite_eq_left hbv] at h ⊢; simp at h; exact congrArg some h.2
        · rw [ite_eq_right hbv] at h; cases h
    rw [ite_eq_right h0] at h ⊢
    by_cases h3 : p8.1 == 3
    · rw [ite_eq_left h3] at h ⊢
      cases h32 : univDecU32 p8.2 with
      | none => rw [h32] at h; cases h
      | some p =>
        rcases p with ⟨li, bs2⟩
        rw [h32] at h; dsimp only at h ⊢
        cases hg : levels[li]? with
        | none => rw [hg] at h; cases h
        | some lv => rw [hg] at h; simp at h; rw [ite_eq_left (hltOf hg), h.2]
    rw [ite_eq_right h3] at h ⊢
    by_cases h4 : p8.1 == 4
    · rw [ite_eq_left h4] at h ⊢
      cases h32 : univDecU32 p8.2 with
      | none => rw [h32] at h; cases h
      | some p =>
        rcases p with ⟨ni, bs2⟩
        rw [h32] at h; dsimp only at h ⊢
        cases hg : names[ni]? with
        | none => rw [hg] at h; cases h
        | some nm =>
          rw [hg] at h; dsimp only at h
          cases hi : univDecIdxList levels bs2 with
          | none => rw [hi] at h; cases h
          | some pi =>
            rw [hi] at h; simp at h; rw [ite_eq_left (hltOf hg), ← h.2]
            exact sfSkipIdxList_of_dec levels hi
    rw [ite_eq_right h4] at h ⊢
    by_cases h5 : p8.1 == 5
    · rw [ite_eq_left h5] at h ⊢
      cases hf : univDecU32 p8.2 with
      | none => rw [hf] at h; cases h
      | some pf =>
        rcases pf with ⟨fi, bs2⟩
        rw [hf] at h; dsimp only at h ⊢
        cases ha : univDecU32 bs2 with
        | none => rw [ha] at h; cases h
        | some pa =>
          rcases pa with ⟨ai, bs3⟩
          rw [ha] at h; dsimp only at h ⊢
          cases hgf : acc[fi]? with
          | none => rw [hgf] at h; cases h
          | some _ =>
            rw [hgf] at h; dsimp only at h
            cases hga : acc[ai]? with
            | none => rw [hga] at h; cases h
            | some _ =>
              rw [hga] at h; simp at h
              rw [ite_eq_left (by simp [hltOf hgf, hltOf hga]), h.2]
    rw [ite_eq_right h5] at h ⊢
    by_cases h67 : (p8.1 == 6 || p8.1 == 7) = true
    · rw [ite_eq_left h67] at h ⊢
      cases hni : univDecU32 p8.2 with
      | none => rw [hni] at h; cases h
      | some pni =>
        rcases pni with ⟨ni, bs2⟩
        rw [hni] at h; dsimp only at h ⊢
        cases hti : univDecU32 bs2 with
        | none => rw [hti] at h; cases h
        | some pti =>
          rcases pti with ⟨ti, bs3⟩
          rw [hti] at h; dsimp only at h ⊢
          cases hbi : univDecU32 bs3 with
          | none => rw [hbi] at h; cases h
          | some pbi =>
            rcases pbi with ⟨biE, bs4⟩
            rw [hbi] at h; dsimp only at h ⊢
            cases hb8 : univDecU8 bs4 with
            | none => rw [hb8] at h; cases h
            | some pb8 =>
              rw [hb8] at h; dsimp only at h
              have hsk1 : sfSkipBytes 1 bs4 = some pb8.2 := by
                cases h2 : bs4 <;> simp [univDecU8, h2] at hb8; subst hb8; rfl
              rw [hsk1]; dsimp only
              cases hgn : names[ni]? with
              | none => rw [hgn] at h; cases h
              | some _ =>
                rw [hgn] at h; dsimp only at h
                cases hgt : acc[ti]? with
                | none => rw [hgt] at h; cases h
                | some _ =>
                  rw [hgt] at h; dsimp only at h
                  cases hgb : acc[biE]? with
                  | none => rw [hgb] at h; cases h
                  | some _ =>
                    rw [hgb] at h; simp at h
                    rw [ite_eq_left (by simp [hltOf hgn, hltOf hgt, hltOf hgb]), h.2]
    rw [ite_eq_right h67] at h ⊢
    by_cases h8 : p8.1 == 8
    · rw [ite_eq_left h8] at h ⊢
      cases hni : univDecU32 p8.2 with
      | none => rw [hni] at h; cases h
      | some pni =>
        rcases pni with ⟨ni, bs2⟩
        rw [hni] at h; dsimp only at h ⊢
        cases hti : univDecU32 bs2 with
        | none => rw [hti] at h; cases h
        | some pti =>
          rcases pti with ⟨ti, bs3⟩
          rw [hti] at h; dsimp only at h ⊢
          cases hvi : univDecU32 bs3 with
          | none => rw [hvi] at h; cases h
          | some pvi =>
            rcases pvi with ⟨vi, bs4⟩
            rw [hvi] at h; dsimp only at h ⊢
            cases hbi : univDecU32 bs4 with
            | none => rw [hbi] at h; cases h
            | some pbi =>
              rcases pbi with ⟨bdi, bs5⟩
              rw [hbi] at h; dsimp only at h ⊢
              cases hb8 : univDecU8 bs5 with
              | none => rw [hb8] at h; cases h
              | some pb8 =>
                rw [hb8] at h; dsimp only at h
                have hsk1 : sfSkipBytes 1 bs5 = some pb8.2 := by
                  cases h2 : bs5 <;> simp [univDecU8, h2] at hb8; subst hb8; rfl
                rw [hsk1]; dsimp only
                cases hgn : names[ni]? with
                | none => rw [hgn] at h; cases h
                | some _ =>
                  rw [hgn] at h; dsimp only at h
                  cases hgt : acc[ti]? with
                  | none => rw [hgt] at h; cases h
                  | some _ =>
                    rw [hgt] at h; dsimp only at h
                    cases hgv : acc[vi]? with
                    | none => rw [hgv] at h; cases h
                    | some _ =>
                      rw [hgv] at h; dsimp only at h
                      cases hgb : acc[bdi]? with
                      | none => rw [hgb] at h; cases h
                      | some _ =>
                        rw [hgb] at h; simp at h
                        rw [ite_eq_left (by simp [hltOf hgn, hltOf hgt, hltOf hgv, hltOf hgb]),
                          h.2]
    rw [ite_eq_right h8] at h ⊢
    by_cases h9 : p8.1 == 9
    · rw [ite_eq_left h9] at h ⊢
      cases h64 : univDecU64 p8.2 with
      | none => rw [h64] at h; cases h
      | some p64 => rw [h64] at h; simp at h; rw [← h.2]; exact sfSkipBytes_of_u64 h64
    rw [ite_eq_right h9] at h ⊢
    by_cases h10 : p8.1 == 10
    · rw [ite_eq_left h10] at h ⊢
      cases hs : univDecString p8.2 with
      | none => rw [hs] at h; cases h
      | some ps => rw [hs] at h; simp at h; rw [← h.2]; exact sfSkipStr_of_dec hs
    rw [ite_eq_right h10] at h ⊢
    by_cases h11 : p8.1 == 11
    · rw [ite_eq_left h11] at h ⊢
      cases hni : univDecU32 p8.2 with
      | none => rw [hni] at h; cases h
      | some pni =>
        rcases pni with ⟨ni, bs2⟩
        rw [hni] at h; dsimp only at h ⊢
        cases h64 : univDecU64 bs2 with
        | none => rw [h64] at h; cases h
        | some p64 =>
          rw [h64] at h; dsimp only at h
          rw [sfSkipBytes_of_u64 h64]; dsimp only
          cases hsi : univDecU32 p64.2 with
          | none => rw [hsi] at h; cases h
          | some psi =>
            rcases psi with ⟨si, bs4⟩
            rw [hsi] at h; dsimp only at h ⊢
            cases hgn : names[ni]? with
            | none => rw [hgn] at h; cases h
            | some _ =>
              rw [hgn] at h; dsimp only at h
              cases hgs : acc[si]? with
              | none => rw [hgs] at h; cases h
              | some _ =>
                rw [hgs] at h; simp at h
                rw [ite_eq_left (by simp [hltOf hgn, hltOf hgs]), h.2]
    rw [ite_eq_right h11] at h ⊢
    by_cases h12 : p8.1 == 12
    · rw [ite_eq_left h12] at h ⊢
      cases hnl : univDecU32 p8.2 with
      | none => rw [hnl] at h; cases h
      | some pnl =>
        rcases pnl with ⟨nlim, bs2⟩
        rw [hnl] at h; dsimp only at h ⊢
        by_cases hgt : nlim > 4096
        · rw [ite_eq_left hgt] at h; cases h
        · rw [ite_eq_right hgt] at h ⊢
          cases hls : univDecLimbsAux nlim bs2 with
          | none => rw [hls] at h; cases h
          | some pls =>
            rw [hls] at h; simp at h; rw [← h.2]; exact sfSkipBytes_of_limbs hls
    rw [ite_eq_right h12] at h ⊢
    have hne13 : (p8.1 == 13) = false := beq_false_of_ne (h13 p8.1 p8.2 hu)
    rw [ite_eq_right (by simp [hne13])] at h; cases h

theorem sfExprsNoTag13Aux_step_ne13 (names : Array LkName) (levels : Array LkLevel) :
    ∀ {k i : Nat} {acc evs : Array LkExpr} {bs rem : List UInt8},
      i < k → sfExprsNoTag13Aux names.size levels.size k acc.size bs = true →
      univDecExprsAux names levels i acc bs = some (evs, rem) →
      ∀ b tl, rem = b :: tl → b.toNat ≠ 13
  | 0, _, _, _, _, _, hi, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, 0, acc, evs, bs, rem, _, hno, hdec, b, tl, hrem => by
    simp only [univDecExprsAux, Option.some.injEq, Prod.mk.injEq] at hdec
    obtain ⟨_, rfl⟩ := hdec; subst hrem
    unfold sfExprsNoTag13Aux univDecU8 at hno
    intro heq; simp [heq] at hno
  | k + 1, i + 1, acc, evs, bs, rem, hi, hno, hdec, b, tl, hrem => by
    simp only [univDecExprsAux, bind, Option.bind] at hdec
    cases h1 : univDecExprOne names levels acc bs with
    | none => rw [h1] at hdec; cases hdec
    | some pair =>
      rcases pair with ⟨ex, bs1⟩
      rw [h1] at hdec
      have hne13 : ∀ tag tl, univDecU8 bs = some (tag, tl) → tag ≠ 13 := fun tag tl hu heq => by
        subst heq; unfold sfExprsNoTag13Aux at hno; rw [hu] at hno; simp at hno
      have hno1 : sfExprsNoTag13Aux names.size levels.size k (acc.push ex).size bs1 = true := by
        unfold sfExprsNoTag13Aux at hno
        cases hu : univDecU8 bs with
        | none => unfold univDecExprOne at h1; rw [hu] at h1; cases h1
        | some p8 =>
          rw [hu] at hno; dsimp only at hno
          have ht : (p8.1 == 13) = false := beq_false_of_ne (hne13 p8.1 p8.2 hu)
          rw [ite_eq_right (by simp [ht]), sfSkipExprOneNo13_of_dec hne13 h1] at hno
          simpa [Array.size_push] using hno
      exact sfExprsNoTag13Aux_step_ne13 names levels (Nat.lt_of_succ_lt_succ hi) hno1 hdec b tl hrem

theorem sfLksfNoTag13_defP0 : sfLksfNoTag13 sfStreamDefP0 = true := by decide
theorem sfLksfNoTag13_badSort : sfLksfNoTag13 sfStreamBadSort = true := by decide

/-- Every `LKSF` stream whose magic header is malformed (`bs_kissat_bad_hdr`, etc.) satisfies
`sfLksfNoTag13 bs = true`! -/
theorem sfLksfNoTag13_of_badHeader {bs : List UInt8} (h : sfIsBadLksfHeader bs = true) :
    sfLksfNoTag13 bs = true := by
  unfold sfLksfNoTag13
  by_cases hlt : bs.length < 20
  · simp [hlt]
  simp only [hlt, ↓reduceIte]
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 ::
    b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: rest =>
    unfold sfIsBadLksfHeader sfPeekU32LE at h
    have hnotLen : ¬ (rest.length + 20 < 20) := by omega
    have h1 :
        (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat != 0x46534B4C ||
         b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat > 65536 ||
         b8.toNat + 256 * b9.toNat + 65536 * b10.toNat + 16777216 * b11.toNat > 65536 ||
         b12.toNat + 256 * b13.toNat + 65536 * b14.toNat + 16777216 * b15.toNat > 65536 ||
         b16.toNat + 256 * b17.toNat + 65536 * b18.toNat + 16777216 * b19.toNat > 65536) =
        true := by simpa [hnotLen] using h
    dsimp only [univDecU32]
    by_cases hmag :
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) != univMagicLksf) = true
    · rw [ite_eq_left hmag]
    · rw [ite_eq_right hmag]
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, univMagicLksf] at h1 hmag
      have hgt :
          (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) > 65536 ||
           b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)) > 65536 ||
           b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) > 65536 ||
           b16.toNat + 256 * (b17.toNat + 256 * (b18.toNat + 256 * b19.toNat)) > 65536) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases h1 with (((h1 | h2) | h3) | h4) | h5
        · exfalso; apply hmag; omega
        · left; left; left; omega
        · left; left; right; omega
        · left; right; omega
        · right; omega
      rw [ite_eq_left hgt]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp at hlt

/-! ## 2. Gap A Strengthened Outer Loop Invariants (`v2AlignEnvInv`, `v2AlignTcInv`) -/

/-- Gap-A aligned outer `LkEnv` loop invariant: `sfSafeEnvInv ∧ v2EnvRecArityOk`. -/
@[expose] def v2AlignEnvInv (st : DecodeSt) (envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  sfSafeEnvInv st envRaw d ∧ v2EnvRecArityOk st d

/-- Gap-A aligned `LkTcState` loop invariant (outer & Mode-V):
`sfSafeTcInv ∧ d.ngIdx.toNat ≤ 0xFFFFFFFF`. -/
@[expose] def v2AlignTcInv (st : DecodeSt) (stRaw envRaw : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  sfSafeTcInv st stRaw envRaw d ∧ d.ngIdx.toNat ≤ 0xFFFFFFFF

theorem v2AlignEnvInv_empty (st : DecodeSt) (envRaw : BitVec 64) (hne : envRaw ≠ 0#64) :
    v2AlignEnvInv st envRaw LkDecodeEnvData.empty :=
  ⟨sfSafeEnvInv_empty st envRaw hne, fun _ _ hs => by cases hs⟩

theorem v2AlignTcInv_init (st : DecodeSt) (stRaw envRaw nm : BitVec 64)
    (hstNe : stRaw ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    v2AlignTcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)) :=
  ⟨sfSafeTcInv_init st stRaw envRaw nm hstNe henvNe hNm, by
    simp [LkDecodeTcStateData.init]⟩

theorem v2AlignTcInv_mvInit (st : DecodeSt) (blk nm : BitVec 64)
    (hblkNe : blk ≠ 0#64) (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    v2AlignTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64) :=
  ⟨sfSafeTcInv_mvInit st blk nm hblkNe hNm, by
    simp [LkDecodeTcStateData.init]⟩

theorem v2AlignEnvInv_mono {H H' : LkHeapMap} {ext ext' : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData}
    (hEnv : v2AlignEnvInv (H, ext) envRaw d) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp d.bag)) H H') :
    v2AlignEnvInv (H', ext') envRaw d := by
  have hp : LkDecodePreservesOn (H, ext) (H', ext') d.bag (fun _ => False) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root hq) hv,
     fun _ _ _ h => False.elim h⟩
  refine ⟨sfSafeEnvInv_preserve hEnv.1 hp hwf', fun s rv hs hu hci' => ?_⟩
  by_cases hes : d.es = 0#64
  · rw [(hEnv.1.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, ci0, _, _, hci0, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
    have hciB : 0 < d.bag s.cinfo := by
      unfold LkDecodeEnvData.bag
      have aux : ∀ {ss : List LkEnvSlot}, s ∈ ss → (s.state &&& 3#64) = 1#64 →
          0 < bagOfEnvSlots ss s.cinfo := by
        intro ss; induction ss with
        | nil => intro hm; cases hm
        | cons x xs ih =>
          intro hm hst; dsimp only [bagOfEnvSlots]
          rcases List.mem_cons.mp hm with rfl | htl
          · rw [ite_eq_left hst]
            exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
          · by_cases hx : (x.state &&& 3#64) = 1#64
            · rw [ite_eq_left hx]
              exact bagAdd_pos_right (bagAdd_pos_right (ih htl hst))
            · rw [ite_eq_right hx]; exact ih htl hst
      exact aux hs hu
    have hci1 : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root hciB) hci0
    rcases hci' with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci1 with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := hEnv.2 s rv0 hs hu hci0
      rcases hci1 with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with heq; subst heq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨_, _, np1, ni1, nm1, nmin1, _, hrc1, _, _, hnp1, hni1, hnm1, hnmin1, _⟩
          rcases hrv0 with ⟨_, _, np0, ni0, nm0, nmin0, _, hrc0, _, _, hnp0, hni0, hnm0, hnmin0, _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hp, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hp, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hwf' hnp1 hnp0, liveNatIn_func hwf' hni1 hni0,
                liveNatIn_func hwf' hnm1 hnm0, liveNatIn_func hwf' hnmin1 hnmin0]
              exact hAr0
            · cases hp
          · cases hp
        · cases hp
      · cases hp

theorem v2AlignTcInv_preserve {stA stB : DecodeSt} {stRaw envRaw : BitVec 64}
    {d : LkDecodeTcStateData} {KeepRaw : BitVec 64 → Prop}
    (hTc : v2AlignTcInv stA stRaw envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) :
    v2AlignTcInv stB stRaw envRaw d :=
  ⟨sfSafeTcInv_preserve hTc.1 hp, hTc.2⟩

theorem v2NoMDataHeap_of_noTag10 {H : LkHeapMap}
    (h10 : ∀ p o, H p = some o → o.hdr.tag.toNat ≠ 10) : v2NoMDataHeap H := by
  intro p e he
  induction e generalizing p with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    exact ⟨rfl, trivial⟩
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, _, hf, ha⟩
    exact ⟨rfl, (ihf fp hf).2, (iha ap ha).2⟩
  | lam _ ty bd _ iht ihb =>
    rcases he with ⟨_, tp, bp, _, _, ht, hb⟩
    exact ⟨rfl, (iht tp ht).2, (ihb bp hb).2⟩
  | forallE _ ty bd _ iht ihb =>
    rcases he with ⟨_, tp, bp, _, _, ht, hb⟩
    exact ⟨rfl, (iht tp ht).2, (ihb bp hb).2⟩
  | letE _ ty val bd _ iht ihv ihb =>
    rcases he with ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
    exact ⟨rfl, (iht tp ht).2, (ihv vp hv).2, (ihb bp hb).2⟩
  | proj _ _ st ih =>
    rcases he with ⟨_, _, sp, _, _, _, hs⟩
    exact ⟨rfl, (ih sp hs).2⟩
  | mdata _ _ _ =>
    rcases he with ⟨_, _, ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp0, _⟩⟩, _, _⟩
    · exact absurd htag (h10 p o ho)
    · cases hp0

/-! ## 3. Generic `wp_noCallee_transfer` & `foldFnEnv_wpRoInd_conj_wp` -/

mutual
/-- Decidable syntactic check on `TFlat` that `bad` is never called and there is no `callInd`. -/
@[expose] def tflatNoCallee (bad : Sym) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => tflatNoCallee bad k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k => tflatNoCallee bad k
  | .call f _ _ k _ => (f != bad) && tflatNoCallee bad k
  | .callTable tbl _ _ _ k => tbl.targets.all (· != bad) && tflatNoCallee bad k
  | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => false
  | .jnz _ t e => tflatNoCallee bad t && tflatNoCallee bad e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bs k => tblocksNoCallee bad bs && tflatNoCallee bad k

@[expose] def tblocksNoCallee (bad : Sym) {rs : List Ty} {sig : List (List Ty)} :
    TBlocks rs sig → Bool
  | .nil => true
  | .cons b bs => tflatNoCallee bad b && tblocksNoCallee bad bs
end

/-- Decidable syntactic check that `bad` is never called in `f.body`. -/
@[expose] def fnNoCallee (bad : Sym) (f : Fn) : Bool :=
  tflatNoCallee bad (reifyFunc f.body)

mutual
private theorem denote_wp_noCallee_aux {bad : Sym} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hEq : ∀ g as bs xs m Q X, g ≠ bad → Γ₁ g as bs xs m Q X → Γ₂ g as bs xs m Q X) :
    (tf : TFlat rs) → tflatNoCallee bad tf = true →
    ∀ (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts))
      {Q : Post rs} {X : XPost} m,
      wp Γ₁ Q X (denote Val Cont tf vs ls) m → wp Γ₂ Q X (denote Val Cont tf vs ls) m
  | .let_ op k, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee] at hno; dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs op.args <;> simp only [hda] at h ⊢
    · exact h
    · exact Op.wp_mono (fun r => denote_wp_noCallee_aux hEq k hno (pushTup r vs) ls m) h
  | .roAddr _ _, _, _, _, _, _, _, h | .fnAddr _ _, _, _, _, _, _, _, h => h
  | .load t a k, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee] at hno; dsimp only [denote] at h ⊢
    cases hda : denoteArg vs a <;> simp only [hda] at h ⊢
    · exact h
    · rcases h with ⟨v, hv, hk⟩
      exact ⟨v, hv, denote_wp_noCallee_aux hEq k hno (⟨t, v⟩ :: vs) ls m hk⟩
  | .store v a k, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee] at hno; dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v <;> simp only [hdv] at h ⊢
    · exact h
    · cases hda : denoteArg vs a <;> simp only [hda] at h ⊢
      · exact h
      · exact ⟨h.1, denote_wp_noCallee_aux hEq k hno vs ls _ h.2⟩
  | .call f _ args k _, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee, Bool.and_eq_true, bne_iff_ne] at hno
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢
    · exact h
    · rcases h with ⟨P, E, hc, hk, hE⟩
      exact ⟨P, E, hEq f _ _ _ _ _ _ hno.1 hc,
        fun r m' hr => denote_wp_noCallee_aux hEq k hno.2 (pushTup r vs) ls m' (hk r m' hr), hE⟩
  | .callTable tbl _ idx args k, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee, Bool.and_eq_true] at hno
    dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx <;> simp only [hdi] at h ⊢
    · exact h
    · cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢
      · exact h
      · rcases h with ⟨f, hf, P, E, hc, hk, hE⟩
        have hne : f ≠ bad :=
          bne_iff_ne.mp (List.all_eq_true.mp hno.1 f (List.mem_of_getElem? hf))
        exact ⟨f, hf, P, E, hEq f _ _ _ _ _ _ hne hc,
          fun r m' hr => denote_wp_noCallee_aux hEq k hno.2 (pushTup r vs) ls m' (hk r m' hr), hE⟩
  | .callInd _ _ _ _, hno, _, _, _, _, _, _
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _ => by simp [tflatNoCallee] at hno
  | .jnz c t e, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee, Bool.and_eq_true] at hno
    dsimp only [denote] at h ⊢
    cases hdc : denoteArg vs c <;> simp only [hdc] at h ⊢
    · exact h
    · exact ⟨fun hc => denote_wp_noCallee_aux hEq t hno.1 vs ls m (h.1 hc),
        fun hc => denote_wp_noCallee_aux hEq e hno.2 vs ls m (h.2 hc)⟩
  | .jump (ts := ts) j args, _, vs, ls, _, _, m, h => by
    dsimp only [denote] at h ⊢
    cases hl : lookupL ls ts j <;> simp only [hl] at h ⊢
    · exact h
    · cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢ <;> exact h
  | .ret vs', _, vs, _, _, _, m, h => by
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs vs' <;> simp only [hda] at h ⊢ <;> exact h
  | .exit _ args, _, vs, _, _, _, m, h => by
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢ <;> exact h
  | .hlt, _, _, _, _, _, _, h => h
  | .group bodies k, hno, vs, ls, Q, X, m, h => by
    simp only [tflatNoCallee, Bool.and_eq_true] at hno
    dsimp only [denote, wp] at h ⊢
    intro Js hcl
    refine denote_wp_noCallee_aux hEq k hno.2 vs (pushTup Js ls) m (h Js ?_)
    rw [closed_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (denoteB_wp_noCallee_aux hEq bodies hno.1 i vs (pushTup Js ls) xs m' hb)

private theorem denoteB_wp_noCallee_aux {bad : Sym} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hEq : ∀ g as bs xs m Q X, g ≠ bad → Γ₁ g as bs xs m Q X → Γ₂ g as bs xs m Q X) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    tblocksNoCallee bad tb = true →
    {ts : List Ty} → (i : Member ts sig) →
    (vs : List ((t : Ty) × Val t)) → (ls : List ((ts : List Ty) × Cont ts)) →
    (xs : Tup Val ts) → {Q : Post rs} → {X : XPost} → ∀ m,
      wp Γ₁ Q X ((denoteB Val Cont tb vs ls).get i xs) m →
      wp Γ₂ Q X ((denoteB Val Cont tb vs ls).get i xs) m
  | _ :: _, .cons b _, hno, _, .here, vs, ls, xs, _, _, m, h => by
    simp only [tblocksNoCallee, Bool.and_eq_true] at hno
    exact denote_wp_noCallee_aux hEq b hno.1 (pushTup xs vs) ls m h
  | _ :: _, .cons _ bs, hno, _, .there i, vs, ls, xs, _, _, m, h => by
    simp only [tblocksNoCallee, Bool.and_eq_true] at hno
    exact denoteB_wp_noCallee_aux hEq bs hno.2 i vs ls xs m h
end

theorem wp_noCallee_transfer {bad : Sym} {Γ₁ Γ₂ : Env} {f : Fn}
    (hwf : f.Wf) (hno : fnNoCallee bad f = true)
    (hEq : ∀ g as bs xs m Q X, g ≠ bad → Γ₁ g as bs xs m Q X → Γ₂ g as bs xs m Q X)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Func.wp Γ₁ f.body xs m Q X) : Func.wp Γ₂ f.body xs m Q X := by
  have h1 : (Func.renorm f.body).wp Γ₁ xs m Q X := by
    rw [Func.wp_iff_wpGen (Func.renorm_wf f.body)]
    rw [Func.wp_iff_wpGen hwf] at h
    exact (Func.renorm_wpGen_iff ObsSem.plain_mono hwf).mpr h
  have h2 : (Func.renorm f.body).wp Γ₂ xs m Q X :=
    denote_wp_noCallee_aux hEq (reifyFunc f.body) hno (pushTup xs []) [] m h1
  rw [Func.wp_iff_wpGen hwf]
  rw [Func.wp_iff_wpGen (Func.renorm_wf f.body)] at h2
  exact (Func.renorm_wpGen_iff ObsSem.plain_mono hwf).mp h2

private theorem la_mem_inter_empty_iff {m1 m2 : Mem 64} :
    m1.inter m2 = ∅ ↔ ∀ a, a ∈ m1 → a ∉ m2 := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  constructor
  · intro h a ha1 ha2
    have := h a; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at this
    exact this ⟨ha1, ha2⟩
  · intro h a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact h a ha.1 ha.2

private theorem la_roLoadMem_eq_union {roMem m : Mem 64} (hd : m.inter roMem = ∅) :
    roLoadMem roMem m = m.union roMem := by
  apply ExtHashMap.ext_getElem?; intro k
  unfold roLoadMem
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases hmk : m[k]? with
  | none =>
    simp only [Option.none_or]
    cases hrk : roMem[k]? <;> rfl
  | some v =>
    have hkm : k ∈ m := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hmk])
    have hkNotRo : k ∉ roMem := la_mem_inter_empty_iff.mp hd k hkm
    rw [ExtHashMap.getElem?_eq_none hkNotRo]; rfl

private theorem la_storeMem_union_disj {roMem m : Mem 64} {t : Ty} {a : BitVec 64}
    {v : Val t} (hd : m.inter roMem = ∅) (hok : storeOk m t a) :
    (storeMem m t a v).inter roMem = ∅ ∧
    storeMem (m.union roMem) t a v = (storeMem m t a v).union roMem := by
  rcases hok with ⟨i, hi⟩
  have ⟨heq, hd'⟩ := Mem.storeInt_frame_disjoint
    ((toBits t v).setWidth (8 * t.bytes)).toInt hd hi
  exact ⟨hd', heq⟩

mutual
/-- Decidable syntactic check on `TFlat`: zero `roAddr`, `fnAddr`, `callInd`, `stackalloc`, `exit`.
-/
@[expose] def tflatNoRoInd : {rs : List Ty} → TFlat rs → Bool
  | _, .let_ _ k => tflatNoRoInd k
  | _, .roAddr _ _ | _, .fnAddr _ _ | _, .callInd _ _ _ _ | _, .stackalloc _ _ _ _ _
  | _, .exit _ _ => false
  | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _ | _, .callTable _ _ _ _ k =>
      tflatNoRoInd k
  | _, .jnz _ t e => tflatNoRoInd t && tflatNoRoInd e
  | _, .jump _ _ | _, .ret _ | _, .hlt => true
  | _, .group bs k => tblocksNoRoInd bs && tflatNoRoInd k

@[expose] def tblocksNoRoInd : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, _, .nil => true
  | _, _, .cons b bs => tflatNoRoInd b && tblocksNoRoInd bs
end

private theorem la_op_wp_conj {rs : List Ty} (op : Op Val rs)
    {p q : Tup Val rs → Prop} (hp : op.wp p) (hq : op.wp q) :
    op.wp (fun r => p r ∧ q r) := by
  cases op with
  | mk code args => exact OpCode.wp_conj code (vals args) hp hq

private inductive RoConjLs (roMem : Mem 64) :
    List ((ts : List Ty) × Cont ts) →
    List ((ts : List Ty) × Cont ts) →
    List ((ts : List Ty) × Cont ts) → Prop
  | nil : RoConjLs roMem [] [] []
  | cons {ts : List Ty} {j1 j2 j12 : Cont ts} {ls1 ls2 ls12} :
      (∀ xs m, m.inter roMem = ∅ → j1 xs m → j2 xs (m.union roMem) → j12 xs m) →
      RoConjLs roMem ls1 ls2 ls12 →
      RoConjLs roMem (⟨ts, j1⟩ :: ls1) (⟨ts, j2⟩ :: ls2) (⟨ts, j12⟩ :: ls12)

private theorem roConjLs_pushTup {roMem : Mem 64} :
    {sig : List (List Ty)} → (Js1 Js2 Js : Tup Cont sig) →
    (∀ ts (i : Member ts sig) xs m, m.inter roMem = ∅ →
      Js1.get i xs m → Js2.get i xs (m.union roMem) → Js.get i xs m) →
    {ls1 ls2 ls12 : _} → RoConjLs roMem ls1 ls2 ls12 →
    RoConjLs roMem (pushTup Js1 ls1) (pushTup Js2 ls2) (pushTup Js ls12)
  | [], (), (), (), _, _, _, _, hls => hls
  | _ :: _, (_, js1), (_, js2), (_, js), hJ, _, _, _, hls =>
    roConjLs_pushTup js1 js2 js (fun ts i => hJ ts (.there i)) (.cons (hJ _ .here) hls)

private theorem lookupL_roConjLs {roMem : Mem 64}
    {ls1 ls2 ls12 : List ((ts : List Ty) × Cont ts)}
    (h : RoConjLs roMem ls1 ls2 ls12) (ts : List Ty) (idx : Nat) :
    match lookupL ls1 ts idx, lookupL ls2 ts idx, lookupL ls12 ts idx with
    | some j1, some j2, some j12 =>
      ∀ xs m, m.inter roMem = ∅ → j1 xs m → j2 xs (m.union roMem) → j12 xs m
    | none, none, none => True
    | _, _, _ => False := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons us _ _ _ _ _ _ hj _ ih =>
    cases idx with
    | zero =>
      dsimp only [lookupL, listGet?, castListTy]
      cases listTyDecEq us ts with
      | isFalse _ => trivial
      | isTrue heq => subst heq; exact hj
    | succ idx =>
      dsimp only [lookupL, listGet?]; exact ih idx

private def laDiagCtxV (vs : List ((t : Ty) × Val t)) : Ctx Val Val :=
  vs.map fun ⟨t, v⟩ => ⟨t, v, v⟩

private def laDiagCtxL (ls : List ((ts : List Ty) × Cont ts)) : Ctx Cont Cont :=
  ls.map fun ⟨ts, l⟩ => ⟨ts, l, l⟩

private theorem la_ctxRel_diagV : (vs : List ((t : Ty) × Val t)) →
    CtxRel (laDiagCtxV vs) vs vs
  | [] => .nil
  | ⟨_, _⟩ :: vs =>
    .cons List.mem_cons_self ((la_ctxRel_diagV vs).mono fun _ hp => List.mem_cons_of_mem _ hp)

private theorem la_ctxRel_diagL : (ls : List ((ts : List Ty) × Cont ts)) →
    CtxRel (laDiagCtxL ls) ls ls
  | [] => .nil
  | ⟨_, _⟩ :: ls =>
    .cons List.mem_cons_self ((la_ctxRel_diagL ls).mono fun _ hp => List.mem_cons_of_mem _ hp)

private theorem la_diagV_diagV (vs : List ((t : Ty) × Val t)) : DiagV (laDiagCtxV vs) := by
  intro p hp; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp; rfl

private theorem la_monoD_diagL : (ls : List ((ts : List Ty) × Cont ts)) → MonoD (laDiagCtxL ls)
  | [] => fun _ hp => nomatch hp
  | ⟨_, _⟩ :: ls => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · intro _ _ h; exact h
    · exact la_monoD_diagL ls p htl

private theorem la_monoD_zip_of_le {sig : List (List Ty)} {Ja Jb : Tup Cont sig}
    (hle : ∀ {us} (j : Member us sig) ys m', Ja.get j ys m' → Jb.get j ys m') :
    MonoD (Tup.zip Ja Jb) := by
  induction sig with
  | nil => intro _ hp; cases hp
  | cons u us ih =>
    rcases Ja with ⟨a, ja⟩; rcases Jb with ⟨b, jb⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hle .here
    · exact ih (fun j => hle (.there j)) p htl

private theorem la_monoD_append {D1 D2 : Ctx Cont Cont} (h1 : MonoD D1) (h2 : MonoD D2) :
    MonoD (D1 ++ D2) := fun p hp =>
  (List.mem_append.mp hp).elim (h1 p) (h2 p)

private theorem laLfpWp_unfold (Γ : Env) {rs : List Ty} {sig : List (List Ty)}
    (Q : Post rs) (X : XPost) {G : Ctx Val Val} {D : Ctx Cont Cont}
    (hG : DiagV G) (hD : MonoD D)
    {bodies : Tup Cont sig → Blocks Val Cont rs sig}
    (hwf : ∀ Ja Jb, WfB G (Tup.zip Ja Jb ++ D) (bodies Ja) (bodies Jb))
    {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64)
    (h : (lfp Γ Q X bodies).get i xs m) :
    wp Γ Q X ((bodies (lfp Γ Q X bodies)).get i xs) m := by
  let Js1 : Tup Cont sig := Tup.ofMember sig fun j ys m' =>
    wp Γ Q X ((bodies (lfp Γ Q X bodies)).get j ys) m'
  have hle1 : ∀ {us} (j : Member us sig) ys m', Js1.get j ys m' →
      (lfp Γ Q X bodies).get j ys m' := by
    intro us j ys m' hj; rw [Tup.get_ofMember] at hj
    exact (closed_iff Γ Q X _ _).mp (lfp_closed hG hD hwf) j ys m' hj
  have hcl1 : Closed Γ Q X (bodies Js1) Js1 := by
    rw [closed_iff]; intro us j ys m' hb; rw [Tup.get_ofMember]
    exact wp_label_mono ((hwf Js1 (lfp Γ Q X bodies)).get j ys ys) (hG.append ys)
      ((mono_zip _ _ hle1).append hD) m' hb
  have h1 := lfp_le hcl1 i xs m h
  rwa [Tup.get_ofMember] at h1

mutual
private theorem denote_wpRoInd_conj_wp {ro : RoState} {Γr Γw : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    (hCall : ∀ (g : Sym) (as bs : List Ty) (xs : Tup Val as) (m_mut : Mem 64)
      (P1 P2 : Post bs) (E1 E2 : XPost),
      m_mut.inter ro.mem = ∅ →
      (∀ (f : Sym) (c : List Ty) (y : Tup Val c) (m' : Mem 64), E1 f c y m' → False) →
      (∀ (f : Sym) (c : List Ty) (y : Tup Val c) (m' : Mem 64), E2 f c y m' → False) →
      Γr g as bs xs m_mut P1 E1 →
      Γw g as bs xs (m_mut.union ro.mem) P2 E2 →
      Γr g as bs xs m_mut (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
        (fun _ _ _ _ => False)) :
    (tf : TFlat rs) → tflatNoRoInd tf = true →
    {Q1 Q2 Q : Post rs} →
    (∀ r m, m.inter ro.mem = ∅ → Q1 r m → Q2 r (m.union ro.mem) → Q r m) →
    (vs : List ((t : Ty) × Val t)) →
    {ls1 ls2 ls12 : List ((ts : List Ty) × Cont ts)} →
    RoConjLs ro.mem ls1 ls2 ls12 →
    ∀ m_mut, m_mut.inter ro.mem = ∅ →
      wpRoInd ro Γr Ψ Q1 (fun _ _ _ _ => False) (denote Val Cont tf vs ls1) m_mut →
      wp Γw Q2 (fun _ _ _ _ => False) (denote Val Cont tf vs ls2) (m_mut.union ro.mem) →
      wpRoInd ro Γr Ψ Q (fun _ _ _ _ => False) (denote Val Cont tf vs ls12) m_mut
  | .let_ op k, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd] at hno; dsimp only [denote] at h1 h2 ⊢
    cases hda : denoteArgs vs op.args <;> simp only [hda] at h1 h2 ⊢
    · exact h1
    · dsimp only [wpRoInd, wp] at h1 h2 ⊢
      exact Op.wp_mono (fun r ⟨hr1, hr2⟩ =>
        denote_wpRoInd_conj_wp hCall k hno hQ (pushTup r vs) hls m_mut hd hr1 hr2)
        (la_op_wp_conj (Op.mk op.code _) h1 h2)
  | .roAddr _ _, hno, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .fnAddr _ _, hno, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callInd _ _ _ _, hno, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .exit _ _, hno, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [tflatNoRoInd] at hno
  | .load t a k, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd] at hno; dsimp only [denote] at h1 h2 ⊢
    cases hda : denoteArg vs a <;> simp only [hda] at h1 h2 ⊢
    · exact h1
    · rcases h1 with ⟨v1, hv1, hk1⟩; rcases h2 with ⟨v2, hv2, hk2⟩
      rw [la_roLoadMem_eq_union hd] at hv1
      have hv : v1 = v2 := Option.some.inj (hv1.symm.trans hv2); subst hv
      exact ⟨v1, by rw [la_roLoadMem_eq_union hd]; exact hv1,
        denote_wpRoInd_conj_wp hCall k hno hQ (⟨t, v1⟩ :: vs) hls m_mut hd hk1 hk2⟩
  | .store (t := t) v a k, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd] at hno; dsimp only [denote] at h1 h2 ⊢
    cases hdv : denoteArg vs v <;> simp only [hdv] at h1 h2 ⊢
    · exact h1
    · rename_i vv
      cases hda : denoteArg vs a <;> simp only [hda] at h1 h2 ⊢
      · exact h1
      · rename_i va
        dsimp only [wpRoInd, wp] at h1 h2 ⊢
        have ⟨hd', hsU⟩ := la_storeMem_union_disj (v := vv.val) hd h1.1
        rw [hsU] at h2
        exact ⟨h1.1, denote_wpRoInd_conj_wp hCall k hno hQ vs hls _ hd' h1.2 h2.2⟩
  | .call f _ args k _, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd] at hno; dsimp only [denote] at h1 h2 ⊢
    cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2 ⊢
    · exact h1
    · rcases h1 with ⟨P1, E1, hc1, hk1, hE1⟩; rcases h2 with ⟨P2, E2, hc2, hk2, hE2⟩
      refine ⟨fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem),
        fun _ _ _ _ => False, hCall f _ _ _ m_mut P1 P2 E1 E2 hd hE1 hE2 hc1 hc2,
        fun r m' ⟨hp1, hd', hp2⟩ =>
          denote_wpRoInd_conj_wp hCall k hno hQ (pushTup r vs) hls m' hd' (hk1 r m' hp1)
            (hk2 r (m'.union ro.mem) hp2),
        fun _ _ _ _ hf => hf⟩
  | .callTable tbl _ idx args k, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd] at hno; dsimp only [denote] at h1 h2 ⊢
    cases hdi : denoteArg vs idx <;> simp only [hdi] at h1 h2 ⊢
    · exact h1
    · cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2 ⊢
      · exact h1
      · rcases h1 with ⟨f1, hf1, P1, E1, hc1, hk1, hE1⟩
        rcases h2 with ⟨f2, hf2, P2, E2, hc2, hk2, hE2⟩
        have hfEq : f1 = f2 := Option.some.inj (hf1.symm.trans hf2); subst hfEq
        refine ⟨f1, hf1, fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem),
          fun _ _ _ _ => False, hCall f1 _ _ _ m_mut P1 P2 E1 E2 hd hE1 hE2 hc1 hc2,
          fun r m' ⟨hp1, hd', hp2⟩ =>
            denote_wpRoInd_conj_wp hCall k hno hQ (pushTup r vs) hls m' hd' (hk1 r m' hp1)
              (hk2 r (m'.union ro.mem) hp2),
          fun _ _ _ _ hf => hf⟩
  | .jnz c t e, hno, _, _, _, hQ, vs, _, _, _, hls, m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd, Bool.and_eq_true] at hno
    dsimp only [denote] at h1 h2 ⊢
    cases hdc : denoteArg vs c <;> simp only [hdc] at h1 h2 ⊢
    · exact h1
    · exact ⟨fun hc => denote_wpRoInd_conj_wp hCall t hno.1 hQ vs hls m_mut hd (h1.1 hc) (h2.1 hc),
        fun hc => denote_wpRoInd_conj_wp hCall e hno.2 hQ vs hls m_mut hd (h1.2 hc) (h2.2 hc)⟩
  | .jump (ts := ts) j args, _, _, _, _, _, vs, ls1, ls2, ls12, hls, m_mut, hd, h1, h2 => by
    dsimp only [denote] at h1 h2 ⊢
    have hlk := lookupL_roConjLs hls ts j
    cases hl1 : lookupL ls1 ts j <;> cases hl2 : lookupL ls2 ts j <;>
        cases hl12 : lookupL ls12 ts j <;> simp only [hl1, hl2, hl12] at hlk h1 h2 ⊢
    · exact h1
    · cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2 ⊢
      · exact h1
      · exact hlk _ m_mut hd h1 h2
  | .ret vs', _, _, _, _, hQ, vs, _, _, _, _, m_mut, hd, h1, h2 => by
    dsimp only [denote] at h1 h2 ⊢
    cases hda : denoteArgs vs vs' <;> simp only [hda] at h1 h2 ⊢
    · exact h1
    · exact hQ _ m_mut hd h1 h2
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ => h1
  | .group (sig := sig) bodies k, hno, Q1, Q2, Q, hQ, vs, ls1, ls2, ls12, hls,
      m_mut, hd, h1, h2 => by
    simp only [tflatNoRoInd, Bool.and_eq_true] at hno
    dsimp only [denote, wpRoInd, wp] at h1 h2 ⊢
    intro Js hcl
    let bodies2 : Tup Cont sig → Blocks Val Cont rs sig :=
      fun Js2 => denoteB Val Cont bodies vs (pushTup Js2 ls2)
    have hwfB2 : ∀ Ja Jb, WfB (laDiagCtxV vs) (Tup.zip Ja Jb ++ laDiagCtxL ls2)
        (bodies2 Ja) (bodies2 Jb) := fun Ja Jb =>
      denoteB_wf bodies (la_ctxRel_diagV vs) (ctxRel_pushTup Ja Jb (la_ctxRel_diagL ls2))
    let Js2 := lfp Γw Q2 (fun _ _ _ _ => False) bodies2
    have hcl2 : Closed Γw Q2 (fun _ _ _ _ => False) (bodies2 Js2) Js2 :=
      lfp_closed (la_diagV_diagV vs) (la_monoD_diagL ls2) hwfB2
    let Js1 : Tup Cont sig := Tup.ofMember sig fun i xs m' =>
      m'.inter ro.mem = ∅ → Js2.get i xs (m'.union ro.mem) → Js.get i xs m'
    have hJrel : ∀ ts (i : Member ts sig) xs m', m'.inter ro.mem = ∅ →
        Js1.get i xs m' → Js2.get i xs (m'.union ro.mem) → Js.get i xs m' := by
      intro ts i xs m' hd' hj1 hj2; rw [Tup.get_ofMember] at hj1; exact hj1 hd' hj2
    have hls' := roConjLs_pushTup Js1 Js2 Js hJrel hls
    have hcl1 : ClosedRoInd ro Γr Ψ Q1 (fun _ _ _ _ => False)
        (denoteB Val Cont bodies vs (pushTup Js1 ls1)) Js1 := by
      rw [closedRoInd_iff]; intro ts i xs m' hb1
      rw [Tup.get_ofMember]; intro hd' hj2
      have hb2 := laLfpWp_unfold Γw Q2 (fun _ _ _ _ => False) (la_diagV_diagV vs)
        (la_monoD_diagL ls2) hwfB2 i xs (m'.union ro.mem) hj2
      have hb12 := denoteB_wpRoInd_conj_wp hCall bodies hno.1 hQ i vs hls' xs m' hd' hb1 hb2
      exact (closedRoInd_iff ro Γr Ψ Q (fun _ _ _ _ => False) _ Js).mp hcl i xs m' hb12
    exact denote_wpRoInd_conj_wp hCall k hno.2 hQ vs hls' m_mut hd (h1 Js1 hcl1) (h2 Js2 hcl2)

private theorem denoteB_wpRoInd_conj_wp {ro : RoState} {Γr Γw : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    (hCall : ∀ (g : Sym) (as bs : List Ty) (xs : Tup Val as) (m_mut : Mem 64)
      (P1 P2 : Post bs) (E1 E2 : XPost),
      m_mut.inter ro.mem = ∅ →
      (∀ (f : Sym) (c : List Ty) (y : Tup Val c) (m' : Mem 64), E1 f c y m' → False) →
      (∀ (f : Sym) (c : List Ty) (y : Tup Val c) (m' : Mem 64), E2 f c y m' → False) →
      Γr g as bs xs m_mut P1 E1 →
      Γw g as bs xs (m_mut.union ro.mem) P2 E2 →
      Γr g as bs xs m_mut (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
        (fun _ _ _ _ => False)) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → tblocksNoRoInd tb = true →
    {Q1 Q2 Q : Post rs} →
    (∀ r m, m.inter ro.mem = ∅ → Q1 r m → Q2 r (m.union ro.mem) → Q r m) →
    {ts : List Ty} → (i : Member ts sig) → (vs : List ((t : Ty) × Val t)) →
    {ls1 ls2 ls12 : List ((ts : List Ty) × Cont ts)} →
    RoConjLs ro.mem ls1 ls2 ls12 →
    (xs : Tup Val ts) → ∀ m_mut, m_mut.inter ro.mem = ∅ →
      wpRoInd ro Γr Ψ Q1 (fun _ _ _ _ => False) ((denoteB Val Cont tb vs ls1).get i xs) m_mut →
      wp Γw Q2 (fun _ _ _ _ => False) ((denoteB Val Cont tb vs ls2).get i xs)
        (m_mut.union ro.mem) →
      wpRoInd ro Γr Ψ Q (fun _ _ _ _ => False) ((denoteB Val Cont tb vs ls12).get i xs) m_mut
  | _ :: _, .cons b _, hno, _, _, _, hQ, _, .here, vs, _, _, _, hls, xs, m_mut, hd, h1, h2 => by
    simp only [tblocksNoRoInd, Bool.and_eq_true] at hno
    exact denote_wpRoInd_conj_wp hCall b hno.1 hQ (pushTup xs vs) hls m_mut hd h1 h2
  | _ :: _, .cons _ bs, hno, _, _, _, hQ, _, .there i, vs, _, _, _, hls, xs, m_mut, hd, h1, h2 => by
    simp only [tblocksNoRoInd, Bool.and_eq_true] at hno
    exact denoteB_wpRoInd_conj_wp hCall bs hno.2 hQ i vs hls xs m_mut hd h1 h2
end

/-- Fuse RO-safe `Func.wpRoInd` on `m_mut` with pure `Func.wp` on `m_mut.union ro.mem`. -/
theorem func_wpRoInd_conj_wp {ro : RoState} {Γr Γw : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf) (hno : tflatNoRoInd (reifyFunc f) = true)
    (hCall : ∀ (g : Sym) (a b : List Ty) (xs : Tup Val a) (m_mut : Mem 64)
      (P1 P2 : Post b) (E1 E2 : XPost),
      m_mut.inter ro.mem = ∅ →
      (∀ f c y m', E1 f c y m' → False) →
      (∀ f c y m', E2 f c y m' → False) →
      Γr g a b xs m_mut P1 E1 →
      Γw g a b xs (m_mut.union ro.mem) P2 E2 →
      Γr g a b xs m_mut (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
        (fun _ _ _ _ => False))
    {xs : Tup Val as} {m_mut : Mem 64} {Q1 Q2 : Post rs}
    (hd : m_mut.inter ro.mem = ∅)
    (h1 : Func.wpRoInd ro Γr Ψ f xs m_mut Q1 (fun _ _ _ _ => False))
    (h2 : Func.wp Γw f xs (m_mut.union ro.mem) Q2 (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γr Ψ f xs m_mut
      (fun r m' => Q1 r m' ∧ m'.inter ro.mem = ∅ ∧ Q2 r (m'.union ro.mem))
      (fun _ _ _ _ => False) := by
  have h1r := (Func.renorm_wpRoInd_iff hwf xs m_mut Q1 (fun _ _ _ _ => False)).mpr h1
  have h2r : (Func.renorm f).wp Γw xs (m_mut.union ro.mem) Q2 (fun _ _ _ _ => False) := by
    rw [Func.wp_iff_wpGen (Func.renorm_wf f)]
    rw [Func.wp_iff_wpGen hwf] at h2
    exact (Func.renorm_wpGen_iff ObsSem.plain_mono hwf).mpr h2
  have h12 : (Func.renorm f).wpRoInd ro Γr Ψ xs m_mut
      (fun r m' => Q1 r m' ∧ m'.inter ro.mem = ∅ ∧ Q2 r (m'.union ro.mem))
      (fun _ _ _ _ => False) :=
    denote_wpRoInd_conj_wp hCall (reifyFunc f) hno
      (fun r m hd' hq1 hq2 => ⟨hq1, hd', hq2⟩) (pushTup xs []) .nil m_mut hd h1r h2r
  exact (Func.renorm_wpRoInd_iff hwf xs m_mut _ (fun _ _ _ _ => False)).mp h12

/-- Fold RO + pure-WP conjunction across any acyclic function list `fs`. -/
theorem foldFnEnv_wpRoInd_conj_wp (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf ∧ tflatNoRoInd (reifyFunc f.body) = true) →
    ∀ (Γr Γw : Env),
      (∀ (g : Sym) (a b : List Ty) (xs : Tup Val a) (m_mut : Mem 64)
        (P1 P2 : Post b) (E1 E2 : XPost),
        m_mut.inter ro.mem = ∅ →
        (∀ f c y m', E1 f c y m' → False) →
        (∀ f c y m', E2 f c y m' → False) →
        Γr g a b xs m_mut P1 E1 →
        Γw g a b xs (m_mut.union ro.mem) P2 E2 →
        Γr g a b xs m_mut (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
          (fun _ _ _ _ => False)) →
      ∀ (g : Sym) (a b : List Ty) (xs : Tup Val a) (m_mut : Mem 64)
        (P1 P2 : Post b) (E1 E2 : XPost),
        m_mut.inter ro.mem = ∅ →
        (∀ f c y m', E1 f c y m' → False) →
        (∀ f c y m', E2 f c y m' → False) →
        foldFnEnv ro Ψ Γr fs g a b xs m_mut P1 E1 →
        foldFnEnv RoState.empty sfBotCodeSpec Γw fs g a b xs (m_mut.union ro.mem) P2 E2 →
        foldFnEnv ro Ψ Γr fs g a b xs m_mut
          (fun r m' => P1 r m' ∧ m'.inter ro.mem = ∅ ∧ P2 r (m'.union ro.mem))
          (fun _ _ _ _ => False)
  | [], _, _, _, hBase =>
    fun g a b xs m_mut P1 P2 E1 E2 hd _ _ h1 h2 => by
      dsimp only [foldFnEnv] at h1 h2 ⊢
      exact hBase g a b xs m_mut P1 P2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) hd
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) h1 h2
  | f :: fs, hwf, Γr, Γw, hBase => by
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    refine foldFnEnv_wpRoInd_conj_wp ro Ψ fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
      (extendFnEnv ro Ψ Γr f) (extendFnEnv RoState.empty sfBotCodeSpec Γw f) ?_
    intro g a b xs m_mut P1 P2 E1 E2 hd hE1 hE2 h1 h2
    dsimp only [extendFnEnv] at h1 h2 ⊢
    by_cases hnm : g = f.name
    · rw [ite_eq_left hnm] at h1 h2 ⊢
      rcases h1 with ⟨ha1, hr1, hwp1⟩; rcases h2 with ⟨ha2, hr2, hwp2⟩
      subst ha1; subst hr1
      have hwp2' : Func.wp Γw f.body xs (m_mut.union ro.mem) P2 (fun _ _ _ _ => False) :=
        (wp_iff_wpRoInd_empty _ _).mpr hwp2
      exact ⟨rfl, rfl, func_wpRoInd_conj_wp hfWf hfNo hBase hd hwp1 hwp2'⟩
    · rw [ite_eq_right hnm] at h1 h2 ⊢
      exact hBase g a b xs m_mut P1 P2 (fun _ _ _ _ => False) (fun _ _ _ _ => False) hd
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) h1 h2

/-! ## 4. `lkV2NoMdInv` → `LkTwoZoneExtInv + v2HeapInv` Coercion (Gap B2) -/

/-- No-`.mdata` + strict-MPZ refinement of `lkDecodeInv` used across Stage 1–3 decoding. -/
@[expose] def lkV2NoMdInv (rt : BitVec 64) (st : DecodeSt) (roots : Bag) : Mem 64 → Prop :=
  fun m =>
    lkDecodeInv rt st roots m ∧
    UnivTcWhnfDeepWpBase.LkHeapMpzWf st.1 ∧
    LkHeapMpzBoundWf st.1 ∧
    (∀ p o, st.1 p = some o → o.hdr.tag.toNat ≠ 10)

/-- Concrete `DecodeModel` refinement (`lkDecodeModelV2NoMd`) carrying `LkHeapMpzWf`,
`LkHeapMpzBoundWf`, and `tag ≠ 10` through `lk_sf_decode_file` and `lk_sf_decode_mode_v_blob`. -/
@[expose] def lkDecodeModelV2NoMd : DecodeModel where
  St := DecodeSt
  RawTok := Nat
  inv := lkV2NoMdInv
  rawLive := lkDecodeRawLive
  rawSlack := lkDecodeRawSlack
  den := lkDecodeDenNz
  den_ne_zero := lkDecodeDenNz_ne_zero
  den_bvar_lt := lkDecodeDenNz_bvar_lt
  den_level_depth := lkDecodeDenNz_level_depth
  scalar_intro := fun rt st roots p v R m hsc hm => by
    obtain ⟨m1, m2, hu, hd, ⟨⟨w, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpz, h10⟩, hr⟩ := sep_iff.mp hm
    have hscP : isTaggedScalar p = true ∧ lkDecodeDenNz st p v := by
      cases hsc with
      | natZero => exact ⟨by decide, by decide, Or.inl (Or.inl ⟨by decide, by decide⟩)⟩
      | nameAnon => exact ⟨by decide, by decide, rfl⟩
      | levelZero =>
        exact ⟨by decide, by decide, rfl,
          by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
      | nameListNil | levelListNil | ctorListNil | indTypeListNil | mdataNil
      | rhOpaque | rhAbbrev | declQuot => exact ⟨by decide, by decide, rfl⟩
    refine ⟨st, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, hscP.2,
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨w, fun q hq => ?_, hnd, fun q o ho => ?_, hwmem⟩,
        hmpzW, hmpz, h10⟩, hr⟩⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inl hscP.1)
      · rw [ite_eq_right hqp, Nat.zero_add] at hq; exact hrl q hq
    · have hns := (w.objWf q o (Or.inl ho)).2.1
      have hne : q ≠ p := fun heq => by rw [heq, hscP.1] at hns; cases hns
      have hb : bagAdd (bagSingle p) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q o ho

/-- **Zero-Cost Stage-3 → Stage-4 Coercion (`lkV2NoMdInv_to_twoZoneExt_v2HeapInv`):**
drops `lkDecodeInv`'s global `mpAlloc < 2^31` requirement at the end of decoding and yields
`LkTwoZoneExtInv`, `v2HeapInv` (`M = 0`, inclusive + reachable-strict MPZ bounds), AND
`LkMpzAllocClosedOn H (rcSupp roots)` (preserving `mpAlloc < 2^31` on the decoded Mode-V roots)! -/
theorem lkV2NoMdInv_to_twoZoneExt_v2HeapInv {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkV2NoMdInv rt st roots ⋆ F) m) :
    (LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F) m ∧
    v2HeapInv st.1 roots ∧
    LkMpzAllocClosedOn st.1 (rcSupp roots) := by
  obtain ⟨m1, m2, hu, hd, ⟨hi, hmpzWf, hmpzB, h10⟩, hr⟩ := sep_iff.mp hm
  have hDec : (lkDecodeModel.inv rt st roots ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hi, hr⟩
  obtain ⟨htz, hrc, hwf, hnd, hcs, hmpzDec, hrl⟩ := lkDecodeInv_to_twoZoneExt_rc hDec
  have hAlg : LkAlgHeapInvLe 0 st.1 roots :=
    ⟨hwf, hnd, fun p e he => by
       have ⟨hd0, hem⟩ := v2NoMDataHeap_of_noTag10 h10 p e he; exact ⟨by omega, hem⟩,
     hmpzWf, fun p o a s d ls lc ho hp => Nat.le_of_lt (hmpzB p o a s d ls lc ho hp),
     fun p o ho => (hcs p o ho).1, hrc, fun p hp => hrl p hp⟩
  have hReach : LkHeapMpzBoundWfOnReach st.1 (rcSupp roots) :=
    ⟨hAlg.2.2.2.2.1, fun p o a s d ls lc _ ho hp => hmpzB p o a s d ls lc ho hp⟩
  have hClosed : LkMpzAllocClosedOn st.1 (rcSupp roots) := by
    refine ⟨fun p => HeapReach st.1 (rcSupp roots) p ∧ ∃ o, st.1 p = some o,
      fun _ h => h.1, fun p ⟨hrp, o, ho⟩ => ⟨o, ho,
        fun a s d ls lc hp => (hmpzDec p o a s d ls lc ho hp).2.1,
        fun q hedge => ?_⟩, fun q hq => ?_⟩
    · rcases hnd p o ho q (by
        rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpy⟩ | ⟨_, hp0, _⟩⟩, hq'⟩ |
          ⟨es, ⟨_, _, ⟨ox, _, hox, _, hpy⟩ | ⟨_, _, _, hp0, _⟩⟩, hq'⟩
        · rw [ho] at hox; cases hox; rw [hpy]; exact hq'
        · cases hp0
        · rw [ho] at hox; cases hox; rw [hpy]; exact hq'
        · cases hp0) with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨TwoZoneReach.step hrp hedge, oq, hoq⟩)
    · rcases hrl q hq with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨TwoZoneReach.root hq, oq, hoq⟩)
  exact ⟨htz, ⟨hAlg, hReach⟩, hClosed⟩

end

#assert_std3 sfSkipBytes
#assert_std3 sfSkipStr
#assert_std3 sfSkipIdxListAux
#assert_std3 sfSkipIdxList
#assert_std3 sfSkipNames
#assert_std3 sfSkipLevels
#assert_std3 sfSkipExprOneNo13
#assert_std3 sfExprsNoTag13Aux
#assert_std3 sfLksfNoTag13
#assert_std3 sfLkmvNoTag13
#assert_std3 lkSfV2SingleFileStd3NoMDataDom
#assert_std3 lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom
#assert_std3 lkSfV2SingleFileStd3NoMDataDom_of_len
#assert_std3 sfSkipNames_of_dec
#assert_std3 sfSkipLevels_of_dec
#assert_std3 sfExprsNoTag13Aux_step_ne13
#assert_std3 sfLksfNoTag13_defP0
#assert_std3 sfLksfNoTag13_badSort
#assert_std3 sfLksfNoTag13_of_badHeader
#assert_std3 v2AlignEnvInv
#assert_std3 v2AlignTcInv
#assert_std3 v2AlignEnvInv_empty
#assert_std3 v2AlignTcInv_init
#assert_std3 v2AlignTcInv_mvInit
#assert_std3 v2AlignEnvInv_mono
#assert_std3 v2AlignTcInv_preserve
#assert_std3 v2NoMDataHeap_of_noTag10
#assert_std3 tflatNoCallee
#assert_std3 tblocksNoCallee
#assert_std3 fnNoCallee
#assert_std3 wp_noCallee_transfer
#assert_std3 tflatNoRoInd
#assert_std3 tblocksNoRoInd
#assert_std3 func_wpRoInd_conj_wp
#assert_std3 foldFnEnv_wpRoInd_conj_wp
#assert_std3 lkV2NoMdInv
#assert_std3 lkDecodeModelV2NoMd
#assert_std3 lkV2NoMdInv_to_twoZoneExt_v2HeapInv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
