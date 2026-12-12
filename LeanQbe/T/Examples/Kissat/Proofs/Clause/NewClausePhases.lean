/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Phase Helpers for `kissat_new_clause` (`Proofs.Clause.NewClausePhases`)

Extracted helper lemmas, IR slice definitions, and loop/binary/push phase theorems for
`Proofs.Clause.kissat_new_clause` so every file/declaration obeys P0-5.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Src.Clause

/-! ## 1. BitVec, `ArrLensOk`, `WatchesInv` & Header Helpers -/

public theorem bv32_tag_large_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) &&& 0x80000000#32 = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
      (l &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  grind

private theorem newClauseArrs_lens_flags {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {flags' : List (BitVec 32)} (hfl : flags'.length = h.max_vars.toNat) :
    ArrLensOk h' newClauseArrs { vs with flags := flags' } := by
  intro a ha
  cases a with
  | flags =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using hfl
  | watch_vec | wsort | tmp_lits =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using
      hlen _ ha
  | watch_stk =>
    simpa only [ArrLensOk, arrset_simp, Val, hwc] using
      hlen _ ha
  | arena =>
    simpa only [ArrLensOk, arrset_simp, Val, hac] using
      hlen _ ha
  | glue_used =>
    simpa only [ArrLensOk, arrset_simp, Val] using hlen _ ha
  | _ => exact absurd ha (by decide)

public theorem newClauseArrs_lens_push {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat)
    (hwo : wsort'.length = 2 * h.max_vars.toNat) :
    ArrLensOk h' newClauseArrs
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } := by
  intro a ha
  cases a with
  | flags | tmp_lits =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using
      hlen _ ha
  | arena =>
    simpa only [ArrLensOk, arrset_simp, Val, hac] using
      hlen _ ha
  | watch_vec =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using hwv
  | watch_stk =>
    simpa only [ArrLensOk, arrset_simp, Val, hwc] using hws
  | wsort =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using hwo
  | glue_used =>
    simpa only [ArrLensOk, arrset_simp, Val] using hlen _ ha
  | _ => exact absurd ha (by decide)

public theorem newClauseArrs_lens_pop {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {wvec' wstk' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat) :
    ArrLensOk h' newClauseArrs { vs with watch_vec := wvec', watch_stk := wstk' } := by
  intro a ha
  cases a with
  | flags | wsort | tmp_lits =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using
      hlen _ ha
  | arena =>
    simpa only [ArrLensOk, arrset_simp, Val, hac] using
      hlen _ ha
  | watch_vec =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using hwv
  | watch_stk =>
    simpa only [ArrLensOk, arrset_simp, Val, hwc] using hws
  | glue_used =>
    simpa only [ArrLensOk, arrset_simp, Val] using hlen _ ha
  | _ => exact absurd ha (by decide)

public theorem newClauseArrs_lens_arena {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {ar' : List (BitVec 32)} (har : ar'.length = h.arena_cap.toNat) :
    ArrLensOk h' newClauseArrs { vs with arena := ar' } := by
  intro a ha
  cases a with
  | arena =>
    simpa only [ArrLensOk, arrset_simp, Val, hac] using har
  | flags | watch_vec | wsort | tmp_lits =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using
      hlen _ ha
  | watch_stk =>
    simpa only [ArrLensOk, arrset_simp, Val, hwc] using
      hlen _ ha
  | glue_used =>
    simpa only [ArrLensOk, arrset_simp, Val] using hlen _ ha
  | _ => exact absurd ha (by decide)

public theorem newClauseArrs_lens_flags_gu {h h' : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h newClauseArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap) (hac : h'.arena_cap = h.arena_cap)
    {flags' glue_used' : List (BitVec 32)}
    (hfl : flags'.length = h.max_vars.toNat) (hgu : glue_used'.length = 64) :
    ArrLensOk h' newClauseArrs { vs with flags := flags', glue_used := glue_used' } := by
  intro a ha
  cases a with
  | flags =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using hfl
  | glue_used =>
    simpa only [ArrLensOk, arrset_simp, Val] using hgu
  | watch_vec | wsort | tmp_lits =>
    simpa only [ArrLensOk, arrset_simp, Val, hmv] using
      hlen _ ha
  | arena =>
    simpa only [ArrLensOk, arrset_simp, Val, hac] using
      hlen _ ha
  | watch_stk =>
    simpa only [ArrLensOk, arrset_simp, Val, hwc] using
      hlen _ ha
  | _ => exact absurd ha (by decide)

public theorem watchesInv_of_push_fail {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 w1 cnt : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 w1 cnt false wlen' wvec' wstk' wsort') :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  refine watchesInv_of_same_slices hw (hcv ▸ hpost.2.2.2.2.1) (fun _ hr => hr) fun l hl => ?_
  by_cases hll : l = lit.toNat
  · have hfa := hpost.2.2.2.2.2.2.2 rfl (hll ▸ (hcv ▸ hl))
    subst hll; exact hfa
  · exact hpost.2.2.2.2.2.1 l (hcv ▸ hl) hll

private theorem watchesInv_of_push_pop {F_cur : List (List Nat)} {cv al al' : Nat}
    {h h1 : FullHdr} {ar ar' wvec wstk : List (BitVec 32)} {lit w0 w1 cnt : BitVec 32}
    {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 wvec2 wstk2 : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv) (hcv1 : h1.cur_vars = h.cur_vars)
    (hwl1 : h1.wlen = wlen1) (_hcnt : 0 < cnt.toNat)
    (hrefs : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpush : PushWatchPost h wvec wstk lit w0 w1 cnt true wlen1 wvec1 wstk1 wsort1)
    (hpop : PopWatchPost h1 wvec1 wstk1 lit cnt wvec2 wstk2) :
    WatchesInv F_cur cv al' wlen1.toNat ar' wvec2 wstk2 := by
  have hlay2 : WatchStackLayout cv wlen1.toNat wvec2 wstk2 := by
    have := hpop.2.2.1; rw [hcv1, hwl1, hcv] at this; exact this
  refine watchesInv_of_same_slices hw hlay2 hrefs fun l hl => ?_
  have hok_p := hpush.2.2.2.2.2.2.1 rfl
  by_cases hll : l = lit.toNat
  · subst hll
    have hws2 : watchSize wvec2 lit.toNat = watchSize wvec lit.toNat := by
      have := hpop.2.2.2.2.2.1; rw [hok_p.2.2.1] at this; omega
    refine ⟨hws2, fun k hk => ?_⟩
    have h1 := hpop.2.2.2.2.2.2 k (by rw [hok_p.2.2.1]; omega)
    have h2 := hok_p.2.2.2.1 k hk
    exact h1.trans h2
  · have hp1 := hpush.2.2.2.2.2.1 l (hcv ▸ hl) hll
    have hp2 := hpop.2.2.2.1 l (by rw [hcv1, hcv]; exact hl) hll
    refine ⟨hp2.2.1.trans hp1.1, fun k hk => ?_⟩
    have h1 := hp2.2.2 k (hp1.1.symm ▸ hk)
    have h2 := hp1.2 k hk
    exact h1.trans h2

private theorem watchesInv_of_push_bin_ok {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 0#32 1#32 true wlen' wvec' wstk' wsort')
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  have hok := hpost.2.2.2.2.2.2.1 rfl
  exact watchesInv_of_push_bin hw (hcv ▸ hpost.2.2.2.2.1)
    (fun l hl hne => hpost.2.2.2.2.2.1 l (hcv ▸ hl) hne)
    (by simpa only [show (1#32 : BitVec 32).toNat = 1 from rfl] using hok.2.2.1)
    hok.2.2.2.1 hok.2.2.2.2.1 hhi hne hlt hent

public theorem watchesInv_of_push_large_ok {F_cur : List (List Nat)} {cv al : Nat}
    {h : FullHdr} {ar wvec wstk : List (BitVec 32)} {lit w0 cref : BitVec 32}
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 true wlen' wvec' wstk' wsort')
    (hlo : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wlen'.toNat ar wvec' wstk' := by
  have hok := hpost.2.2.2.2.2.2.1 rfl
  exact watchesInv_of_push_large hw (hcv ▸ hpost.2.2.2.2.1)
    (fun l hl hne => hpost.2.2.2.2.2.1 l (hcv ▸ hl) hne)
    (by simpa only [show (2#32 : BitVec 32).toNat = 2 from rfl] using hok.2.2.1)
    hok.2.2.2.1 hok.2.2.2.2.1 (hok.2.2.2.2.2 rfl) hlo hlt href

private theorem newClauseBinHdr_push1 (h : FullHdr) (wlen1 wu1 : BitVec 64) :
    newClauseBinHdr h wlen1 wu1 h.num_binary = pushWatchHdr h wlen1 wu1 := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem newClauseBinHdr_pop (h : FullHdr) (wlen1 wu1 wlen2 wu2 wu3 : BitVec 64) :
    newClauseBinHdr h wlen2 wu3 h.num_binary =
      ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3) := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem newClauseBinHdr_ok (h : FullHdr) (wlen1 wu1 wlen2 wu2 nb' : BitVec 64) :
    newClauseBinHdr h wlen2 wu2 nb' =
      ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary nb') := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem newClauseLargeHdr_push1_fail (h : FullHdr) (alen1 wlen1 wu1 : BitVec 64) :
    newClauseLargeHdr h h.arena_len wlen1 wu1 h.first_reducible h.num_irred h.num_redundant =
      ((pushWatchHdr (h.set_arena_len alen1) wlen1 wu1).set_arena_len h.arena_len) := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem newClauseLargeHdr_pop_fail (h : FullHdr)
    (alen1 wlen1 wu1 wlen2 wu2 wu3 : BitVec 64) :
    newClauseLargeHdr h h.arena_len wlen2 wu3 h.first_reducible h.num_irred h.num_redundant =
      ((((pushWatchHdr (pushWatchHdr (h.set_arena_len alen1) wlen1 wu1) wlen2 wu2).set_wusable
        wu3).set_arena_len h.arena_len)) := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem newClauseLargeHdr_ok (h : FullHdr)
    (alen1 wlen1 wu1 wlen2 wu2 fred' ni' nr' : BitVec 64) :
    newClauseLargeHdr h alen1 wlen2 wu2 fred' ni' nr' =
      ((((pushWatchHdr (pushWatchHdr (h.set_arena_len alen1) wlen1 wu1) wlen2
        wu2).set_first_reducible fred').set_num_irred ni').set_num_redundant nr') := by
  rcases h with ⟨⟨⟩⟩; rfl

/-! ## 2. HOAS Sub-Expression Extractors -/

-- Explicit `Expr.rec`/`Expr.casesOn` definitions avoid `.match_*`/`.splitter`/`.congr_eq_*`
-- equation constants when downstream `simp only [...]` unfolds `newClauseCopyExpr`.

/-- Dummy `Val t` inhabitant used to skip dead continuations in HOAS step extractors. -/
@[expose] public noncomputable def ncDummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (ncDummyVal a, ncDummyVal b)

@[expose] public noncomputable def ncDummyTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (ncDummyVal t, ncDummyTup ts)

@[expose] public noncomputable def eNcToStop {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.rec Val Cont rs (fun _ => Expr Val Cont rs) (fun _ _ => PUnit)
    (fun {ts} _ _ ih => ih (ncDummyTup ts))
    (fun _ _ ih => ih 0#64)
    (fun _ _ ih => ih 0#64)
    (fun t _ _ ih => ih (ncDummyVal t))
    (fun _ _ _ ih => ih)
    (fun f {_ _} args k hint _ => .call f args k hint)
    (fun tbl {_ _} idx args k _ => .callTable tbl idx args k)
    (fun fn {_ _} args k _ => .callInd fn args k)
    (fun sz al {_} body k _ _ => .stackalloc sz al body k)
    (fun c t e' _ _ => .jnz c t e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k _ _ => .group b k)
    PUnit.unit (fun _ _ _ _ => PUnit.unit) e

@[expose] public noncomputable def eNcLetSkip {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.rec Val Cont rs (fun _ => Expr Val Cont rs) (fun _ _ => PUnit)
    (fun {ts} _ _ ih => ih (ncDummyTup ts))
    (fun sym k _ => .roAddr sym k)
    (fun sym k _ => .fnAddr sym k)
    (fun t a k _ => .load t a k)
    (fun v a k _ => .store v a k)
    (fun f {_ _} args k hint _ => .call f args k hint)
    (fun tbl {_ _} idx args k _ => .callTable tbl idx args k)
    (fun fn {_ _} args k _ => .callInd fn args k)
    (fun sz al {_} body k _ _ => .stackalloc sz al body k)
    (fun c t e' _ _ => .jnz c t e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k _ _ => .group b k)
    PUnit.unit (fun _ _ _ _ => PUnit.unit) e

@[expose] public noncomputable def eNcLd64 {rs : List Ty} (v : BitVec 64)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k)
    (fun sym k => .roAddr sym k)
    (fun sym k => .fnAddr sym k)
    (fun t a k =>
      @Ty.casesOn (fun t' => (Val t' → Expr Val Cont rs) → Expr Val Cont rs) t
        (fun k' => .load .bool a k')
        (fun n k' => if h : n = 64 then k' (h ▸ v) else .load (.bits n) a k')
        (fun f k' => .load (.float f) a k')
        (fun p q k' => .load (.pair p q) a k')
        k)
    (fun u a k => .store u a k)
    (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k => .group b k)

@[expose] public noncomputable def eNcCall64 {rs : List Ty} (v : BitVec 64)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k)
    (fun sym k => .roAddr sym k)
    (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k)
    (fun u a k => .store u a k)
    (fun f {_ bs} args k hint =>
      @List.casesOn Ty (fun bs' => (Tup Val bs' → Expr Val Cont rs) → Expr Val Cont rs) bs
        (fun k' => .call f args k' hint)
        (fun t ts k' =>
          @List.casesOn Ty (fun ts' => (Tup Val (t :: ts') → Expr Val Cont rs) → Expr Val Cont rs)
            ts
            (fun k'' =>
              @Ty.casesOn (fun t' => (Val t' × PUnit → Expr Val Cont rs) → Expr Val Cont rs) t
                (fun k''' => .call f (bs := [.bool]) args k''' hint)
                (fun n k''' =>
                  if h : n = 64 then k''' (h ▸ v, ())
                  else .call f (bs := [.bits n]) args k''' hint)
                (fun fl k''' => .call f (bs := [.float fl]) args k''' hint)
                (fun p q k''' => .call f (bs := [.pair p q]) args k''' hint)
                k'')
            (fun u us k'' => .call f (bs := t :: u :: us) args k'' hint)
            k')
        k)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k => .group b k)

@[expose] public noncomputable def eNcCallBool {rs : List Ty} (v : Bool)
    (e : Expr Val Cont rs) : Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k)
    (fun sym k => .roAddr sym k)
    (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k)
    (fun u a k => .store u a k)
    (fun f {_ bs} args k hint =>
      @List.casesOn Ty (fun bs' => (Tup Val bs' → Expr Val Cont rs) → Expr Val Cont rs) bs
        (fun k' => .call f args k' hint)
        (fun t ts k' =>
          @List.casesOn Ty (fun ts' => (Tup Val (t :: ts') → Expr Val Cont rs) → Expr Val Cont rs)
            ts
            (fun k'' =>
              @Ty.casesOn (fun t' => (Val t' × PUnit → Expr Val Cont rs) → Expr Val Cont rs) t
                (fun k''' => k''' (v, ()))
                (fun n k''' => .call f (bs := [.bits n]) args k''' hint)
                (fun fl k''' => .call f (bs := [.float fl]) args k''' hint)
                (fun p q k''' => .call f (bs := [.pair p q]) args k''' hint)
                k'')
            (fun u us k'' => .call f (bs := t :: u :: us) args k'' hint)
            k')
        k)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun c t e' => .jnz c t e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k => .group b k)

@[expose] public noncomputable def eNcJnzT {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k)
    (fun sym k => .roAddr sym k)
    (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k)
    (fun u a k => .store u a k)
    (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun _ t _ => t)
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k => .group b k)

@[expose] public noncomputable def eNcJnzE {rs : List Ty} (e : Expr Val Cont rs) :
    Expr Val Cont rs :=
  @Expr.casesOn Val Cont rs (fun _ => Expr Val Cont rs) e
    (fun op k => .let_ op k)
    (fun sym k => .roAddr sym k)
    (fun sym k => .fnAddr sym k)
    (fun t a k => .load t a k)
    (fun u a k => .store u a k)
    (fun f {_ _} args k hint => .call f args k hint)
    (fun tbl {_ _} idx args k => .callTable tbl idx args k)
    (fun fn {_ _} args k => .callInd fn args k)
    (fun sz al {_} body k => .stackalloc sz al body k)
    (fun _ _ e' => e')
    (fun j args => .jump j args)
    (fun vs => .ret vs)
    (fun f {_} args => .exit f args)
    .hlt
    (fun b k => .group b k)

c0_subexpr! newClauseBinFalseSub from kissat_new_clause_body at
  [letSkip 1, loadSkip 1, to_jnz, jnzT]

private c0_subexpr! newClauseBinTrueSub from newClauseBinFalseSub at
  [to_call "kissat_push_watch", callSkip 1, to_jnz, jnzT,
   to_call "kissat_push_watch", callSkip 1, to_jnz, jnzT]

c0_subexpr! newClauseCopySub from kissat_new_clause_body at
  [letSkip 1, loadSkip 1, to_jnz, jnzF, to_jnz, jnzF,
   to_call "kissat_allocate_clause", callSkip 1, to_jnz, jnzF, letSkip 1, loadSkip 1]

private c0_subexpr! newClausePushFalseSub from newClauseCopySub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! newClausePushTrueSub from newClausePushFalseSub at
  [to_call "kissat_push_watch", callSkip 1, to_jnz, jnzT,
   to_call "kissat_push_watch", callSkip 1, to_jnz, jnzT]

@[expose, reducible] public noncomputable def newClauseBinExpr (flagsPhase : Bool)
    (hp : BitVec 64) (_sz _glue : BitVec 32) (_red : Bool) (tmpLits : BitVec 64) :
    Expr Val Cont [i64] :=
  match flagsPhase with
  | true =>
    eNcJnzT (eNcCallBool true (eNcToStop
      (eNcJnzT (eNcCallBool true (eNcToStop (newClauseBinFalseSub hp tmpLits))))))
  | false => newClauseBinFalseSub hp tmpLits

@[expose, reducible] public noncomputable def newClauseCopyExpr (hp : BitVec 64)
    (sz glue : BitVec 32) (red : Bool) (tmpLits cref arenaPtr : BitVec 64) :
    Expr Val Cont [i64] :=
  let e0 := kissat_new_clause_body Val Cont (hp, sz, glue, red, ())
  let e1 := eNcLd64 tmpLits (eNcLetSkip e0)
  let e2 := eNcJnzE (eNcToStop (eNcJnzE (eNcToStop e1)))
  let e3 := eNcJnzE (eNcToStop (eNcCall64 cref e2))
  eNcLd64 arenaPtr (eNcLetSkip e3)

private theorem newClauseCopyExpr_eq_sub (hp : BitVec 64) (sz glue : BitVec 32) (red : Bool)
    (tmpLits cref arenaPtr : BitVec 64) :
    newClauseCopyExpr hp sz glue red tmpLits cref arenaPtr =
      newClauseCopySub hp sz red tmpLits cref arenaPtr := by
  unfold newClauseCopyExpr newClauseCopySub
  rfl

/-! ## 3. Binary (`size = 2`) Phase Proofs -/

private theorem newClauseBinFlagsNb_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64}
    {h2 : FullHdr} {vs2 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    (hmv : h2.max_vars.toNat < 2 ^ 29)
    (htl_len : vs2.tmp_lits.length = h2.max_vars.toNat)
    (hflg_len : vs2.flags.length = h2.max_vars.toNat)
    (hgu_len : vs2.glue_used.length = 64)
    (h2_le_tl : 2 ≤ vs2.tmp_lits.length)
    (ha_lt : vs2.tmp_lits[0].toNat < 2 * h2.cur_vars.toNat)
    (hb_lt : vs2.tmp_lits[1].toNat < 2 * h2.cur_vars.toNat)
    (hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 newClauseArrs vs2 ⋆ F hp h2 ⋆ R) m2)
    (hDone : ∀ (flags' glue_used' : List (BitVec 32)) (m' : Mem 64),
      flags'.length = h2.max_vars.toNat →
      glue_used'.length = 64 →
      glue_used'[23]? = vs2.glue_used[23]? →
      (Eq ((h2.set_num_binary (h2.num_binary + 1#64)).At hp) ⋆
        ArrSet (h2.set_num_binary (h2.num_binary + 1#64)) newClauseArrs
          { vs2 with flags := flags', glue_used := glue_used' } ⋆
        F hp (h2.set_num_binary (h2.num_binary + 1#64)) ⋆ R) m' →
      Q (0xFFFFFFFE#64, ()) m') :
    wp Γ Q X (newClauseBinTrueSub hp h2.tmp_lits) m2 := by
  let lit0 := vs2.tmp_lits[0]
  let lit1 := vs2.tmp_lits[1]
  have htl0_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 0#32)).toNat < vs2.tmp_lits.length := by
    grind
  have htl1_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 1#32)).toNat < vs2.tmp_lits.length := by
    grind
  have hcv_32 : h2.cur_vars.toNat < 2 ^ 32 := by omega
  have hcv_le_fl : h2.cur_vars.toNat ≤ vs2.flags.length := by omega
  rw [arrSet_carve_newClause_mark h2 vs2] at hm2
  simp only [sep_assoc] at hm2
  unfold newClauseBinTrueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hMark
      refine ⟨h2, vs2.flags, vs2.glue_used,
        (array (t := i32) h2.tmp_lits vs2.tmp_lits ⋆
          ArrSet h2 [.watch_vec, .arena, .watch_stk, .wsort] vs2 ⋆ F hp h2 ⋆ R),
        hcv_32, hcv_le_fl, hgu_len, (by simpa only [sep_assoc] using hm2), ?_⟩
      · have hnot0 : ¬ h2.cur_vars.toNat ≤ lit0.toNat / 2 := by
          have : lit0.toNat / 2 < h2.cur_vars.toNat := by dsimp [lit0]; omega
          omega
        rw [ite_eq_right hnot0]
        intro m4
        dsimp only
        intro hm4
        let fl1 := vs2.flags.set (lit0.toNat / 2)
          ((vs2.flags[lit0.toNat / 2]?.getD 0#32) ||| 8#32 |||
          if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
        let gu1 := if ((vs2.flags[lit0.toNat / 2]?.getD 0#32) &&&
            (if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
          then extSet64List vs2.glue_used 24 (extGet64Val vs2.glue_used 24 + 1#64)
          else vs2.glue_used
        have hfl1_len : fl1.length = h2.max_vars.toNat := by simp [fl1, hflg_len]
        have hgu1_len : gu1.length = 64 := by
          dsimp [gu1]
          by_cases hc1 : ((vs2.flags[lit0.toNat / 2]?.getD 0#32) &&&
              (if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
          · rw [ite_eq_left hc1]; simp [extSet64List, hgu_len]
          · rw [ite_eq_right hc1]; exact hgu_len
        have hcv_le_fl1 : h2.cur_vars.toNat ≤ fl1.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hMark
            refine ⟨h2, fl1, gu1,
              (array (t := i32) h2.tmp_lits vs2.tmp_lits ⋆
                ArrSet h2 [.watch_vec, .arena, .watch_stk, .wsort] vs2 ⋆ F hp h2 ⋆ R),
              hcv_32, hcv_le_fl1, hgu1_len, (by simpa only [sep_assoc] using hm4), ?_⟩
            · have hnot1 : ¬ h2.cur_vars.toNat ≤ lit1.toNat / 2 := by
                have : lit1.toNat / 2 < h2.cur_vars.toNat := by dsimp [lit1]; omega
                omega
              rw [ite_eq_right hnot1]
              intro m5
              dsimp only
              intro hm5
              let fl2 := fl1.set (lit1.toNat / 2) ((fl1[lit1.toNat / 2]?.getD 0#32) ||| 8#32 |||
                if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
              let gu2 := if ((fl1[lit1.toNat / 2]?.getD 0#32) &&&
                  (if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                then extSet64List gu1 24 (extGet64Val gu1 24 + 1#64)
                else gu1
              have hfl2_len : fl2.length = h2.max_vars.toNat := by simp [fl2, hfl1_len]
              have hgu2_len : gu2.length = 64 := by
                dsimp [gu2]
                by_cases hc2 : ((fl1[lit1.toNat / 2]?.getD 0#32) &&&
                    (if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                · rw [ite_eq_left hc2]; simp [extSet64List, hgu1_len]
                · rw [ite_eq_right hc2]; exact hgu1_len
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pk hpk_eq hpk_len hm6
                  let h3 := h2.set_num_binary (h2.num_binary + 1#64)
                  let vs3 : ArrVals := { vs2 with flags := pk, glue_used := gu2 }
                  have hgu1_23 : gu1[23]? = vs2.glue_used[23]? := by
                    dsimp [gu1]
                    by_cases hc1 : (vs2.flags[lit0.toNat / 2]?.getD 0#32 &&&
                        if (lit0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32) = 0#32
                    · rw [ite_eq_left hc1]
                      simp only [Spec.Limits.extSet64List]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    · rw [ite_eq_right hc1]
                  have hgu2_23 : gu2[23]? = vs2.glue_used[23]? := by
                    dsimp [gu2]
                    by_cases hc2' : (fl1[lit1.toNat / 2]?.getD 0#32 &&&
                        if (lit1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32) = 0#32
                    · rw [ite_eq_left hc2']
                      simp only [Spec.Limits.extSet64List]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                        hgu1_23]
                    · rw [ite_eq_right hc2']; exact hgu1_23
                  refine hDone pk gu2 _ (hpk_len.trans hfl1_len) hgu2_len hgu2_23 ?_
                  have hcfg3 : h2.CfgEq h3 := rfl
                  rw [arrSet_carve_newClause_mark h3 vs3]
                  rw [← ArrSet.congr_hdr hcfg3, ← hF hp h2 h3 hcfg3]
                  have hun : ArrSet h2 [.watch_vec, .arena, .watch_stk, .wsort] vs3 =
                      ArrSet h2 [.watch_vec, .arena, .watch_stk, .wsort] vs2 :=
                    ArrSet.congr_vals fun c hc => by
                      cases c with
                      | flags | glue_used => simp at hc
                      | _ => rfl
                  rw [hun]
                  have h3_flg : h3.flags = h2.flags := rfl
                  have h3_gu : h3.glue_used = h2.glue_used := rfl
                  have h3_tl : h3.tmp_lits = h2.tmp_lits := rfl
                  rw [h3_flg, h3_gu, h3_tl]
                  simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
                    sep_assoc] using hm6

private theorem newClauseBin_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq ((pushWatchHdr h wlen1 wu1).At hp) ⋆
        ArrSet (pushWatchHdr h wlen1 wu1) newClauseArrs
          { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp (pushWatchHdr h wlen1 wu1) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32))
      (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        (((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 1#32 wvec3 wstk3 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3)
          newClauseArrs
          { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      flags'.length = h.max_vars.toNat →
      glue_used'.length = 64 →
      glue_used'[23]? = vs.glue_used[23]? →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        (((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        (((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)).At hp) ⋆
        ArrSet ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)) newClauseArrs
          { vs with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
          (h.num_binary + 1#64)) ⋆ R) m' →
      Q (0xFFFFFFFE#64, ()) m') :
    wp Γ Q X (newClauseBinExpr false hp sz glue red h.tmp_lits) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv_lt; omega
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hflg_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have h2_le_tl : 2 ≤ vs.tmp_lits.length := by omega
  have ha_get : vs.tmp_lits[0]?.getD 0#32 = vs.tmp_lits[0] := by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hb_get : vs.tmp_lits[1]?.getD 0#32 = vs.tmp_lits[1] := by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rw [ha_get] at ha_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  rw [hb_get] at hb_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  let a := vs.tmp_lits[0]
  let b := vs.tmp_lits[1]
  have ha_lt0 : a.toNat < 2 * h.cur_vars.toNat := ha_lt
  have hb_lt0 : b.toNat < 2 * h.cur_vars.toNat := hb_lt
  let wb := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  let wa := (a &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  have hwb_ne : wb ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := b) (by omega)).1
  have hwa_ne : wa ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := a) (by omega)).1
  have htl0_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 0#32)).toNat < vs.tmp_lits.length := by
    change 0 < vs.tmp_lits.length; omega
  have htl1_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 1#32)).toNat < vs.tmp_lits.length := by
    change 1 < vs.tmp_lits.length; omega
  have hcarve_tl : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ F hp h' ⋆ R) m' →
      (Eq (h'.toBytes.At hp) ⋆ array (t := i32) h'.tmp_lits vs'.tmp_lits ⋆
        ArrSet h' (newClauseArrs.filter (· ∉ [.tmp_lits])) vs' ⋆ F hp h' ⋆ R) m' := by
    intro h' vs' m' hm'
    rw [ArrSet.carve (h := h') (as := newClauseArrs) (vs := vs') [.tmp_lits]
      (by decide) newClauseArrs_nodup (by decide)] at hm'
    simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm'
  have hpack_tl : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (Eq (h'.toBytes.At hp) ⋆ array (t := i32) h'.tmp_lits vs'.tmp_lits ⋆
        ArrSet h' (newClauseArrs.filter (· ∉ [.tmp_lits])) vs' ⋆ F hp h' ⋆ R) m' →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ F hp h' ⋆ R) m' := by
    intro h' vs' m' hm'
    rw [ArrSet.carve (h := h') (as := newClauseArrs) (vs := vs') [.tmp_lits]
      (by decide) newClauseArrs_nodup (by decide)]
    simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm'
  have hm_c := hcarve_tl h vs m hm
  clear hm
  unfold newClauseBinExpr newClauseBinFalseSub
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hPush
      refine ⟨h, vs, R, hmv_lt, hwc_lt, hcv_le, hwl_le, hlen, hlay, (fun _ => hwb_ne),
        (fun h2 => absurd h2 (by decide)), hW, hpack_tl h vs _ (by assumption), ?_⟩
      intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
      let h1 := pushWatchHdr h wlen1 wu1
      let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hok1_eq : ok1 = true := by assumption
            subst ok1
            have hlen1 := newClauseArrs_lens_push hlen rfl rfl rfl
              hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
            have hm1_c := hcarve_tl h1 vs1 m1 hm1
            clear hm1
            have h1_tl : h1.tmp_lits = h.tmp_lits := rfl
            rw [h1_tl] at hm1_c
            clear hm_c
            have hW1 := hW_push h wlen1 wu1 hW hpost1.1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ ?_
                dsimp only [LeanQbe.T.vals, Arg.val]
                apply hPush
                refine ⟨h1, vs1, R, hmv_lt, hwc_lt, hcv_le, hpost1.1, hlen1,
                  hpost1.2.2.2.2.1, (fun _ => hwa_ne), (fun h2 => absurd h2 (by decide)),
                  hW1, hpack_tl h1 vs1 _ (by rw [h1_tl]; assumption), ?_⟩
                intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
                let h2 := pushWatchHdr h1 wlen2 wu2
                let vs2 : ArrVals :=
                  { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
                sym =>
                  fstep
                  · ftactic =>
                      have hok2_eq : ok2 = true := by assumption
                      subst ok2
                      have h2_mv : h2.max_vars = h.max_vars := rfl
                      have h2_cv : h2.cur_vars = h.cur_vars := rfl
                      have h2_tl : h2.tmp_lits = h.tmp_lits := rfl
                      have hfn := newClauseBinFlagsNb_wp Γ F hF hMark (hp := hp)
                        (h2 := h2) (vs2 := vs2) (Q := Q) (X := X)
                        (by rw [h2_mv]; exact hmv_29) (by rw [h2_mv]; exact htl_len)
                        (by rw [h2_mv]; exact hflg_len) hgu_len h2_le_tl
                        (by rw [h2_cv]; exact ha_lt) (by rw [h2_cv]; exact hb_lt)
                        (by rw [h2_mv, h2_cv]; exact hcv_le) hm2
                        (fun flags' glue_used' m' hfl_eq hgu_eq hgu_23 hm' => by
                          have hh : (h2.set_num_binary (h2.num_binary + 1#64)) =
                              ((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary
                                (h.num_binary + 1#64)) := rfl
                          rw [hh] at hm'
                          exact hRet_ok wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2
                            wvec2 wstk2 wsort2 flags' glue_used' m'
                            (by rw [h2_mv] at hfl_eq; exact hfl_eq) hgu_eq hgu_23
                            hpost1 hpost2 hm')
                      unfold newClauseBinTrueSub at hfn
                      rw [← h2_tl]
                      exact hfn
                  · fsteps_nogrp
                    ftactic =>
                      have hok2_eq : ok2 = false := by assumption
                      subst ok2
                      have hlen2 := newClauseArrs_lens_push hlen rfl rfl rfl
                        hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
                      have hm2_c := hcarve_tl h2 vs2 m2 hm2
                      clear hm2
                      have h2_tl : h2.tmp_lits = h.tmp_lits := rfl
                      rw [h2_tl] at hm2_c
                      clear hm1_c
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
                          have hne_ab_nat : a.toNat ≠ BitVec.toNat vs1.tmp_lits[4 / 4] :=
                            fun heq => hne_ab (BitVec.toNat_inj.mp heq)
                          have hws_ge : 1 ≤ watchSize wvec2 a.toNat := by
                            have hfa2 := hpost2.2.2.2.2.2.1 a.toNat ha_lt hne_ab_nat
                            have h1w :
                                watchSize wvec1 a.toNat = watchSize vs.watch_vec a.toNat + 1 :=
                              hok1_p.2.2.1
                            have h2w : watchSize wvec2 a.toNat = watchSize wvec1 a.toNat := hfa2.1
                            omega
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hPop
                          refine ⟨h2, vs2, R, hmv_lt, hwc_lt, hcv_le, hpost2.1, hlen2,
                            hpost2.2.2.2.2.1, ha_lt, (by decide),
                            (by change 1 ≤ watchSize wvec2 a.toNat; omega),
                            hW_push h1 wlen2 wu2 (hW_push h wlen1 wu1 hW hpost1.1) hpost2.1,
                            hpack_tl h2 vs2 _ (by rw [h2_tl]; assumption), ?_⟩
                          intro wu3 wvec3 wstk3 m3 hpop hm3
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hRet_fail2 wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3
                                wvec2 wstk2 wsort2 wvec3 wstk3 m3 hpost1 hpost2 hpop hm3
        · ftactic =>
            have hok1_eq : ok1 = false := by assumption
            subst ok1
            exact hRet_fail1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1

@[expose] public noncomputable def largeRetHdr
    (h : FullHdr) (cref : BitVec 64) (red : Bool) : FullHdr :=
  let fred' := if red then
    (if h.first_reducible == 0xFFFFFFFF#64 then cref else h.first_reducible)
    else h.first_reducible
  let ni' := if red then h.num_irred else h.num_irred + 1#64
  let nr' := if red then h.num_redundant + 1#64 else h.num_redundant
  ((h.set_first_reducible fred').set_num_irred ni').set_num_redundant nr'

private theorem largeRetHdr_cfgEq (h : FullHdr) (cref : BitVec 64) (red : Bool) :
    h.CfgEq (largeRetHdr h cref red) := by
  cases red <;> simp only [largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem largeRetHdr_arrSet (h : FullHdr) (cref : BitVec 64) (red : Bool)
    (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet (largeRetHdr h cref red) as vs = ArrSet h as vs := by
  cases red <;> simp only [largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem newClausePostRet_wp
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hp cref : BitVec 64) (sz : BitVec 32) (red : Bool)
    (tmpLits : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (htmp_eq : tmpLits = h.tmp_lits)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet : ∀ (flags' glue_used' : List (BitVec 32)) (m' : Mem 64),
      flags'.length = h.max_vars.toNat →
      glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      (Eq ((largeRetHdr h cref red).At hp) ⋆
        ArrSet (largeRetHdr h cref red) newClauseArrs
          { vs with flags := flags', glue_used := glue_used' } ⋆
        F hp (largeRetHdr h cref red) ⋆ R) m' →
      Q (cref, ()) m') :
    wp Γ Q X (newClausePushTrueSub hp sz red tmpLits cref) m := by
  subst htmp_eq
  let h' := largeRetHdr h cref red
  have hcfg : h.CfgEq h' := largeRetHdr_cfgEq h cref red
  have hF_eq : F hp h = F hp h' := hF hp h h' hcfg
  have hflg_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv_lt; omega
  have hcv_eq : h'.cur_vars = h.cur_vars := by cases red <;> rfl
  have hcv_32 : h'.cur_vars.toNat < 2 ^ 32 := by rw [hcv_eq]; omega
  rw [FullHdr.At] at hm
  unfold newClausePushTrueSub
  refine wp_join_group (P := fun _ m' =>
      ∃ fl gu, fl.length = h.max_vars.toNat ∧ gu.length = 64 ∧
        (red = true → fl = vs.flags ∧ gu = vs.glue_used) ∧
        (∀ v < h.cur_vars.toNat,
          (fl[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) ∧
        gu[23]? = vs.glue_used[23]? ∧
        (Eq (h'.toBytes.At hp) ⋆
          ArrSet h' newClauseArrs { vs with flags := fl, glue_used := gu } ⋆ F hp h' ⋆ R) m') ?_ ?_
  · intro J xs m' ⟨fl, gu, hfl_l, hgu_l, hred, hact, hgu23, hm'⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [← FullHdr.At] at hm'
        exact hRet fl gu m' hfl_l hgu_l hred hact hgu23 (by simpa only [sep_assoc] using hm')
  · intro J hJ
    cases red
    · simp only []
      sym =>
        fsteps_nogrp
        ftactic =>
          have heq : h.set_num_irred (h.num_irred + 1#64) = h' := by
            cases h
            simp only [h', largeRetHdr, Bool.false_eq_true, ↓reduceIte,
              FullHdr.set_first_reducible, FullHdr.set_num_irred, FullHdr.set_num_redundant]
          rename_i m1 hm1
          rw [heq] at hm1
          let Inv : Nat → Tup Val [i32] → Mem 64 → Prop := fun n s m_l =>
            ∃ (fl gu : List (BitVec 32)),
              s.1.toNat ≤ sz.toNat ∧
              n = sz.toNat - s.1.toNat ∧
              fl.length = h.max_vars.toNat ∧
              gu.length = 64 ∧
              (∀ v < h.cur_vars.toNat,
                (fl[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) ∧
              gu[23]? = vs.glue_used[23]? ∧
              (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs { vs with flags := fl, glue_used := gu } ⋆
                F hp h' ⋆ R) m_l
          refine wp_loop_group Inv ?_ ?_
          · rintro J_m n ⟨mi, ⟨⟩⟩ m_l hJm ⟨fl, gu, hmi_le, hn_eq, hfl_l, hgu_l, hact, hgu23, hm_l⟩
            rw [Blocks.get_here]
            dsimp only at hmi_le hn_eq
            sym =>
              fstep
              fstep
              · ftactic =>
                  have hmi_lt : mi.toNat < sz.toNat := by assumption
                  have htl_bd : (BitVec.setWidth 64 mi).toNat < vs.tmp_lits.length := by grind
                  have hm_c : (Eq (h'.At hp) ⋆
                      array (t := i32) h'.flags fl ⋆ array (t := i32) h'.glue_used gu ⋆
                      array (t := i32) h'.tmp_lits vs.tmp_lits ⋆
                      ArrSet h' [.watch_vec, .arena, .watch_stk, .wsort]
                        { vs with flags := fl, glue_used := gu } ⋆
                      F hp h' ⋆ R) m_l := by
                    rw [arrSet_carve_newClause_mark h'
                      { vs with flags := fl, glue_used := gu }] at hm_l
                    simpa only [sep_assoc] using hm_l
                  have h_tl_eq : h'.tmp_lits = h.tmp_lits := rfl
                  rw [h_tl_eq] at hm_c
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let lit := vs.tmp_lits[mi.toNat]
                      have hcv_le_fl : h'.cur_vars.toNat ≤ fl.length := by rw [hcv_eq]; omega
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hMark
                      refine ⟨h', fl, gu,
                        (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                          ArrSet h' [.watch_vec, .arena, .watch_stk, .wsort]
                            { vs with flags := fl, glue_used := gu } ⋆ F hp h' ⋆ R),
                        hcv_32, hcv_le_fl, hgu_l, (by simpa only [sep_assoc] using hm_c), ?_⟩
                      · by_cases hge : h'.cur_vars.toNat ≤ lit.toNat / 2
                        · rw [ite_eq_left hge]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
                                  { vs with flags := fl, glue_used := gu } ⋆ F hp h' ⋆ R) m_l := by
                                rw [arrSet_carve_newClause_mark h'
                                  { vs with flags := fl, glue_used := gu }, h_tl_eq]
                                simpa only [sep_assoc] using hm_c
                              exact hJm (sz.toNat - (mi + 1#32).toNat) (mi + 1#32, ()) m_l
                                (by grind)
                                  ⟨fl, gu, by grind, rfl, hfl_l, hgu_l, hact, hgu23, hm_pack⟩
                        · rw [ite_eq_right hge]
                          intro m_nxt
                          dsimp only
                          intro hm_nxt
                          let v := lit.toNat / 2
                          let fv := fl[v]?.getD 0#32
                          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
                          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
                          let gu' := if (fv &&& fbit) = 0#32
                            then extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
                          have hfl'_l : fl'.length = h.max_vars.toNat := by simp [fl', hfl_l]
                          have hgu'_l : gu'.length = 64 := by
                            dsimp [gu']
                            by_cases hcg : (fv &&& fbit) = 0#32
                            · rw [ite_eq_left hcg]; simp [extSet64List, hgu_l]
                            · rw [ite_eq_right hcg]; exact hgu_l
                          have hact' : ∀ u < h.cur_vars.toNat,
                              (fl'[u]?.getD 0#32 &&& 1#32) = (vs.flags[u]?.getD 0#32 &&& 1#32) := by
                            intro u hu
                            by_cases huv : u = v
                            · subst huv
                              have hv_lt : v < fl.length := by rw [← hcv_eq] at hu; omega
                              have hget : fl'[v]?.getD 0#32 = (fv ||| 8#32 ||| fbit) := by
                                simp [fl', List.getElem?_set_self hv_lt]
                              rw [hget]
                              have hbit : ((fv ||| 8#32 ||| fbit) &&& 1#32) = (fv &&& 1#32) := by
                                dsimp [fbit]
                                by_cases hlb : (lit &&& 1#32) ≠ 0#32
                                · rw [ite_eq_left hlb]
                                  simp only [BitVec.and_or_distrib_right,
                                    show (8#32 &&& 1#32) = 0#32 by decide,
                                    show (64#32 &&& 1#32) = 0#32 by decide, BitVec.or_zero]
                                · rw [ite_eq_right hlb]
                                  simp only [BitVec.and_or_distrib_right,
                                    show (8#32 &&& 1#32) = 0#32 by decide,
                                    show (32#32 &&& 1#32) = 0#32 by decide, BitVec.or_zero]
                              rw [hbit]
                              exact hact v hu
                            · have hget : fl'[u]?.getD 0#32 = fl[u]?.getD 0#32 := by
                                simp [fl', List.getElem?_set_ne (Ne.symm huv)]
                              rw [hget]
                              exact hact u hu
                          have hgu23' : gu'[23]? = vs.glue_used[23]? := by
                            dsimp [gu']
                            split
                            · unfold extSet64List
                              rw [List.getElem?_set_ne (by decide),
                                List.getElem?_set_ne (by decide)]
                              exact hgu23
                            · exact hgu23
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hm_pack : (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
                                  { vs with flags := fl', glue_used := gu' } ⋆
                                  F hp h' ⋆ R) m_nxt := by
                                rw [arrSet_carve_newClause_mark h'
                                  { vs with flags := fl', glue_used := gu' }, h_tl_eq]
                                have hun : ArrSet h' [.watch_vec, .arena, .watch_stk, .wsort]
                                    { vs with flags := fl', glue_used := gu' } =
                                    ArrSet h' [.watch_vec, .arena, .watch_stk, .wsort]
                                    { vs with flags := fl, glue_used := gu } :=
                                  ArrSet.congr_vals fun c hc => by
                                    cases c with
                                    | flags | glue_used => simp at hc
                                    | _ => rfl
                                rw [hun]
                                simpa only [sep_assoc] using hm_nxt
                              exact hJm (sz.toNat - (mi + 1#32).toNat) (mi + 1#32, ()) m_nxt
                                (by grind)
                                  ⟨fl', gu', by grind, rfl, hfl'_l, hgu'_l, hact', hgu23', hm_pack⟩
              · ftactic =>
                  exact hJ () m_l
                    ⟨fl, gu, hfl_l, hgu_l, fun hr => absurd hr (by decide), hact, hgu23, hm_l⟩
          · intro J_m hJm
            sym =>
              fstep
              ftactic =>
                have hm1_pack : (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
                    { vs with flags := vs.flags, glue_used := vs.glue_used } ⋆ F hp h' ⋆ R) m1 := by
                  rw [FullHdr.At, largeRetHdr_arrSet h cref false newClauseArrs vs, ← hF_eq]
                  simpa only [sep_assoc] using hm1
                exact hJm sz.toNat (0#32, ()) m1 ⟨vs.flags, vs.glue_used, Nat.zero_le _, rfl,
                  hflg_len, hgu_len, fun _ _ => rfl, rfl, hm1_pack⟩
    · simp only []
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (P := fun _ m' =>
              (Eq (h'.toBytes.At hp) ⋆ ArrSet h' newClauseArrs vs ⋆ F hp h' ⋆ R) m') ?_ ?_
          · intro J1 xs1 m1 hm1
            exact hJ () m1 ⟨vs.flags, vs.glue_used, hflg_len, hgu_len,
              fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, rfl, hm1⟩
          · intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heq_fr : (h.first_reducible == 0xFFFFFFFF#64) = true := by
                    rw [beq_iff_eq]; assumption
                  have heq : ((h.set_num_redundant (h.num_redundant + 1#64)).set_first_reducible
                      cref) = h' := by
                    cases h
                    simp only [h', largeRetHdr, ↓reduceIte, heq_fr,
                      FullHdr.set_first_reducible, FullHdr.set_num_irred, FullHdr.set_num_redundant]
                  have h_arr : ArrSet h' newClauseArrs vs = ArrSet h newClauseArrs vs :=
                    largeRetHdr_arrSet h cref true newClauseArrs vs
                  rename_i hm1_r
                  rw [h_arr, ← hF_eq]
                  rw [heq] at hm1_r
                  simpa only [sep_assoc] using hm1_r
              · ftactic =>
                  have hne_fr : (h.first_reducible == 0xFFFFFFFF#64) = false := by
                    rw [beq_eq_false_iff_ne]; assumption
                  have heq : h.set_num_redundant (h.num_redundant + 1#64) = h' := by
                    cases h
                    simp only [h', largeRetHdr, ↓reduceIte, hne_fr, Bool.false_eq_true,
                      FullHdr.set_first_reducible, FullHdr.set_num_irred, FullHdr.set_num_redundant]
                  have h_arr : ArrSet h' newClauseArrs vs = ArrSet h newClauseArrs vs :=
                    largeRetHdr_arrSet h cref true newClauseArrs vs
                  rename_i hm1_r
                  rw [h_arr, ← hF_eq]
                  rw [heq] at hm1_r
                  simpa only [sep_assoc] using hm1_r

private theorem newClausePush_wp
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp cref : BitVec 64} {sz : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hcref_lt : cref.toNat < 2 ^ 31)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq (((pushWatchHdr h wlen1 wu1).set_arena_len cref).At hp) ⋆
        ArrSet ((pushWatchHdr h wlen1 wu1).set_arena_len cref) newClauseArrs
          { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp ((pushWatchHdr h wlen1 wu1).set_arena_len cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32))
      (m' : Mem 64),
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 2#32 wvec3 wstk3 →
      (Eq ((((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref).At hp) ⋆
        ArrSet (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) newClauseArrs
          { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      let h' := largeRetHdr (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2) cref red
      flags'.length = h.max_vars.toNat →
      glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
          { vs with
              watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp h' ⋆ R) m' →
      Q (cref, ()) m') :
    wp Γ Q X (newClausePushFalseSub hp sz red h.tmp_lits cref) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv_lt; omega
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have h2_le_tl : 2 ≤ vs.tmp_lits.length := by omega
  have ha_get : vs.tmp_lits[0]?.getD 0#32 = vs.tmp_lits[0] := by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hb_get : vs.tmp_lits[1]?.getD 0#32 = vs.tmp_lits[1] := by
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rw [ha_get] at ha_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  rw [hb_get] at hb_lt hne_ab hRet_fail1 hRet_fail2 hRet_ok
  let a := vs.tmp_lits[0]
  let b := vs.tmp_lits[1]
  have ha_lt0 : a.toNat < 2 * h.cur_vars.toNat := ha_lt
  have hb_lt0 : b.toNat < 2 * h.cur_vars.toNat := hb_lt
  let wb := b &&& 0x7FFFFFFF#32
  let wa := a &&& 0x7FFFFFFF#32
  have hwb_props := bv32_tag_large_props (l := b) (by omega)
  have hwa_props := bv32_tag_large_props (l := a) (by omega)
  have hwb_ne : wb ≠ 0xFFFFFFFF#32 := hwb_props.2.1
  have hwa_ne : wa ≠ 0xFFFFFFFF#32 := hwa_props.2.1
  have hcr_lt : (BitVec.setWidth 32 cref).toNat < 2147483648 := by grind
  have hcr_ne : BitVec.setWidth 32 cref ≠ 0xFFFFFFFF#32 := by grind
  have htl0_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 0#32)).toNat < vs.tmp_lits.length := by
    grind
  have htl1_bd : (BitVec.setWidth 64 (BitVec.signExtend 64 1#32)).toNat < vs.tmp_lits.length := by
    grind
  have hcarve_tl : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ F hp h' ⋆ R) m' →
      (Eq (h'.toBytes.At hp) ⋆ array (t := i32) h'.tmp_lits vs'.tmp_lits ⋆
        ArrSet h' (newClauseArrs.filter (· ∉ [.tmp_lits])) vs' ⋆ F hp h' ⋆ R) m' := by
    intro h' vs' m' hm'
    rw [ArrSet.carve (h := h') (as := newClauseArrs) (vs := vs') [.tmp_lits]
      (by decide) newClauseArrs_nodup (by decide)] at hm'
    simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm'
  have hpack_tl : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (Eq (h'.toBytes.At hp) ⋆ array (t := i32) h'.tmp_lits vs'.tmp_lits ⋆
        ArrSet h' (newClauseArrs.filter (· ∉ [.tmp_lits])) vs' ⋆ F hp h' ⋆ R) m' →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs vs' ⋆ F hp h' ⋆ R) m' := by
    intro h' vs' m' hm'
    rw [ArrSet.carve (h := h') (as := newClauseArrs) (vs := vs') [.tmp_lits]
      (by decide) newClauseArrs_nodup (by decide)]
    simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm'
  have hm_c := hcarve_tl h vs m hm
  clear hm
  unfold newClausePushFalseSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hPush
      refine ⟨h, vs, R, hmv_lt, hwc_lt, hcv_le, hwl_le, hlen, hlay,
        (fun h0 => absurd h0 (by decide)), (fun _ => ⟨hwb_ne, hcr_ne⟩),
        hW, hpack_tl h vs _ (by assumption), ?_⟩
      intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
      let h1 := pushWatchHdr h wlen1 wu1
      let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hok1_eq : ok1 = true := by assumption
            subst ok1
            have hlen1 := newClauseArrs_lens_push hlen rfl rfl rfl
              hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
            have hm1_c := hcarve_tl h1 vs1 m1 hm1
            clear hm1
            have h1_tl : h1.tmp_lits = h.tmp_lits := rfl
            rw [h1_tl] at hm1_c
            clear hm_c
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ ?_
                dsimp only [LeanQbe.T.vals, Arg.val]
                apply hPush
                refine ⟨h1, vs1, R, hmv_lt, hwc_lt, hcv_le, hpost1.1, hlen1,
                  hpost1.2.2.2.2.1, (fun h0 => absurd h0 (by decide)),
                  (fun _ => ⟨hwa_ne, hcr_ne⟩),
                  hW_push h wlen1 wu1 hW hpost1.1,
                  hpack_tl h1 vs1 _ (by rw [h1_tl]; assumption), ?_⟩
                intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
                let h2 := pushWatchHdr h1 wlen2 wu2
                let vs2 : ArrVals :=
                  { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
                sym =>
                  fstep
                  · ftactic =>
                      have hok2_eq : ok2 = true := by assumption
                      subst ok2
                      have hlen2 := newClauseArrs_lens_push hlen1 rfl rfl rfl
                        hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
                      have hm2_pack : (Eq (h2.At hp) ⋆ ArrSet h2 newClauseArrs vs2 ⋆
                          F hp h2 ⋆ R) m2 := by
                        simpa only [FullHdr.At, sep_assoc] using hm2
                      refine newClausePostRet_wp Γ F hF hMark hp cref sz red h.tmp_lits
                        h2 vs2 R m2 Q X rfl hmv_lt hcv_le hsz_le_mv hlen2 hm2_pack ?_
                      intro flags' glue_used' m' hfl_l hgu_l hred hact hgu23 hm'
                      exact hRet_ok wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
                        flags' glue_used' m' hfl_l hgu_l hred hact hgu23 hpost1 hpost2 hm'
                  · fsteps_nogrp
                    ftactic =>
                      have hok2_eq : ok2 = false := by assumption
                      subst ok2
                      have hlen2 := newClauseArrs_lens_push hlen rfl rfl rfl
                        hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
                      have hm2_c := hcarve_tl h2 vs2 m2 hm2
                      clear hm2
                      have h2_tl : h2.tmp_lits = h.tmp_lits := rfl
                      rw [h2_tl] at hm2_c
                      clear hm1_c
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
                          have hne_ab_nat : a.toNat ≠ BitVec.toNat vs1.tmp_lits[4 / 4] :=
                            fun heq => hne_ab (BitVec.toNat_inj.mp heq)
                          have hws_ge : 2 ≤ watchSize wvec2 a.toNat := by
                            have hfa2 := hpost2.2.2.2.2.2.1 a.toNat ha_lt hne_ab_nat
                            have h1w : watchSize wvec1 a.toNat =
                                watchSize vs.watch_vec a.toNat + 2 := hok1_p.2.2.1
                            have h2w : watchSize wvec2 a.toNat = watchSize wvec1 a.toNat := hfa2.1
                            omega
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hPop
                          refine ⟨h2, vs2, R, hmv_lt, hwc_lt, hcv_le, hpost2.1, hlen2,
                            hpost2.2.2.2.2.1, ha_lt, (by decide),
                            (by change 2 ≤ watchSize wvec2 a.toNat; omega),
                            hW_push h1 wlen2 wu2 (hW_push h wlen1 wu1 hW hpost1.1) hpost2.1,
                            hpack_tl h2 vs2 _ (by rw [h2_tl]; assumption), ?_⟩
                          intro wu3 wvec3 wstk3 m3 hpop hm3
                          let h2' := h2.set_wusable wu3
                          let vs3 := { vs2 with watch_vec := wvec3, watch_stk := wstk3 }
                          have hm3_b : (Eq (h2'.toBytes.At hp) ⋆
                              (ArrSet h2' newClauseArrs vs3 ⋆ F hp h2' ⋆ R)) m3 := by
                            simpa only [FullHdr.At, sep_assoc] using hm3
                          clear hm3
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine hRet_fail2 wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3
                                wvec2 wstk2 wsort2 wvec3 wstk3 _ hpost1 hpost2 hpop ?_
                              have hcfg : h2'.CfgEq (h2'.set_arena_len cref) := rfl
                              have hF_eq : F hp h2' = F hp (h2'.set_arena_len cref) :=
                                hF hp h2' _ hcfg
                              rw [← hF_eq]
                              simpa only [FullHdr.At, FullHdr.set_arena_len,
                                ArrSet.cons, ArrSet.nil, sep_assoc] using (by assumption)
        · ftactic =>
            have hok1_eq : ok1 = false := by assumption
            subst ok1
            let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
            have hm1_b : (Eq ((pushWatchHdr h wlen1 wu1).toBytes.At hp) ⋆
                (ArrSet (pushWatchHdr h wlen1 wu1) newClauseArrs vs1 ⋆
                F hp (pushWatchHdr h wlen1 wu1) ⋆ R)) m1 := by
              simpa only [FullHdr.At, sep_assoc] using hm1
            clear hm1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hRet_fail1 wlen1 wu1 wvec1 wstk1 wsort1 _ hpost1 ?_
                have hcfg : (pushWatchHdr h wlen1 wu1).CfgEq
                    ((pushWatchHdr h wlen1 wu1).set_arena_len cref) := rfl
                have hF_eq : F hp (pushWatchHdr h wlen1 wu1) =
                    F hp ((pushWatchHdr h wlen1 wu1).set_arena_len cref) :=
                  hF hp _ _ hcfg
                rw [← hF_eq]
                simpa only [FullHdr.At, FullHdr.set_arena_len, ArrSet.cons,
                  ArrSet.nil, sep_assoc] using (by assumption)

public theorem pushFail_slices {h : FullHdr} {wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt : BitVec 32} {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt false wlen1 wvec1 wstk1 wsort1) :
    ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec1 l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk1[watchOff wvec1 l + k]? = wstk[watchOff wvec l + k]? :=
  fun l hl =>
    if hle : l = lit0.toNat then
      hle ▸ hp1.2.2.2.2.2.2.2 rfl (hle ▸ hl)
    else hp1.2.2.2.2.2.1 l hl hle

public theorem pushFailPop_slices {cv : Nat} {h h1 h2 : FullHdr} {wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt lit1 w0' w1' : BitVec 32}
    {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    {wlen2 : BitVec 64} {wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv) (hcv1 : h1.cur_vars = h.cur_vars)
    (hcv2 : h2.cur_vars = h1.cur_vars)
    (ha_lt : lit0.toNat < 2 * cv) (hb_lt : lit1.toNat < 2 * cv) (hne : lit0.toNat ≠ lit1.toNat)
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt true wlen1 wvec1 wstk1 wsort1)
    (hp2 : PushWatchPost h1 wvec1 wstk1 lit1 w0' w1' cnt false wlen2 wvec2 wstk2 wsort2)
    (hpop : PopWatchPost h2 wvec2 wstk2 lit0 cnt wvec3 wstk3) :
    ∀ l < 2 * cv,
      watchSize wvec3 l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk3[watchOff wvec3 l + k]? = wstk[watchOff wvec l + k]? := by
  intro l hl
  by_cases hla : l = lit0.toNat
  · subst hla
    have hp1_a := hp1.2.2.2.2.2.2.1 rfl
    have hp2_a := hp2.2.2.2.2.2.1 lit0.toNat (by rw [hcv1, hcv]; exact ha_lt) hne
    have hws3 : watchSize wvec3 lit0.toNat = watchSize wvec lit0.toNat := by
      have h1 := hpop.2.2.2.2.2.1; have h2 := hp2_a.1; have h3 := hp1_a.2.2.1; omega
    refine ⟨hws3, fun k hk => ?_⟩
    have h2 := hp2_a.1; have h3 := hp1_a.2.2.1
    rw [hpop.2.2.2.2.2.2 k (by omega), hp2_a.2 k (by omega), hp1_a.2.2.2.1 k hk]
  · have h32 := hpop.2.2.2.1 l (by rw [hcv2, hcv1, hcv]; exact hl) hla
    have h10 := hp1.2.2.2.2.2.1 l (by rw [hcv]; exact hl) hla
    by_cases hlb : l = lit1.toNat
    · subst hlb
      have hp2_b := hp2.2.2.2.2.2.2.2 rfl (by rw [hcv1, hcv]; exact hb_lt)
      refine ⟨by rw [h32.2.1, hp2_b.1, h10.1], fun k hk => ?_⟩
      rw [h32.2.2 k (by rw [hp2_b.1, h10.1]; exact hk), hp2_b.2 k (by rw [h10.1]; exact hk),
        h10.2 k hk]
    · have hp2_o := hp2.2.2.2.2.2.1 l (by rw [hcv1, hcv]; exact hl) hlb
      refine ⟨by rw [h32.2.1, hp2_o.1, h10.1], fun k hk => ?_⟩
      rw [h32.2.2 k (by rw [hp2_o.1, h10.1]; exact hk), hp2_o.2 k (by rw [h10.1]; exact hk),
        h10.2 k hk]

public theorem watchesInv_of_push_fail_pop
    {F_cur : List (List Nat)} {cv al al' : Nat}
    {h h1 h2 : FullHdr} {ar ar' wvec wstk : List (BitVec 32)}
    {lit0 w0 w1 cnt lit1 w0' w1' : BitVec 32}
    {wlen1 : BitVec 64} {wvec1 wstk1 wsort1 : List (BitVec 32)}
    {wlen2 : BitVec 64} {wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32)}
    (hcv : h.cur_vars.toNat = cv)
    (hcv1 : h1.cur_vars = h.cur_vars)
    (hcv2 : h2.cur_vars = h1.cur_vars)
    (hwl2 : h2.wlen = wlen2)
    (ha_lt : lit0.toNat < 2 * cv) (hb_lt : lit1.toNat < 2 * cv) (hne : lit0.toNat ≠ lit1.toNat)
    (hrefs : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (hw : WatchesInv F_cur cv al h.wlen.toNat ar wvec wstk)
    (hp1 : PushWatchPost h wvec wstk lit0 w0 w1 cnt true wlen1 wvec1 wstk1 wsort1)
    (hp2 : PushWatchPost h1 wvec1 wstk1 lit1 w0' w1' cnt false wlen2 wvec2 wstk2 wsort2)
    (hpop : PopWatchPost h2 wvec2 wstk2 lit0 cnt wvec3 wstk3) :
    WatchesInv F_cur cv al' wlen2.toNat ar' wvec3 wstk3 := by
  have hlay3 : WatchStackLayout cv wlen2.toNat wvec3 wstk3 := by
    simpa only [hcv, hcv1, hcv2, hwl2] using hpop.2.2.1
  exact watchesInv_of_same_slices hw hlay3 hrefs
    (pushFailPop_slices hcv hcv1 hcv2 ha_lt hb_lt hne hp1 hp2 hpop)

public theorem newClauseCopyLoop
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp cref : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hac_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hmv_ge2 : 2 ≤ h.max_vars.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat)
    (hsz_le_mv : sz.toNat ≤ h.max_vars.toNat)
    (hcref_bd : cref.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat)
    (hlen : ArrLensOk h newClauseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_fail1 : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m' : Mem 64),
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen1 wvec1 wstk1 wsort1 →
      (Eq (((pushWatchHdr h wlen1 wu1).set_arena_len cref).At hp) ⋆
        ArrSet ((pushWatchHdr h wlen1 wu1).set_arena_len cref) newClauseArrs
          { vs with arena := ar', watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
        F hp ((pushWatchHdr h wlen1 wu1).set_arena_len cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_fail2 : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 wu3 : BitVec 64) (wvec2 wstk2 wsort2 wvec3 wstk3 : List (BitVec 32))
      (m' : Mem 64),
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 false wlen2 wvec2 wstk2 wsort2 →
      PopWatchPost (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        wvec2 wstk2 (vs.tmp_lits[0]?.getD 0#32) 2#32 wvec3 wstk3 →
      (Eq ((((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref).At hp) ⋆
        ArrSet (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) newClauseArrs
          { vs with arena := ar', watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 } ⋆
        F hp (((pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_wusable wu3).set_arena_len
          cref) ⋆ R) m' →
      Q (0xFFFFFFFF#64, ()) m')
    (hRet_ok : ∀ (ar' : List (BitVec 32))
      (wlen1 wu1 : BitVec 64) (wvec1 wstk1 wsort1 : List (BitVec 32))
      (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 flags' glue_used' : List (BitVec 32))
      (m' : Mem 64),
      let h' := largeRetHdr (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2) cref red
      flags'.length = h.max_vars.toNat →
      glue_used'.length = 64 →
      (red = true → flags' = vs.flags ∧ glue_used' = vs.glue_used) →
      (∀ v < h.cur_vars.toNat,
        (flags'[v]?.getD 0#32 &&& 1#32) = (vs.flags[v]?.getD 0#32 &&& 1#32)) →
      glue_used'[23]? = vs.glue_used[23]? →
      ar'.length = h.arena_cap.toNat →
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) →
      (∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) →
      PushWatchPost h vs.watch_vec vs.watch_stk (vs.tmp_lits[0]?.getD 0#32)
        ((vs.tmp_lits[1]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen1 wvec1 wstk1 wsort1 →
      PushWatchPost (pushWatchHdr h wlen1 wu1) wvec1 wstk1 (vs.tmp_lits[1]?.getD 0#32)
        ((vs.tmp_lits[0]?.getD 0#32) &&& 0x7FFFFFFF#32)
        (BitVec.setWidth 32 cref) 2#32 true wlen2 wvec2 wstk2 wsort2 →
      (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrs
          { vs with
              arena := ar', watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
              flags := flags', glue_used := glue_used' } ⋆
        F hp h' ⋆ R) m' →
      Q (cref, ()) m') :
    wp Γ Q X (newClauseCopyExpr hp sz glue red h.tmp_lits cref h.arena) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv_lt; omega
  have hac_29 : h.arena_cap.toNat < 2 ^ 29 := by unfold dimacsBound at hac_lt; omega
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have har_len0 : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hcref_lt : cref.toNat < 2 ^ 31 := by omega
  let Inv : Nat → Tup Val [i32] → Mem 64 → Prop := fun n xs m' =>
    ∃ ar' : List (BitVec 32),
      xs.1.toNat ≤ sz.toNat ∧
      n = sz.toNat - xs.1.toNat ∧
      ar'.length = h.arena_cap.toNat ∧
      (∀ k < cref.toNat + 3, ar'[k]? = vs.arena[k]?) ∧
      (∀ k < xs.1.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]?) ∧
      (Eq (h.At hp) ⋆ ArrSet h newClauseArrs { vs with arena := ar' } ⋆ F hp h ⋆ R) m'
  rw [newClauseCopyExpr_eq_sub]
  unfold newClauseCopySub
  refine wp_loop_group Inv ?_ ?_
  · rintro J n ⟨i, ⟨⟩⟩ m1 hJ ⟨ar', hi_le, hn_eq, har_len, hpre, hcpy, hm1⟩
    rw [Blocks.get_here]
    dsimp only at hi_le hn_eq hcpy
    have hm1_c : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.arena ar' ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h [.flags, .watch_vec, .watch_stk, .wsort, .glue_used] { vs with arena := ar' } ⋆
        F hp h ⋆ R) m1 := by
      rw [FullHdr.At, arrSet_carve_newClause_copy h { vs with arena := ar' }] at hm1
      simpa only [sep_assoc] using hm1
    clear hm1
    sym =>
      fstep
      fstep
      · ftactic =>
          have hi_lt : i.toNat < sz.toNat := by assumption
          have htl_bd : (BitVec.setWidth 64 i).toNat < vs.tmp_lits.length := by grind
          have har_bd : (cref + 3#64 + BitVec.setWidth 64 i).toNat < ar'.length := by grind
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_nxt ar_nxt har_nxt_eq har_nxt_len hm_nxt
              have har_idx_div :
                  ((cref + 3#64 + BitVec.setWidth 64 i) * 4#64).toNat / 4 =
                    cref.toNat + 3 + i.toNat := by grind
              refine hJ (sz.toNat - (i + 1#32).toNat) (i + 1#32, ()) m_nxt (by grind)
                ⟨ar_nxt, by grind, rfl, by grind,
                  fun k hk => by rw [har_nxt_eq]; grind,
                  fun k hk => by rw [har_nxt_eq]; grind, ?_⟩
              simpa only [FullHdr.At, arrSet_carve_newClause_copy h { vs with arena := ar_nxt },
                ArrSet.cons, ArrSet.nil, arrset_simp, sep_assoc] using hm_nxt
      · ftactic =>
          have hi_ge : ¬ i.toNat < sz.toNat := by assumption
          have hi_eq : i.toNat = sz.toNat := by omega
          have hcpy_all : ∀ k < sz.toNat, ar'[cref.toNat + 3 + k]? = vs.tmp_lits[k]? :=
            fun k hk => hcpy k (by omega)
          have hm1_pack : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs { vs with arena := ar' } ⋆
              F hp h ⋆ R) m1 := by
            rw [FullHdr.At, arrSet_carve_newClause_copy h { vs with arena := ar' }]
            simpa only [sep_assoc] using hm1_c
          have hlen_copy := newClauseArrs_lens_arena hlen rfl rfl rfl har_len
          have hpush_wp := newClausePush_wp Γ F hF W hPush hPop hMark (hp := hp) (cref := cref)
            (sz := sz) (red := red) (h := h) (vs := { vs with arena := ar' })
            (R := R) (m := m1) (Q := Q) (X := X) hmv_lt hwc_lt hcv_le hwl_le hmv_ge2
            hsz_le_mv hcref_lt hlen_copy hlay hW hW_push ha_lt hb_lt hne_ab hm1_pack
            (fun wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm' =>
              hRet_fail1 ar' wlen1 wu1 wvec1 wstk1 wsort1 m' har_len hpre hcpy_all hpost1 hm')
            (fun wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2 wvec3 wstk3
              m' hpost1 hpost2 hpop hm' =>
              hRet_fail2 ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2
                wvec3 wstk3 m' har_len hpre hcpy_all hpost1 hpost2 hpop hm')
            (fun wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used'
              m' hfl_l hgu_l hred hact hgu23 hpost1 hpost2 hm' =>
              hRet_ok ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
                flags' glue_used' m' hfl_l hgu_l hred hact hgu23 har_len hpre hcpy_all hpost1 hpost2
                hm')
          unfold newClausePushFalseSub at hpush_wp
          exact hpush_wp
  · intro J hJ
    have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
    have hinv0 : Inv sz.toNat (0#32, ()) m :=
      ⟨vs.arena, by rw [h0n]; omega, by rw [h0n]; omega, har_len0, fun _ _ => rfl,
        fun k hk => by rw [h0n] at hk; omega, hm⟩
    sym =>
      fstep
      exact hJ sz.toNat (0#32, ()) m hinv0


/-- Binary (`sz = 2#32`) branch soundness proof for `kissat_new_clause_wp_framed`. -/
public theorem newClauseBinCase
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hok : NewClauseOk F_cur h vs)
    (htmp : NewClauseTmpOk F_cur h vs sz)
    (hW : W h)
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat → W (pushWatchHdr h1 wlen' wu'))
    (hsz2 : sz = 2#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_bin : sz.toNat = 2 →
      ∀ (r wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        NewClauseBinPost F_cur h (newClauseBinHdr h wlen' wu' nb') vs vs' r →
        (Eq ((newClauseBinHdr h wlen' wu' nb').At hp) ⋆
          ArrSet (newClauseBinHdr h wlen' wu' nb') newClauseArrs vs' ⋆
          F hp (newClauseBinHdr h wlen' wu' nb') ⋆ R) m' →
        Q (r, ()) m') :
    wp Γ Q X (newClauseBinExpr false hp sz glue red h.tmp_lits) m := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
    have := hok.max_vars_lt; unfold dimacsBound at this; omega
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.arr_lens .tmp_lits (by decide)
  have hsz_nat : sz.toNat = 2 := by rw [hsz2]; decide
  have hmv_ge2 : 2 ≤ h.max_vars.toNat := by have := htmp.len_le; omega
  have h2_tl : 2 ≤ vs.tmp_lits.length := by omega
  obtain ⟨hlts, hnd, hent⟩ := htmp.on_ge2 (by omega)
  have ha_mem : vs.tmp_lits[0]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
    rw [hsz_nat, List.getElem?_eq_getElem (by omega)]
    exact List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩
  have hb_mem : vs.tmp_lits[1]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
    rw [hsz_nat, List.getElem?_eq_getElem (by omega)]
    exact List.mem_take_iff_getElem.mpr ⟨1, by omega, rfl⟩
  have ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    hlts _ (List.mem_map_of_mem ha_mem)
  have hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
    hlts _ (List.mem_map_of_mem hb_mem)
  have hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32 := by
    rcases htl_eq : vs.tmp_lits with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [htl_eq] at h2_tl
    · simp [htl_eq] at h2_tl
    · simp only [htl_eq, hsz_nat, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true] at hnd
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      intro heq; apply hnd.1; rw [heq]
  have hne_ab_nat : (vs.tmp_lits[0]?.getD 0#32).toNat ≠
      (vs.tmp_lits[1]?.getD 0#32).toNat :=
    fun heq => hne_ab (BitVec.toNat_inj.mp heq)
  have hent_ab : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.tmp_lits[0]?.getD 0#32).toNat,
        (vs.tmp_lits[1]?.getD 0#32).toNat]) := by
    rcases htl_eq : vs.tmp_lits with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp [htl_eq] at h2_tl
    · simp [htl_eq] at h2_tl
    · simpa only [htl_eq, hsz_nat, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] using hent
  have hent_ba : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs.tmp_lits[1]?.getD 0#32).toNat,
        (vs.tmp_lits[0]?.getD 0#32).toNat]) :=
    Std.Sat.CNF.entails_clause_def.mpr fun τ hτ =>
      (sat_cnfClause_congr (by intro x; simp [or_comm])).mp
        (Std.Sat.CNF.entails_clause_def.mp hent_ab τ hτ)
  have hm_bin : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m := hm
  have hbin := newClauseBin_wp Γ F hF W hPush hPop hMark (hp := hp) (sz := sz) (glue := glue)
    (red := red) (Q := Q) (X := X) hok.max_vars_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le
    hmv_ge2 hok.arr_lens hok.watches.1 hW hW_push ha_lt hb_lt hne_ab hm_bin ?_ ?_ ?_
  · exact hbin
  · intro wlen1 wu1 wvec1 wstk1 wsort1 m' hpost1 hm'
    let vs1 : ArrVals :=
      { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
    have hlen1 := newClauseArrs_lens_push hok.arr_lens rfl rfl rfl
      hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
    have hwat1 := watchesInv_of_push_fail rfl hok.watches hpost1
    have hok1 : NewClauseOk F_cur (newClauseBinHdr h wlen1 wu1 h.num_binary) vs1 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost1.1, hok.dense_zero, hlen1, hok.arena, hwat1⟩
    have hwext1 : WatchBinExtendOk F_cur h vs vs1 := fun l hl => by
      have hps := pushFail_slices hpost1 l hl
      exact ⟨Nat.le_of_eq hps.1.symm, hps.2, fun k hk1 hk2 => by
        dsimp [vs1] at hk2; rw [hps.1] at hk2; omega⟩
    have hpost_bin : NewClauseBinPost F_cur h
        (newClauseBinHdr h wlen1 wu1 h.num_binary) vs vs1 0xFFFFFFFF#64 :=
      ⟨Or.inl rfl, hok1,
        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha, rfl, rfl, hwext1,
        rfl⟩
    rw [← newClauseBinHdr_push1 h wlen1 wu1] at hm'
    exact hRet_bin hsz_nat 0xFFFFFFFF#64 wlen1 wu1 h.num_binary vs1 m' hpost_bin hm'
  · intro wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3 wvec2 wstk2 wsort2 wvec3 wstk3
      m' hpost1 hpost2 hpop hm'
    let vs3 : ArrVals :=
      { vs with watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 }
    have hlen3 := newClauseArrs_lens_pop
      (newClauseArrs_lens_push hok.arr_lens rfl rfl rfl
        hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1)
      rfl rfl rfl hpop.1 hpop.2.1
    have hwat3 := watchesInv_of_push_fail_pop
      (h := h)
      (h1 := pushWatchHdr h wlen1 wu1)
      (h2 := pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
      rfl rfl rfl rfl ha_lt hb_lt hne_ab_nat (fun _ hr => hr)
      hok.watches hpost1 hpost2 hpop
    have hok3 : NewClauseOk F_cur (newClauseBinHdr h wlen2 wu3 h.num_binary) vs3 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost2.1, hok.dense_zero, hlen3, hok.arena, hwat3⟩
    have hwext3 : WatchBinExtendOk F_cur h vs vs3 := fun l hl => by
      have hps := pushFailPop_slices (h := h) (h1 := pushWatchHdr h wlen1 wu1)
        (h2 := pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2)
        rfl rfl rfl ha_lt hb_lt hne_ab_nat hpost1 hpost2 hpop l hl
      exact ⟨Nat.le_of_eq hps.1.symm, hps.2, fun k hk1 hk2 => by
        dsimp [vs3] at hk2; rw [hps.1] at hk2; omega⟩
    have hpost_bin : NewClauseBinPost F_cur h
        (newClauseBinHdr h wlen2 wu3 h.num_binary) vs vs3 0xFFFFFFFF#64 :=
      ⟨Or.inl rfl, hok3,
        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha, rfl, rfl, hwext3,
        rfl⟩
    rw [← newClauseBinHdr_pop h wlen1 wu1 wlen2 wu2 wu3] at hm'
    exact hRet_bin hsz_nat 0xFFFFFFFF#64 wlen2 wu3 h.num_binary vs3 m' hpost_bin hm'
  · intro wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2 flags' glue_used' m'
      hfl' hgu' hgu23 hpost1 hpost2 hm'
    let vs2 : ArrVals :=
      { vs with
          flags := flags', glue_used := glue_used',
          watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
    have hcv_29 : h.cur_vars.toNat < 2 ^ 29 := by have := hok.cur_vars_le; omega
    have hwb := bv32_tag_bin_props (l := vs.tmp_lits[1]?.getD 0#32) (by omega)
    have hwa := bv32_tag_bin_props (l := vs.tmp_lits[0]?.getD 0#32) (by omega)
    have hwat1 := watchesInv_of_push_bin_ok rfl hok.watches hpost1 hwb.2.1 hwb.1
      (by rw [hwb.2.2]; exact hb_lt) (by rw [hwb.2.2]; exact hent_ab)
    have hwat2 := watchesInv_of_push_bin_ok rfl hwat1 hpost2 hwa.2.1 hwa.1
      (by rw [hwa.2.2]; exact ha_lt) (by rw [hwa.2.2]; exact hent_ba)
    have hlen2 := newClauseArrs_lens_flags_gu hok.arr_lens rfl rfl rfl hfl' hgu'
    have hlen2' := newClauseArrs_lens_push hlen2 rfl rfl rfl
      hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
    have hok2 : NewClauseOk F_cur
        (newClauseBinHdr h wlen2 wu2 (h.num_binary + 1#64)) vs2 :=
      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
        hpost2.1, hok.dense_zero, hlen2', hok.arena, hwat2⟩
    have hwext2 : WatchBinExtendOk F_cur h vs vs2 := fun l hl => by
      have hp1_ok := hpost1.2.2.2.2.2.2.1 rfl
      have hp2_ok := hpost2.2.2.2.2.2.2.1 rfl
      have h1_cnt : (1#32 : BitVec 32).toNat = 1 := rfl
      by_cases hla : l = (vs.tmp_lits[0]?.getD 0#32).toNat
      · have hp2_a := hpost2.2.2.2.2.2.1 (vs.tmp_lits[0]?.getD 0#32).toNat ha_lt hne_ab_nat
        subst hla
        have hsz : watchSize wvec2 (vs.tmp_lits[0]?.getD 0#32).toNat =
            watchSize vs.watch_vec (vs.tmp_lits[0]?.getD 0#32).toNat + 1 := by
          rw [hp2_a.1, hp1_ok.2.2.1, h1_cnt]
        refine ⟨by dsimp [vs2]; omega, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
        · dsimp [vs2]; rw [hp2_a.2 k (by rw [hp1_ok.2.2.1, h1_cnt]; omega), hp1_ok.2.2.2.1 k hk]
        · have hke : k = watchSize vs.watch_vec (vs.tmp_lits[0]?.getD 0#32).toNat := by
            dsimp [vs2] at hk2; omega
          subst hke
          refine ⟨_, ?_, hwb.2.1, hwb.1, by rw [hwb.2.2]; exact hb_lt,
            by rw [hwb.2.2]; exact hent_ab⟩
          dsimp [vs2]
          rw [hp2_a.2 _ (by rw [hp1_ok.2.2.1, h1_cnt]; omega), hp1_ok.2.2.2.2.1]
      · by_cases hlb : l = (vs.tmp_lits[1]?.getD 0#32).toNat
        · have hp1_b := hpost1.2.2.2.2.2.1 (vs.tmp_lits[1]?.getD 0#32).toNat hb_lt hne_ab_nat.symm
          subst hlb
          have hsz : watchSize wvec2 (vs.tmp_lits[1]?.getD 0#32).toNat =
              watchSize vs.watch_vec (vs.tmp_lits[1]?.getD 0#32).toNat + 1 := by
            rw [hp2_ok.2.2.1, h1_cnt, hp1_b.1]
          refine ⟨by dsimp [vs2]; omega, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
          · dsimp [vs2]; rw [hp2_ok.2.2.2.1 k (by rw [hp1_b.1]; exact hk), hp1_b.2 k hk]
          · have hke : k = watchSize vs.watch_vec (vs.tmp_lits[1]?.getD 0#32).toNat := by
              dsimp [vs2] at hk2; omega
            subst hke
            refine ⟨_, ?_, hwa.2.1, hwa.1, by rw [hwa.2.2]; exact ha_lt,
              by rw [hwa.2.2]; exact hent_ba⟩
            dsimp [vs2]; rw [← hp1_b.1]; exact hp2_ok.2.2.2.2.1
        · have hp1_o := hpost1.2.2.2.2.2.1 l hl hla
          have hp2_o := hpost2.2.2.2.2.2.1 l hl hlb
          refine ⟨by dsimp [vs2]; rw [hp2_o.1, hp1_o.1]; exact Nat.le_refl _,
            fun k hk => ?_, fun k hk1 hk2 => ?_⟩
          · dsimp [vs2]; rw [hp2_o.2 k (by rw [hp1_o.1]; exact hk), hp1_o.2 k hk]
          · dsimp [vs2] at hk2; rw [hp2_o.1, hp1_o.1] at hk2; omega
    have hpost_bin : NewClauseBinPost F_cur h
        (newClauseBinHdr h wlen2 wu2 (h.num_binary + 1#64)) vs vs2 0xFFFFFFFE#64 :=
      ⟨Or.inr rfl, hok2,
        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha, rfl, rfl, hwext2,
        hgu23⟩
    rw [← newClauseBinHdr_ok h wlen1 wu1 wlen2 wu2 (h.num_binary + 1#64)] at hm'
    exact hRet_bin hsz_nat 0xFFFFFFFE#64 wlen2 wu2 (h.num_binary + 1#64) vs2 m' hpost_bin hm'

end LeanQbe.T.Examples.Kissat.Proofs.Clause
