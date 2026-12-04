module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import RegexC0.Proofs.Deriv.IterP0
import RegexC0.Proofs.Deriv.IterP1

/-!
# `RegexC0.Proofs.Deriv`: `rx_deriv` satisfies `derivSpec`

`rx_deriv` is a post-order walk with a frame stack `fs` of `(node, phase)` pairs and a value
stack `vs`. The proof describes both stacks by a zipper (`DCf`):

* `kids ws x`: the children of node `x` in visiting order (`cat` visits `b` only when `a` is
  nullable, read from the nullable word of `a`).
* `Cor cx ws p c v`: `v` is a node, and when `oom` is clear it is a correct derivative of `c`.
* `DCtx`: a phase-1 frame `x` with `kids ws x = done ++ c :: rest`; the values of `done` are on
  the value stack, `c` is in progress above it, the frames of `rest` are just above `x`.
* `DFoc`: the top frame, either `pend y` (phase 0) or `ready x vals` (phase 1, all children done).
* `DCf.done v`: the walk is over and `vs[0] = v`.

The loop invariant (`LoopSt`) says the arena state grew from the initial one (`Grows`), the cache
is `CacheOk`, the configuration is `DCf.Ok`, and the stack words are its frames and values
(`FsMem`, `VsMem`). The fuel word cannot be the measure (the callee contracts may change it), so
the loop is closed with `wp_loop_group` and the structural measure `DCf.w` (a pending node `y`
costs `4 ^ y`), which every iteration decreases (`ret_step`, `expand_step`). When `oom` is set
every `Cor` is trivially true past `v < n`, so the same invariant covers memory safety.

All functions take one context pointer `c` (`RxCtx`); the loop reads the buffers through the
pointers loaded at entry (those of the initial context `cx`, which `Grows` keeps), and each
iteration case is a separate lemma about a named fragment of `rx_deriv_body` (`rx_frag%`).

The proof is split into `Deriv.Inv` (the zipper and loop state), `Deriv.Frag` (the
fragments and `LoopP`), `Deriv.StepsP0` / `Deriv.StepsP1` (the `p0_*` / `p1_*` lemmas) and
`Deriv.IterP0` / `Deriv.IterP1` (the `iter_*` lemmas); all helpers live in `RegexC0.Deriv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC
open Deriv

public theorem rx_deriv_wp (Γ : Env) (hAc : Γ.Has "rx_ac" acSpec) (hCatd : Γ.Has "rx_catd" catdSpec)
    (hInterd : Γ.Has "rx_interd" interdSpec) (hCompl : Γ.Has "rx_compl" complSpec) :
    ∀ xs m Q X, derivSpec xs m Q X → Func.wp Γ rx_deriv_body xs m Q X := by
  rintro ⟨c, s, p, ⟨⟩⟩ mem Q X
    ⟨cx, ws, hts, tbs, dcs, fss, vss, R, hinv, htbl, hdcl, hfsl, hvsl, hcache, hsn, hm, hQ⟩
  -- Returning node 0 with `oom` set.
  have hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m' := by
    intro cx' ws' hts' tbs' dcs' fss' vss' m' hi hg h1 h2 h3 h4 hc hm'
    obtain ⟨hi', hg', hn', ho'⟩ := set_oom hi
    have := hi.arena.two_le
    refine hQ 0#64 _ ws' hts' tbs' dcs' fss' vss' m' hi' (hg.trans hg') h1 h2 h3 h4
      (by rw [hn']; exact hc) (by rw [hn']; simp; omega) (fun h => absurd h ho') ?_
    show (Eq ((withOom cx').At c) ⋆ array64 cx'.ar ws' ⋆ array64 cx'.ht hts' ⋆
      (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆ array64 cx'.vs
          vss' ⋆ R)) m'
    rw [hg.ar, hg.ht, hg.tb, hg.dc, hg.fs, hg.vs]
    framecalc
  have hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m' := by
    intro cx' ws' hts' tbs' dcs' fss' vss' v m' hi hg h1 h2 h3 h4 hc hm'
    obtain ⟨hi', hg', hn', _⟩ := set_fuel hi v
    exact hoom (withFuel cx' v) ws' hts' tbs' dcs' fss' vss' m' hi' (hg.trans hg') h1 h2 h3 h4
      (by rw [hn']; exact hc) hm'
  have hfsl' : fss.length = 2 * cx.h.kcap.toNat := hfsl
  have hvsl' : vss.length = cx.h.kcap.toNat := hvsl
  unfold Func.wp rx_deriv_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hoom cx ws hts tbs dcs fss vss _ hinv (Grows.refl _ _) rfl rfl rfl rfl hcache ‹_›
    · fsteps_nogrp
      ftactic =>
        refine wp_loop_group (ts := [i64, i64])
          (LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R)
          (fun J n xs ml ih hi => ?_) (fun J hJ => ?_)
        · obtain ⟨fsp, vsp, ⟨⟩⟩ := xs
          obtain ⟨cx', ws', hts', tbs', dcs', fss', vss', k, hLS, hw, hml⟩ := hi
          obtain ⟨hinv', -, -, -, -, -, -, hok, -⟩ := id hLS
          rcases k with v | ⟨Ks, f⟩
          · exact iter_done hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml
          rcases f with y | ⟨x, vals⟩
          · have hy : y < nOf cx' := hok.2.2
            have hle := (hinv'.arena.nodes y hy).tag_le
            rcases (by omega : wd ws' (4 * y) ≤ 2 ∨ wd ws' (4 * y) = 3 ∨ wd ws' (4 * y) = 4 ∨
                wd ws' (4 * y) = 5 ∨ wd ws' (4 * y) = 6 ∨ wd ws' (4 * y) = 7)
                    with h | h | h | h | h | h
            · exact iter_leaf hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_expand3 hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_expand4 hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_expand5 hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_expand6 hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_expand7 hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
          · have htg := kids_ne_tag hok.2.2.2.1
            rcases (by omega : wd ws' (4 * x) = 3 ∨ wd ws' (4 * x) = 4 ∨
                wd ws' (4 * x) = 5 ∨ wd ws' (4 * x) = 6 ∨ wd ws' (4 * x) = 7) with h | h | h | h | h
            · exact iter_ready3 hAc hCatd hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_ready4 hAc hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_ready5 hInterd hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_ready6 hCompl hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
            · exact iter_ready7 hCatd hinv htbl hdcl hfsl hvsl hsn hoom hoom2 hQ ih hLS hw hml h
        · sym =>
            fsteps
            tactic =>
              rename_i m1 f1 hf1 hl1 hm1 m2 f2 hf2 hl2 hm2
              have hk1 : 1 ≤ kcapOf cx := by
                have : cx.h.kcap.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
                exact Nat.pos_of_ne_zero this
              have hF := (show FsMem fss [] from fun i hi => absurd hi (Nat.not_lt_zero _)).push
                (by simp; omega) s 0#64
              subst hf1 hf2
              refine hJ _ (1#64, 0#64, ()) _ ⟨cx, ws, hts, tbs, dcs, _, vss, .run []
                  (.pend s.toNat),
                ⟨hinv, Grows.refl _ _, rfl, rfl, by simp, rfl, hcache, ⟨rfl, by simp, hsn⟩,
                  by simp [DCf.fr, ctxsFr, DFoc.fr], by simp [DCf.vl, ctxsVl, DFoc.vl],
                      by simpa using hk1,
                  by simp, hF, fun i hi => by simp [DCf.vl, ctxsVl, DFoc.vl] at hi⟩, rfl,
                      by framecalc⟩

end RegexC0
