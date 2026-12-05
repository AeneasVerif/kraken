/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Tier3.Core
public import LeanQbe.T.FastInterp.Tier3.CoreLemmas

/-!
# Tier-3 Hot-Function Dispatch Table & Verified Handler Interface (`Tier3.Dispatch`)

Pure-Lean verified dispatch interface (`<= std3`, zero `sorry`, zero `unsafe`, zero edits to
`VM`/`Instr`/`Descr`/`Compile`) mapping compiled `Fn` entries to `tier3_fn!` implementations:
- `T3Pre M fn argsU mem`: terminating `interpFn` precondition connecting unboxed arguments back to
  a concrete `Module`.
- `Tier3FnEntry` and arity constructors (`ofFree1`..`ofFree4`, `ofEsc1`..`ofEsc4`): uniform
  interface over both call-free (`T3Safe`) and call-escaping (`T3CallSafe`) `tier3_fn!` entries,
  extracting erased `T3Safe`/`T3CallSafe` witnesses constructively (zero `Classical.choice`).
- `Tier3Table`: deduplicated entry table with `find?`, `InModule`, O(1) `alignToProg P` lookup
  vector ready for `VM.execCall`, and verified handler composition (`overrideHandler`,
  `composeHandlers`) producing `T3CallHandlerOk M` proofs.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.Tier3

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. `encTup` Injectivity & `Module.namesNodup` Lookup Helpers -/

/-- Injectivity of `encTup` over word-supported type lists. -/
public theorem encTup_inj : {ts : List Ty} → (hts : ∀ t ∈ ts, t.wordSupported = true) →
    {xs ys : Tup Val ts} → encTup xs = encTup ys → xs = ys
  | [], _, (), (), _ => rfl
  | t :: ts, hts, (x, xs), (y, ys), h => by
    simp only [encTup, List.cons.injEq] at h
    exact Prod.ext (enc_inj (hts t (by simp)) h.1)
      (encTup_inj (fun u hu => hts u (by simp [hu])) h.2)

private theorem mem_fns_find_of_namesNodup {fns : List Fn} (hnodup : (fns.map Fn.name).Nodup)
    {fn : Fn} (hmem : fn ∈ fns) (p : Fn → Bool) (hp : p fn = true)
    (hname : ∀ g, p g = true → g.name = fn.name) : fns.find? p = some fn := by
  induction fns with
  | nil => cases hmem
  | cons g gs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    rcases hmem with hhead | htail
    · subst hhead; simp [List.find?, hp]
    · have hne : g.name ≠ fn.name := fun heq =>
        hnodup.1 (heq ▸ List.mem_map_of_mem htail)
      have hpg : p g = false := Bool.eq_false_iff.mpr fun hpt => hne (hname g hpt)
      simp only [List.find?, hpg]
      exact ih hnodup.2 htail

/-- Under `M.namesNodup`, any `fn ∈ M.fns` resolves uniquely in `lookupFn`. -/
public theorem lookupFn_of_mem_namesNodup {M : Module} (hnodup : M.namesNodup)
    {fn : Fn} (hmem : fn ∈ M.fns) : lookupFn M fn.name fn.as fn.rs = some fn.body := by
  have hfnNodup : (M.fns.map Fn.name).Nodup := by
    dsimp only [Module.namesNodup, Module.names] at hnodup
    exact (List.nodup_append.mp hnodup).1
  have hfind := mem_fns_find_of_namesNodup hfnNodup hmem
    (fun g => g.name == fn.name && Ty.listBeq g.as fn.as && Ty.listBeq g.rs fn.rs)
    (by simp [Ty.listBeq_iff_eq])
    (fun g hg => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact hg.1.1)
  dsimp only [lookupFn]
  rw [hfind]
  cases h1 : listTyDecEq fn.as fn.as with
  | isFalse h => exact absurd rfl h
  | isTrue ha =>
    cases h2 : listTyDecEq fn.rs fn.rs with
    | isFalse h => exact absurd rfl h
    | isTrue hb => simp [h1, h2]

private theorem fn_eq_of_mem_nodup_name {fns : List Fn} (hnodup : (fns.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fns) (hg : g ∈ fns) (hname : g.name = f.name) : g = f := by
  induction fns with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup hf hg
    rcases hf with hfx | hfs <;> rcases hg with hgx | hgs
    · rw [hfx, hgx]
    · subst hfx; exact absurd (hname ▸ List.mem_map_of_mem hgs) hnodup.1
    · subst hgx; exact absurd (hname.symm ▸ List.mem_map_of_mem hfs) hnodup.1
    · exact ih hnodup.2 hfs hgs

/-- Under `M.namesNodup`, any `lookupFn M fn.name as bs = some body` for `fn ∈ M.fns` forces
signature equality `(fn.as, fn.rs) = (as, bs)` and body equality. -/
public theorem lookupFn_inj_of_namesNodup {M : Module} (hnodup : M.namesNodup)
    {fn : Fn} (hmem : fn ∈ M.fns) {as bs : List Ty} {body : Func as bs}
    (hlu : lookupFn M fn.name as bs = some body) :
    ∃ (h1 : fn.as = as) (h2 : fn.rs = bs), h1 ▸ h2 ▸ fn.body = body := by
  dsimp only [lookupFn] at hlu
  cases hf : M.fns.find? (fun g => g.name == fn.name && Ty.listBeq g.as as && Ty.listBeq g.rs bs)
  with
  | none => rw [hf] at hlu; cases hlu
  | some g =>
    have hg_mem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hfnNodup : (M.fns.map Fn.name).Nodup := by
      dsimp only [Module.namesNodup, Module.names] at hnodup
      exact (List.nodup_append.mp hnodup).1
    have hgEq : g = fn := fn_eq_of_mem_nodup_name hfnNodup hmem hg_mem hp.1.1
    subst hgEq
    rw [hf] at hlu
    dsimp only at hlu
    cases h1 : listTyDecEq g.as as with
    | isFalse _ => simp [h1] at hlu
    | isTrue ha =>
      cases h2 : listTyDecEq g.rs bs with
      | isFalse _ => simp [h1, h2] at hlu
      | isTrue hb =>
        simp only [h1, h2, Option.some.injEq] at hlu
        exact ⟨ha, hb, hlu⟩

/-! ## 2. Uniform Verified Tier-3 Entry (`T3Pre`, `Tier3FnEntry`) -/

/-- Precondition witnessing that `(argsU, mem)` corresponds to a terminating `interpFn` call on
`fn` in module `M`. -/
@[expose] public def T3Pre (M : Module) (fn : Fn) {sz : UInt64}
    (argsU : List UInt64) (mem : T3Mem sz) : Prop :=
  ∃ (fuel : Nat) (vargs : Tup Val fn.as) (m : Mem 64)
    (rets : Tup Val fn.rs) (m' : Mem 64),
    argsU = encTup vargs ∧ MemRefines mem.mem m ∧
    interpFn M fuel fn vargs m = .ok rets m'

/-- A single verified Tier-3 function entry packaged for uniform dispatch in `Tier3Table` and
`VM.execCall` (`fi10c-hybrid-vm`). -/
public structure Tier3FnEntry where
  fn : Fn
  asWord : ∀ t ∈ fn.as, t.wordSupported = true
  run : ∀ {M : Module} {sz : UInt64}
    (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz)
    (_hCall : T3CallHandlerOk M onCall)
    (argsU : List UInt64) (mem : T3Mem sz),
    T3Pre M fn argsU mem → T3Out sz
  sound : ∀ {M : Module} {fuel : Nat} {sz : UInt64}
    (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz)
    (_hCall : T3CallHandlerOk M onCall)
    (args : Tup Val fn.as) {m : Mem 64} (mem : T3Mem sz)
    (hMem : MemRefines mem.mem m) {res : Tup Val fn.rs} {m' : Mem 64}
    (hI : interpFn M fuel fn args m = .ok res m')
    (hPre : T3Pre M fn (encTup args) mem :=
      ⟨fuel, args, m, res, m', rfl, hMem, hI⟩),
    match run onCall _hCall (encTup args) mem hPre with
    | .ok resU memOut =>
      resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
    | .trap => False

/-! ## 3. Shared Entry Builders (`ofFree1`..`ofFree4`, `ofEsc1`..`ofEsc4`) -/

public theorem t3Pre_safe_of_callFree (fn : Fn)
    {step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz)}
    {pad : List UInt64 → List UInt64}
    (hpad : ∀ vargs : Tup Val fn.as,
      pad (encTup vargs) = pad (encTup vargs))
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz), MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ _hSafe : T3Safe (step sz) ⟨0, pad (encTup args), mem⟩, True)
    {M : Module} {sz : UInt64} {argsU : List UInt64} {mem : T3Mem sz}
    (hPre : T3Pre M fn argsU mem) :
    T3Safe (step sz) ⟨0, pad argsU, mem⟩ := by
  obtain ⟨_, vargs, _, _, _, rfl, hMem, hI⟩ := hPre
  let _ := hpad vargs
  exact (href vargs mem hMem hI).1

/-- Build a call-free `Tier3FnEntry` from a `List UInt64`-parameterized runner, initial-state
padding function, and `tier3_fn!` refinement theorem. -/
@[expose, inline] public def Tier3FnEntry.ofFreeList (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (pad : List UInt64 → List UInt64)
    (exec : ∀ {sz : UInt64} (argsU : List UInt64) (mem : T3Mem sz),
      T3Safe (step sz) ⟨0, pad argsU, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz), MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3Safe (step sz) ⟨0, pad (encTup args), mem⟩,
        match exec (encTup args) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry where
  fn := fn
  asWord := asWord
  run _ _ argsU mem hPre :=
    exec argsU mem (t3Pre_safe_of_callFree fn (fun _ => rfl)
      (fun {_ _} args {_ _} mem hMem {_ _} hI => ⟨(href args mem hMem hI).1, trivial⟩) hPre)
  sound := fun {_ _ _} _ _ args {_} mem hMem {_ _} hI _ => (href args mem hMem hI).2

/-- Build a call-escaping `Tier3FnEntry` from a `List UInt64`-parameterized runner and `tier3_fn!`
refinement theorem. -/
@[expose, inline] public def Tier3FnEntry.ofEscList (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (pad : List UInt64 → List UInt64)
    (exec : ∀ {M : Module} {sz : UInt64}
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (_ : T3CallHandlerOk M onCall) (argsU : List UInt64) (mem : T3Mem sz),
      T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M) ⟨0, pad argsU, mem⟩ →
      T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz)
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (hCall : T3CallHandlerOk M onCall),
      MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M)
          ⟨0, pad (encTup args), mem⟩,
        match exec onCall hCall (encTup args) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry where
  fn := fn
  asWord := asWord
  run onCall hCall argsU mem hPre :=
    exec onCall hCall argsU mem (by
      obtain ⟨_, vargs, _, _, _, rfl, hMem, hI⟩ := hPre
      exact (href vargs mem onCall hCall hMem hI).1)
  sound := fun {_ _ _} onCall hCall args {m} mem hMem {_ _} hI _ =>
    (href args mem onCall hCall hMem hI).2

/-- 1-argument call-free `Tier3FnEntry` constructor. -/
@[expose, inline] public def Tier3FnEntry.ofFree1 (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (numSlots : Nat) (hSlots : 1 ≤ numSlots)
    (exec : ∀ {sz : UInt64} (a0 : UInt64) (mem : T3Mem sz),
      T3Safe (step sz) ⟨0, a0 :: List.replicate (numSlots - 1) 0, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz), MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3Safe (step sz)
          ⟨0, (encTup args).getD 0 0 :: List.replicate (numSlots - 1) 0, mem⟩,
        match exec ((encTup args).getD 0 0) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry :=
  let _ := hSlots
  .ofFreeList fn asWord step (fun us => us.getD 0 0 :: List.replicate (numSlots - 1) 0)
    (fun us mem hs => exec (us.getD 0 0) mem hs) href

/-- 2-argument call-free `Tier3FnEntry` constructor. -/
@[expose, inline] public def Tier3FnEntry.ofFree2 (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (numSlots : Nat) (hSlots : 2 ≤ numSlots)
    (exec : ∀ {sz : UInt64} (a0 a1 : UInt64) (mem : T3Mem sz),
      T3Safe (step sz) ⟨0, a0 :: a1 :: List.replicate (numSlots - 2) 0, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz), MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3Safe (step sz)
          ⟨0, (encTup args).getD 0 0 :: (encTup args).getD 1 0 ::
            List.replicate (numSlots - 2) 0, mem⟩,
        match exec ((encTup args).getD 0 0) ((encTup args).getD 1 0) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry :=
  let _ := hSlots
  .ofFreeList fn asWord step
    (fun us => us.getD 0 0 :: us.getD 1 0 :: List.replicate (numSlots - 2) 0)
    (fun us mem hs => exec (us.getD 0 0) (us.getD 1 0) mem hs) href

/-- 3-argument call-free `Tier3FnEntry` constructor. -/
@[expose, inline] public def Tier3FnEntry.ofFree3 (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (numSlots : Nat) (hSlots : 3 ≤ numSlots)
    (exec : ∀ {sz : UInt64} (a0 a1 a2 : UInt64) (mem : T3Mem sz),
      T3Safe (step sz) ⟨0, a0 :: a1 :: a2 :: List.replicate (numSlots - 3) 0, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz), MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3Safe (step sz)
          ⟨0, (encTup args).getD 0 0 :: (encTup args).getD 1 0 :: (encTup args).getD 2 0 ::
            List.replicate (numSlots - 3) 0, mem⟩,
        match exec ((encTup args).getD 0 0) ((encTup args).getD 1 0)
            ((encTup args).getD 2 0) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry :=
  let _ := hSlots
  .ofFreeList fn asWord step
    (fun us => us.getD 0 0 :: us.getD 1 0 :: us.getD 2 0 :: List.replicate (numSlots - 3) 0)
    (fun us mem hs => exec (us.getD 0 0) (us.getD 1 0) (us.getD 2 0) mem hs) href

/-- 1-argument call-escaping `Tier3FnEntry` constructor. -/
@[expose, inline] public def Tier3FnEntry.ofEsc1 (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (numSlots : Nat) (hSlots : 1 ≤ numSlots)
    (exec : ∀ {M : Module} {sz : UInt64}
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (_ : T3CallHandlerOk M onCall) (a0 : UInt64) (mem : T3Mem sz),
      T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M)
        ⟨0, a0 :: List.replicate (numSlots - 1) 0, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz)
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (hCall : T3CallHandlerOk M onCall),
      MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M)
          ⟨0, (encTup args).getD 0 0 :: List.replicate (numSlots - 1) 0, mem⟩,
        match exec onCall hCall ((encTup args).getD 0 0) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry :=
  let _ := hSlots
  .ofEscList fn asWord step (fun us => us.getD 0 0 :: List.replicate (numSlots - 1) 0)
    (fun onCall hCall us mem hs => exec onCall hCall (us.getD 0 0) mem hs) href

/-- 2-argument call-escaping `Tier3FnEntry` constructor. -/
@[expose, inline] public def Tier3FnEntry.ofEsc2 (fn : Fn)
    (asWord : ∀ t ∈ fn.as, t.wordSupported = true)
    (step : (sz : UInt64) → UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (numSlots : Nat) (hSlots : 2 ≤ numSlots)
    (exec : ∀ {M : Module} {sz : UInt64}
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (_ : T3CallHandlerOk M onCall) (a0 a1 : UInt64) (mem : T3Mem sz),
      T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M)
        ⟨0, a0 :: a1 :: List.replicate (numSlots - 2) 0, mem⟩ → T3Out sz)
    (href : ∀ {M : Module} {fuel : Nat} (args : Tup Val fn.as) {m : Mem 64} {sz : UInt64}
      (mem : T3Mem sz)
      (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz)
      (hCall : T3CallHandlerOk M onCall),
      MemRefines mem.mem m → ∀ {res : Tup Val fn.rs} {m' : Mem 64},
      interpFn M fuel fn args m = .ok res m' →
      ∃ hSafe : T3CallSafe (step sz) (T3ModuleCallPre M) (T3ModuleCallPost M)
          ⟨0, (encTup args).getD 0 0 :: (encTup args).getD 1 0 ::
            List.replicate (numSlots - 2) 0, mem⟩,
        match exec onCall hCall ((encTup args).getD 0 0) ((encTup args).getD 1 0) mem hSafe with
        | .ok resU memOut =>
          resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = mem.mem.size
        | .trap => False) : Tier3FnEntry :=
  let _ := hSlots
  .ofEscList fn asWord step
    (fun us => us.getD 0 0 :: us.getD 1 0 :: List.replicate (numSlots - 2) 0)
    (fun onCall hCall us mem hs => exec onCall hCall (us.getD 0 0) (us.getD 1 0) mem hs) href

/-! ## 4. Deduplicated Dispatch Table (`Tier3Table`) & `VM.execCall` Alignment -/

/-- Deduplicated table of verified Tier-3 hot functions. -/
public structure Tier3Table where
  entries : List Tier3FnEntry
  nodup : (entries.map (·.fn.name)).Nodup

/-- Look up a Tier-3 entry by function name. -/
@[expose] public def Tier3Table.find? (t : Tier3Table) (nm : String) : Option Tier3FnEntry :=
  t.entries.find? (fun e => e.fn.name == nm)

/-- Every entry in `t` belongs to `M.fns`. -/
@[expose] public def Tier3Table.InModule (t : Tier3Table) (M : Module) : Prop :=
  ∀ e ∈ t.entries, e.fn ∈ M.fns

/-- Build an O(1) index-aligned dispatch vector matching `P.fnNames` for `VM.execCall`. -/
@[expose] public def Tier3Table.alignToProg (t : Tier3Table) (P : Prog) :
    Array (Option Tier3FnEntry) :=
  P.fnNames.map fun nm => t.find? nm

public theorem Tier3Table.find?_some_mem {t : Tier3Table} {nm : String} {e : Tier3FnEntry}
    (h : t.find? nm = some e) : e ∈ t.entries ∧ e.fn.name = nm := by
  dsimp only [Tier3Table.find?] at h
  exact ⟨List.mem_of_find?_eq_some h,
    beq_iff_eq.mp (List.find?_some (p := fun x : Tier3FnEntry => x.fn.name == nm) h)⟩

public theorem Tier3Table.alignToProg_size (t : Tier3Table) (P : Prog) :
    (t.alignToProg P).size = P.fnNames.size := by
  simp [Tier3Table.alignToProg]

public theorem Tier3Table.alignToProg_getElem? (t : Tier3Table) (P : Prog) (i : Nat) :
    (t.alignToProg P)[i]? = P.fnNames[i]?.map (fun nm => t.find? nm) := by
  simp [Tier3Table.alignToProg]

/-! ## 5. Verified Handler Composition (`overrideHandler`, `composeHandlers`) -/

public theorem t3Pre_of_moduleCallPre {M : Module} (hnodup : M.namesNodup)
    {fn : Fn} (hmem : fn ∈ M.fns) {sz : UInt64} {argsU : List UInt64} {mem : T3Mem sz}
    (hp : T3ModuleCallPre M fn.name argsU mem) : T3Pre M fn argsU mem := by
  obtain ⟨as, bs, fuel, body, vargs, m, rets, m', hargs, hlu, hMem, hI⟩ := hp
  obtain ⟨h1, h2, hbody⟩ := lookupFn_inj_of_namesNodup hnodup hmem hlu
  subst h1; subst h2; subst hbody
  exact ⟨fuel, vargs, m, rets, m', hargs, hMem, hI⟩

private theorem t3Entry_moduleCallPost {M : Module} (hnodup : M.namesNodup)
    (e : Tier3FnEntry) (he : e.fn ∈ M.fns) {sz : UInt64}
    (onCall : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz)
    (hCall : T3CallHandlerOk M onCall)
    (argsU : List UInt64) (mem : T3Mem sz) (hp : T3ModuleCallPre M e.fn.name argsU mem) :
    match e.run onCall hCall argsU mem (t3Pre_of_moduleCallPre hnodup he hp) with
    | .ok resU mem1 => T3ModuleCallPost M e.fn.name argsU mem resU mem1
    | .trap => False := by
  obtain ⟨as1, bs1, fuel1, body1, vargs1, m1, rets1, m1', hargs1, hlu1, hMem1, hI1⟩ := hp
  obtain ⟨ha1, hb1, hbd1⟩ := lookupFn_inj_of_namesNodup hnodup he hlu1
  subst ha1; subst hb1; subst hbd1; subst hargs1
  have hluExact := lookupFn_of_mem_namesNodup hnodup he
  have hs := e.sound onCall hCall vargs1 mem hMem1 hI1
  cases hres : e.run onCall hCall (encTup vargs1) mem
      (t3Pre_of_moduleCallPre hnodup he
        ⟨e.fn.as, e.fn.rs, fuel1, e.fn.body, vargs1, m1, rets1, m1', rfl,
          hluExact, hMem1, hI1⟩)
  with
  | trap =>
    have hrunEq : e.run onCall hCall (encTup vargs1) mem
        ⟨fuel1, vargs1, m1, rets1, m1', rfl, hMem1, hI1⟩ = .trap := by
      simpa using hres
    rw [hrunEq] at hs; exact hs
  | ok resU memOut =>
    intro as2 bs2 fuel2 body2 vargs2 m2 rets2 m2' hargs2 hlu2 hMem2 hI2
    obtain ⟨ha2, hb2, hbd2⟩ := lookupFn_inj_of_namesNodup hnodup he hlu2
    subst ha2; subst hb2; subst hbd2
    have hvEq : vargs2 = vargs1 := encTup_inj e.asWord hargs2.symm
    subst hvEq
    have hs2 := e.sound onCall hCall vargs2 mem hMem2 hI2
    have hrunEq2 : e.run onCall hCall (encTup vargs2) mem
        ⟨fuel2, vargs2, m2, rets2, m2', rfl, hMem2, hI2⟩ = .ok resU memOut := by
      simpa using hres
    rw [hrunEq2] at hs2
    exact hs2

/-- Override one callee `e` on top of a verified fallback handler `base`. -/
@[expose, inline] public def overrideHandler (M : Module) (hnodup : M.namesNodup)
    (e : Tier3FnEntry) (he : e.fn ∈ M.fns) {sz : UInt64}
    (base : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz)
    (hBase : T3CallHandlerOk M base) :
    (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz :=
  fun f args mem hp =>
    if hf : f = e.fn.name then
      e.run base hBase args mem (t3Pre_of_moduleCallPre hnodup he (hf ▸ hp))
    else base f args mem hp

public theorem overrideHandler_ok (M : Module) (hnodup : M.namesNodup)
    (e : Tier3FnEntry) (he : e.fn ∈ M.fns) {sz : UInt64}
    (base : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz)
    (hBase : T3CallHandlerOk M base) :
    T3CallHandlerOk M (overrideHandler M hnodup e he base hBase) := by
  intro f args mem hp
  dsimp only [overrideHandler]
  by_cases hf : f = e.fn.name
  · subst hf
    simp only [↓reduceDIte]
    exact t3Entry_moduleCallPost hnodup e he base hBase args mem hp
  · simp only [hf, ↓reduceDIte]
    exact hBase f args mem hp

public theorem Tier3Table.InModule.mono {t : Tier3Table} {M M' : Module}
    (hSub : ∀ fn ∈ M.fns, fn ∈ M'.fns) (hIn : t.InModule M) : t.InModule M' :=
  fun e he => hSub e.fn (hIn e he)

/-- Compose a topologically ordered list of Tier-3 entries (leaves first, callers after) atop a
verified `base` handler, returning both the composed handler and its `T3CallHandlerOk` proof. -/
@[expose] public def composeHandlers (M : Module) (hnodup : M.namesNodup) :
    (es : List Tier3FnEntry) → (∀ e ∈ es, e.fn ∈ M.fns) → {sz : UInt64} →
    (base : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M f args mem → T3Out sz) →
    T3CallHandlerOk M base →
    { h : (f : String) → (args : List UInt64) → (mem : T3Mem sz) →
        T3ModuleCallPre M f args mem → T3Out sz // T3CallHandlerOk M h }
  | [], _, _, base, hBase => ⟨base, hBase⟩
  | e :: rest, hes, sz, base, hBase =>
    let cur := overrideHandler M hnodup e (hes e (by simp)) base hBase
    let hCur := overrideHandler_ok M hnodup e (hes e (by simp)) base hBase
    composeHandlers M hnodup rest (fun x hx => hes x (by simp [hx])) cur hCur

end LeanQbe.T.FastInterp.Tier3
