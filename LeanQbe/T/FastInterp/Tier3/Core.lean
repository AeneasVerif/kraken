/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr

/-!
# Tier-3 Verified Native-Speed Runtime Helpers (`LeanQbe.T.FastInterp.Tier3.Core`)

Pure-Lean (zero `sorry`, zero `unsafe`, zero `@[extern]`, zero `partial`, M1-clean, defs-only)
runtime primitives for Tier-3 compiled `TFlat` hot functions:
- `T3Mem sz`: unboxed `ByteArray` wrapper with erased `mem.size = sz.toNat` and
  `mem.size < USize.size` invariants.
- `lim1` / `lim2` / `lim4` / `lim8`, `t3Ld1` / `t3Ld2` / `t3Ld4` / `t3Ld8`, and
  `t3St1` / `t3St2` / `t3St4` / `t3St8`: `USize`-limit-checked wrappers over `FastInterp.Mem`
  matching the `T3u` design.
- `T3YieldState`, `T3LoopOut`, `T3Out`, `T3ChunkStep`, `T3Safe`, `runSafeLoop`: fuel-free
  `Acc`-based outer loop wrapper around the unboxed `UInt64`-fuel inner block-dispatch loop.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.Tier3

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Unboxed `ByteArray` Memory Wrapper and `USize`-Limit Checked Accessors -/

/-- Unboxed `ByteArray` wrapper carrying erased size equality, `USize` fit, and `< 2^40` bounds. -/
structure T3Mem (sz : UInt64) where
  mem : ByteArray
  hsz : mem.size = sz.toNat
  hfit : mem.size < USize.size
  h40 : mem.size < 2 ^ 40

/-- Upper bound for 1-byte access (`addr < lim1 sz`). -/
@[inline] def lim1 (sz : UInt64) : UInt64 := sz

/-- Upper bound for 2-byte access (`addr < lim2 sz`). -/
@[inline] def lim2 (sz : UInt64) : UInt64 := if sz < 1 then 0 else sz - 1

/-- Upper bound for 4-byte access (`addr < lim4 sz`). -/
@[inline] def lim4 (sz : UInt64) : UInt64 := if sz < 3 then 0 else sz - 3

/-- Upper bound for 8-byte access (`addr < lim8 sz`). -/
@[inline] def lim8 (sz : UInt64) : UInt64 := if sz < 7 then 0 else sz - 7

private theorem toUSize_toNat_of_lt {sz : UInt64} (m : T3Mem sz) {addr : UInt64}
    (h : addr.toNat < sz.toNat) : addr.toUSize.toNat = addr.toNat := by
  have h1 : addr.toNat < m.mem.size := m.hsz ▸ h
  have h2 : addr.toNat < USize.size := Nat.lt_trans h1 m.hfit
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt h2]

private theorem addr_mask40_eq {sz : UInt64} (m : T3Mem sz) {addr : UInt64}
    (h : addr.toNat < sz.toNat) : addr &&& 0xFFFFFFFFFF = addr := by
  have h1 : addr.toNat < m.mem.size := m.hsz ▸ h
  have h2 : addr.toNat < 2 ^ 40 := Nat.lt_trans h1 m.h40
  apply UInt64.toNat.inj
  change (addr.toBitVec &&& (0xFFFFFFFFFF : UInt64).toBitVec).toNat = addr.toNat
  rw [BitVec.toNat_and, UInt64.toNat_toBitVec,
    show ((0xFFFFFFFFFF : UInt64).toBitVec).toNat = 2 ^ 40 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]

private theorem sub_toNat_of_ge {sz : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (hge : ¬ (sz < OfNat.ofNat k)) :
    (sz - OfNat.ofNat k).toNat = sz.toNat - k := by
  have hk_nat : (OfNat.ofNat k : UInt64).toNat = k := by
    change (UInt64.ofNat k).toNat = k
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hle : OfNat.ofNat k ≤ sz := by
    rw [UInt64.le_iff_toNat_le]
    have hnot : ¬ (sz.toNat < (OfNat.ofNat k : UInt64).toNat) := fun hlt =>
      hge (UInt64.lt_iff_toNat_lt.mpr hlt)
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle, hk_nat]

/-- Checked 1-byte load over `T3Mem sz`. -/
@[inline] def t3Ld1 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim1 sz) : UInt64 :=
  have hlt : addr.toNat < m.mem.size := m.hsz ▸ UInt64.lt_iff_toNat_lt.mp h
  have ho : addr.toUSize.toNat < m.mem.size := by
    rw [toUSize_toNat_of_lt m (UInt64.lt_iff_toNat_lt.mp h)]; exact hlt
  ld1 m.mem addr.toUSize ho

/-- Checked 2-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld2 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim2 sz) : UInt64 :=
  have hlt : addr.toNat + 1 < m.mem.size := by
    dsimp only [lim2] at h
    by_cases h0 : sz < 1
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 1) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 1 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld2 m.mem addr.toUSize ho m.hfit

/-- Checked 4-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld4 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim4 sz) : UInt64 :=
  have hlt : addr.toNat + 3 < m.mem.size := by
    dsimp only [lim4] at h
    by_cases h0 : sz < 3
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 3) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 3 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld4 m.mem addr.toUSize ho m.hfit

/-- Checked 8-byte little-endian load over `T3Mem sz`. -/
@[inline] def t3Ld8 {sz : UInt64} (m : T3Mem sz) (addr : UInt64) (h : addr < lim8 sz) : UInt64 :=
  have hlt : addr.toNat + 7 < m.mem.size := by
    dsimp only [lim8] at h
    by_cases h0 : sz < 7
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 7) (by decide) h0] at hs
      rw [m.hsz]; omega
  have ho : addr.toUSize.toNat + 7 < m.mem.size := by
    rw [toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  ld8 m.mem addr.toUSize ho m.hfit

/-- Checked 1-byte store over `T3Mem sz`. -/
@[inline] def t3St1 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim1 sz) : T3Mem sz :=
  have hlt : addr.toNat < m.mem.size := m.hsz ▸ UInt64.lt_iff_toNat_lt.mp h
  have ho : addr.toUSize.toNat < m.mem.size := by
    rw [toUSize_toNat_of_lt m (UInt64.lt_iff_toNat_lt.mp h)]; exact hlt
  let mem' := st1 m.mem addr.toUSize v ho
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st1, ByteArray.size]
    exact Array.size_uset ho
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit, hsz' ▸ m.h40⟩

/-- Checked 2-byte little-endian store over `T3Mem sz` with 40-bit masked offset. -/
@[inline] def t3St2 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim2 sz) : T3Mem sz :=
  have hlt : addr.toNat + 1 < m.mem.size := by
    dsimp only [lim2] at h
    by_cases h0 : sz < 1
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 1) (by decide) h0] at hs
      rw [m.hsz]; omega
  let addr40 := addr &&& 0xFFFFFFFFFF
  have hmask : addr40 = addr := by exact addr_mask40_eq m (m.hsz ▸ by omega)
  have ho : addr40.toUSize.toNat + 1 < m.mem.size := by
    rw [hmask, toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st2 m.mem addr40.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st2]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit, hsz' ▸ m.h40⟩

/-- Checked 4-byte little-endian store over `T3Mem sz` with 40-bit masked offset so LLVM BasicAA
collapses the 4 byte-store exclusivity checks into a single check. -/
@[inline] def t3St4 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim4 sz) : T3Mem sz :=
  have hlt : addr.toNat + 3 < m.mem.size := by
    dsimp only [lim4] at h
    by_cases h0 : sz < 3
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 3) (by decide) h0] at hs
      rw [m.hsz]; omega
  let addr40 := addr &&& 0xFFFFFFFFFF
  have hmask : addr40 = addr := by exact addr_mask40_eq m (m.hsz ▸ by omega)
  have ho : addr40.toUSize.toNat + 3 < m.mem.size := by
    rw [hmask, toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st4 m.mem addr40.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st4]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit, hsz' ▸ m.h40⟩

/-- Checked 8-byte little-endian store over `T3Mem sz` with 40-bit masked offset so LLVM BasicAA
collapses the 8 byte-store exclusivity checks into a single check. -/
@[inline] def t3St8 {sz : UInt64} (m : T3Mem sz) (addr v : UInt64)
    (h : addr < lim8 sz) : T3Mem sz :=
  have hlt : addr.toNat + 7 < m.mem.size := by
    dsimp only [lim8] at h
    by_cases h0 : sz < 7
    · simp only [h0, ↓reduceIte] at h
      exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
    · simp only [h0, ↓reduceIte] at h
      have hs := UInt64.lt_iff_toNat_lt.mp h
      rw [sub_toNat_of_ge (k := 7) (by decide) h0] at hs
      rw [m.hsz]; omega
  let addr40 := addr &&& 0xFFFFFFFFFF
  have hmask : addr40 = addr := by exact addr_mask40_eq m (m.hsz ▸ by omega)
  have ho : addr40.toUSize.toNat + 7 < m.mem.size := by
    rw [hmask, toUSize_toNat_of_lt m (m.hsz ▸ by omega)]; exact hlt
  let mem' := st8 m.mem addr40.toUSize v ho m.hfit
  have hsz' : mem'.size = m.mem.size := by
    dsimp only [mem', st8]
    simp only [ByteArray.size, ByteArray.uset, Array.size_uset]
  ⟨mem', hsz'.trans m.hsz, hsz' ▸ m.hfit, hsz' ▸ m.h40⟩

/-! ## 2. Fuel-Free Block-Dispatch Loop Wrapper (`T3Safe`, `runSafeLoop`) -/

/-- Cold continuation state yielded only if `2^64 - 1` inner `UInt64` loop steps exhaust. -/
structure T3YieldState (sz : UInt64) where
  blk : UInt32
  regs : List UInt64
  mem : T3Mem sz

/-- Result of one bounded `UInt64`-fuel inner Tier-3 loop execution. -/
inductive T3LoopOut (sz : UInt64) (S : Type) where
  | done (res : List UInt64) (mem : T3Mem sz)
  | trap
  | yield (next : S)
  | call (fn : String) (args : List UInt64) (mem : T3Mem sz)
      (resume : List UInt64 → T3Mem sz → S)

/-- Final result of a fuel-free Tier-3 function execution. -/
inductive T3Out (sz : UInt64) where
  | ok (res : List UInt64) (mem : T3Mem sz)
  | trap

/-- One `2^64 - 1`-step chunk transition in the outer fuel-free loop. -/
def T3ChunkStep {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s' s : S) : Prop :=
  go 0xFFFFFFFFFFFFFFFF s = .yield s'

/-- Accessibility-based halting witness (`SafeHalts`) for a call-free Tier-3 function. -/
def T3Safe {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s : S) : Prop :=
  Acc (T3ChunkStep go) s

/-- Fuel-free outer loop wrapper driven by `T3Safe` (`Acc`), executing `go` in unboxed
`2^64 - 1`-step chunks with zero runtime fuel overhead inside the hot loop. -/
def runSafeLoop {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S) (s : S) (h : T3Safe go s) : T3Out sz :=
  h.rec (motive := fun _ _ => T3Out sz) fun s _ ih =>
    match hgo : go 0xFFFFFFFFFFFFFFFF s with
    | .done res mem => .ok res mem
    | .trap => .trap
    | .yield s' => ih s' hgo
    | .call _ _ _ _ => .trap

/-- Reflexive-transitive reachability along backward step relation `R next cur`. -/
inductive T3Reach {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl {s : α} : T3Reach R s s
  | head {s t u : α} : R t s → T3Reach R t u → T3Reach R s u

/-- One outer transition step for a call-escaping Tier-3 function: either a `2^64 - 1`-step
`.yield` or a `.call` escape resolved under `(CallPre, CallPost)`. -/
def T3CallStep {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S)
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (s' s : S) : Prop :=
  go 0xFFFFFFFFFFFFFFFF s = .yield s' ∨
  ∃ fn args mem resume resU mem1,
    go 0xFFFFFFFFFFFFFFFF s = .call fn args mem resume ∧
    CallPre fn args mem ∧
    CallPost fn args mem resU mem1 ∧
    s' = resume resU mem1

/-- Fuel-free termination & call-precondition witness for a call-escaping Tier-3 function. -/
structure T3CallSafe {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S)
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (s : S) : Prop where
  acc : Acc (T3CallStep go CallPre CallPost) s
  pre : ∀ t, T3Reach (T3CallStep go CallPre CallPost) s t →
    ∀ fn args mem resume, go 0xFFFFFFFFFFFFFFFF t = .call fn args mem resume → CallPre fn args mem

theorem t3CallSafe_yield {sz : UInt64} {S : Type}
    {go : UInt64 → S → T3LoopOut sz S}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {s s' : S} (h : T3CallSafe go CallPre CallPost s)
    (hgo : go 0xFFFFFFFFFFFFFFFF s = .yield s') :
    T3CallSafe go CallPre CallPost s' :=
  ⟨h.acc.inv (Or.inl hgo), fun t ht => h.pre t (.head (Or.inl hgo) ht)⟩

theorem t3CallSafe_call_pre {sz : UInt64} {S : Type}
    {go : UInt64 → S → T3LoopOut sz S}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {s : S} {fn : String} {args : List UInt64} {mem : T3Mem sz}
    {resume : List UInt64 → T3Mem sz → S}
    (h : T3CallSafe go CallPre CallPost s)
    (hgo : go 0xFFFFFFFFFFFFFFFF s = .call fn args mem resume) :
    CallPre fn args mem :=
  h.pre s .refl fn args mem resume hgo

theorem t3CallSafe_call_next {sz : UInt64} {S : Type}
    {go : UInt64 → S → T3LoopOut sz S}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {s : S} {fn : String} {args : List UInt64} {mem : T3Mem sz}
    {resume : List UInt64 → T3Mem sz → S} {resU : List UInt64} {mem1 : T3Mem sz}
    (h : T3CallSafe go CallPre CallPost s)
    (hgo : go 0xFFFFFFFFFFFFFFFF s = .call fn args mem resume)
    (hp : CallPre fn args mem) (hpost : CallPost fn args mem resU mem1) :
    T3CallSafe go CallPre CallPost (resume resU mem1) :=
  let hstep : T3CallStep go CallPre CallPost (resume resU mem1) s :=
    Or.inr ⟨fn, args, mem, resume, resU, mem1, hgo, hp, hpost, rfl⟩
  ⟨h.acc.inv hstep, fun t ht => h.pre t (.head hstep ht)⟩

/-- Fuel-free outer loop helper indexed directly by `Acc` for clean unfolding in proofs. -/
def runSafeCallLoopAcc {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S)
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem),
      match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1
      | .trap => False)
    (s : S) (hacc : Acc (T3CallStep go CallPre CallPost) s)
    (hpre : ∀ t, T3Reach (T3CallStep go CallPre CallPost) s t →
      ∀ fn args mem resume, go 0xFFFFFFFFFFFFFFFF t = .call fn args mem resume →
        CallPre fn args mem) : T3Out sz :=
  (Acc.rec (r := T3CallStep go CallPre CallPost)
    (motive := fun t _ =>
      (∀ u, T3Reach (T3CallStep go CallPre CallPost) t u →
        ∀ fn args mem resume, go 0xFFFFFFFFFFFFFFFF u = .call fn args mem resume →
          CallPre fn args mem) → T3Out sz)
    (fun t _ ih hpre =>
      match hgo : go 0xFFFFFFFFFFFFFFFF t with
      | .done res mem => .ok res mem
      | .trap => .trap
      | .yield s' =>
        have hstep : T3CallStep go CallPre CallPost s' t := Or.inl hgo
        ih s' hstep (fun u hu => hpre u (.head hstep hu))
      | .call fn args mem resume =>
        have hp : CallPre fn args mem := hpre t .refl fn args mem resume hgo
        match hres : onCall fn args mem hp with
        | .ok resU mem1 =>
          have hpost : CallPost fn args mem resU mem1 := by
            have hc := hCall fn args mem hp; rw [hres] at hc; exact hc
          have hstep : T3CallStep go CallPre CallPost (resume resU mem1) t :=
            Or.inr ⟨fn, args, mem, resume, resU, mem1, hgo, hp, hpost, rfl⟩
          ih (resume resU mem1) hstep (fun u hu => hpre u (.head hstep hu))
        | .trap => .trap)
    hacc) hpre

/-- Fuel-free outer loop supporting both `2^64 - 1`-step `.yield` chunks and `.call` escapes
dispatched to a verified `onCall` handler. -/
def runSafeCallLoop {sz : UInt64} {S : Type}
    (go : UInt64 → S → T3LoopOut sz S)
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem),
      match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1
      | .trap => False)
    (s : S) (h : T3CallSafe go CallPre CallPost s) : T3Out sz :=
  runSafeCallLoopAcc go CallPre CallPost onCall hCall s h.acc h.pre

/-- Fast-path wrapper for a call-escaping Tier-3 entry after `go 0xFFFFFFFFFFFFFFFF s0`. -/
@[inline] def runCallEntry {sz : UInt64} {S : Type}
    (step : UInt64 → S → T3LoopOut sz S)
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem),
      match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1
      | .trap => False)
    (s0 : S) (out : T3LoopOut sz S) (hout : out = step 0xFFFFFFFFFFFFFFFF s0)
    (hSafe : T3CallSafe step CallPre CallPost s0) : T3Out sz :=
  match hout2 : out with
  | .done resU memOut => .ok resU memOut
  | .trap => .trap
  | .yield s' =>
    runSafeCallLoop step CallPre CallPost onCall hCall s'
      (t3CallSafe_yield hSafe hout.symm)
  | .call fn args mem resume =>
    let hp := t3CallSafe_call_pre hSafe hout.symm
    match hres : onCall fn args mem hp with
    | .ok resU mem1 =>
      let hpost : CallPost fn args mem resU mem1 := by
        have hc := hCall fn args mem hp; rw [hres] at hc; exact hc
      runSafeCallLoop step CallPre CallPost onCall hCall (resume resU mem1)
        (t3CallSafe_call_next hSafe hout.symm hp hpost)
    | .trap => .trap

/-- Strict `UInt64` fuel well-founded relation for `Acc.rec`-based Tier-3 loops. -/
public def t3FuelRel (a b : UInt64) : Prop := a.toNat < b.toNat

/-- Accessibility witness for `t3FuelRel` (in `Prop`, zero runtime cost). -/
public theorem t3FuelAcc (_fuel : UInt64) : Acc t3FuelRel _fuel :=
  (InvImage.wf UInt64.toNat Nat.lt_wfRel.wf).apply _fuel

/-- Unfolding equation for `Acc.rec` over `t3FuelAcc`, bypassing WF `PSigma` packing. -/
public theorem accRec_t3Fuel_eq.{u} {α : Sort u}
    (step : (f : UInt64) → (∀ y, t3FuelRel y f → Acc t3FuelRel y) →
      ((y : UInt64) → t3FuelRel y f → α) → α)
    (fuel : UInt64) :
    @Acc.rec UInt64 t3FuelRel (fun _ _ => α) step fuel (t3FuelAcc fuel) =
    step fuel (fun y _ => t3FuelAcc y) (fun y _ =>
      @Acc.rec UInt64 t3FuelRel (fun _ _ => α) step y (t3FuelAcc y)) := by
  have hsub : t3FuelAcc fuel = Acc.intro fuel (fun y _ => t3FuelAcc y) :=
    Subsingleton.elim _ _
  exact congrArg (fun h =>
    @Acc.rec UInt64 t3FuelRel (fun _ _ => α) step fuel h) hsub

/-- Fast `if`-false step for Tier-3 block dispatch elimination. -/
public theorem t3_ite_false.{u} {α : Sort u} {c : Bool} (hc : c = false) (a b : α) :
    (if c = true then a else b) = b := by subst hc; exact ite_eq_right Bool.false_ne_true

/-- Fast `if`-true step for Tier-3 block dispatch elimination. -/
public theorem t3_ite_true.{u} {α : Sort u} {c : Bool} (hc : c = true) (a b : α) :
    (if c = true then a else b) = a := by subst hc; exact ite_eq_left rfl

/-- Direct substitution helper avoiding `congrArg` + `Eq.mpr` unification overhead. -/
public theorem t3_subst_out {α : Type} (P : α → Prop) {a b : α} (h : a = b) (hb : P b) : P a :=
  h ▸ hb

/-- `UInt32` boolean equality true from `toNat` equality and `< 2^32`. -/
public theorem u32_beq_true_of_toNat_eq {b : UInt32} {k : Nat} (hlt : k < 2 ^ 32)
    (h : b.toNat = k) : (b == UInt32.ofNat k) = true := by
  have heq : b = UInt32.ofNat k := UInt32.toNat_inj.mp (by
    rw [h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt])
  subst heq; simp

/-- `UInt32` boolean equality false from `toNat` disequality and `< 2^32`. -/
public theorem u32_beq_false_of_toNat_ne {b : UInt32} {k : Nat} (hlt : k < 2 ^ 32)
    (h : b.toNat ≠ k) : (b == UInt32.ofNat k) = false := by
  refine Bool.eq_false_iff.mpr fun hbeq => h ?_
  have heq : b = UInt32.ofNat k := beq_iff_eq.mp hbeq
  rw [heq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- `UInt32` boolean equality false from `k + 1 ≤ b.toNat` and `k < 2^32`. -/
public theorem u32_beq_false_of_succ_le (b : UInt32) (k : Nat) (hlt : k < 2 ^ 32)
    (hle : k + 1 ≤ b.toNat) : (b == UInt32.ofNat k) = false :=
  u32_beq_false_of_toNat_ne hlt (Nat.ne_of_gt hle)

/-- Direct single-branch soundness wrapper keeping `hPre` outside `blkNat = k` binding. -/
public theorem t3_ite_branch_sound {α : Type} (P : α → Prop) {goCall a b : α}
    {c : Bool} {blkNat k : Nat}
    (hPre : k ≤ blkNat → goCall = (if c = true then a else b))
    (hc : blkNat = k → c = true)
    (ha : blkNat = k → P a) :
    blkNat = k → P goCall := fun hk =>
  ((hPre (Nat.le_of_eq hk.symm)).trans (t3_ite_true (hc hk) a b)) ▸ ha hk

/-- Direct skip step for dispatch peeling without lambda re-abstraction overhead. -/
public theorem t3_ite_skip {α : Type} {goCall a b : α} {c : Bool} {blkNat k : Nat}
    (hPre : k ≤ blkNat → goCall = (if c = true then a else b))
    (hc : k + 1 ≤ blkNat → c = false) :
    k + 1 ≤ blkNat → goCall = b := fun hle =>
  (hPre (Nat.le_of_succ_le hle)).trans (t3_ite_false (hc hle) a b)

end LeanQbe.T.FastInterp.Tier3
