/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.FuseLive

/-!
# Union-Find & Pointer-Chase Pure-Lean Kernels (`LeanQbe.T.FastInterp.IndirectScanKernelPath`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
general pointer-chase and union-find path compression kernels plus shared address,
bounds, and orbit-disjointness helpers for `IndirectScanKernel` (`subop = 6`):
- **`u32Chase`**: `while ((p = parent[x]) != x) x = p` (bounded fuel, read-only).
- **`u32PathCompress` / `u32PathCompress2`**: union-find 32-bit path compression
  (two-pass orbit-disjoint guard + 1-step fast path, linear in-place `st4`).
-/

namespace LeanQbe.T.FastInterp
set_option autoImplicit false
@[expose] public section

/-! ## 1. Shared Address, Bounds & Slot Primitives -/

/-- `O(1)` single-byte bounds check `addr < sz`. -/
@[inline] def indAddr1Ok (sz addr : UInt64) : Bool := addr < sz

/-- `O(1)` 4-byte bounds check `[addr, addr + 4) ⊆ [0, sz)`. -/
@[inline] def indAddr4Ok (sz addr : UInt64) : Bool := addr ≤ sz && 4 ≤ sz - addr

/-- Single `u32` element byte address `base + (idx <<< 2)`. -/
@[inline] def indU32Addr (base idx : UInt64) : UInt64 := base + (idx <<< 2)

/-- Extract the other operand of a commutative op when exactly one equals `key`. -/
@[inline] def indCommArg? (a b key : Slot) : Option Slot :=
  if a == key && b != key then some b
  else if b == key && a != key then some a
  else none

/-- Check that slot `s` is distinct from every slot in `xs`. -/
@[inline] def indSlotNotIn (s : Slot) (xs : List Slot) : Bool :=
  xs.all (· != s)

/-- Check pairwise distinctness of a slot list. -/
def indSlotsAllDistinct : List Slot → Bool
  | [] => true
  | s :: rest => indSlotNotIn s rest && indSlotsAllDistinct rest

/-- Helper: write slot `s` in `hi` preserving `out.size = sz`. -/
@[inline] def indSetSz (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s : Slot) (v : UInt64) (hs : s.toNat * 8 + 7 < sz) :
    { out : ByteArray // out.size = sz } :=
  let hs' : Frame.SlotOk hi s := by unfold Frame.SlotOk; rw [hsz]; exact hs
  let hhi : hi.size < USize.size := hsz ▸ hlim
  ⟨Frame.set hi s v hs' hhi, (Frame.set_size hi s v hs' hhi).trans hsz⟩

/-- Default bounded step fuel for pointer-chase and path-compression loops. -/
def indChaseFuel : UInt32 := 1024

/-- `n`-fold function iteration (`M1`-clean without Mathlib `^[n]` notation). -/
def indIter (f : UInt64 → UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => indIter f n (f x)

end

public theorem indAddr1Ok_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : indAddr1Ok memSize.toUInt64 addr = true) :
    addr.toUSize.toNat < memSize := by
  unfold indAddr1Ok at hok; simp only [decide_eq_true_eq] at hok
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)
  have hlt : addr.toNat < memSize := hszNat ▸ UInt64.lt_iff_toNat_lt.mp hok
  have hltUsz : addr.toNat < USize.size := Nat.lt_trans hlt hsz
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]; exact hlt

public theorem indAddr4Ok_lt {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : indAddr4Ok memSize.toUInt64 addr = true) :
    addr.toUSize.toNat + 3 < memSize := by
  unfold indAddr4Ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)
  have hle : addr.toNat ≤ memSize := hszNat ▸ UInt64.le_iff_toNat_le.mp hok.1
  have h4 : 4 ≤ memSize - addr.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hok.2
    rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat] at h
    exact h
  have h4add : addr.toNat + 4 ≤ memSize := by
    have h := Nat.add_le_add_left h4 addr.toNat
    rwa [Nat.add_sub_cancel' hle] at h
  have hltUsz : addr.toNat < USize.size := Nat.lt_of_le_of_lt hle hsz
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
  exact h4add

public theorem execInd_fallback_ite {α : Type} {P : Prop} [Decidable P]
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut α}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : ∀ hp, t hp = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  by_cases hp : P <;> simp only [hp, ↓reduceDIte] at h
  · exact ht hp h
  · cases h; exact ⟨rfl, rfl⟩

public theorem ind_u64_add1_toNat {i lim : UInt64} (hlt : i < lim) :
    (i + 1).toNat = i.toNat + 1 := by
  have h1 : i.toNat < lim.toNat := hlt
  have h2 := lim.toNat_lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 h2)

public theorem ind_memSize_toUInt64_toNat {memSize : Nat} (hsz : memSize < USize.size) :
    memSize.toUInt64.toNat = memSize := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)

private theorem nat_add_le_of_lt_mod_eq {a b d : Nat} (hlt : a < b) (hmod : a % d = b % d) :
    a + d ≤ b := by
  have hq : a / d < b / d := by
    cases Nat.lt_or_ge (a / d) (b / d) with
    | inl h => exact h
    | inr h =>
      have hab : b ≤ a := by
        rw [← Nat.div_add_mod b d, ← Nat.div_add_mod a d, hmod]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left d h) _
      exact absurd hlt (Nat.not_lt.mpr hab)
  have h1 : d * (a / d + 1) ≤ d * (b / d) := Nat.mul_le_mul_left d hq
  rw [Nat.mul_add, Nat.mul_one] at h1
  have h2 := Nat.add_le_add_right h1 (a % d)
  rw [Nat.add_right_comm, Nat.div_add_mod, hmod, Nat.div_add_mod] at h2
  exact h2

private theorem nat_disj_of_mod_eq {a b d : Nat} (hne : a ≠ b) (hmod : a % d = b % d) :
    a + d ≤ b ∨ b + d ≤ a :=
  match Nat.lt_or_gt_of_ne hne with
  | .inl h => .inl (nat_add_le_of_lt_mod_eq h hmod)
  | .inr h => .inr (nat_add_le_of_lt_mod_eq h hmod.symm)

private theorem nat_sub_eq_sub_succ_add_one {a b : Nat} (h : a + 1 ≤ b) :
    b - a = b - (a + 1) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

private theorem nat_succ_lt_of_lt_sub_one {j rem : Nat} (h : j < rem - 1) : j + 1 < rem := by
  have h1 : 1 ≤ rem := by
    cases rem with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.sub_add_cancel h1 ▸ Nat.add_lt_add_right h 1

private theorem indIter_succ' (f : UInt64 → UInt64) (n : Nat) (x : UInt64) :
    indIter f (n + 1) x = f (indIter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem indIter_add (f : UInt64 → UInt64) (m n : Nat) (x : UInt64) :
    indIter f (m + n) x = indIter f m (indIter f n x) := by
  induction m generalizing x with
  | zero => simp [indIter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n, indIter_succ', ih, indIter_succ']

private theorem ind_u32Addr_mod4_eq (base a b : UInt64) :
    (indU32Addr base a).toNat % 4 = (indU32Addr base b).toNat % 4 := by
  have h4 : 2 ^ 64 = 4 * 2 ^ 62 := by decide
  have hsh : ∀ x : UInt64, (x <<< 2).toNat % 4 = 0 := fun x => by
    rw [UInt64.toNat_shiftLeft]
    change (x.toNat <<< (2 % 64)) % 2 ^ 64 % 4 = 0
    rw [Nat.shiftLeft_eq, show 2 % 64 = 2 from rfl, h4, Nat.mod_mul_right_mod,
      show 2 ^ 2 = 4 from rfl, Nat.mul_mod_left]
  unfold indU32Addr
  have hmod : ∀ x : UInt64, (base + (x <<< 2)).toNat % 4 = base.toNat % 4 := fun x => by
    rw [UInt64.toNat_add, h4, Nat.mod_mul_right_mod, Nat.add_mod, hsh x,
      Nat.add_zero, Nat.mod_mod]
  rw [hmod a, hmod b]

private theorem indAddr4Ok_toUSize_toNat {memSize : Nat} {addr : UInt64}
    (hsz : memSize < USize.size) (hok : indAddr4Ok memSize.toUInt64 addr = true) :
    addr.toUSize.toNat = addr.toNat := by
  have hszN := ind_memSize_toUInt64_toNat hsz
  unfold indAddr4Ok at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hle : addr.toNat ≤ memSize := hszN ▸ UInt64.le_iff_toNat_le.mp hok.1
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hsz)]

private theorem ind_u32Addr_disj {memSize : Nat} {base a b : UInt64}
    (hsz : memSize < USize.size)
    (ha : indAddr4Ok memSize.toUInt64 (indU32Addr base a) = true)
    (hb : indAddr4Ok memSize.toUInt64 (indU32Addr base b) = true)
    (hne : indU32Addr base a ≠ indU32Addr base b) :
    (indU32Addr base a).toUSize.toNat + 4 ≤ (indU32Addr base b).toUSize.toNat ∨
    (indU32Addr base b).toUSize.toNat + 4 ≤ (indU32Addr base a).toUSize.toNat := by
  have haN := indAddr4Ok_toUSize_toNat hsz ha
  have hbN := indAddr4Ok_toUSize_toNat hsz hb
  have hneN : (indU32Addr base a).toNat ≠ (indU32Addr base b).toNat :=
    fun h => hne (UInt64.toNat.inj h)
  rw [haN, hbN]
  exact nat_disj_of_mod_eq hneN (ind_u32Addr_mod4_eq base a b)

private theorem ld4_st4_disj {mem : ByteArray} {a w : USize} {v : UInt64}
    (ha : a.toNat + 3 < mem.size) (hw : w.toNat + 3 < mem.size) (hsz : mem.size < USize.size)
    (hdisj : w.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ w.toNat)
    (ha' : a.toNat + 3 < (st4 mem w v hw hsz).size)
    (hsz' : (st4 mem w v hw hsz).size < USize.size) :
    ld4 (st4 mem w v hw hsz) a ha' hsz' = ld4 mem a ha hsz := by
  unfold ld4 st4
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have hw4 : w.toNat + 4 ≤ mem.size := hw
  have hbyte : ∀ k (hk : k < 4)
      (h' : a.toNat + k < (mem.usetUInt32LE w v.toUInt32 hw4).size),
      (mem.usetUInt32LE w v.toUInt32 hw4)[a.toNat + k]'h' =
      mem[a.toNat + k]'(Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_of_lt_succ hk) a.toNat) ha) := by
    intro k hk h'
    rw [ByteArray.getElem_usetUInt32LE]
    split
    · rename_i hmem
      cases hdisj with
      | inl hd => exact absurd hmem.2 (Nat.not_lt.mpr (Nat.le_trans hd (Nat.le_add_right _ _)))
      | inr hd =>
        exact absurd hmem.1 (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hd))
    · rfl
  have h0 : ∀ (h' : a.toNat < (mem.usetUInt32LE w v.toUInt32 hw4).size),
      (mem.usetUInt32LE w v.toUInt32 hw4)[a.toNat]'h' =
      mem[a.toNat]'(Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) ha) := by
    intro h'
    rw [ByteArray.getElem_usetUInt32LE]
    split
    · rename_i hmem
      cases hdisj with
      | inl hd => exact absurd hmem.2 (Nat.not_lt.mpr hd)
      | inr hd =>
        exact absurd hmem.1
          (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 4) _) hd))
    · rfl
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]

/-! ## 2. Pointer-Chase & Union-Find Descriptors -/

@[expose] public section

/-- `u32` union-find root chase: `while ((p = parent[x]) != x) x = p`. -/
structure IndU32ChaseDesc where
  sBase : Slot
  sX : Slot
  sP : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- `u32` union-find path compression (form 1):
`do { parent[x] = root; next = parent[p]; if (next == root) break; x = p; p = next; }`. -/
structure IndU32PathCompressDesc where
  sBase : Slot
  sRoot : Slot
  sX : Slot
  sP : Slot
  sNext : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- `u32` union-find path compression (form 2):
`while ((next = parent[x]) != root) { parent[x] = root; x = next; }`. -/
structure IndU32PathCompress2Desc where
  sBase : Slot
  sRoot : Slot
  sX : Slot
  sAddr : Slot
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-! ## 3. `u32Chase` Executor -/

/-- Bounded zero-allocation root chase returning root `< 2^32`, or `0xffffffffffffffff` on OOB /
fuel exhaustion. -/
def indU32ChaseLoop (base sz : UInt64) (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (x : UInt64) (fuel : UInt32) : UInt64 :=
  let a4 := indU32Addr base x
  if h4 : indAddr4Ok sz a4 then
    let p := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    if p == x then p
    else if h0 : fuel == 0 then 0xffffffffffffffff
    else indU32ChaseLoop base sz mem hsz hszEq p (fuel - 1)
  else 0xffffffffffffffff
termination_by fuel.toNat
decreasing_by
  have hne : fuel ≠ 0 := fun h => h0 (by simp [h])
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt32.toNat.inj hz)
  have hle : (1 : UInt32) ≤ fuel := UInt32.le_iff_toNat_le.mpr hpos
  rw [UInt32.toNat_sub_of_le _ _ hle]
  exact Nat.sub_lt hpos Nat.one_pos

/-- Execute `IndU32ChaseDesc` on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32ChaseHi (d : @& IndU32ChaseDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsBase : d.sBase.toNat * 8 + 7 < sz then
      if hsX : d.sX.toNat * 8 + 7 < sz then
        if hsP : d.sP.toNat * 8 + 7 < sz then
          let base := Frame.get hi d.sBase hsBase hhi
          let x0 := Frame.get hi d.sX hsX hhi
          let root := indU32ChaseLoop base mem.size.toUInt64 mem hsz rfl x0 indChaseFuel
          if root != 0xffffffffffffffff then
            let r1 := indSetSz sz hhi hi rfl d.sX root hsX
            let r2 := indSetSz sz hhi r1.1 r1.2 d.sP root hsP
            .ok d.exitOff r2.1 mem
          else .fallback hi mem
        else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem

/-! ## 4. `u32PathCompress` (Form 1) Executor -/

/-- Pass 1 for `u32PathCompress`: verify all `aP_j` in bounds and `≠ aX0` until
`ld4 mem aP == root`.
Returns `k ≥ 1` on success, `0` on OOB / alias / fuel exhaustion. -/
def indU32PathCompCheck (base root aX0 sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (p : UInt64) (acc fuel : UInt32) : UInt32 :=
  let aP := indU32Addr base p
  if h4 : indAddr4Ok sz aP then
    if aP == aX0 then 0
    else
      let nxt := ld4 mem aP.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
      if nxt == root then acc
      else if h0 : fuel == 0 then 0
      else indU32PathCompCheck base root aX0 sz mem hsz hszEq nxt (acc + 1) (fuel - 1)
  else 0
termination_by fuel.toNat
decreasing_by
  have hne : fuel ≠ 0 := fun h => h0 (by simp [h])
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt32.toNat.inj hz)
  have hle : (1 : UInt32) ≤ fuel := UInt32.le_iff_toNat_le.mpr hpos
  rw [UInt32.toNat_sub_of_le _ _ hle]
  exact Nat.sub_lt hpos Nat.one_pos

/-- Single `u32` orbit step on unmodified `mem0`. -/
def indU32OrbitStep (base : UInt64) (mem0 : ByteArray) (hsz0 : mem0.size < USize.size)
    (q : UInt64) : UInt64 :=
  let a := indU32Addr base q
  if h4 : indAddr4Ok mem0.size.toUInt64 a then
    ld4 mem0 a.toUSize (indAddr4Ok_lt hsz0 h4) hsz0
  else 0

/-- Orbit trace predicate from `p` for `steps` steps on unmodified `mem0`, ending at `root`
without hitting `aX0`. -/
def indU32PathCompOrbitOk (base root aX0 : UInt64) (mem0 : ByteArray)
    (hsz0 : mem0.size < USize.size) (p : UInt64) (steps : Nat) : Prop :=
  let f := indU32OrbitStep base mem0 hsz0
  0 < steps ∧
  (∀ j < steps,
    let q := indIter f j p
    indAddr4Ok mem0.size.toUInt64 (indU32Addr base q) = true ∧
    indU32Addr base q ≠ aX0) ∧
  (∀ j < steps - 1, f (indIter f j p) ≠ root) ∧
  f (indIter f (steps - 1) p) = root

end

public theorem indU32PathCompCheck_orbit {base root aX0 sz : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {hszEq : sz = mem0.size.toUInt64}
    {p : UInt64} {acc fuel res : UInt32}
    (hacc : acc.toNat + fuel.toNat < 2 ^ 32) (haccPos : 0 < acc.toNat)
    (hchk : indU32PathCompCheck base root aX0 sz mem0 hsz0 hszEq p acc fuel = res)
    (hres : res ≠ 0) :
    acc.toNat ≤ res.toNat ∧
    indU32PathCompOrbitOk base root aX0 mem0 hsz0 p (res.toNat - acc.toNat + 1) := by
  unfold indU32PathCompCheck at hchk; dsimp only at hchk
  split at hchk
  · rename_i h4
    split at hchk
    · exact absurd hchk.symm hres
    · rename_i hneX0
      have hneX0' : indU32Addr base p ≠ aX0 := fun h => hneX0 (beq_iff_eq.mpr h)
      have h4' : indAddr4Ok mem0.size.toUInt64 (indU32Addr base p) = true := hszEq ▸ h4
      have hf0 : indU32OrbitStep base mem0 hsz0 p =
          ld4 mem0 (indU32Addr base p).toUSize (indAddr4Ok_lt hsz0 h4') hsz0 := by
        unfold indU32OrbitStep; simp only [h4', ↓reduceDIte]
      split at hchk
      · rename_i hroot
        have hroot' : ld4 mem0 (indU32Addr base p).toUSize (indAddr4Ok_lt hsz0 h4') hsz0 = root :=
          beq_iff_eq.mp hroot
        subst hchk
        refine ⟨Nat.le_refl _, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
        · intro j hj
          rw [Nat.sub_self] at hj
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hj0; exact ⟨h4', hneX0'⟩
        · intro j hj
          rw [Nat.sub_self, Nat.add_sub_cancel] at hj
          exact absurd hj (Nat.not_lt_zero j)
        · simp only [Nat.sub_self, indIter]; rw [hf0]; exact hroot'
      · rename_i hneRoot
        have hneRoot' : ld4 mem0 (indU32Addr base p).toUSize (indAddr4Ok_lt hsz0 h4') hsz0 ≠ root :=
          fun h => hneRoot (beq_iff_eq.mpr h)
        split at hchk
        · exact absurd hchk.symm hres
        · next hfuel0 =>
          have hne0 : fuel ≠ 0 := fun h => hfuel0 (by simp [h])
          have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne0 (UInt32.toNat.inj hz)
          have hle1 : (1 : UInt32) ≤ fuel := UInt32.le_iff_toNat_le.mpr hpos
          have hfm : (fuel - 1).toNat = fuel.toNat - 1 := by
            rw [UInt32.toNat_sub_of_le _ _ hle1]; rfl
          have hap : (acc + 1).toNat = acc.toNat + 1 := by
            rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hpos acc.toNat) hacc)
          have hacc' : (acc + 1).toNat + (fuel - 1).toNat < 2 ^ 32 := by
            rw [hap, hfm, Nat.add_assoc, Nat.add_sub_cancel' hpos]; exact hacc
          have haccPos' : 0 < (acc + 1).toNat := by
            rw [hap]; exact Nat.lt_trans haccPos (Nat.lt_succ_self _)
          have hrec := indU32PathCompCheck_orbit (hacc := hacc') (haccPos := haccPos') hchk hres
          rcases hrec with ⟨hleR, hposR, hallR, hneR, hendR⟩
          have hleS : acc.toNat + 1 ≤ res.toNat := hap ▸ hleR
          have hsub1 : res.toNat - acc.toNat = res.toNat - (acc + 1).toNat + 1 := by
            rw [hap]; exact nat_sub_eq_sub_succ_add_one hleS
          refine ⟨Nat.le_of_succ_le hleS, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
          · intro j hj
            cases j with
            | zero => exact ⟨h4', hneX0'⟩
            | succ j' =>
              have hj' : j' < res.toNat - (acc + 1).toNat + 1 :=
                Nat.lt_of_succ_lt_succ (hsub1 ▸ hj)
              simpa [indIter, hf0] using hallR j' hj'
          · intro j hj
            cases j with
            | zero => simpa [indIter, hf0] using hneRoot'
            | succ j' =>
              have hj' : j' < (res.toNat - (acc + 1).toNat + 1) - 1 := by
                rw [Nat.add_sub_cancel] at hj ⊢
                rw [hsub1] at hj; exact Nat.lt_of_succ_lt_succ hj
              simpa [indIter, hf0] using hneR j' hj'
          · have hsub : res.toNat - acc.toNat + 1 - 1 =
                (res.toNat - (acc + 1).toNat + 1 - 1) + 1 := by
              rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub1]
            rw [hsub]; simpa [indIter, hf0] using hendR
  · exact absurd hchk.symm hres
termination_by fuel.toNat
decreasing_by rw [hfm]; exact Nat.sub_lt hpos Nat.one_pos

private theorem indU32Orbit_step_of_addr_eq {base : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {a b : UInt64}
    (h : indU32Addr base a = indU32Addr base b) :
    indU32OrbitStep base mem0 hsz0 a = indU32OrbitStep base mem0 hsz0 b := by
  unfold indU32OrbitStep; simp only [h]

private theorem indU32Orbit_perMod {base : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {p : UInt64} {i d : Nat} (hd : 0 < d)
    (hper : ∀ m, indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (i + d + m) p) =
      indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (i + m) p)) :
    ∀ t, i ≤ t →
      indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) t p) =
      indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (i + (t - i) % d) p) := by
  intro t hit
  by_cases hlt : t - i < d
  · rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' hit]
  · have hge : d ≤ t - i := Nat.le_of_not_lt hlt
    have hid : i + d ≤ t := by
      have h := Nat.add_le_add_left hge i
      rwa [Nat.add_sub_cancel' hit] at h
    have hi_td : i ≤ t - d := Nat.le_sub_of_add_le hid
    have hstep := hper (t - i - d)
    have h1 : i + d + (t - i - d) = t := by
      rw [Nat.add_assoc, Nat.add_sub_cancel' hge, Nat.add_sub_cancel' hit]
    have h2 : i + (t - i - d) = t - d := by
      rw [Nat.sub_right_comm, Nat.add_sub_cancel' hi_td]
    rw [h1, h2] at hstep
    rw [hstep, indU32Orbit_perMod hd hper (t - d) hi_td]
    have hmod : (t - d - i) % d = (t - i) % d := by
      rw [← Nat.sub_right_comm, ← Nat.add_mod_right (t - i - d) d, Nat.sub_add_cancel hge]
    rw [hmod]
termination_by t => t
decreasing_by
  exact Nat.sub_lt (Nat.lt_of_lt_of_le hd (Nat.le_trans (Nat.le_add_left d i) hid)) hd

private theorem indU32Orbit_no_repeat_core {base root : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {p : UInt64} {steps : Nat}
    (hneR : ∀ j < steps - 1,
      indU32OrbitStep base mem0 hsz0 (indIter (indU32OrbitStep base mem0 hsz0) j p) ≠ root)
    (hendR : indU32OrbitStep base mem0 hsz0
      (indIter (indU32OrbitStep base mem0 hsz0) (steps - 1) p) = root)
    {i j : Nat} (hij : i < j) (hj : j < steps) :
    indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p) ≠
    indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) i p) := by
  intro heq
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hperAddr : ∀ m, indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (i + d + m) p) =
      indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (i + m) p) := by
    intro m
    induction m with
    | zero => simpa [d, Nat.add_sub_cancel' (Nat.le_of_lt hij)] using heq
    | succ m ih =>
      have h1 : indIter (indU32OrbitStep base mem0 hsz0) (i + d + (m + 1)) p =
          indU32OrbitStep base mem0 hsz0
            (indIter (indU32OrbitStep base mem0 hsz0) (i + d + m) p) := by
        rw [← Nat.add_assoc, indIter_succ']
      have h2 : indIter (indU32OrbitStep base mem0 hsz0) (i + (m + 1)) p =
          indU32OrbitStep base mem0 hsz0 (indIter (indU32OrbitStep base mem0 hsz0) (i + m) p) := by
        rw [← Nat.add_assoc, indIter_succ']
      rw [h1, h2, indU32Orbit_step_of_addr_eq ih]
  have haddrN := indU32Orbit_perMod hd hperAddr (steps - 1)
    (Nat.le_sub_of_add_le (Nat.lt_trans hij hj))
  let r := i + (steps - 1 - i) % d
  have hrLt : r < steps - 1 := by
    have h1 : r < i + d := Nat.add_lt_add_left (Nat.mod_lt _ hd) i
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.le_sub_of_add_le hj)
  exact hneR r hrLt ((indU32Orbit_step_of_addr_eq haddrN).symm.trans hendR)

@[expose] public section

/-- Pass-2 invariant for `u32PathCompress` linking live `mem` to unmodified `mem0`. -/
def indU32PathCompSafe (base root : UInt64) (x p : UInt64) (rem : Nat)
    (mem : ByteArray) : Prop :=
  ∃ (mem0 : ByteArray) (hsz0 : mem0.size < USize.size) (aX0 : UInt64),
    mem.size = mem0.size ∧
    indAddr4Ok mem0.size.toUInt64 (indU32Addr base x) = true ∧
    indU32PathCompOrbitOk base root aX0 mem0 hsz0 p rem ∧
    (∀ j < rem, indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p) ≠
      indU32Addr base x) ∧
    (∀ j < rem,
      ∀ (h4 : (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p)).toUSize.toNat + 3 <
          mem.size)
        (hsz : mem.size < USize.size)
        (h40 : (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p)).toUSize.toNat + 3 <
          mem0.size),
        ld4 mem (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p)).toUSize h4 hsz =
        ld4 mem0 (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j p)).toUSize h40 hsz0)

end

public theorem indU32PathCompSafe_init {base root x0 p0 : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {steps : Nat}
    (hx0 : indAddr4Ok mem0.size.toUInt64 (indU32Addr base x0) = true)
    (horb : indU32PathCompOrbitOk base root (indU32Addr base x0) mem0 hsz0 p0 steps) :
    indU32PathCompSafe base root x0 p0 steps mem0 :=
  ⟨mem0, hsz0, indU32Addr base x0, rfl, hx0, horb,
    fun j hj => (horb.2.1 j hj).2, fun _ _ _ _ _ => rfl⟩

public theorem indU32PathCompSafe_head {base root x p : UInt64} {rem : Nat} {mem : ByteArray}
    (hsafe : indU32PathCompSafe base root x p rem mem) :
    indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true ∧
    indAddr4Ok mem.size.toUInt64 (indU32Addr base p) = true := by
  rcases hsafe with ⟨mem0, hsz0, aX0, hszEq, hxOk, horb, _, _⟩
  rw [hszEq]; exact ⟨hxOk, (horb.2.1 0 horb.1).1⟩

public theorem indU32PathCompSafe_step {base root x p : UInt64} {rem : Nat} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hrem : 1 < rem)
    (hsafe : indU32PathCompSafe base root x p rem mem)
    (hxOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true)
    (hpOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base p) = true) :
    let mem1 := st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz
    let hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    let nxt := ld4 mem1 (indU32Addr base p).toUSize (indAddr4Ok_lt (hsz1 ▸ hsz) (hsz1 ▸ hpOk))
      (hsz1 ▸ hsz)
    indU32PathCompSafe base root p nxt (rem - 1) mem1 := by
  rcases hsafe with ⟨mem0, hsz0, aX0, hszEq, hxOk0, horb, hneX, hldEq⟩
  let mem1 := st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz
  have hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
  have hpOk0 : indAddr4Ok mem0.size.toUInt64 (indU32Addr base p) = true := hszEq ▸ hpOk
  have hdisj0 := ind_u32Addr_disj hsz hxOk hpOk (hneX 0 horb.1).symm
  have hld0 := hldEq 0 horb.1 (indAddr4Ok_lt hsz hpOk) hsz (indAddr4Ok_lt hsz0 hpOk0)
  dsimp only [indIter] at hld0
  have hldP1 : ld4 mem1 (indU32Addr base p).toUSize (indAddr4Ok_lt (hsz1 ▸ hsz) (hsz1 ▸ hpOk))
      (hsz1 ▸ hsz) = indU32OrbitStep base mem0 hsz0 p := by
    rw [ld4_st4_disj (indAddr4Ok_lt hsz hpOk) (indAddr4Ok_lt hsz hxOk) hsz hdisj0, hld0]
    unfold indU32OrbitStep; simp only [hpOk0, ↓reduceDIte]
  change indU32PathCompSafe base root p (ld4 mem1 (indU32Addr base p).toUSize
    (indAddr4Ok_lt (hsz1 ▸ hsz) (hsz1 ▸ hpOk)) (hsz1 ▸ hsz)) (rem - 1) mem1
  rw [hldP1]
  refine ⟨mem0, hsz0, aX0, hsz1.trans hszEq, hpOk0, ?_, ?_, ?_⟩
  · refine ⟨Nat.sub_pos_of_lt hrem, ?_, ?_, ?_⟩
    · intro j hj; simpa [indIter] using horb.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    · intro j hj; simpa [indIter] using horb.2.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    · have hs : (rem - 1) - 1 + 1 = rem - 1 := Nat.sub_add_cancel (Nat.sub_pos_of_lt hrem)
      have h2 := horb.2.2.2; rw [← hs] at h2; exact h2
  · intro j hj
    exact indU32Orbit_no_repeat_core horb.2.2.1 horb.2.2.2 (i := 0) (j := j + 1)
      (Nat.zero_lt_succ j) (nat_succ_lt_of_lt_sub_one hj)
  · intro j hj h4 hsz' h40
    have hokJ0 : indAddr4Ok mem0.size.toUInt64
        (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (j + 1) p)) = true :=
      (horb.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)).1
    have hokJ : indAddr4Ok mem.size.toUInt64
        (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (j + 1) p)) = true :=
      hszEq.symm ▸ hokJ0
    have hneJ : indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (j + 1) p) ≠
        indU32Addr base x := hneX (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    have hdisjJ := ind_u32Addr_disj hsz hxOk hokJ hneJ.symm
    exact (ld4_st4_disj (indAddr4Ok_lt hsz hokJ) (indAddr4Ok_lt hsz hxOk) hsz hdisjJ h4 hsz').trans
      (hldEq (j + 1) (nat_succ_lt_of_lt_sub_one hj) (indAddr4Ok_lt hsz hokJ) hsz h40)

@[expose] public section

/-- Pass 2 for `u32PathCompress`: execute `rem` verified iterations in-place, returning
`(xLast, pLast, mem')`. -/
def indU32PathCompExec (base root : UInt64) (x p : UInt64) (rem : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hsafe : indU32PathCompSafe base root x p rem mem) : UInt64 × UInt64 × ByteArray :=
  let hok := indU32PathCompSafe_head hsafe
  let aX := indU32Addr base x
  let mem1 := st4 mem aX.toUSize root (indAddr4Ok_lt hsz hok.1) hsz
  if hgt : 1 < rem then
    have hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    let aP := indU32Addr base p
    let nxt := ld4 mem1 aP.toUSize (indAddr4Ok_lt (hsz1 ▸ hsz) (hsz1 ▸ hok.2)) (hsz1 ▸ hsz)
    indU32PathCompExec base root p nxt (rem - 1) mem1 (hsz1 ▸ hsz)
      (indU32PathCompSafe_step hsz hgt hsafe hok.1 hok.2)
  else (x, p, mem1)
termination_by rem
decreasing_by exact Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hgt) Nat.one_pos

/-- Execute `IndU32PathCompressDesc` on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32PathCompressHi (d : @& IndU32PathCompressDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsBase : d.sBase.toNat * 8 + 7 < sz then
      if hsRoot : d.sRoot.toNat * 8 + 7 < sz then
        if hsX : d.sX.toNat * 8 + 7 < sz then
          if hsP : d.sP.toNat * 8 + 7 < sz then
            if hsNext : d.sNext.toNat * 8 + 7 < sz then
              let base := Frame.get hi d.sBase hsBase hhi
              let root := Frame.get hi d.sRoot hsRoot hhi
              let x0 := Frame.get hi d.sX hsX hhi
              let p0 := Frame.get hi d.sP hsP hhi
              let aX0 := indU32Addr base x0
              if hx0 : indAddr4Ok mem.size.toUInt64 aX0 then
                let aP0 := indU32Addr base p0
                if hp0 : indAddr4Ok mem.size.toUInt64 aP0 then
                  if hne0 : aP0 != aX0 then
                    let nxt0 := ld4 mem aP0.toUSize (indAddr4Ok_lt hsz hp0) hsz
                    if nxt0 == root then
                      let mem1 := st4 mem aX0.toUSize root (indAddr4Ok_lt hsz hx0) hsz
                      let r1 := indSetSz sz hhi hi rfl d.sNext root hsNext
                      .ok d.exitOff r1.1 mem1
                    else
                      let steps := indU32PathCompCheck base root aX0 mem.size.toUInt64 mem hsz rfl
                        p0 1 indChaseFuel
                      if hst : steps != 0 then
                        have hres : steps ≠ 0 := bne_iff_ne.mp hst
                        have horb := (indU32PathCompCheck_orbit (hacc := by decide)
                          (haccPos := by decide) rfl hres).2
                        let (xL, pL, mem') := indU32PathCompExec base root x0 p0
                          (steps.toNat - 1 + 1) mem hsz (indU32PathCompSafe_init hx0 horb)
                        let r1 := indSetSz sz hhi hi rfl d.sX xL hsX
                        let r2 := indSetSz sz hhi r1.1 r1.2 d.sP pL hsP
                        let r3 := indSetSz sz hhi r2.1 r2.2 d.sNext root hsNext
                        .ok d.exitOff r3.1 mem'
                      else .fallback hi mem
                  else .fallback hi mem
                else .fallback hi mem
              else .fallback hi mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem
  else .fallback hi mem

/-! ## 5. `u32PathCompress2` (Form 2) Executor -/

/-- Pass 1 for `u32PathCompress2`: verify `aX_j` in bounds along orbit until `ld4 mem aX == root`.
Returns `k ≥ 1` on success (`k - 1` writes + final exit check), `0` on OOB / fuel exhaustion. -/
def indU32PathComp2Check (base root sz : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (x : UInt64) (acc fuel : UInt32) : UInt32 :=
  let aX := indU32Addr base x
  if h4 : indAddr4Ok sz aX then
    let nxt := ld4 mem aX.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    if nxt == root then acc
    else if h0 : fuel == 0 then 0
    else indU32PathComp2Check base root sz mem hsz hszEq nxt (acc + 1) (fuel - 1)
  else 0
termination_by fuel.toNat
decreasing_by
  have hne : fuel ≠ 0 := fun h => h0 (by simp [h])
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne (UInt32.toNat.inj hz)
  have hle : (1 : UInt32) ≤ fuel := UInt32.le_iff_toNat_le.mpr hpos
  rw [UInt32.toNat_sub_of_le _ _ hle]
  exact Nat.sub_lt hpos Nat.one_pos

/-- Orbit trace predicate for `u32PathCompress2` on unmodified `mem0`. -/
def indU32PathComp2OrbitOk (base root : UInt64) (mem0 : ByteArray)
    (hsz0 : mem0.size < USize.size) (x : UInt64) (steps : Nat) : Prop :=
  let f := indU32OrbitStep base mem0 hsz0
  0 < steps ∧
  (∀ j < steps, indAddr4Ok mem0.size.toUInt64 (indU32Addr base (indIter f j x)) = true) ∧
  (∀ j < steps - 1, f (indIter f j x) ≠ root) ∧
  f (indIter f (steps - 1) x) = root

end

public theorem indU32PathComp2Check_orbit {base root sz : UInt64} {mem0 : ByteArray}
    {hsz0 : mem0.size < USize.size} {hszEq : sz = mem0.size.toUInt64}
    {x : UInt64} {acc fuel res : UInt32}
    (hacc : acc.toNat + fuel.toNat < 2 ^ 32) (haccPos : 0 < acc.toNat)
    (hchk : indU32PathComp2Check base root sz mem0 hsz0 hszEq x acc fuel = res)
    (hres : res ≠ 0) :
    acc.toNat ≤ res.toNat ∧
    indU32PathComp2OrbitOk base root mem0 hsz0 x (res.toNat - acc.toNat + 1) := by
  unfold indU32PathComp2Check at hchk; dsimp only at hchk
  split at hchk
  · rename_i h4
    have h4' : indAddr4Ok mem0.size.toUInt64 (indU32Addr base x) = true := hszEq ▸ h4
    have hf0 : indU32OrbitStep base mem0 hsz0 x =
        ld4 mem0 (indU32Addr base x).toUSize (indAddr4Ok_lt hsz0 h4') hsz0 := by
      unfold indU32OrbitStep; simp only [h4', ↓reduceDIte]
    split at hchk
    · rename_i hroot
      subst hchk
      refine ⟨Nat.le_refl _, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
      · intro j hj
        rw [Nat.sub_self] at hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0; exact h4'
      · intro j hj
        rw [Nat.sub_self, Nat.add_sub_cancel] at hj
        exact absurd hj (Nat.not_lt_zero j)
      · simp only [Nat.sub_self, indIter]; rw [hf0]; exact beq_iff_eq.mp hroot
    · rename_i hneRoot
      have hneRoot' : ld4 mem0 (indU32Addr base x).toUSize (indAddr4Ok_lt hsz0 h4') hsz0 ≠ root :=
        fun h => hneRoot (beq_iff_eq.mpr h)
      split at hchk
      · exact absurd hchk.symm hres
      · next hfuel0 =>
        have hne0 : fuel ≠ 0 := fun h => hfuel0 (by simp [h])
        have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero fun hz => hne0 (UInt32.toNat.inj hz)
        have hle1 : (1 : UInt32) ≤ fuel := UInt32.le_iff_toNat_le.mpr hpos
        have hfm : (fuel - 1).toNat = fuel.toNat - 1 := by
          rw [UInt32.toNat_sub_of_le _ _ hle1]; rfl
        have hap : (acc + 1).toNat = acc.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hpos acc.toNat) hacc)
        have hacc' : (acc + 1).toNat + (fuel - 1).toNat < 2 ^ 32 := by
          rw [hap, hfm, Nat.add_assoc, Nat.add_sub_cancel' hpos]; exact hacc
        have haccPos' : 0 < (acc + 1).toNat := by
          rw [hap]; exact Nat.lt_trans haccPos (Nat.lt_succ_self _)
        have hrec := indU32PathComp2Check_orbit (hacc := hacc') (haccPos := haccPos') hchk hres
        rcases hrec with ⟨hleR, hposR, hallR, hneR, hendR⟩
        have hleS : acc.toNat + 1 ≤ res.toNat := hap ▸ hleR
        have hsub1 : res.toNat - acc.toNat = res.toNat - (acc + 1).toNat + 1 := by
          rw [hap]; exact nat_sub_eq_sub_succ_add_one hleS
        refine ⟨Nat.le_of_succ_le hleS, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact h4'
          | succ j' =>
            have hj' : j' < res.toNat - (acc + 1).toNat + 1 :=
              Nat.lt_of_succ_lt_succ (hsub1 ▸ hj)
            simpa [indIter, hf0] using hallR j' hj'
        · intro j hj
          cases j with
          | zero => simpa [indIter, hf0] using hneRoot'
          | succ j' =>
            have hj' : j' < (res.toNat - (acc + 1).toNat + 1) - 1 := by
              rw [Nat.add_sub_cancel] at hj ⊢
              rw [hsub1] at hj; exact Nat.lt_of_succ_lt_succ hj
            simpa [indIter, hf0] using hneR j' hj'
        · have hsub : res.toNat - acc.toNat + 1 - 1 =
              (res.toNat - (acc + 1).toNat + 1 - 1) + 1 := by
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub1]
          rw [hsub]; simpa [indIter, hf0] using hendR
  · exact absurd hchk.symm hres
termination_by fuel.toNat
decreasing_by rw [hfm]; exact Nat.sub_lt hpos Nat.one_pos

@[expose] public section

/-- Pass-2 invariant for `u32PathCompress2`. -/
def indU32PathComp2Safe (base root x : UInt64) (rem : Nat) (mem : ByteArray) : Prop :=
  ∃ (mem0 : ByteArray) (hsz0 : mem0.size < USize.size),
    mem.size = mem0.size ∧
    indU32PathComp2OrbitOk base root mem0 hsz0 x rem ∧
    (∀ j < rem,
      ∀ (h4 : (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j x)).toUSize.toNat + 3 <
          mem.size)
        (hsz : mem.size < USize.size)
        (h40 : (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j x)).toUSize.toNat + 3 <
          mem0.size),
        ld4 mem (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j x)).toUSize h4 hsz =
        ld4 mem0 (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) j x)).toUSize h40 hsz0)

end

public theorem indU32PathComp2Safe_head {base root x : UInt64} {rem : Nat} {mem : ByteArray}
    (hsafe : indU32PathComp2Safe base root x rem mem) :
    indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true := by
  rcases hsafe with ⟨mem0, hsz0, hszEq, horb, _⟩
  rw [hszEq]; exact horb.2.1 0 horb.1

public theorem indU32PathComp2Safe_step {base root x : UInt64} {rem : Nat} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hrem : 1 < rem)
    (hsafe : indU32PathComp2Safe base root x rem mem)
    (hxOk : indAddr4Ok mem.size.toUInt64 (indU32Addr base x) = true) :
    let nxt := ld4 mem (indU32Addr base x).toUSize (indAddr4Ok_lt hsz hxOk) hsz
    let mem1 := st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz
    indU32PathComp2Safe base root nxt (rem - 1) mem1 := by
  rcases hsafe with ⟨mem0, hsz0, hszEq, horb, hldEq⟩
  have hxOk0 : indAddr4Ok mem0.size.toUInt64 (indU32Addr base x) = true := hszEq ▸ hxOk
  have hld0 := hldEq 0 horb.1 (indAddr4Ok_lt hsz hxOk) hsz (indAddr4Ok_lt hsz0 hxOk0)
  dsimp only [indIter] at hld0
  have hnxt : ld4 mem (indU32Addr base x).toUSize (indAddr4Ok_lt hsz hxOk) hsz =
      indU32OrbitStep base mem0 hsz0 x := by
    rw [hld0]; unfold indU32OrbitStep; simp only [hxOk0, ↓reduceDIte]
  let mem1 := st4 mem (indU32Addr base x).toUSize root (indAddr4Ok_lt hsz hxOk) hsz
  have hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
  change indU32PathComp2Safe base root
    (ld4 mem (indU32Addr base x).toUSize (indAddr4Ok_lt hsz hxOk) hsz) (rem - 1) mem1
  rw [hnxt]
  refine ⟨mem0, hsz0, hsz1.trans hszEq, ?_, ?_⟩
  · refine ⟨Nat.sub_pos_of_lt hrem, ?_, ?_, ?_⟩
    · intro j hj; simpa [indIter] using horb.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    · intro j hj; simpa [indIter] using horb.2.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    · have hs : (rem - 1) - 1 + 1 = rem - 1 := Nat.sub_add_cancel (Nat.sub_pos_of_lt hrem)
      have h2 := horb.2.2.2; rw [← hs] at h2; exact h2
  · intro j hj h4 hsz' h40
    have hokJ0 : indAddr4Ok mem0.size.toUInt64
        (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (j + 1) x)) = true :=
      horb.2.1 (j + 1) (nat_succ_lt_of_lt_sub_one hj)
    have hokJ : indAddr4Ok mem.size.toUInt64
        (indU32Addr base (indIter (indU32OrbitStep base mem0 hsz0) (j + 1) x)) = true :=
      hszEq.symm ▸ hokJ0
    have hneJ := indU32Orbit_no_repeat_core horb.2.2.1 horb.2.2.2 (i := 0) (j := j + 1)
      (Nat.zero_lt_succ j) (nat_succ_lt_of_lt_sub_one hj)
    have hdisjJ := ind_u32Addr_disj hsz hxOk hokJ hneJ.symm
    exact (ld4_st4_disj (indAddr4Ok_lt hsz hokJ) (indAddr4Ok_lt hsz hxOk) hsz hdisjJ h4 hsz').trans
      (hldEq (j + 1) (nat_succ_lt_of_lt_sub_one hj) (indAddr4Ok_lt hsz hokJ) hsz h40)

@[expose] public section

/-- Pass 2 for `u32PathCompress2`: execute `rem - 1` stores + return final `(addrLast, mem')`. -/
def indU32PathComp2Exec (base root x : UInt64) (rem : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hsafe : indU32PathComp2Safe base root x rem mem) : UInt64 × ByteArray :=
  let hxOk := indU32PathComp2Safe_head hsafe
  let aX := indU32Addr base x
  if hgt : 1 < rem then
    let nxt := ld4 mem aX.toUSize (indAddr4Ok_lt hsz hxOk) hsz
    let mem1 := st4 mem aX.toUSize root (indAddr4Ok_lt hsz hxOk) hsz
    have hsz1 : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    indU32PathComp2Exec base root nxt (rem - 1) mem1 (hsz1 ▸ hsz)
      (indU32PathComp2Safe_step hsz hgt hsafe hxOk)
  else (aX, mem)
termination_by rem
decreasing_by exact Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hgt) Nat.one_pos

/-- Execute `IndU32PathCompress2Desc` on flat frame `hi` and memory `mem`. -/
@[inline] def execIndU32PathCompress2Hi (d : @& IndU32PathCompress2Desc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsBase : d.sBase.toNat * 8 + 7 < sz then
      if hsRoot : d.sRoot.toNat * 8 + 7 < sz then
        if hsX : d.sX.toNat * 8 + 7 < sz then
          if hsAddr : d.sAddr.toNat * 8 + 7 < sz then
            let base := Frame.get hi d.sBase hsBase hhi
            let root := Frame.get hi d.sRoot hsRoot hhi
            let x0 := Frame.get hi d.sX hsX hhi
            let a0 := indU32Addr base x0
            if h0 : indAddr4Ok mem.size.toUInt64 a0 then
              let nxt0 := ld4 mem a0.toUSize (indAddr4Ok_lt hsz h0) hsz
              if nxt0 == root then
                let r1 := indSetSz sz hhi hi rfl d.sAddr a0 hsAddr
                let r2 := indSetSz sz hhi r1.1 r1.2 d.sX root hsX
                .ok d.exitOff r2.1 mem
              else
                let steps := indU32PathComp2Check base root mem.size.toUInt64 mem hsz rfl
                  x0 1 indChaseFuel
                if hst : steps != 0 then
                  have hres : steps ≠ 0 := bne_iff_ne.mp hst
                  have horb := (indU32PathComp2Check_orbit (hacc := by decide)
                    (haccPos := by decide) rfl hres).2
                  let (aLast, mem') := indU32PathComp2Exec base root x0 (steps.toNat - 1 + 1) mem
                    hsz ⟨mem, hsz, rfl, horb, fun _ _ _ _ _ => rfl⟩
                  let r1 := indSetSz sz hhi hi rfl d.sAddr aLast hsAddr
                  let r2 := indSetSz sz hhi r1.1 r1.2 d.sX root hsX
                  .ok d.exitOff r2.1 mem'
                else .fallback hi mem
            else .fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem

end

end LeanQbe.T.FastInterp
