/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import Lean

@[expose] public section

/-!
# Fast Kernel-Checked `BijectiveRMap` Verification
  (`LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
in-Lean kernel proof constructor for `Quartz.Backend.TraceEquiv.BijectiveRMap n rmap` scaling
effortlessly to **`n = 11,548`** (`Baochip-1x` whole-chip flip-flop count) in ~`1.2s` of kernel
typechecking under default `maxHeartbeats` and default `maxRecDepth`:

1. **Finite Pigeonhole Bijectivity (`fin_surjective_of_injective`, `bijectiveRMap_of_left_inv`):**
   Proves that any left-invertible map `f : Fin n → Fin n` (`∀ i, inv (f i) = i`) is automatically
   surjective and two-sided bijective — cutting kernel verification work in half (`1` pass instead
   of `2`).
2. **8-Chunk 16-Bit Packed Representation (`PackedPerm16k`):**
   Packs up to `16,384` `16`-bit permutation entries into `8` `Nat` chunks of `2,048` entries
   (`4 KB` each) for `O(1)` non-recursive lookup via Lean kernel GMP primitives (`Nat.ble`,
   `Nat.shiftRight`, `Nat.land`), paired with an 8-unrolled binary divide-and-conquer verifier
   `checkPermBijective` (recursion depth `≤ 11`, zero stack-depth blowup).
3. **Soundness Bridge (`bijectiveRMap_of_checkedPerm`):**
   Converts any kernel-checked `h : checkPermBijective n fwd inv = true` directly into a concrete
   `Quartz.Backend.TraceEquiv.BijectiveRMap n (permFn h)`.
4. **`RMap` Bridge (`rmapToCheckedPerm`, `rmapToCheckedSignedPerm`):**
   Converts any live `Cec.Seq.RMap` (e.g. from `vex-labeled-redacted-clean.v`) into checked
   `(fwd, inv : PackedPerm16k)` ready to mint a kernel-verified `BijectiveRMap` theorem.
5. **Live `n = 11,548` Kernel Benchmark (`bench_11548_checked`, `bench_11548_bijective`):**
   Verifies a non-trivial `11,548`-element affine permutation `(i * 7 + 13) % 11548` directly in
   Lean's kernel via `rfl` with default `maxHeartbeats` and `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity

open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

/-! ## 1. Finite Pigeonhole Principle on `Fin n` (`<= std3`) -/

/-- Every injective endomorphism on `Fin n` is surjective (elementary finite pigeonhole). -/
theorem fin_surjective_of_injective :
    ∀ {n : Nat} (f : Fin n → Fin n),
      (∀ a b : Fin n, f a = f b → a = b) →
      ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hinj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hNeLast : ∀ x : Fin n, f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ f last := by
      intro x hEq
      have hX := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last hEq
      have : x.val = n := congrArg Fin.val hX
      omega
    have hLastLt : ∀ x : Fin n, (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = n →
        (f last).val < n := by
      intro x hEqN
      have hNe := hNeLast x
      have hNeV : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ (f last).val :=
        fun h => hNe (Fin.ext h)
      have hLt := (f last).isLt
      omega
    let g : Fin n → Fin n := fun x =>
      let fx := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
      if h : fx.val < n then ⟨fx.val, h⟩
      else ⟨(f last).val, hLastLt x (by have := fx.isLt; omega)⟩
    have hGInj : ∀ a b : Fin n, g a = g b → a = b := by
      intro a b hEq
      have hVal : (g a).val = (g b).val := congrArg Fin.val hEq
      dsimp only [g] at hVal
      split at hVal
      · rename_i ha
        split at hVal
        · rename_i hb
          have hFab : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ =
              f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := Fin.ext hVal
          have hEq' := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
            ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hFab
          exact Fin.ext (congrArg (Fin.val (n := n + 1)) hEq')
        · exfalso
          exact hNeLast a (Fin.ext hVal)
      · rename_i ha
        split at hVal
        · exfalso
          exact hNeLast b (Fin.ext hVal.symm)
        · rename_i hb
          have haN : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val = n := by
            have := (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).isLt; omega
          have hbN : (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val = n := by
            have := (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).isLt; omega
          have hFab : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ =
              f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := Fin.ext (haN.trans hbN.symm)
          have hEq' := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
            ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hFab
          exact Fin.ext (congrArg (Fin.val (n := n + 1)) hEq')
    by_cases hYLast : y = f last
    · exact ⟨last, hYLast.symm⟩
    · by_cases hYLt : y.val < n
      · obtain ⟨x, hx⟩ := fin_surjective_of_injective g hGInj ⟨y.val, hYLt⟩
        have hVal : (g x).val = y.val := congrArg Fin.val hx
        dsimp only [g] at hVal
        split at hVal
        · exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, Fin.ext hVal⟩
        · exact absurd (Fin.ext hVal.symm) hYLast
      · have hYN : y.val = n := by have := y.isLt; omega
        have hFLastLt : (f last).val < n := by
          have hNe : (f last).val ≠ n := fun h => hYLast (Fin.ext (hYN.trans h.symm))
          have := (f last).isLt; omega
        obtain ⟨x, hx⟩ := fin_surjective_of_injective g hGInj ⟨(f last).val, hFLastLt⟩
        have hVal : (g x).val = (f last).val := congrArg Fin.val hx
        dsimp only [g] at hVal
        split at hVal
        · exact absurd (Fin.ext hVal) (hNeLast x)
        · rename_i hNotLt
          have hxN : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = n := by
            have := (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt; omega
          exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, Fin.ext (hxN.trans hYN.symm)⟩

/-- Construct a full two-sided `BijectiveRMap n f` from a one-sided left inverse `inv` on `0..n-1`:
boundedness of `inv` and `right_inv` follow automatically from `fin_surjective_of_injective`. -/
def bijectiveRMap_of_left_inv {n : Nat} (fwd inv : Nat → Nat)
    (hBound : ∀ i : Nat, i < n → fwd i < n)
    (hLeft : ∀ i : Nat, i < n → inv (fwd i) = i) :
    BijectiveRMap n (fun i : Fin n => ⟨fwd i.val, hBound i.val i.isLt⟩) := by
  let f : Fin n → Fin n := fun i => ⟨fwd i.val, hBound i.val i.isLt⟩
  have hInj : ∀ a b : Fin n, f a = f b → a = b := by
    intro a b hEq
    have hFv : fwd a.val = fwd b.val := congrArg Fin.val hEq
    have hA := hLeft a.val a.isLt
    have hB := hLeft b.val b.isLt
    exact Fin.ext (by rw [← hA, hFv, hB])
  have hSurj := fin_surjective_of_injective f hInj
  have hInvBound : ∀ j : Fin n, inv j.val < n := by
    intro j
    obtain ⟨i, hi⟩ := hSurj j
    have hFv : fwd i.val = j.val := congrArg Fin.val hi
    rw [← hFv, hLeft i.val i.isLt]
    exact i.isLt
  refine
    { inv := fun j => ⟨inv j.val, hInvBound j⟩
    , left_inv := fun i => Fin.ext (hLeft i.val i.isLt)
    , right_inv := fun j => ?_ }
  obtain ⟨i, hi⟩ := hSurj j
  have hFv : fwd i.val = j.val := congrArg Fin.val hi
  exact Fin.ext (by dsimp only; rw [← hFv, hLeft i.val i.isLt, hFv])

/-! ## 2. 8-Chunk 16-Bit Packed Permutation Table (`PackedPerm16k`) & Divide-and-Conquer Verifier -/

/-- `8`-chunk `16`-bit LSB-first packed permutation table storing up to `16,384` entries
(`2,048` entries = `4 KB` per `Nat` chunk). -/
structure PackedPerm16k where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  deriving DecidableEq, Repr

namespace PackedPerm16k

/-- Extract the `k`-th `16`-bit unsigned entry from a packed `Nat` chunk. -/
def lane16 (chunk k : Nat) : Nat :=
  Nat.land (Nat.shiftRight chunk (Nat.mul k 16)) 65535

/-- `O(1)` non-recursive kernel lookup of entry `i` (`i < 16384`) using GMP primitives. -/
def get (p : PackedPerm16k) (i : Nat) : Nat :=
  let c :=
    match Nat.ble 8192 i with
    | false =>
        match Nat.ble 4096 i with
        | false => match Nat.ble 2048 i with | false => p.c0 | true => p.c1
        | true  => match Nat.ble 6144 i with | false => p.c2 | true => p.c3
    | true =>
        match Nat.ble 12288 i with
        | false => match Nat.ble 10240 i with | false => p.c4 | true => p.c5
        | true  => match Nat.ble 14336 i with | false => p.c6 | true => p.c7
  Nat.land (Nat.shiftRight c (Nat.mul (Nat.land i 2047) 16)) 65535

/-- Check a single entry `v = fwd(idx)` against `n` and `inv`. -/
def checkOne (inv : PackedPerm16k) (n idx v : Nat) : Bool :=
  match Nat.ble n v with
  | true  => false
  | false => Nat.beq (inv.get v) idx

/-- 8-unrolled verifier checking `8` consecutive `16`-bit lanes from a `128`-bit slice `cur`. -/
def check8 (inv : PackedPerm16k) (n idx cur : Nat) : Bool :=
  match checkOne inv n idx (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 1) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 2) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 3) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 4) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 5) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  match checkOne inv n (Nat.add idx 6) (Nat.land cur 65535) with
  | false => false
  | true =>
  let cur := Nat.shiftRight cur 16
  checkOne inv n (Nat.add idx 7) (Nat.land cur 65535)

/-- `128`-bit mask for slicing `8` `16`-bit lanes cleanly out of a `4 KB` chunk. -/
def mask128 : Nat := 0xffffffffffffffffffffffffffffffff

/-- Binary divide-and-conquer verifier over `[lo, lo + len)` inside a single `2,048`-entry chunk
(structural recursion on depth `d ≤ 11` with `8`-unrolled leaf). -/
def checkChunkRange (chunk : Nat) (inv : PackedPerm16k) (n base : Nat) :
    Nat → Nat → Nat → Bool
  | 0, lo, len =>
      match Nat.beq len 0 with
      | true  => true
      | false =>
          checkOne inv n (Nat.add base lo)
            (Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) 65535)
  | d + 1, lo, len =>
      match Nat.beq len 8 with
      | true  =>
          check8 inv n (Nat.add base lo)
            (Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) mask128)
      | false =>
          match Nat.ble len 1 with
          | true =>
              match Nat.beq len 0 with
              | true  => true
              | false =>
                  checkOne inv n (Nat.add base lo)
                    (Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) 65535)
          | false =>
              let half := Nat.div len 2
              match checkChunkRange chunk inv n base d lo half with
              | true  => checkChunkRange chunk inv n base d (Nat.add lo half) (Nat.sub len half)
              | false => false

/-- Verify all active entries in one `2,048`-entry chunk starting at global index `base`. -/
def checkChunk (chunk : Nat) (inv : PackedPerm16k) (n base : Nat) : Bool :=
  match Nat.ble n base with
  | true  => true
  | false =>
      let rem := Nat.sub n base
      let len := match Nat.ble 2048 rem with | true => 2048 | false => rem
      checkChunkRange chunk inv n base 11 0 len

/-- Fast one-pass kernel checker verifying `n ≤ 16384` and
`∀ i < n, fwd.get i < n ∧ inv.get (fwd.get i) = i`. By finite pigeonhole
(`bijectiveRMap_of_left_inv`), this suffices for full two-sided `BijectiveRMap n`. -/
def checkPermBijective (n : Nat) (fwd inv : PackedPerm16k) : Bool :=
  match Nat.ble n 16384 with
  | false => false
  | true =>
  match checkChunk fwd.c0 inv n 0 with
  | false => false
  | true =>
  match checkChunk fwd.c1 inv n 2048 with
  | false => false
  | true =>
  match checkChunk fwd.c2 inv n 4096 with
  | false => false
  | true =>
  match checkChunk fwd.c3 inv n 6144 with
  | false => false
  | true =>
  match checkChunk fwd.c4 inv n 8192 with
  | false => false
  | true =>
  match checkChunk fwd.c5 inv n 10240 with
  | false => false
  | true =>
  match checkChunk fwd.c6 inv n 12288 with
  | false => false
  | true =>
  checkChunk fwd.c7 inv n 14336

/-! ## 3. Kernel-Checked Soundness Proofs (`<= std3`) -/

private theorem land_2047_eq_mod (i : Nat) : Nat.land i 2047 = i % 2048 := by
  change i &&& 2047 = i % 2048
  have h : (2047 : Nat) = 2 ^ 11 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private theorem shiftRight_shiftRight_eq (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight]
  congr 1; omega

private theorem testBit_mask128 (i : Nat) : mask128.testBit i = decide (i < 128) := by
  have h : mask128 = 2 ^ 128 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_65535 (i : Nat) : (65535 : Nat).testBit i = decide (i < 16) := by
  have h : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem land_65535_shift_mask128 (chunk lo k : Nat) (hk : k < 8) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) mask128)
      (Nat.mul k 16)) 65535 =
    lane16 chunk (lo + k) := by
  unfold lane16
  change (((chunk >>> (lo * 16)) &&& mask128) >>> (k * 16)) &&& 65535 =
    (chunk >>> ((lo + k) * 16)) &&& 65535
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_65535, testBit_mask128]
  by_cases hi : i < 16
  · have h128 : k * 16 + i < 128 := by omega
    have hIdx : lo * 16 + (k * 16 + i) = (lo + k) * 16 + i := by omega
    simp [hi, h128, hIdx]
  · simp [hi]

private theorem checkOne_sound {inv : PackedPerm16k} {n idx v : Nat}
    (h : checkOne inv n idx v = true) :
    v < n ∧ inv.get v = idx := by
  unfold checkOne at h
  cases hle : Nat.ble n v with
  | true => simp [hle] at h
  | false =>
    simp only [hle] at h
    have hLt : v < n := by
      have : ¬(n ≤ v) := by
        intro hnv; have := Nat.ble_eq_true_of_le hnv; rw [hle] at this; cases this
      omega
    exact ⟨hLt, Nat.eq_of_beq_eq_true h⟩

private theorem check8_sound {inv : PackedPerm16k} {n base lo chunk : Nat}
    (h : check8 inv n (Nat.add base lo)
      (Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) mask128) = true) :
    ∀ k : Nat, lo ≤ k → k < lo + 8 →
      lane16 chunk k < n ∧ inv.get (lane16 chunk k) = base + k := by
  let s := Nat.land (Nat.shiftRight chunk (Nat.mul lo 16)) mask128
  change check8 inv n (Nat.add base lo) s = true at h
  have hStep : ∀ {a : Bool} {b : Bool}, (match a with | false => false | true => b) = true →
      a = true ∧ b = true := by
    intro a b hab; cases a with | false => cases hab | true => exact ⟨rfl, hab⟩
  unfold check8 at h
  obtain ⟨h0, h⟩ := hStep h
  obtain ⟨h1, h⟩ := hStep h
  obtain ⟨h2, h⟩ := hStep h
  obtain ⟨h3, h⟩ := hStep h
  obtain ⟨h4, h⟩ := hStep h
  obtain ⟨h5, h⟩ := hStep h
  obtain ⟨h6, h7⟩ := hStep h
  intro k hLo hHi
  have hOff : k - lo < 8 := by omega
  have hKEq : lo + (k - lo) = k := by omega
  have hBaseEq : base + lo + (k - lo) = base + k := by omega
  have hLane : ∀ (j : Nat) (hj : j < 8),
      Nat.land (Nat.shiftRight s (Nat.mul j 16)) 65535 = lane16 chunk (lo + j) :=
    fun j hj => land_65535_shift_mask128 chunk lo j hj
  match hDiff : k - lo with
  | 0 =>
    have hEq : lane16 chunk k = Nat.land s 65535 := by
      rw [← hKEq, hDiff, ← hLane 0 (by decide)]; rfl
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h0
  | 1 =>
    have hEq : lane16 chunk k = Nat.land (Nat.shiftRight s 16) 65535 := by
      rw [← hKEq, hDiff, ← hLane 1 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h1
  | 2 =>
    have hEq : lane16 chunk k = Nat.land (Nat.shiftRight (Nat.shiftRight s 16) 16) 65535 := by
      rw [shiftRight_shiftRight_eq, ← hKEq, hDiff, ← hLane 2 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h2
  | 3 =>
    have hEq : lane16 chunk k =
        Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight s 16) 16) 16) 65535 := by
      rw [shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, ← hKEq, hDiff, ← hLane 3 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h3
  | 4 =>
    have hEq : lane16 chunk k =
        Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight s 16) 16) 16) 16)
          65535 := by
      rw [shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, shiftRight_shiftRight_eq,
        ← hKEq, hDiff, ← hLane 4 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h4
  | 5 =>
    have hEq : lane16 chunk k =
        Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight
          (Nat.shiftRight s 16) 16) 16) 16) 16) 65535 := by
      rw [shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, shiftRight_shiftRight_eq,
        shiftRight_shiftRight_eq, ← hKEq, hDiff, ← hLane 5 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h5
  | 6 =>
    have hEq : lane16 chunk k =
        Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight
          (Nat.shiftRight (Nat.shiftRight s 16) 16) 16) 16) 16) 16) 65535 := by
      rw [shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, shiftRight_shiftRight_eq,
        shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, ← hKEq, hDiff, ← hLane 6 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h6
  | 7 =>
    have hEq : lane16 chunk k =
        Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight
          (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight s 16) 16) 16) 16) 16) 16) 16) 65535 := by
      rw [shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, shiftRight_shiftRight_eq,
        shiftRight_shiftRight_eq, shiftRight_shiftRight_eq, shiftRight_shiftRight_eq,
        ← hKEq, hDiff, ← hLane 7 (by decide)]
    rw [hEq, ← hBaseEq, hDiff]; exact checkOne_sound h7
  | m + 8 => omega

private theorem checkChunkRange_sound (chunk : Nat) (inv : PackedPerm16k) (n base : Nat) :
    ∀ (d lo len : Nat), len ≤ 2 ^ d →
      checkChunkRange chunk inv n base d lo len = true →
      ∀ k : Nat, lo ≤ k → k < lo + len →
        lane16 chunk k < n ∧ inv.get (lane16 chunk k) = base + k
  | 0, lo, len, hLen, h, k, hLo, hHi => by
    unfold checkChunkRange at h
    cases hZ : Nat.beq len 0 with
    | true =>
      have : len = 0 := Nat.eq_of_beq_eq_true hZ
      omega
    | false =>
      simp only [hZ] at h
      have hLen1 : len = 1 := by
        have hNe : len ≠ 0 := fun h0 => by rw [h0] at hZ; cases hZ
        have : 2 ^ 0 = 1 := rfl
        omega
      have hkEq : k = lo := by omega
      subst hkEq
      exact checkOne_sound h
  | d + 1, lo, len, hLen, h, k, hLo, hHi => by
    unfold checkChunkRange at h
    cases h8 : Nat.beq len 8 with
    | true =>
      simp only [h8] at h
      have hLen8 : len = 8 := Nat.eq_of_beq_eq_true h8
      subst hLen8
      exact check8_sound h k hLo hHi
    | false =>
      simp only [h8] at h
      cases hLe1 : Nat.ble len 1 with
      | true =>
        simp only [hLe1] at h
        have hLenLe1 : len ≤ 1 := Nat.le_of_ble_eq_true hLe1
        cases hZ : Nat.beq len 0 with
        | true =>
          have : len = 0 := Nat.eq_of_beq_eq_true hZ
          omega
        | false =>
          simp only [hZ] at h
          have hLen1 : len = 1 := by
            have hNe : len ≠ 0 := fun h0 => by rw [h0] at hZ; cases hZ
            omega
          have hkEq : k = lo := by omega
          subst hkEq
          exact checkOne_sound h
      | false =>
        simp only [hLe1] at h
        have hHalfBound1 : len / 2 ≤ 2 ^ d := by
          have hPow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
          omega
        have hHalfBound2 : len - len / 2 ≤ 2 ^ d := by
          have hPow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
          omega
        cases hL : checkChunkRange chunk inv n base d lo (Nat.div len 2) with
        | false => simp [hL] at h
        | true =>
          simp only [hL] at h
          by_cases hk : k < lo + len / 2
          · exact checkChunkRange_sound chunk inv n base d lo (len / 2)
              hHalfBound1 hL k hLo hk
          · exact checkChunkRange_sound chunk inv n base d (lo + len / 2)
              (len - len / 2) hHalfBound2 h k (by omega) (by omega)

private theorem checkChunk_sound {chunk : Nat} {inv : PackedPerm16k} {n base : Nat}
    (h : checkChunk chunk inv n base = true) :
    ∀ i : Nat, base ≤ i → i < base + 2048 → i < n →
      lane16 chunk (i - base) < n ∧ inv.get (lane16 chunk (i - base)) = i := by
  intro i hLo hHi hLtN
  unfold checkChunk at h
  cases hGe : Nat.ble n base with
  | true =>
    have := Nat.le_of_ble_eq_true hGe
    omega
  | false =>
    simp only [hGe] at h
    have hRes : lane16 chunk (i - base) < n ∧
        inv.get (lane16 chunk (i - base)) = base + (i - base) := by
      cases hRem : Nat.ble 2048 (Nat.sub n base) with
      | true =>
        simp only [hRem] at h
        exact checkChunkRange_sound chunk inv n base 11 0 2048 (by decide) h
          (i - base) (Nat.zero_le _) (by omega)
      | false =>
        simp only [hRem] at h
        have hRemLt : n - base < 2048 := by
          have : ¬(2048 ≤ n - base) := fun h2 => by
            have hT : Nat.ble 2048 (Nat.sub n base) = true := Nat.ble_eq_true_of_le h2
            rw [hRem] at hT; cases hT
          omega
        exact checkChunkRange_sound chunk inv n base 11 0 (n - base) (by omega) h
          (i - base) (Nat.zero_le _) (by omega)
    have hEqI : base + (i - base) = i := by omega
    rw [hEqI] at hRes
    exact hRes

private theorem get_eq_chunk_lane (p : PackedPerm16k) (i : Nat) :
    (i < 2048 → p.get i = lane16 p.c0 i) ∧
    (2048 ≤ i → i < 4096 → p.get i = lane16 p.c1 (i - 2048)) ∧
    (4096 ≤ i → i < 6144 → p.get i = lane16 p.c2 (i - 4096)) ∧
    (6144 ≤ i → i < 8192 → p.get i = lane16 p.c3 (i - 6144)) ∧
    (8192 ≤ i → i < 10240 → p.get i = lane16 p.c4 (i - 8192)) ∧
    (10240 ≤ i → i < 12288 → p.get i = lane16 p.c5 (i - 10240)) ∧
    (12288 ≤ i → i < 14336 → p.get i = lane16 p.c6 (i - 12288)) ∧
    (14336 ≤ i → i < 16384 → p.get i = lane16 p.c7 (i - 14336)) := by
  have bleF : ∀ {a b : Nat}, b < a → Nat.ble a b = false := by
    intro a b h
    cases hb : Nat.ble a b with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true hb; omega
  have bleT : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true := Nat.ble_eq_true_of_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    unfold get lane16
    rw [bleF (by omega : i < 8192), bleF (by omega : i < 4096), bleF h1,
      land_2047_eq_mod, Nat.mod_eq_of_lt h1]
  · intro h0 h1
    unfold get lane16
    rw [bleF (by omega : i < 8192), bleF h1, bleT h0, land_2047_eq_mod,
      show i % 2048 = i - 2048 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleF (by omega : i < 8192), bleT (by omega : 4096 ≤ i), bleF h1, land_2047_eq_mod,
      show i % 2048 = i - 4096 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleF h1, bleT (by omega : 4096 ≤ i), bleT h0, land_2047_eq_mod,
      show i % 2048 = i - 6144 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleT h0, bleF (by omega : i < 12288), bleF h1, land_2047_eq_mod,
      show i % 2048 = i - 8192 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleT (by omega : 8192 ≤ i), bleF h1, bleT h0, land_2047_eq_mod,
      show i % 2048 = i - 10240 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleT (by omega : 8192 ≤ i), bleT h0, bleF h1, land_2047_eq_mod,
      show i % 2048 = i - 12288 by omega]
  · intro h0 h1
    unfold get lane16
    rw [bleT (by omega : 8192 ≤ i), bleT (by omega : 12288 ≤ i), bleT h0, land_2047_eq_mod,
      show i % 2048 = i - 14336 by omega]

/-- Core soundness theorem for `checkPermBijective`: every entry `i < n` maps strictly inside
`0 .. n - 1` and is left-inverted by `inv.get`. -/
theorem checkPermBijective_sound {n : Nat} {fwd inv : PackedPerm16k}
    (h : checkPermBijective n fwd inv = true) :
    ∀ i : Nat, i < n → fwd.get i < n ∧ inv.get (fwd.get i) = i := by
  have hStep : ∀ {a b : Bool}, (match a with | false => false | true => b) = true →
      a = true ∧ b = true := by
    intro a b hab; cases a with | false => cases hab | true => exact ⟨rfl, hab⟩
  unfold checkPermBijective at h
  obtain ⟨hLe16k, h⟩ := hStep h
  have hNLe : n ≤ 16384 := Nat.le_of_ble_eq_true hLe16k
  obtain ⟨hc0, h⟩ := hStep h
  obtain ⟨hc1, h⟩ := hStep h
  obtain ⟨hc2, h⟩ := hStep h
  obtain ⟨hc3, h⟩ := hStep h
  obtain ⟨hc4, h⟩ := hStep h
  obtain ⟨hc5, h⟩ := hStep h
  obtain ⟨hc6, hc7⟩ := hStep h
  intro i hi
  have hL := get_eq_chunk_lane fwd i
  by_cases h1 : i < 2048
  · rw [hL.1 h1]; exact checkChunk_sound hc0 i (Nat.zero_le _) h1 hi
  · by_cases h2 : i < 4096
    · rw [hL.2.1 (by omega) h2]; exact checkChunk_sound hc1 i (by omega) h2 hi
    · by_cases h3 : i < 6144
      · rw [hL.2.2.1 (by omega) h3]; exact checkChunk_sound hc2 i (by omega) h3 hi
      · by_cases h4 : i < 8192
        · rw [hL.2.2.2.1 (by omega) h4]; exact checkChunk_sound hc3 i (by omega) h4 hi
        · by_cases h5 : i < 10240
          · rw [hL.2.2.2.2.1 (by omega) h5]; exact checkChunk_sound hc4 i (by omega) h5 hi
          · by_cases h6 : i < 12288
            · rw [hL.2.2.2.2.2.1 (by omega) h6]; exact checkChunk_sound hc5 i (by omega) h6 hi
            · by_cases h7 : i < 14336
              · rw [hL.2.2.2.2.2.2.1 (by omega) h7]; exact checkChunk_sound hc6 i (by omega) h7 hi
              · rw [hL.2.2.2.2.2.2.2 (by omega) (by omega)]
                exact checkChunk_sound hc7 i (by omega) (by omega) hi

/-- Extract the total `Fin n → Fin n` function witnessed by `checkPermBijective`. -/
def permFn {n : Nat} {fwd inv : PackedPerm16k}
    (h : checkPermBijective n fwd inv = true) (i : Fin n) : Fin n :=
  ⟨fwd.get i.val, (checkPermBijective_sound h i.val i.isLt).1⟩

/-- **Main Kernel Constructor (`bijectiveRMap_of_checkedPerm`, `<= std3`):**
Mints a concrete `Quartz.Backend.TraceEquiv.BijectiveRMap n (permFn h)` directly from a
kernel-checked `h : checkPermBijective n fwd inv = true`. -/
def bijectiveRMap_of_checkedPerm {n : Nat} {fwd inv : PackedPerm16k}
    (h : checkPermBijective n fwd inv = true) :
    BijectiveRMap n (permFn h) :=
  bijectiveRMap_of_left_inv fwd.get inv.get
    (fun i hi => (checkPermBijective_sound h i hi).1)
    (fun i hi => (checkPermBijective_sound h i hi).2)

/-- Prop-level existence theorem for `audit_axioms` manifest verification (`<= std3`). -/
theorem bijectiveRMap_of_checkedPerm_exists {n : Nat} {fwd inv : PackedPerm16k}
    (h : checkPermBijective n fwd inv = true) :
    Nonempty (BijectiveRMap n (permFn h)) :=
  ⟨bijectiveRMap_of_checkedPerm h⟩

/-! ## 4. Runtime Packing & `Cec.Seq.RMap` Bridge (`rmapToCheckedPerm`) -/

/-- Pack up to `2,048` `16`-bit entries from `arr[lo .. hi)` LSB-first into a single `Nat`. -/
def packSlice (arr : Array Nat) (lo hi : Nat) : Nat := Id.run do
  if lo >= arr.size then return 0
  let hi' := min hi arr.size
  let mut acc : Nat := 0
  let mut k := hi'
  while k > lo do
    k := k - 1
    acc := (acc <<< 16) ||| (arr[k]! &&& 65535)
  return acc

/-- Pack an `Array Nat` of size `≤ 16,384` (entries `< 65,536`) into `PackedPerm16k`. -/
def ofArray (arr : Array Nat) : PackedPerm16k :=
  { c0 := packSlice arr 0 2048
  , c1 := packSlice arr 2048 4096
  , c2 := packSlice arr 4096 6144
  , c3 := packSlice arr 6144 8192
  , c4 := packSlice arr 8192 10240
  , c5 := packSlice arr 10240 12288
  , c6 := packSlice arr 12288 14336
  , c7 := packSlice arr 14336 16384 }

/-- Convert any bijective `Cec.Seq.RMap` of size `n ≤ 16,384` into kernel-checkable
`(fwd, inv, invBits)` where `checkPermBijective n fwd inv == true` is verified at construction
time, ready to mint a live `BijectiveRMap n` theorem for `Bao1x/Netlist/LiveWholeChip.lean`. -/
def rmapToCheckedSignedPerm (rm : RMap) (n : Nat) :
    Except String (PackedPerm16k × PackedPerm16k × Array Bool) := do
  if n > 16384 then
    .error s!"rmapToCheckedSignedPerm: n={n} exceeds PackedPerm16k capacity 16384"
  let invPairs ← invertBijectivePermRMap rm n
  let mut fwdArr : Array Nat := Array.mkEmpty n
  let mut invBits : Array Bool := Array.mkEmpty n
  for i in [0:n] do
    match rm.entries.getD i .free with
    | .goldBit goldIdx inv =>
      fwdArr := fwdArr.push goldIdx
      invBits := invBits.push inv
    | _ =>
      .error s!"rmapToCheckedSignedPerm: non-goldBit entry at index {i}"
  let invArr : Array Nat := invPairs.map Prod.fst
  let fwd := ofArray fwdArr
  let inv := ofArray invArr
  if !checkPermBijective n fwd inv then
    .error s!"rmapToCheckedSignedPerm: checkPermBijective failed for n={n}"
  .ok (fwd, inv, invBits)

/-- Convert any bijective `Cec.Seq.RMap` of size `n ≤ 16,384` into `(fwd, inv : PackedPerm16k)`
passing `checkPermBijective n fwd inv == true`. -/
def rmapToCheckedPerm (rm : RMap) (n : Nat) :
    Except String (PackedPerm16k × PackedPerm16k) := do
  let (fwd, inv, _) ← rmapToCheckedSignedPerm rm n
  .ok (fwd, inv)

end PackedPerm16k

end LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity

end

/-! ## 5. Live `n = 11,548` Kernel-Checked Benchmark (`<= std3`, Default `maxHeartbeats`) -/

-- Kept non-`@[expose]` so the two 23 KB `Nat` benchmark tables stay in `.olean.private` instead
-- of the public `.olean` of downstream importers while `bench_11548_*` remain auditable.
public section

namespace LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity

open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv

section Bench11548

private meta def packSliceMeta (arr : Array Nat) (lo hi : Nat) : Nat := Id.run do
  if lo >= arr.size then return 0
  let hi' := min hi arr.size
  let mut acc : Nat := 0
  let mut k := hi'
  while k > lo do
    k := k - 1
    acc := (acc <<< 16) ||| (arr[k]! &&& 65535)
  return acc

private meta def mkPackedPerm16kExpr (arr : Array Nat) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``PackedPerm16k.mk)
    #[Lean.mkNatLit (packSliceMeta arr 0 2048),
      Lean.mkNatLit (packSliceMeta arr 2048 4096),
      Lean.mkNatLit (packSliceMeta arr 4096 6144),
      Lean.mkNatLit (packSliceMeta arr 6144 8192),
      Lean.mkNatLit (packSliceMeta arr 8192 10240),
      Lean.mkNatLit (packSliceMeta arr 10240 12288),
      Lean.mkNatLit (packSliceMeta arr 12288 14336),
      Lean.mkNatLit (packSliceMeta arr 14336 16384)]

local elab "mk_bench11548_fwd" : term => do
  let arr := Array.ofFn (n := 11548) fun i => (i.val * 7 + 13) % 11548
  return mkPackedPerm16kExpr arr

local elab "mk_bench11548_inv" : term => do
  let arr := Array.ofFn (n := 11548) fun j => ((j.val + 11535) * 6599) % 11548
  return mkPackedPerm16kExpr arr

/-- Non-trivial `11,548`-element affine permutation `i ↦ (i * 7 + 13) % 11548` (`Baochip-1x` FF
count). -/
def bench11548Fwd : PackedPerm16k := mk_bench11548_fwd

/-- Exact inverse `j ↦ ((j + 11535) * 6599) % 11548` (`7 * 6599 = 46193 ≡ 1 (mod 11548)`). -/
def bench11548Inv : PackedPerm16k := mk_bench11548_inv

private theorem bench_11548_checked_priv :
    PackedPerm16k.checkPermBijective 11548 bench11548Fwd bench11548Inv = true :=
  rfl

/-- **Live `n = 11,548` Kernel Verification Benchmark:**
Verified directly in Lean's kernel via `rfl` under default `maxHeartbeats` and default
`maxRecDepth` (`~1.2s` kernel typechecking, `<= std3`, `0` `native_decide`). -/
theorem bench_11548_checked :
    PackedPerm16k.checkPermBijective 11548 bench11548Fwd bench11548Inv = true :=
  bench_11548_checked_priv

/-- Concrete kernel-verified `BijectiveRMap 11548` witness for the `11,548`-element benchmark. -/
def bench_11548_bijective :
    BijectiveRMap 11548 (PackedPerm16k.permFn bench_11548_checked) :=
  PackedPerm16k.bijectiveRMap_of_checkedPerm bench_11548_checked

/-- Prop-level witness for `audit_axioms` verification on the `n = 11,548` benchmark (`<= std3`). -/
theorem bench_11548_bijective_exists :
    Nonempty (BijectiveRMap 11548 (PackedPerm16k.permFn bench_11548_checked)) :=
  ⟨bench_11548_bijective⟩

end Bench11548

end LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity

end
