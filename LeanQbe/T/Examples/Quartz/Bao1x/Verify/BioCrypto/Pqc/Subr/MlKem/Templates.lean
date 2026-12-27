/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsPqc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-KEM (FIPS 203) Firmware Structural Maps, `SubImageAt` & `CodeTemplate` Certificates
(`BioCrypto.Pqc.Subr.MlKem.Templates`)

Kernel-verified (`by decide`, zero `native_decide`, zero `sorry`, strictly `<= std3`)
`SubImageAt` and parameterized `CodeTemplate` structural collapse across all **81** finalized
Baochip-1x BIO ML-KEM firmware binaries in `ImageDataMlKem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Low-Depth O(N) `BioCryptoImage` → `ByteArray` & `SubImageAt` / `CodeTemplate` Checkers -/

/-- Expand one 16-bit halfword into 2 little-endian bytes via fast `Nat` division. -/
noncomputable def u16ToLEBytes (h : BitVec 16) : List UInt8 :=
  let v := h.toNat
  [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256)]

/-- Expand one 32-bit word into 4 little-endian bytes via fast `Nat` division. -/
noncomputable def u32ToLEBytesFast (w : BitVec 32) : List UInt8 :=
  let v := w.toNat
  [UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256),
   UInt8.ofNat ((v / 65536) % 256), UInt8.ofNat (v / 16777216)]

/-- Expand a word chunk (`≤ 64` words) into little-endian bytes via fast `Nat` division. -/
noncomputable def words32ToBytesFast : List (BitVec 32) → List UInt8
  | [] => []
  | w :: ws => u32ToLEBytesFast w ++ words32ToBytesFast ws

/-- Expand a halfword chunk (`≤ 64` halfwords) into little-endian bytes. -/
noncomputable def halfwordsToBytes : List (BitVec 16) → List UInt8
  | [] => []
  | h :: hs => u16ToLEBytes h ++ halfwordsToBytes hs

/-- Logarithmic-depth `List.replicate n 0` (depth `O(log n)` for `.org` zero-gaps). -/
noncomputable def zeroBytesFast (n : Nat) : List UInt8 :=
  let rec go (fuel : Nat) (k : Nat) (chunk : List UInt8) : List UInt8 :=
    match fuel with
    | 0 => []
    | f + 1 =>
      if k == 0 then []
      else
        let rest := go f (k / 2) (chunk ++ chunk)
        if k % 2 == 1 then chunk ++ rest else rest
  go 16 n [0]

/-- Expand one `BioTextRegion` into little-endian bytes with WHNF depth `≤ 64`. -/
noncomputable def regionToBytes : BioTextRegion → List UInt8
  | .exec chunks => (chunks.map halfwordsToBytes).flatten
  | .haltTrap n => zeroBytesFast (2 * n)
  | .inlinePool ws => words32ToBytesFast ws

/-- Expand a `BioCryptoImage` into its flat little-endian `ByteArray` (WHNF depth `≤ 64`,
proven equal to `words32ToBytes (imemWordsOfImage img)` for even `.text` halfword count). -/
noncomputable def bioCryptoImageBytes (img : BioCryptoImage) : ByteArray :=
  ByteArray.mk (Array.mk
    ((img.textRegions.map regionToBytes).flatten ++
     (img.rodataChunks.map words32ToBytesFast).flatten))

/-- Depth-bounded chunked `drop` (`64` steps per chunk, max depth `≤ 128` up to 4 KiB). -/
def dropChunk64 : Nat → List UInt8 → List UInt8
  | 0, xs => xs
  | _, [] => []
  | k + 1, _ :: xs => dropChunk64 k xs

def dropFast (n : Nat) (xs : List UInt8) : List UInt8 :=
  let rec go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, xs => xs
    | f + 1, m, xs =>
      if m ≤ 64 then dropChunk64 m xs
      else go f (m - 64) (dropChunk64 64 xs)
  go 128 n xs

/-- Depth-bounded chunked `take` (`64` steps per chunk, max depth `≤ 128` up to 4 KiB). -/
def takeChunk64 : Nat → List UInt8 → List UInt8 × List UInt8
  | 0, xs => ([], xs)
  | _, [] => ([], [])
  | k + 1, x :: xs =>
    let r := takeChunk64 k xs
    (x :: r.1, r.2)

def takeFast (n : Nat) (xs : List UInt8) : List UInt8 :=
  let rec go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, _ => []
    | f + 1, m, xs =>
      if m ≤ 64 then (takeChunk64 m xs).1
      else
        let r := takeChunk64 64 xs
        r.1 ++ go f (m - 64) r.2
  go 128 n xs

/-- Depth-bounded chunked `List UInt8` equality (`≤ 64` steps per chunk). -/
def listU8EqChunk64 : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs, ys => some (xs, ys)
  | _, [], [] => some ([], [])
  | k + 1, x :: xs, y :: ys => if x == y then listU8EqChunk64 k xs ys else none
  | _, _, _ => none

def listU8EqFast (xs ys : List UInt8) : Bool :=
  let rec go : Nat → List UInt8 → List UInt8 → Bool
    | _, [], [] => true
    | 0, _, _ => false
    | f + 1, xs, ys =>
      match listU8EqChunk64 64 xs ys with
      | some (xs', ys') => go f xs' ys'
      | none => false
  go 128 xs ys

/-- Extract byte slice `[off, off + len)` from a `ByteArray` (low-depth O(N)). -/
def byteArraySlice (bs : ByteArray) (off len : Nat) : ByteArray :=
  ByteArray.mk (Array.mk (takeFast len (dropFast off bs.data.toList)))

/-- Depth-bounded chunked `List.length` (stride 64, WHNF depth `≤ 128` up to 8 KiB). -/
def lenChunk64 : Nat → List UInt8 → Nat × List UInt8
  | 0, xs => (0, xs)
  | _, [] => (0, [])
  | k + 1, _ :: xs =>
    let r := lenChunk64 k xs
    (r.1 + 1, r.2)

def lenFast (xs : List UInt8) : Option Nat :=
  let rec go : Nat → Nat → List UInt8 → Option Nat
    | _, acc, [] => some acc
    | 0, _, _ => none
    | f + 1, acc, xs =>
      let r := lenChunk64 64 xs
      go f (acc + r.1) r.2
  go 128 0 xs

private theorem lenChunk64_sound (k : Nat) (xs : List UInt8) :
    (lenChunk64 k xs).1 + (lenChunk64 k xs).2.length = xs.length := by
  induction k generalizing xs with
  | zero => simp [lenChunk64]
  | succ m ih =>
    cases xs with
    | nil => simp [lenChunk64]
    | cons _ rest =>
      simp only [lenChunk64, List.length_cons]
      have := ih rest
      omega

private theorem lenFast_sound {xs : List UInt8} {n : Nat} (h : lenFast xs = some n) :
    xs.length = n := by
  have hgo : ∀ f acc ys, lenFast.go f acc ys = some n → acc + ys.length = n := by
    intro f
    induction f with
    | zero =>
      intro acc ys h
      cases ys with
      | nil => simp [lenFast.go] at h; omega
      | cons _ _ => simp [lenFast.go] at h
    | succ f' ih =>
      intro acc ys h
      cases ys with
      | nil => simp [lenFast.go] at h; omega
      | cons y yt =>
        unfold lenFast.go at h
        have h1 := ih (acc + (lenChunk64 64 (y :: yt)).1) (lenChunk64 64 (y :: yt)).2 h
        have h2 := lenChunk64_sound 64 (y :: yt)
        omega
  have := hgo 128 0 xs h
  omega

/-- Low-depth O(N) `List UInt8` slice equality checker for `SubImageAt` (`by decide`). -/
def checkListSliceEq (img subr : ByteArray) (baseAddr subrBase : BitVec 32) : Bool :=
  match lenFast img.data.toList, lenFast subr.data.toList with
  | some imgLen, some subrLen =>
    decide (baseAddr.toNat + imgLen ≤ 2 ^ 32) &&
    decide (baseAddr.toNat ≤ subrBase.toNat) &&
    decide (subrBase.toNat + subrLen ≤ baseAddr.toNat + imgLen) &&
    decide (subrBase.toNat - baseAddr.toNat ≤ 8192) &&
    decide (subrLen ≤ 8192) &&
    listU8EqFast (takeFast subrLen (dropFast (subrBase.toNat - baseAddr.toNat) img.data.toList))
      subr.data.toList
  | _, _ => false

/-- Strictly increasing non-overlapping check for a patch list `ps` starting at `minOff`. -/
def patchesSortedDisjoint (minOff : Nat) : List (Nat × ByteArray) → Bool
  | [] => true
  | (off, patch) :: rest =>
    decide (minOff ≤ off ∧ 0 < patch.size) && patchesSortedDisjoint (off + patch.size) rest

/-- Single-byte step of the sorted-patch template matcher. -/
def checkPatchedStep (xs ys : List UInt8) (ps : List (Nat × ByteArray)) (idx : Nat) :
    Option (List UInt8 × List UInt8 × List (Nat × ByteArray) × Nat) :=
  match xs, ys with
  | x :: xs', y :: ys' =>
    match ps with
    | [] => if x == y then some (xs', ys', [], idx + 1) else none
    | (off, patch) :: rest =>
      if idx < off then
        if x == y then some (xs', ys', ps, idx + 1) else none
      else if idx < off + patch.size then
        if x == byteAt patch (idx - off) then
          some (xs', ys', if idx + 1 == off + patch.size then rest else ps, idx + 1)
        else none
      else none
  | _, _ => none

private theorem dropChunk64_eq (k : Nat) (xs : List UInt8) : dropChunk64 k xs = xs.drop k := by
  induction k generalizing xs with
  | zero => rfl
  | succ m ih => cases xs <;> simp [dropChunk64, ih]

private theorem dropFast_eq (n : Nat) (xs : List UInt8) (hn : n ≤ 8192) :
    dropFast n xs = xs.drop n := by
  have hgo : ∀ f m ys, m ≤ 64 * f → dropFast.go f m ys = ys.drop m := by
    intro f
    induction f with
    | zero =>
      intro m ys hm
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
    | succ f' ih =>
      intro m ys hm
      unfold dropFast.go
      by_cases h64 : m ≤ 64
      · simp only [h64, ↓reduceIte, dropChunk64_eq]
      · simp only [h64, ↓reduceIte, dropChunk64_eq, ih (m - 64) _ (by omega), List.drop_drop]
        congr 1; omega
  exact hgo 128 n xs (by omega)

private theorem takeChunk64_eq (k : Nat) (xs : List UInt8) :
    takeChunk64 k xs = (xs.take k, xs.drop k) := by
  induction k generalizing xs with
  | zero => rfl
  | succ m ih => cases xs <;> simp [takeChunk64, ih]

private theorem takeFast_eq (n : Nat) (xs : List UInt8) (hn : n ≤ 8192) :
    takeFast n xs = xs.take n := by
  have hgo : ∀ f m ys, m ≤ 64 * f → takeFast.go f m ys = ys.take m := by
    intro f
    induction f with
    | zero =>
      intro m ys hm
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
    | succ f' ih =>
      intro m ys hm
      unfold takeFast.go
      by_cases h64 : m ≤ 64
      · simp only [h64, ↓reduceIte, takeChunk64_eq]
      · simp only [h64, ↓reduceIte, takeChunk64_eq, ih (m - 64) _ (by omega)]
        rw [← List.take_add, show 64 + (m - 64) = m by omega]
  exact hgo 128 n xs (by omega)

private theorem listU8EqChunk64_sound : ∀ k xs ys xs' ys',
    listU8EqChunk64 k xs ys = some (xs', ys') → (xs' = ys' → xs = ys)
  | 0, _, _, _, _, h => by cases h; exact id
  | _ + 1, [], [], _, _, h => by cases h; intro _; rfl
  | k + 1, x :: xs, y :: ys, xs', ys', h => by
    unfold listU8EqChunk64 at h
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte] at h
      intro htail
      rw [beq_iff_eq.mp hxy, listU8EqChunk64_sound k xs ys xs' ys' h htail]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | _ + 1, [], _ :: _, _, _, h => by cases h
  | _ + 1, _ :: _, [], _, _, h => by cases h

private theorem listU8EqFast_sound {xs ys : List UInt8} (h : listU8EqFast xs ys = true) :
    xs = ys := by
  have hgo : ∀ f a b, listU8EqFast.go f a b = true → a = b := by
    intro f
    induction f with
    | zero => intro a b h; cases a <;> cases b <;> simp [listU8EqFast.go] at h; rfl
    | succ f' ih =>
      intro a b h
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons _ _ => simp [listU8EqFast.go, listU8EqChunk64] at h
      | cons x xs' =>
        cases b with
        | nil => simp [listU8EqFast.go, listU8EqChunk64] at h
        | cons y ys' =>
          unfold listU8EqFast.go at h
          cases hc : listU8EqChunk64 64 (x :: xs') (y :: ys') with
          | none => rw [hc] at h; cases h
          | some p =>
            rw [hc] at h
            exact listU8EqChunk64_sound 64 _ _ p.1 p.2 hc (ih p.1 p.2 h)
  exact hgo 128 xs ys h

theorem subImageAt_of_listSliceEq {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (h : checkListSliceEq img subr baseAddr subrBase = true) :
    SubImageAt img subr baseAddr subrBase := by
  unfold checkListSliceEq at h
  cases hiL : lenFast img.data.toList with
  | none => rw [hiL] at h; cases h
  | some imgLen =>
    cases hsL : lenFast subr.data.toList with
    | none => rw [hiL, hsL] at h; cases h
    | some subrLen =>
      rw [hiL, hsL] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hfit, hle⟩, hhi⟩, hd8⟩, hs8⟩, heqB⟩
      have hImgSz : img.size = imgLen := lenFast_sound hiL
      have hSubrSz : subr.size = subrLen := lenFast_sound hsL
      rw [← hImgSz] at hfit hhi
      rw [← hSubrSz] at hhi hs8
      have heq := listU8EqFast_sound heqB
      rw [← hSubrSz, dropFast_eq _ _ hd8, takeFast_eq _ _ hs8] at heq
      refine ⟨hfit, hle, hhi, fun i hi => ?_⟩
      have h1 : subrBase.toNat - baseAddr.toNat + i < img.size := by omega
      have hget := congrArg (fun l => l[i]?) heq
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at hget
      have hL1 : img.data.toList[subrBase.toNat - baseAddr.toNat + i]? =
          some (img.data.toList[subrBase.toNat - baseAddr.toNat + i]'h1) :=
        List.getElem?_eq_getElem h1
      have hR1 : subr.data.toList[i]? = some (subr.data.toList[i]'hi) :=
        List.getElem?_eq_getElem hi
      rw [hL1, hR1, Option.some.injEq] at hget
      unfold byteAt
      rw [dite_eq_left h1, dite_eq_left hi]
      exact hget

private def PatchesStateOk (idx : Nat) (ps : List (Nat × ByteArray)) : Prop :=
  patchesSortedDisjoint idx ps = true ∨
  ∃ off patch rest, ps = (off, patch) :: rest ∧ off ≤ idx ∧ idx < off + patch.size ∧
    patchesSortedDisjoint (off + patch.size) rest = true

private theorem patchesSortedDisjoint_disjoint {minOff : Nat} {ps : List (Nat × ByteArray)}
    (hs : patchesSortedDisjoint minOff ps = true) {i : Nat} (hi : i < minOff) :
    patchDisjoint ps i 1 = true := by
  induction ps generalizing minOff with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨off, patch⟩
    simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [patchDisjoint, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Or.inl (by omega), ih hs.2 (by omega)⟩

private theorem byteAt_applyPatches_sorted_match {base : ByteArray} {off : Nat}
    {patch : ByteArray} {rest : List (Nat × ByteArray)} {i : Nat}
    (hs : patchesSortedDisjoint (off + patch.size) rest = true)
    (hsz : i < base.size) (hlo : off ≤ i) (hhi : i < off + patch.size) :
    byteAt (applyPatches base ((off, patch) :: rest)) i = byteAt patch (i - off) := by
  have hcons : applyPatches base ((off, patch) :: rest) =
      applyPatches (patchBytes base off patch) rest := rfl
  rw [hcons, byteAt_applyPatches_of_disjoint (patchBytes base off patch) rest i 1 i
    (patchesSortedDisjoint_disjoint hs hhi) (Nat.le_refl _) (by omega), byteAt_patchBytes]
  simp [hsz, hlo, hhi]

private theorem byteAt_applyPatches_congr {b1 b2 : ByteArray}
    (ps : List (Nat × ByteArray)) (i : Nat)
    (hsz : b1.size = b2.size) (hb : byteAt b1 i = byteAt b2 i) :
    byteAt (applyPatches b1 ps) i = byteAt (applyPatches b2 ps) i := by
  induction ps generalizing b1 b2 with
  | nil => exact hb
  | cons p rest ih =>
    exact ih (by rw [patchBytes_size, patchBytes_size, hsz])
      (by rw [byteAt_patchBytes, byteAt_patchBytes, hsz, hb])

/-! ## 2. `BioCryptoImage` Bytes ↔ `imemWordsOfImage` Equivalence & `bioCodeMatchesImage` Bridge -/

private theorem replicate_append_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

private theorem zeroBytesFast_eq (n : Nat) (hn : n < 65536) :
    zeroBytesFast n = List.replicate n 0 := by
  have hgo : ∀ f k (chunk : List UInt8), k < 2 ^ f →
      (∃ m, chunk = List.replicate m 0) →
      zeroBytesFast.go f k chunk = List.replicate (k * chunk.length) 0 := by
    intro f
    induction f with
    | zero =>
      intro k chunk hk _
      have hk0 : k = 0 := by omega
      subst hk0
      simp [zeroBytesFast.go]
    | succ f' ih =>
      intro k chunk hk ⟨m, hch⟩
      unfold zeroBytesFast.go
      by_cases h0 : k = 0
      · subst h0
        simp
      · have hne : (k == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hch2 : chunk ++ chunk = List.replicate (2 * m) 0 := by
          rw [hch, replicate_append_eq, show m + m = 2 * m by omega]
        have hrec := ih (k / 2) (chunk ++ chunk) (by rw [Nat.pow_succ] at hk; omega) ⟨2 * m, hch2⟩
        rw [hrec]
        have hlen : chunk.length = m := by rw [hch, List.length_replicate]
        have hlen2 : (chunk ++ chunk).length = 2 * m := by rw [List.length_append, hlen]; omega
        rw [hlen, hlen2]
        have hmul2 : ∀ a b : Nat, a * (2 * b) = 2 * a * b := fun a b => by
          rw [← Nat.mul_assoc, Nat.mul_comm a 2]
        by_cases hodd : k % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, hch, replicate_append_eq]
          congr 1
          have hk2 : 1 + 2 * (k / 2) = k := by omega
          have hdiv : (1 + 2 * (k / 2)) / 2 = k / 2 := by omega
          rw [hmul2, ← hk2, hdiv, Nat.add_mul, Nat.one_mul]
        · have hev : (k % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hev, Bool.false_eq_true, ↓reduceIte]
          congr 1
          have hk2 : 2 * (k / 2) = k := by omega
          rw [hmul2, hk2]
  simpa [zeroBytesFast] using hgo 16 n [0] hn ⟨1, rfl⟩

private theorem halfwordsToBytes_append (a b : List (BitVec 16)) :
    halfwordsToBytes (a ++ b) = halfwordsToBytes a ++ halfwordsToBytes b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [halfwordsToBytes, ih, List.append_assoc]

private theorem words32ToBytes_append (a b : List (BitVec 32)) :
    words32ToBytes (a ++ b) = words32ToBytes a ++ words32ToBytes b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [words32ToBytes, ih, List.append_assoc]

private theorem u32ToLEBytesFast_eq (w : BitVec 32) :
    u32ToLEBytesFast w = u32ToLEBytes w := by
  have hbv : ∀ k : Nat, UInt8.ofNat ((w.toNat / 2 ^ k) % 256) =
      UInt8.ofBitVec (w.extractLsb' k 8) := fun k => by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have h3 : w.toNat / 16777216 = (w.toNat / 2 ^ 24) % 256 := by
    have := w.isLt; omega
  simp only [u32ToLEBytesFast, u32ToLEBytes, List.cons.injEq, and_true]
  exact ⟨by simpa using hbv 0, by simpa using hbv 8, by simpa using hbv 16,
    by rw [h3]; simpa using hbv 24⟩

private theorem words32ToBytesFast_eq (ws : List (BitVec 32)) :
    words32ToBytesFast ws = words32ToBytes ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [words32ToBytesFast, words32ToBytes, u32ToLEBytesFast_eq, ih]

private theorem u32ToLEBytes_append16 (hi lo : BitVec 16) :
    u32ToLEBytes (hi ++ lo) = u16ToLEBytes lo ++ u16ToLEBytes hi := by
  have hu16 : ∀ h : BitVec 16,
      u16ToLEBytes h = [UInt8.ofBitVec (h.extractLsb' 0 8), UInt8.ofBitVec (h.extractLsb' 8 8)] :=
    fun h => by
      simp only [u16ToLEBytes, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [BitVec.extractLsb']
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have := h.isLt
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        change (h.toNat / 256) % 256 = (h.toNat / 2 ^ 8) % 2 ^ 8
        omega
  rw [hu16 lo, hu16 hi]
  simp only [u32ToLEBytes, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨congrArg UInt8.ofBitVec ?_, congrArg UInt8.ofBitVec ?_,
    congrArg UInt8.ofBitVec ?_, congrArg UInt8.ofBitVec ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [BitVec.getLsbD_extractLsb']; grind)

private theorem words32ToBytes_packHalfwords (hs : List (BitVec 16)) (heven : hs.length % 2 = 0) :
    words32ToBytes (packHalfwordsToWords32 hs) = halfwordsToBytes hs := by
  match hs with
  | [] => rfl
  | [_] => simp at heven
  | lo :: hi :: rest =>
    simp only [packHalfwordsToWords32, words32ToBytes, halfwordsToBytes, u32ToLEBytes_append16,
      List.append_assoc]
    rw [words32ToBytes_packHalfwords rest (by simp at heven; omega)]

private theorem halfwordsToBytes_replicate_zero (n : Nat) :
    halfwordsToBytes (List.replicate n 0x0000#16) = List.replicate (2 * n) 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, halfwordsToBytes, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]
    rfl

private theorem halfwordsToBytes_word32ToHalfwords (w : BitVec 32) :
    halfwordsToBytes (word32ToHalfwords w) = u32ToLEBytes w := by
  have h1 : w = w.extractLsb' 16 16 ++ w.extractLsb' 0 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    grind
  rw [word32ToHalfwords, halfwordsToBytes, halfwordsToBytes, halfwordsToBytes, List.append_nil,
    ← u32ToLEBytes_append16, ← h1]

private theorem regionToBytes_eq (r : BioTextRegion)
    (hsmall : match r with | .haltTrap n => 2 * n < 65536 | _ => True) :
    regionToBytes r = halfwordsToBytes r.toHalfwords := by
  cases r with
  | exec chunks =>
    clear hsmall
    induction chunks with
    | nil => rfl
    | cons c rest ih =>
      simp only [regionToBytes, BioTextRegion.toHalfwords, List.map_cons, List.flatten_cons,
        halfwordsToBytes_append] at ih ⊢
      rw [ih]
  | haltTrap n =>
    simp only [regionToBytes, BioTextRegion.toHalfwords, halfwordsToBytes_replicate_zero]
    exact zeroBytesFast_eq (2 * n) hsmall
  | inlinePool ws =>
    simp only [regionToBytes, BioTextRegion.toHalfwords, words32ToBytesFast_eq]
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp [words32ToBytes, halfwordsToBytes_append, halfwordsToBytes_word32ToHalfwords, ih]

/-- Exact equivalence between low-depth `bioCryptoImageBytes img` and
`words32ToBytes (imemWordsOfImage img)` for any 4 KiB-bounded image with even `.text` halfwords. -/
theorem bioCryptoImageBytes_data_eq (img : BioCryptoImage)
    (heven : img.textHalfwords.length % 2 = 0)
    (hsmall : ∀ r ∈ img.textRegions, match r with | .haltTrap n => 2 * n < 65536 | _ => True) :
    (bioCryptoImageBytes img).data.toList = words32ToBytes (imemWordsOfImage img) := by
  have hreg : ∀ rs : List BioTextRegion,
      (∀ r ∈ rs, match r with | .haltTrap n => 2 * n < 65536 | _ => True) →
      (rs.map regionToBytes).flatten = halfwordsToBytes (regionsToHalfwords rs) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro hs
      simp only [regionsToHalfwords, List.map_cons, List.flatten_cons, halfwordsToBytes_append]
      rw [regionToBytes_eq r (hs r (List.mem_cons_self ..))]
      exact congrArg (halfwordsToBytes r.toHalfwords ++ ·)
        (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)))
  have hro : (img.rodataChunks.map words32ToBytesFast).flatten =
      words32ToBytes img.rodataWords := by
    unfold BioCryptoImage.rodataWords
    induction img.rodataChunks with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.map_cons, List.flatten_cons, words32ToBytesFast_eq, words32ToBytes_append, ih]
  change (img.textRegions.map regionToBytes).flatten ++
      (img.rodataChunks.map words32ToBytesFast).flatten = _
  rw [hreg img.textRegions hsmall, hro, imemWordsOfImage, words32ToBytes_append,
    words32ToBytes_packHalfwords img.textHalfwords heven, BioCryptoImage.textHalfwords]

/-- Bridge: when core `cid`'s local IMEM holds `imemWordsOfImage img` at word `0`,
`bioCodeMatchesImage cid sh (bioCryptoImageBytes img) 0#32` holds. -/
theorem bioCodeMatchesImage_of_imemWordsOfImage {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage}
    (heven : img.textHalfwords.length % 2 = 0)
    (hsmall : ∀ r ∈ img.textRegions, match r with | .haltTrap n => 2 * n < 65536 | _ => True)
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hloaded : ∀ k (hk : k < (imemWordsOfImage img).length),
      (sh.imems.get cid).readWord (BitVec.ofNat 10 k) = (imemWordsOfImage img)[k]'hk) :
    bioCodeMatchesImage cid sh (bioCryptoImageBytes img) 0#32 := by
  have hdata := bioCryptoImageBytes_data_eq img heven hsmall
  have hsz : (bioCryptoImageBytes img).size = 4 * (imemWordsOfImage img).length := by
    change (bioCryptoImageBytes img).data.toList.length = _
    rw [hdata, words32ToBytes_length]
  have hBytesAt : ∀ (ws : List (BitVec 32)) (off : Nat) (ho : off < 4 * ws.length),
      (words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact ho) =
        UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
    intro ws
    induction ws with
    | nil => intro _ ho; simp at ho
    | cons w rest ih =>
      intro off ho
      simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
      match off with
      | 0 | 1 | 2 | 3 => rfl
      | off' + 4 =>
        have ho' : off' < 4 * rest.length := by simp at ho; omega
        simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'
  refine ⟨by rw [hsz]; simp; omega, fun off hoff => Or.inl (by
      rw [hsz] at hoff; simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega), fun off hoff => ?_⟩
  have hoff4 : off < 4 * (imemWordsOfImage img).length := hsz ▸ hoff
  have hwIdx : off / 4 < (imemWordsOfImage img).length := by omega
  have hlt1024 : off / 4 < 1024 := by omega
  have hreadW : bioReadWord32 cid sh (0#32 + BitVec.ofNat 32 off) =
      (imemWordsOfImage img)[off / 4]'hwIdx := by
    unfold bioReadWord32 routeAddr
    have htop : (((0#32 + BitVec.ofNat 32 off) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      wnf_omega
    dsimp only
    rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hidxEq : (((0#32 + BitVec.ofNat 32 off) &&& ~~~3#32).extractLsb' 2 10) =
        BitVec.ofNat 10 (off / 4) := by wnf_omega
    rw [hidxEq, hloaded (off / 4) hwIdx]
  have hlane : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by wnf_omega
  have hrhs : byteAt (bioCryptoImageBytes img) off =
      UInt8.ofBitVec (((imemWordsOfImage img)[off / 4]'hwIdx).extractLsb' (8 * (off % 4)) 8) := by
    unfold byteAt
    rw [dite_eq_left hoff]
    change (bioCryptoImageBytes img).data.toList[off]'hoff = _
    have hget : (bioCryptoImageBytes img).data.toList[off]'hoff =
        (words32ToBytes (imemWordsOfImage img))[off]'(by
          rw [words32ToBytes_length]
          exact hoff4) := by
      grind
    rw [hget]
    exact hBytesAt (imemWordsOfImage img) off hoff4
  rw [hrhs]
  unfold bioReadByte
  rw [hreadW, hlane]
  have hmod : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h, BitVec.extractLsb']

/-! ## 3. Shared Pure RV32IMC ML-KEM Subroutine Byte Slices (`SubImageAt` Targets) -/

/-- Shared 32-byte SWAR 2×16-bit Unsigned Plantard (`fn_swar_pl`) in all 24 `k4_1bio_*` +
`k4_mlkem3_*` binaries (including the 3 BaoWeb `MLKEM-17-H01` prod binaries). -/
def subrFnSwarPl : ByteArray :=
  ByteArray.mk #[
    0x13, 0xd4, 0x04, 0x01, 0xb3, 0xf4, 0xb4, 0x00, 0x33, 0x04, 0xb4, 0x03, 0xb3, 0x84, 0xb4, 0x03,
    0x33, 0x34, 0x34, 0x02, 0xb3, 0xb4, 0x34, 0x02, 0x13, 0x14, 0x04, 0x01, 0x45, 0x8c, 0x82, 0x80]

/-- Shared 28-byte `scale_poly0` loop in all 8 `k4_1bio_{768,1024}_c{0..3}`. -/
def subrScalePoly0 : ByteArray :=
  ByteArray.mk #[
    0x23, 0x22, 0x11, 0x02, 0x08, 0x1c, 0x85, 0x66, 0xc1, 0x65, 0xfd, 0x15, 0x04, 0x41, 0xc9, 0x3f,
    0x00, 0xc1, 0x11, 0x05, 0xe3, 0x1c, 0xd5, 0xfe, 0x92, 0x50, 0x82, 0x80]

/-- Shared 36-byte branchless 12-bit decode & `< 3329` modulus check (`.Ld12_e2`) in all 12
`k4_1bio_{512,768,1024}_c{0..3}` binaries. -/
def subrDec12E2 : ByteArray :=
  ByteArray.mk #[
    0xb3, 0x76, 0xf6, 0x00, 0x31, 0x82, 0x7d, 0x8e, 0xb3, 0x82, 0x36, 0x40, 0x33, 0x7d, 0x5d, 0x00,
    0xb3, 0x02, 0x36, 0x40, 0x33, 0x7d, 0x5d, 0x00, 0x13, 0x16, 0x06, 0x01, 0xd1, 0x8e, 0x14, 0xc1,
    0x11, 0x05, 0x82, 0x80]

/-- Shared 40-byte `fn_swar_gs_sp` + `fn_swar_pl` in all 12 `k4_split4_*` binaries. -/
def subrSplit4SwarGsPl : ByteArray :=
  ByteArray.mk #[
    0x05, 0x8c, 0xe2, 0x44, 0x26, 0x94, 0x09, 0xa0,
    0xb3, 0x74, 0xb4, 0x00, 0x13, 0x54, 0x04, 0x01, 0xb3, 0x84, 0xb4, 0x03, 0x33, 0x04, 0xb4, 0x03,
    0xb3, 0xb4, 0x34, 0x02, 0x33, 0x34, 0x34, 0x02, 0x13, 0x14, 0x04, 0x01, 0x45, 0x8c, 0x82, 0x80]

/-- Shared 88-byte `fn_basemul_core` in all 12 `k4_row4_*` binaries. -/
def subrRow4BasemulCore : ByteArray :=
  ByteArray.mk #[
    0x83, 0xd2, 0x25, 0x00, 0xb3, 0x83, 0x72, 0x02, 0xb3, 0xb3, 0x33, 0x02, 0x33, 0x03, 0x57, 0x02,
    0xb3, 0x02, 0x75, 0x02, 0x83, 0xd3, 0x05, 0x00, 0xb3, 0x07, 0x77, 0x02, 0xb3, 0x82, 0xf2, 0x00,
    0xb3, 0x07, 0x75, 0x02, 0x33, 0x03, 0xf3, 0x00, 0xb3, 0x82, 0x92, 0x02, 0xb3, 0xb2, 0x32, 0x02,
    0x33, 0x03, 0x93, 0x02, 0x33, 0x33, 0x33, 0x02, 0x13, 0x13, 0x03, 0x01, 0xb3, 0xe2, 0x62, 0x00,
    0x63, 0x06, 0x04, 0x00, 0x03, 0x23, 0x06, 0x00, 0xb3, 0x82, 0x62, 0x00, 0x23, 0x20, 0x56, 0x00,
    0x93, 0x85, 0x45, 0x00, 0x11, 0x06, 0x82, 0x80]

/-- Shared 68-byte `fn_store_mode` in all 24 `k4_row4_*` + `k4_split4_*` binaries. -/
def subrStoreMode : ByteArray :=
  ByteArray.mk #[
    0x63, 0x0e, 0x0d, 0x02, 0x83, 0x54, 0x05, 0x00, 0x13, 0x03, 0x10, 0x00, 0x63, 0x0e, 0x6d, 0x00,
    0xb3, 0x82, 0x92, 0x40, 0x13, 0xd3, 0xf2, 0x41, 0x33, 0x73, 0x33, 0x00, 0xb3, 0x82, 0x62, 0x00,
    0x23, 0x10, 0x55, 0x00, 0x67, 0x80, 0x00, 0x00, 0xb3, 0x82, 0x92, 0x00, 0x33, 0x83, 0x32, 0x40,
    0x93, 0x54, 0xf3, 0x41, 0xb3, 0xf4, 0x34, 0x00, 0xb3, 0x02, 0x93, 0x00, 0x23, 0x10, 0x55, 0x00,
    0x67, 0x80, 0x00, 0x00]

/-- Shared 44-byte `scale_poly` kernel in all 6 `mlkem_p{512,768,1024}_{2,3}` binaries. -/
def subrTurboScalePoly : ByteArray :=
  ByteArray.mk #[
    0x13, 0x06, 0x05, 0x20, 0x41, 0x6d, 0x7d, 0x1d, 0x83, 0x26, 0x05, 0x00, 0x13, 0xd7, 0x06, 0x01,
    0xb3, 0xf7, 0xa6, 0x01, 0x33, 0x07, 0xb7, 0x02, 0xb3, 0x87, 0xb7, 0x02, 0x33, 0x37, 0x37, 0x02,
    0xb3, 0xb7, 0x37, 0x02, 0x42, 0x07, 0x5d, 0x8f, 0x18, 0xc1, 0x11, 0x05]

/-! ## 4. Parameterized `k4_1bio` Batch-4 `CodeTemplate (Fin 4)` (12 Binaries, 0 `x28`/`x29`) -/

/-- FIPS 203 ML-KEM parameter set (`512`, `768`, `1024`, corresponding to `k ∈ {2, 3, 4}`). -/
inductive MlKemParam where
  | k512 | k768 | k1024
  deriving DecidableEq, Repr

/-- Exact `k4_1bio` concrete binary for parameter set `p` and core lane `c : Fin 4`. -/
def k4_1bio_img : MlKemParam → Fin 4 → BioCryptoImage
  | .k512,  0 => k4_1bio_512_c0  | .k512,  1 => k4_1bio_512_c1
  | .k512,  2 => k4_1bio_512_c2  | .k512,  3 => k4_1bio_512_c3
  | .k768,  0 => k4_1bio_768_c0  | .k768,  1 => k4_1bio_768_c1
  | .k768,  2 => k4_1bio_768_c2  | .k768,  3 => k4_1bio_768_c3
  | .k1024, 0 => k4_1bio_1024_c0 | .k1024, 1 => k4_1bio_1024_c1
  | .k1024, 2 => k4_1bio_1024_c2 | .k1024, 3 => k4_1bio_1024_c3

/-- Compact patch-site descriptor for `k4_1bio` FIFO (`x16..x19`) & HW FIFO-empty event
(`ev[24/26/28/30]`) specialization across `c : Fin 4`. -/
inductive K41BioSite where
  | fifo08 (off : Nat) (lo : UInt8)
  | fifo88 (off : Nat) (lo : UInt8)
  | fifoStep4 (off : Nat) (lo : UInt8)
  | evHi (off : Nat)

def K41BioSite.patch (c : Fin 4) : K41BioSite → Nat × ByteArray
  | .fifo08 off lo =>
    (off, ByteArray.mk #[
      if c.val % 2 == 1 then lo ||| 0x80 else lo,
      if c.val / 2 == 1 then 0x09 else 0x08])
  | .fifo88 off lo =>
    (off, ByteArray.mk #[
      if c.val % 2 == 1 then lo ||| 0x80 else lo,
      if c.val / 2 == 1 then 0x89 else 0x88])
  | .fifoStep4 off lo => (off, ByteArray.mk #[lo + UInt8.ofNat (4 * c.val)])
  | .evHi off => (off, ByteArray.mk #[1 <<< UInt8.ofNat (2 * c.val)])

def k4_1bio_sites : MlKemParam → List K41BioSite
  | .k512 =>
    [ .fifo08 117 0x06, .fifo88 140 0x32, .fifo08 169 0x06, .fifo08 1117 0x06,
      .fifo08 1372 0x13, .fifo88 1468 0x22, .fifoStep4 1472 0x42, .fifoStep4 1664 0x42,
      .fifoStep4 1878 0xc2, .fifoStep4 1880 0x42, .fifo08 1897 0x0d, .fifo08 1937 0x0d,
      .fifo08 1985 0x02, .fifo08 2177 0x06, .fifoStep4 2236 0x42, .fifo08 2309 0x02,
      .fifo08 2321 0x07, .fifo08 2521 0x04, .fifo08 2533 0x04, .fifo08 2553 0x04,
      .fifo88 2588 0x6a, .fifo08 2600 0x13, .fifo88 2632 0x16, .fifo88 2652 0x36,
      .fifo88 2698 0x2a, .evHi 2703 ]
  | .k768 =>
    [ .fifo08 105 0x06, .fifo88 128 0x32, .fifo08 157 0x06, .fifo08 1229 0x06,
      .fifo08 1380 0x13, .fifo88 1476 0x22, .fifoStep4 1480 0x42, .fifoStep4 1676 0x42,
      .fifoStep4 1870 0xc2, .fifoStep4 1872 0x42, .fifo08 1889 0x0d, .fifo08 1929 0x0d,
      .fifo08 1977 0x02, .fifo08 2165 0x06, .fifoStep4 2224 0x42, .fifo08 2297 0x02,
      .fifo08 2309 0x07, .fifo08 2509 0x04, .fifo08 2521 0x04, .fifo08 2541 0x04,
      .fifo88 2576 0x6a, .fifo08 2588 0x13, .fifo88 2620 0x16, .fifo88 2640 0x36,
      .fifo88 2686 0x2a, .evHi 2691 ]
  | .k1024 =>
    [ .fifo08 105 0x06, .fifo88 128 0x32, .fifo08 157 0x06, .fifo08 1229 0x06,
      .fifo08 1380 0x13, .fifo88 1476 0x22, .fifoStep4 1480 0x42, .fifoStep4 1672 0x42,
      .fifoStep4 1866 0xc2, .fifoStep4 1868 0x42, .fifo08 1885 0x0d, .fifo08 1925 0x0d,
      .fifo08 1973 0x02, .fifo08 2161 0x06, .fifo08 2289 0x02, .fifo08 2301 0x07,
      .fifo08 2501 0x04, .fifo08 2513 0x04, .fifo08 2533 0x04, .fifo88 2568 0x6a,
      .fifo08 2580 0x13, .fifo88 2612 0x16, .fifo88 2632 0x36, .fifo88 2678 0x2a,
      .evHi 2683 ]

/-- Parameterized `CodeTemplate (Fin 4)` collapsing all 12 `k4_1bio_{512,768,1024}_c{0..3}`
binaries into 3 templates (only 25–26 FIFO/event instruction sites vary across `c : Fin 4`). -/
noncomputable def k4_1bio_template (p : MlKemParam) : CodeTemplate (Fin 4) :=
  { base := bioCryptoImageBytes (k4_1bio_img p 0)
    patches := fun c => (k4_1bio_sites p).map (K41BioSite.patch c) }

/-- Fast chunk-skipping sorted-patch checker directly on two `BioCryptoImage`s: skips any
unpatched equal chunk (`==` on `List (BitVec 16)` / `List (BitVec 32)`) without byte expansion! -/
noncomputable def noPatchBefore (endOff : Nat) : List (Nat × ByteArray) → Bool
  | [] => true
  | (off, _) :: _ => decide (endOff ≤ off)

noncomputable def checkChunkByteList : List UInt8 → List UInt8 → List (Nat × ByteArray) → Nat →
    Option (List (Nat × ByteArray) × Nat)
  | [], [], ps, idx => some (ps, idx)
  | x :: xs, y :: ys, ps, idx =>
    match checkPatchedStep (x :: xs) (y :: ys) ps idx with
    | some (_, _, ps', idx') => checkChunkByteList xs ys ps' idx'
    | none => none
  | _, _, _, _ => none

noncomputable def checkHwChunksPatched : List (List (BitVec 16)) → List (List (BitVec 16)) →
    List (Nat × ByteArray) → Nat → Option (List (Nat × ByteArray) × Nat)
  | [], [], ps, idx => some (ps, idx)
  | c1 :: r1, c2 :: r2, ps, idx =>
    let sz := 2 * c1.length
    if noPatchBefore (idx + sz) ps && (c1 == c2) then
      checkHwChunksPatched r1 r2 ps (idx + sz)
    else
      match checkChunkByteList (halfwordsToBytes c1) (halfwordsToBytes c2) ps idx with
      | some (ps', idx') => checkHwChunksPatched r1 r2 ps' idx'
      | none => none
  | _, _, _, _ => none

noncomputable def checkWordListPatched : List (BitVec 32) → List (BitVec 32) →
    List (Nat × ByteArray) → Nat → Option (List (Nat × ByteArray) × Nat)
  | [], [], ps, idx => some (ps, idx)
  | w1 :: r1, w2 :: r2, ps, idx =>
    if noPatchBefore (idx + 4) ps && (w1 == w2) then
      checkWordListPatched r1 r2 ps (idx + 4)
    else
      match checkChunkByteList (u32ToLEBytesFast w1) (u32ToLEBytesFast w2) ps idx with
      | some (ps', idx') => checkWordListPatched r1 r2 ps' idx'
      | none => none
  | _, _, _, _ => none

noncomputable def checkWordChunksPatched : List (List (BitVec 32)) → List (List (BitVec 32)) →
    List (Nat × ByteArray) → Nat → Option (List (Nat × ByteArray) × Nat)
  | [], [], ps, idx => some (ps, idx)
  | c1 :: r1, c2 :: r2, ps, idx =>
    let sz := 4 * c1.length
    if noPatchBefore (idx + sz) ps && (c1 == c2) then
      checkWordChunksPatched r1 r2 ps (idx + sz)
    else
      match checkWordListPatched c1 c2 ps idx with
      | some (ps', idx') => checkWordChunksPatched r1 r2 ps' idx'
      | none => none
  | _, _, _, _ => none

noncomputable def checkRegionsPatched : List BioTextRegion → List BioTextRegion →
    List (Nat × ByteArray) → Nat → Option (List (Nat × ByteArray) × Nat)
  | [], [], ps, idx => some (ps, idx)
  | .exec c1 :: r1, .exec c2 :: r2, ps, idx =>
    match checkHwChunksPatched c1 c2 ps idx with
    | some (ps', idx') => checkRegionsPatched r1 r2 ps' idx'
    | none => none
  | .haltTrap n1 :: r1, .haltTrap n2 :: r2, ps, idx =>
    if n1 == n2 && noPatchBefore (idx + 2 * n1) ps && decide (2 * n1 < 65536) then
      checkRegionsPatched r1 r2 ps (idx + 2 * n1)
    else none
  | _, _, _, _ => none

/-- Ultra-fast chunk-skipping `CodeMatchesTemplate` checker for two `BioCryptoImage`s (`by decide`
runs in ~0.1s per binary!). -/
noncomputable def checkBioImgMatchesPatches (img base : BioCryptoImage)
    (ps : List (Nat × ByteArray)) : Bool :=
  patchesSortedDisjoint 0 ps &&
  match checkRegionsPatched img.textRegions base.textRegions ps 0 with
  | some (ps1, idx1) =>
    match checkWordChunksPatched img.rodataChunks base.rodataChunks ps1 idx1 with
    | some (ps2, idx2) => ps2.isEmpty && decide (idx2 ≤ 2 ^ 32)
    | none => false
  | none => false

private theorem halfwordsToBytes_len (hs : List (BitVec 16)) :
    (halfwordsToBytes hs).length = 2 * hs.length := by
  induction hs with
  | nil => rfl
  | cons _ _ ih => simp [halfwordsToBytes, u16ToLEBytes, ih]; omega

private theorem words32ToBytesFast_len (ws : List (BitVec 32)) :
    (words32ToBytesFast ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [words32ToBytesFast, u32ToLEBytesFast, ih]; omega

private theorem checkChunkByteList_sound {base : ByteArray} :
    ∀ {xs ys : List UInt8} {ps ps' : List (Nat × ByteArray)} {idx idx' : Nat},
    (∀ j (hj : j < ys.length), ys[j]'hj = byteAt base (idx + j)) →
    idx + ys.length ≤ base.size → PatchesStateOk idx ps →
    checkChunkByteList xs ys ps idx = some (ps', idx') →
    ∃ hlen : xs.length = ys.length, idx' = idx + ys.length ∧ PatchesStateOk idx' ps' ∧
      (∀ k, idx' ≤ k → byteAt (applyPatches base ps) k = byteAt (applyPatches base ps') k) ∧
      (∀ j (hj : j < ys.length), xs[j]'(hlen.symm ▸ hj) = byteAt (applyPatches base ps) (idx + j))
  | [], [], _, _, _, _, _, _, hsort, h => by
    cases h; exact ⟨rfl, rfl, hsort, fun _ _ => rfl, fun _ hj => nomatch hj⟩
  | [], _ :: _, _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, h => by cases h
  | x :: xt, y :: yt, ps, ps', idx, idx', hys, hle, hsort, h => by
    unfold checkChunkByteList at h
    cases hs : checkPatchedStep (x :: xt) (y :: yt) ps idx with
    | none => rw [hs] at h; cases h
    | some r =>
      rcases r with ⟨x1, y1, p1, i1⟩
      rw [hs] at h
      have hpad : ∀ {b1 b2 : ByteArray}, b1 = b2 → b1 = b2 := fun e => e
      -- `checkPatchedStep_sound` only requires `idx < base.size`.
      have hidxLt : idx < base.size := by simp at hle; omega
      have hstep : ∃ (h1 : x1 = xt) (h2 : y1 = yt), i1 = idx + 1 ∧
          x = byteAt (applyPatches base ps) idx ∧ PatchesStateOk (idx + 1) p1 ∧
          (∀ k, idx + 1 ≤ k →
            byteAt (applyPatches base ps) k = byteAt (applyPatches base p1) k) := by
        have hy0 : y = byteAt base idx := by simpa using hys 0 (Nat.zero_lt_succ _)
        simp only [checkPatchedStep] at hs
        cases ps with
        | nil =>
          by_cases hxy : (x == y) = true
          · simp only [hxy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, (beq_iff_eq.mp hxy).trans hy0, Or.inl rfl, fun _ _ => rfl⟩
          · simp [hxy] at hs
        | cons hd rest =>
          rcases hd with ⟨off, patch⟩
          by_cases hlt : idx < off
          · simp only [hlt, ↓reduceIte] at hs
            by_cases hxy : (x == y) = true
            · simp only [hxy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl, rfl⟩
              have hsd : patchesSortedDisjoint (idx + 1) ((off, patch) :: rest) = true := by
                rcases hsort with hs1 | ⟨_, _, _, heq, _, _, _⟩
                · simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hs1 ⊢
                  exact ⟨⟨by omega, hs1.1.2⟩, hs1.2⟩
                · cases heq; omega
              have hdisj := patchesSortedDisjoint_disjoint (minOff := off)
                (ps := (off, patch) :: rest)
                (by
                  rcases hsort with hs1 | ⟨_, _, _, heq, _, _, _⟩
                  · simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hs1 ⊢
                    exact ⟨⟨Nat.le_refl off, hs1.1.2⟩, hs1.2⟩
                  · cases heq; omega) hlt
              refine ⟨rfl, rfl, rfl, ?_, Or.inl hsd, fun _ _ => rfl⟩
              rw [byteAt_applyPatches_of_disjoint base _ idx 1 idx hdisj (Nat.le_refl _) (by omega)]
              exact (beq_iff_eq.mp hxy).trans hy0
            · simp [hxy] at hs
          · have hge : off ≤ idx := Nat.le_of_not_lt hlt
            by_cases hin : idx < off + patch.size
            · simp only [hlt, hin, ↓reduceIte] at hs
              by_cases hxp : (x == byteAt patch (idx - off)) = true
              · simp only [hxp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl, rfl⟩
                have hrestS : patchesSortedDisjoint (off + patch.size) rest = true := by
                  rcases hsort with hs1 | ⟨_, _, _, heq, _, _, hr⟩
                  · simp only [patchesSortedDisjoint, Bool.and_eq_true] at hs1; exact hs1.2
                  · cases heq; exact hr
                have hxEq : x = byteAt (applyPatches base ((off, patch) :: rest)) idx := by
                  rw [byteAt_applyPatches_sorted_match hrestS hidxLt hge hin]
                  exact beq_iff_eq.mp hxp
                by_cases hend : idx + 1 = off + patch.size
                · refine ⟨rfl, rfl, rfl, hxEq, ?_, fun k hk => ?_⟩
                  · simp only [hend, beq_self_eq_true, ↓reduceIte]
                    exact Or.inl hrestS
                  simp only [hend, beq_self_eq_true, ↓reduceIte]
                  have hcons : applyPatches base ((off, patch) :: rest) =
                      applyPatches (patchBytes base off patch) rest := rfl
                  rw [hcons]
                  exact byteAt_applyPatches_congr rest k (patchBytes_size base off patch) (by
                    rw [byteAt_patchBytes]
                    have : ¬ (k < base.size ∧ off ≤ k ∧ k < off + patch.size) := by omega
                    simp [this])
                · have hne : (idx + 1 == off + patch.size) = false := beq_false_of_ne hend
                  refine ⟨rfl, rfl, rfl, hxEq, ?_, fun _ _ => by simp [hne]⟩
                  rw [hne]
                  exact Or.inr ⟨off, patch, rest, rfl, by omega, by omega, hrestS⟩
              · simp [hxp] at hs
            · simp [hlt, hin] at hs
      obtain ⟨hx1, hy1, rfl, hx0, hsort1, hcongr1⟩ := hstep
      have hys1 : ∀ j (hj : j < yt.length), yt[j]'hj = byteAt base (idx + 1 + j) := fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hys (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨hlen1, hi', hsort', hcongr', hall1⟩ :=
        checkChunkByteList_sound hys1 (by simp at hle; omega) hsort1 h
      refine ⟨congrArg Nat.succ hlen1, by simp [hi']; omega, hsort',
        fun k hk => (hcongr1 k (by omega)).trans (hcongr' k hk), fun j hj => ?_⟩
      cases j with
      | zero => simpa using hx0
      | succ j' =>
        have h1 := hall1 j' (Nat.lt_of_succ_lt_succ hj)
        rw [hcongr1 (idx + (j' + 1)) (by omega)]
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h1

private theorem unpatched_chunk_sound {base : ByteArray} {xs : List UInt8}
    {ps : List (Nat × ByteArray)} {idx : Nat}
    (hys : ∀ j (hj : j < xs.length), xs[j]'hj = byteAt base (idx + j))
    (hsort : PatchesStateOk idx ps) (hnp : noPatchBefore (idx + xs.length) ps = true) :
    PatchesStateOk (idx + xs.length) ps ∧
    ∀ j (hj : j < xs.length), xs[j]'hj = byteAt (applyPatches base ps) (idx + j) := by
  cases xs with
  | nil =>
    exact ⟨by simpa using hsort, fun _ hj => nomatch hj⟩
  | cons x xt =>
    cases ps with
    | nil => exact ⟨Or.inl rfl, fun j hj => by simpa [applyPatches] using hys j hj⟩
    | cons hd rest =>
      rcases hd with ⟨off, patch⟩
      simp only [noPatchBefore, decide_eq_true_eq] at hnp
      have hps : patchesSortedDisjoint idx ((off, patch) :: rest) = true := by
        rcases hsort with hs | ⟨_, _, _, heq, hle, _, _⟩
        · exact hs
        · cases heq; simp at hnp; omega
      simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hps
      have hps' : patchesSortedDisjoint (idx + (x :: xt).length) ((off, patch) :: rest) = true := by
        simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hnp, hps.1.2⟩, hps.2⟩
      refine ⟨Or.inl hps', fun j hj => ?_⟩
      have hdisj := patchesSortedDisjoint_disjoint (minOff := off) (ps := (off, patch) :: rest)
        (i := idx + j)
        (by simp only [patchesSortedDisjoint, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨Nat.le_refl off, hps.1.2⟩, hps.2⟩) (by omega)
      rw [byteAt_applyPatches_of_disjoint base _ (idx + j) 1 (idx + j) hdisj
        (Nat.le_refl _) (by omega)]
      exact hys j hj

/-- Soundness of chunk-skipping `checkBioImgMatchesPatches` → `CodeMatchesTemplate`. -/
theorem codeMatchesTemplate_of_bioImgPatches {Param : Type} {img base : BioCryptoImage}
    {t : CodeTemplate Param} {p : Param}
    (hbase : t.base = bioCryptoImageBytes base)
    (hchk : checkBioImgMatchesPatches img base (t.patches p) = true) :
    CodeMatchesTemplate (bioCryptoImageBytes img) 0#32 0#32 t p := by
  have hslice : ∀ {a b : List UInt8} (ha : a.length = b.length)
      {ps : List (Nat × ByteArray)} {idx : Nat}
      (haEq : ∀ j (hj : j < a.length),
        a[j]'hj = byteAt (applyPatches (bioCryptoImageBytes base) ps) (idx + j))
      {a2 b2 : List UInt8} (ha2 : a2.length = b2.length) {ps1 : List (Nat × ByteArray)}
      (hcongr : ∀ k, idx + b.length ≤ k →
        byteAt (applyPatches (bioCryptoImageBytes base) ps) k =
          byteAt (applyPatches (bioCryptoImageBytes base) ps1) k)
      (ha2Eq : ∀ j (hj : j < a2.length),
        a2[j]'hj = byteAt (applyPatches (bioCryptoImageBytes base) ps1) (idx + b.length + j)),
      ∃ hlen : (a ++ a2).length = (b ++ b2).length,
      ∀ j (hj : j < (b ++ b2).length),
        (a ++ a2)[j]'(hlen.symm ▸ hj) =
          byteAt (applyPatches (bioCryptoImageBytes base) ps) (idx + j) := by
    intro a b ha ps idx haEq a2 b2 ha2 ps1 hcongr ha2Eq
    refine ⟨by simp [ha, ha2], fun j hj => ?_⟩
    by_cases hlt : j < b.length
    · rw [List.getElem_append_left (ha.symm ▸ hlt)]
      exact haEq j (ha.symm ▸ hlt)
    · have hj2 : j - b.length < a2.length := by simp at hj; omega
      rw [List.getElem_append_right (by omega)]
      have hidxEq : idx + j = idx + b.length + (j - b.length) := by omega
      rw [hcongr (idx + j) (by omega), hidxEq]
      simpa [ha] using ha2Eq (j - b.length) hj2
  have hHw : ∀ cs1 cs2 ps idx ps' idx',
      (∀ j (hj : j < (cs2.map halfwordsToBytes).flatten.length),
        (cs2.map halfwordsToBytes).flatten[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j)) →
      idx + (cs2.map halfwordsToBytes).flatten.length ≤ (bioCryptoImageBytes base).size →
      PatchesStateOk idx ps →
      checkHwChunksPatched cs1 cs2 ps idx = some (ps', idx') →
      ∃ hlen : (cs1.map halfwordsToBytes).flatten.length =
          (cs2.map halfwordsToBytes).flatten.length,
        idx' = idx + (cs2.map halfwordsToBytes).flatten.length ∧ PatchesStateOk idx' ps' ∧
        (∀ k, idx' ≤ k → byteAt (applyPatches (bioCryptoImageBytes base) ps) k =
          byteAt (applyPatches (bioCryptoImageBytes base) ps') k) ∧
        (∀ j (hj : j < (cs2.map halfwordsToBytes).flatten.length),
          (cs1.map halfwordsToBytes).flatten[j]'(hlen.symm ▸ hj) =
            byteAt (applyPatches (bioCryptoImageBytes base) ps) (idx + j)) := by
    intro cs1
    induction cs1 with
    | nil =>
      intro cs2 ps idx ps' idx' _ _ hsort h
      cases cs2 <;> simp [checkHwChunksPatched] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hsort, fun _ _ => rfl, fun _ hj => nomatch hj⟩
    | cons c1 r1 ih =>
      intro cs2 ps idx ps' idx' hys hle hsort h
      cases cs2 with
      | nil => simp [checkHwChunksPatched] at h
      | cons c2 r2 =>
        have hflat2 : ((c2 :: r2).map halfwordsToBytes).flatten =
            halfwordsToBytes c2 ++ (r2.map halfwordsToBytes).flatten := rfl
        have hysHead : ∀ j (hj : j < (halfwordsToBytes c2).length),
            (halfwordsToBytes c2)[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j) :=
          fun j hj => by
            have := hys j (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_left hj] using this
        have hysTail : ∀ j (hj : j < (r2.map halfwordsToBytes).flatten.length),
            (r2.map halfwordsToBytes).flatten[j]'hj =
              byteAt (bioCryptoImageBytes base) (idx + (halfwordsToBytes c2).length + j) :=
          fun j hj => by
            have := hys ((halfwordsToBytes c2).length + j)
              (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_right (Nat.le_add_right ..), Nat.add_assoc]
              using this
        have hleHead : idx + (halfwordsToBytes c2).length ≤ (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        have hleTail : idx + (halfwordsToBytes c2).length +
            (r2.map halfwordsToBytes).flatten.length ≤ (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        unfold checkHwChunksPatched at h
        by_cases hfast : (noPatchBefore (idx + 2 * c1.length) ps && (c1 == c2)) = true
        · simp only [hfast, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hfast
          rcases hfast with ⟨hnp, rfl⟩
          rw [← halfwordsToBytes_len c1] at hnp h
          obtain ⟨hsort1, hall1⟩ := unpatched_chunk_sound hysHead hsort hnp
          obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
            ih r2 ps _ ps' idx' hysTail hleTail hsort1 h
          obtain ⟨hlenAll, hallAll⟩ := hslice (rfl : (halfwordsToBytes c1).length = _)
            hall1 hlen2 (fun _ _ => rfl) (fun j hj => hall2 j (hlen2 ▸ hj))
          exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
            hcongr', hallAll⟩
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : checkChunkByteList (halfwordsToBytes c1) (halfwordsToBytes c2) ps idx with
          | none => rw [hc] at h; cases h
          | some p1 =>
            rcases p1 with ⟨ps1, idx1⟩
            rw [hc] at h
            obtain ⟨hlen1, rfl, hsort1, hcongr1, hall1⟩ :=
              checkChunkByteList_sound hysHead hleHead hsort hc
            obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
              ih r2 ps1 _ ps' idx' hysTail hleTail hsort1 h
            obtain ⟨hlenAll, hallAll⟩ := hslice hlen1
              (fun j hj => hall1 j (hlen1 ▸ hj)) hlen2 hcongr1
              (fun j hj => hall2 j (hlen2 ▸ hj))
            exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
              fun k hk => (hcongr1 k (by omega)).trans (hcongr' k hk), hallAll⟩
  have hWd : ∀ cs1 cs2 ps idx ps' idx',
      (∀ j (hj : j < (cs2.map words32ToBytesFast).flatten.length),
        (cs2.map words32ToBytesFast).flatten[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j)) →
      idx + (cs2.map words32ToBytesFast).flatten.length ≤ (bioCryptoImageBytes base).size →
      PatchesStateOk idx ps →
      checkWordChunksPatched cs1 cs2 ps idx = some (ps', idx') →
      ∃ hlen : (cs1.map words32ToBytesFast).flatten.length =
          (cs2.map words32ToBytesFast).flatten.length,
        idx' = idx + (cs2.map words32ToBytesFast).flatten.length ∧ PatchesStateOk idx' ps' ∧
        (∀ k, idx' ≤ k → byteAt (applyPatches (bioCryptoImageBytes base) ps) k =
          byteAt (applyPatches (bioCryptoImageBytes base) ps') k) ∧
        (∀ j (hj : j < (cs2.map words32ToBytesFast).flatten.length),
          (cs1.map words32ToBytesFast).flatten[j]'(hlen.symm ▸ hj) =
            byteAt (applyPatches (bioCryptoImageBytes base) ps) (idx + j)) := by
    intro cs1
    induction cs1 with
    | nil =>
      intro cs2 ps idx ps' idx' _ _ hsort h
      cases cs2 <;> simp [checkWordChunksPatched] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hsort, fun _ _ => rfl, fun _ hj => nomatch hj⟩
    | cons c1 r1 ih =>
      intro cs2 ps idx ps' idx' hys hle hsort h
      cases cs2 with
      | nil => simp [checkWordChunksPatched] at h
      | cons c2 r2 =>
        have hflat2 : ((c2 :: r2).map words32ToBytesFast).flatten =
            words32ToBytesFast c2 ++ (r2.map words32ToBytesFast).flatten := rfl
        have hysHead : ∀ j (hj : j < (words32ToBytesFast c2).length),
            (words32ToBytesFast c2)[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j) :=
          fun j hj => by
            have := hys j (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_left hj] using this
        have hysTail : ∀ j (hj : j < (r2.map words32ToBytesFast).flatten.length),
            (r2.map words32ToBytesFast).flatten[j]'hj =
              byteAt (bioCryptoImageBytes base) (idx + (words32ToBytesFast c2).length + j) :=
          fun j hj => by
            have := hys ((words32ToBytesFast c2).length + j)
              (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_right (Nat.le_add_right ..), Nat.add_assoc]
              using this
        have hleHead : idx + (words32ToBytesFast c2).length ≤ (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        have hleTail : idx + (words32ToBytesFast c2).length +
            (r2.map words32ToBytesFast).flatten.length ≤ (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        unfold checkWordChunksPatched at h
        by_cases hfast : (noPatchBefore (idx + 4 * c1.length) ps && (c1 == c2)) = true
        · simp only [hfast, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hfast
          rcases hfast with ⟨hnp, rfl⟩
          rw [← words32ToBytesFast_len c1] at hnp h
          obtain ⟨hsort1, hall1⟩ := unpatched_chunk_sound hysHead hsort hnp
          obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
            ih r2 ps _ ps' idx' hysTail hleTail hsort1 h
          obtain ⟨hlenAll, hallAll⟩ := hslice (rfl : (words32ToBytesFast c1).length = _)
            hall1 hlen2 (fun _ _ => rfl) (fun j hj => hall2 j (hlen2 ▸ hj))
          exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
            hcongr', hallAll⟩
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
          have hWList : ∀ ws1 ws2 q i q' i',
              (∀ j (hj : j < (words32ToBytesFast ws2).length),
                (words32ToBytesFast ws2)[j]'hj = byteAt (bioCryptoImageBytes base) (i + j)) →
              i + (words32ToBytesFast ws2).length ≤ (bioCryptoImageBytes base).size →
              PatchesStateOk i q →
              checkWordListPatched ws1 ws2 q i = some (q', i') →
              ∃ hlen : (words32ToBytesFast ws1).length = (words32ToBytesFast ws2).length,
                i' = i + (words32ToBytesFast ws2).length ∧ PatchesStateOk i' q' ∧
                (∀ k, i' ≤ k → byteAt (applyPatches (bioCryptoImageBytes base) q) k =
                  byteAt (applyPatches (bioCryptoImageBytes base) q') k) ∧
                (∀ j (hj : j < (words32ToBytesFast ws2).length),
                  (words32ToBytesFast ws1)[j]'(hlen.symm ▸ hj) =
                    byteAt (applyPatches (bioCryptoImageBytes base) q) (i + j)) := by
            intro ws1
            induction ws1 with
            | nil =>
              intro ws2 q i q' i' _ _ hs hw
              cases ws2 <;> simp [checkWordListPatched] at hw
              rcases hw with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, hs, fun _ _ => rfl, fun _ hj => nomatch hj⟩
            | cons w1 t1 ihw =>
              intro ws2 q i q' i' hysw hlew hsw hw
              cases ws2 with
              | nil => simp [checkWordListPatched] at hw
              | cons w2 t2 =>
                have hf2 : words32ToBytesFast (w2 :: t2) =
                    u32ToLEBytesFast w2 ++ words32ToBytesFast t2 := rfl
                have hLen4 : (u32ToLEBytesFast w2).length = 4 := rfl
                have hH : ∀ j (hj : j < (u32ToLEBytesFast w2).length),
                    (u32ToLEBytesFast w2)[j]'hj = byteAt (bioCryptoImageBytes base) (i + j) :=
                  fun j hj => by
                    have := hysw j (by rw [hf2, List.length_append]; omega)
                    simpa [hf2, List.getElem_append_left hj] using this
                have hT : ∀ j (hj : j < (words32ToBytesFast t2).length),
                    (words32ToBytesFast t2)[j]'hj =
                      byteAt (bioCryptoImageBytes base) (i + (u32ToLEBytesFast w2).length + j) :=
                  fun j hj => by
                    have := hysw ((u32ToLEBytesFast w2).length + j)
                      (by rw [hf2, List.length_append]; omega)
                    simpa [hf2, List.getElem_append_right (Nat.le_add_right ..), Nat.add_assoc]
                      using this
                have hleH : i + (u32ToLEBytesFast w2).length ≤ (bioCryptoImageBytes base).size := by
                  rw [hf2, List.length_append] at hlew; omega
                have hleT : i + (u32ToLEBytesFast w2).length + (words32ToBytesFast t2).length ≤
                    (bioCryptoImageBytes base).size := by
                  rw [hf2, List.length_append] at hlew; omega
                unfold checkWordListPatched at hw
                by_cases hfw : (noPatchBefore (i + 4) q && (w1 == w2)) = true
                · simp only [hfw, ↓reduceIte] at hw
                  simp only [Bool.and_eq_true, beq_iff_eq] at hfw
                  rcases hfw with ⟨hnpw, rfl⟩
                  rw [← hLen4] at hnpw hw
                  obtain ⟨hs1, ha1⟩ := unpatched_chunk_sound hH hsw hnpw
                  obtain ⟨hl2, hi2, hs2, hc2, ha2⟩ := ihw t2 q _ q' i' hT hleT hs1 hw
                  obtain ⟨hlA, haA⟩ := hslice (rfl : (u32ToLEBytesFast w1).length = _)
                    ha1 hl2 (fun _ _ => rfl) (fun j hj => ha2 j (hl2 ▸ hj))
                  exact ⟨hlA, by rw [hf2, List.length_append, hi2, Nat.add_assoc], hs2, hc2, haA⟩
                · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hw
                  cases hcb : checkChunkByteList (u32ToLEBytesFast w1)
                      (u32ToLEBytesFast w2) q i with
                  | none => rw [hcb] at hw; cases hw
                  | some p0 =>
                    rcases p0 with ⟨q1, i1⟩
                    rw [hcb] at hw
                    obtain ⟨hl1, rfl, hs1, hc1, ha1⟩ :=
                      checkChunkByteList_sound hH hleH hsw hcb
                    obtain ⟨hl2, hi2, hs2, hc2, ha2⟩ := ihw t2 q1 _ q' i' hT hleT hs1 hw
                    obtain ⟨hlA, haA⟩ := hslice hl1 (fun j hj => ha1 j (hl1 ▸ hj)) hl2 hc1
                      (fun j hj => ha2 j (hl2 ▸ hj))
                    exact ⟨hlA, by rw [hf2, List.length_append, hi2, Nat.add_assoc], hs2,
                      fun k hk => (hc1 k (by omega)).trans (hc2 k hk), haA⟩
          cases hc : checkWordListPatched c1 c2 ps idx with
          | none => rw [hc] at h; cases h
          | some p1 =>
            rcases p1 with ⟨ps1, idx1⟩
            rw [hc] at h
            obtain ⟨hlen1, rfl, hsort1, hcongr1, hall1⟩ :=
              hWList c1 c2 ps idx ps1 idx1 hysHead hleHead hsort hc
            obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
              ih r2 ps1 _ ps' idx' hysTail hleTail hsort1 h
            obtain ⟨hlenAll, hallAll⟩ := hslice hlen1
              (fun j hj => hall1 j (hlen1 ▸ hj)) hlen2 hcongr1
              (fun j hj => hall2 j (hlen2 ▸ hj))
            exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
              fun k hk => (hcongr1 k (by omega)).trans (hcongr' k hk), hallAll⟩
  have hReg : ∀ rs1 rs2 ps idx ps' idx',
      (∀ j (hj : j < (rs2.map regionToBytes).flatten.length),
        (rs2.map regionToBytes).flatten[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j)) →
      idx + (rs2.map regionToBytes).flatten.length ≤ (bioCryptoImageBytes base).size →
      PatchesStateOk idx ps →
      checkRegionsPatched rs1 rs2 ps idx = some (ps', idx') →
      ∃ hlen : (rs1.map regionToBytes).flatten.length = (rs2.map regionToBytes).flatten.length,
        idx' = idx + (rs2.map regionToBytes).flatten.length ∧ PatchesStateOk idx' ps' ∧
        (∀ k, idx' ≤ k → byteAt (applyPatches (bioCryptoImageBytes base) ps) k =
          byteAt (applyPatches (bioCryptoImageBytes base) ps') k) ∧
        (∀ j (hj : j < (rs2.map regionToBytes).flatten.length),
          (rs1.map regionToBytes).flatten[j]'(hlen.symm ▸ hj) =
            byteAt (applyPatches (bioCryptoImageBytes base) ps) (idx + j)) := by
    intro rs1
    induction rs1 with
    | nil =>
      intro rs2 ps idx ps' idx' _ _ hsort h
      cases rs2 <;> simp [checkRegionsPatched] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hsort, fun _ _ => rfl, fun _ hj => nomatch hj⟩
    | cons r1 rest1 ih =>
      intro rs2 ps idx ps' idx' hys hle hsort h
      cases rs2 with
      | nil => cases r1 <;> simp [checkRegionsPatched] at h
      | cons r2 rest2 =>
        have hflat2 : ((r2 :: rest2).map regionToBytes).flatten =
            regionToBytes r2 ++ (rest2.map regionToBytes).flatten := rfl
        have hysHead : ∀ j (hj : j < (regionToBytes r2).length),
            (regionToBytes r2)[j]'hj = byteAt (bioCryptoImageBytes base) (idx + j) :=
          fun j hj => by
            have := hys j (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_left hj] using this
        have hysTail : ∀ j (hj : j < (rest2.map regionToBytes).flatten.length),
            (rest2.map regionToBytes).flatten[j]'hj =
              byteAt (bioCryptoImageBytes base) (idx + (regionToBytes r2).length + j) :=
          fun j hj => by
            have := hys ((regionToBytes r2).length + j) (by rw [hflat2, List.length_append]; omega)
            simpa [hflat2, List.getElem_append_right (Nat.le_add_right ..), Nat.add_assoc]
              using this
        have hleHead : idx + (regionToBytes r2).length ≤ (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        have hleTail : idx + (regionToBytes r2).length + (rest2.map regionToBytes).flatten.length ≤
            (bioCryptoImageBytes base).size := by
          rw [hflat2, List.length_append] at hle; omega
        cases r1 <;> cases r2
        · unfold checkRegionsPatched at h
          cases hc : checkHwChunksPatched _ _ ps idx with
          | none => rw [hc] at h; cases h
          | some p1 =>
            rcases p1 with ⟨ps1, idx1⟩
            rw [hc] at h
            obtain ⟨hlen1, rfl, hsort1, hcongr1, hall1⟩ := hHw _ _ ps idx ps1 idx1
              hysHead hleHead hsort hc
            obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
              ih rest2 ps1 _ ps' idx' hysTail hleTail hsort1 h
            obtain ⟨hlenAll, hallAll⟩ := hslice hlen1
              (fun j hj => hall1 j (hlen1 ▸ hj)) hlen2 hcongr1
              (fun j hj => hall2 j (hlen2 ▸ hj))
            exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
              fun k hk => (hcongr1 k (by
                change idx + (List.map halfwordsToBytes _).flatten.length ≤ k
                dsimp only [regionToBytes] at hi'
                omega)).trans (hcongr' k hk), hallAll⟩
        · simp [checkRegionsPatched] at h
        · simp [checkRegionsPatched] at h
        · simp [checkRegionsPatched] at h
        · rename_i n1 n2
          unfold checkRegionsPatched at h
          by_cases hc : ((n1 == n2) && noPatchBefore (idx + 2 * n1) ps &&
              decide (2 * n1 < 65536)) = true
          · simp only [hc, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨rfl, hnp⟩, hsm⟩
            have hzl : (regionToBytes (.haltTrap n1)).length = 2 * n1 := by
              simp [regionToBytes, zeroBytesFast_eq (2 * n1) hsm]
            rw [← hzl] at hnp h
            obtain ⟨hsort1, hall1⟩ := unpatched_chunk_sound hysHead hsort hnp
            obtain ⟨hlen2, hi', hsort', hcongr', hall2⟩ :=
              ih rest2 ps _ ps' idx' hysTail hleTail hsort1 h
            obtain ⟨hlenAll, hallAll⟩ := hslice (rfl : (regionToBytes (.haltTrap n1)).length = _)
              hall1 hlen2 (fun _ _ => rfl) (fun j hj => hall2 j (hlen2 ▸ hj))
            exact ⟨hlenAll, by rw [hflat2, List.length_append, hi', Nat.add_assoc], hsort',
              hcongr', hallAll⟩
          · simp [hc] at h
        · simp [checkRegionsPatched] at h
        · simp [checkRegionsPatched] at h
        · simp [checkRegionsPatched] at h
        · simp [checkRegionsPatched] at h
  unfold checkBioImgMatchesPatches at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hsort0, hrest⟩
  cases hr1 : checkRegionsPatched img.textRegions base.textRegions (t.patches p) 0 with
  | none => rw [hr1] at hrest; cases hrest
  | some p1 =>
    rcases p1 with ⟨ps1, idx1⟩
    rw [hr1] at hrest
    dsimp only at hrest
    cases hr2 : checkWordChunksPatched img.rodataChunks base.rodataChunks ps1 idx1 with
    | none => rw [hr2] at hrest; cases hrest
    | some p2 =>
      rcases p2 with ⟨ps2, idx2⟩
      rw [hr2] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      have hBaseDef : (bioCryptoImageBytes base).data.toList =
          (base.textRegions.map regionToBytes).flatten ++
          (base.rodataChunks.map words32ToBytesFast).flatten := rfl
      have hImgDef : (bioCryptoImageBytes img).data.toList =
          (img.textRegions.map regionToBytes).flatten ++
          (img.rodataChunks.map words32ToBytesFast).flatten := rfl
      have hBaseAt : ∀ j (hj : j < (bioCryptoImageBytes base).size),
          (bioCryptoImageBytes base).data.toList[j]'hj = byteAt (bioCryptoImageBytes base) j :=
        fun j hj => by unfold byteAt; rw [dite_eq_left hj]; rfl
      obtain ⟨hlen1, rfl, hsort1, hcongr1, hall1⟩ := hReg img.textRegions base.textRegions
        (t.patches p) 0 ps1 idx1
        (fun j hj => by
          have := hBaseAt j (by
            change j < (bioCryptoImageBytes base).data.toList.length
            rw [hBaseDef, List.length_append]
            omega)
          simpa [hBaseDef, List.getElem_append_left hj] using this)
        (by
          change _ ≤ (bioCryptoImageBytes base).data.toList.length
          rw [hBaseDef, List.length_append]
          omega)
        (Or.inl hsort0) hr1
      obtain ⟨hlen2, rfl, _, _, hall2⟩ := hWd img.rodataChunks base.rodataChunks ps1 _ ps2 idx2
        (fun j hj => by
          have := hBaseAt ((base.textRegions.map regionToBytes).flatten.length + j)
            (by
              change _ < (bioCryptoImageBytes base).data.toList.length
              rw [hBaseDef, List.length_append]
              omega)
          simpa [hBaseDef, List.getElem_append_right (Nat.le_add_right ..)] using this)
        (by
          change _ ≤ (bioCryptoImageBytes base).data.toList.length
          rw [hBaseDef, List.length_append]
          omega)
        hsort1 hr2
      obtain ⟨hlenAll, hallAll⟩ := hslice hlen1 (fun j hj => hall1 j (hlen1 ▸ hj))
        hlen2 hcongr1 (fun j hj => hall2 j (hlen2 ▸ hj))
      have hszEq : (bioCryptoImageBytes img).size = (bioCryptoImageBytes base).size := by
        change (bioCryptoImageBytes img).data.toList.length =
          (bioCryptoImageBytes base).data.toList.length
        rw [hImgDef, hBaseDef]
        exact hlenAll
      have hszInst : (t.instantiate p).size = (bioCryptoImageBytes base).size := by
        rw [CodeTemplate.instantiate, applyPatches_size, hbase]
      have hfit : (bioCryptoImageBytes img).size ≤ 2 ^ 32 := by
        rw [hszEq]
        change (bioCryptoImageBytes base).data.toList.length ≤ _
        rw [hBaseDef, List.length_append]
        have := hrest.2
        omega
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      refine ⟨by rw [h0, Nat.zero_add]; exact hfit, Nat.le_refl _,
        by rw [h0, Nat.zero_add, Nat.zero_add, hszEq, hszInst]; exact Nat.le_refl _, fun i hi => ?_⟩
      have hiB : i < ((base.textRegions.map regionToBytes).flatten ++
          (base.rodataChunks.map words32ToBytesFast).flatten).length := by
        rw [hszInst] at hi; exact hi
      have hiI : i < (bioCryptoImageBytes img).size := hszEq.symm ▸ hiB
      have hres := hallAll i hiB
      simp only [Nat.zero_add] at hres
      rw [CodeTemplate.instantiate, hbase]
      have hL : byteAt (bioCryptoImageBytes img) (0 + i) =
          ((img.textRegions.map regionToBytes).flatten ++
            (img.rodataChunks.map words32ToBytesFast).flatten)[i]'(hlenAll.symm ▸ hiB) := by
        unfold byteAt; rw [Nat.zero_add, dite_eq_left hiI]; rfl
      exact hL.trans hres

/-- All 12 concrete `k4_1bio_{512,768,1024}_c{0..3}` binaries match `k4_1bio_template`. -/
theorem k4_1bio_matches_template (p : MlKemParam) (c : Fin 4) :
    CodeMatchesTemplate (bioCryptoImageBytes (k4_1bio_img p c)) 0#32 0#32
      (k4_1bio_template p) c := by
  have hchk : checkBioImgMatchesPatches (k4_1bio_img p c) (k4_1bio_img p 0)
      ((k4_1bio_template p).patches c) = true := by
    have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr (.inl rfl))
      | 3, _ => exact .inr (.inr (.inr rfl))
    cases p <;> rcases h4 with rfl | rfl | rfl | rfl <;> decide
  exact codeMatchesTemplate_of_bioImgPatches rfl hchk

/-- Exact byte length of `img` computed directly from chunk lengths (0 byte conversion!). -/
noncomputable def hwChunksByteLen : List (List (BitVec 16)) → Nat
  | [] => 0
  | c :: cs => 2 * c.length + hwChunksByteLen cs

noncomputable def wordChunksByteLen : List (List (BitVec 32)) → Nat
  | [] => 0
  | c :: cs => 4 * c.length + wordChunksByteLen cs

noncomputable def regionByteLen : BioTextRegion → Nat
  | .exec cs => hwChunksByteLen cs
  | .haltTrap n => 2 * n
  | .inlinePool ws => 4 * ws.length

noncomputable def regionsByteLen : List BioTextRegion → Nat
  | [] => 0
  | r :: rs => regionByteLen r + regionsByteLen rs

noncomputable def bioImgByteLen (img : BioCryptoImage) : Nat :=
  regionsByteLen img.textRegions + wordChunksByteLen img.rodataChunks

/-- Chunk-skipping slice of `[off, off + len)` from a list of byte-producing chunks:
skips every chunk before `off` and stops immediately once `len` bytes are collected! -/
noncomputable def sliceListChunks {α : Type} (lenFn : α → Nat) (toBytes : α → List UInt8) :
    Nat → Nat → List α → List UInt8
  | _, 0, _ => []
  | _, _, [] => []
  | off, len, c :: cs =>
    let sz := lenFn c
    if off ≥ sz then sliceListChunks lenFn toBytes (off - sz) len cs
    else
      let avail := sz - off
      let bs := dropFast off (toBytes c)
      if len ≤ avail then takeFast len bs
      else bs ++ sliceListChunks lenFn toBytes 0 (len - avail) cs

/-- Chunk-skipping byte slice `[off, off + len)` of a single `BioTextRegion` (skips unaccessed
64-halfword chunks inside `.exec cs`!). -/
noncomputable def sliceRegion (off len : Nat) : BioTextRegion → List UInt8
  | .exec cs => sliceListChunks (fun c => 2 * c.length) halfwordsToBytes off len cs
  | .haltTrap n => takeFast len (dropFast off (zeroBytesFast (2 * n)))
  | .inlinePool ws => takeFast len (dropFast off (words32ToBytesFast ws))

/-- Chunk-skipping slice across a `List BioTextRegion` without expanding skipped chunks. -/
noncomputable def sliceRegions : Nat → Nat → List BioTextRegion → List UInt8
  | _, 0, _ => []
  | _, _, [] => []
  | off, len, r :: rs =>
    let sz := regionByteLen r
    if off ≥ sz then sliceRegions (off - sz) len rs
    else
      let avail := sz - off
      if len ≤ avail then sliceRegion off len r
      else sliceRegion off avail r ++ sliceRegions 0 (len - avail) rs

/-- Chunk-skipping byte slice `[off, off + len)` of a `BioCryptoImage`. -/
noncomputable def sliceBioImg (img : BioCryptoImage) (off len : Nat) : List UInt8 :=
  let tLen := regionsByteLen img.textRegions
  if off ≥ tLen then
    sliceListChunks (fun c => 4 * c.length) words32ToBytesFast (off - tLen) len img.rodataChunks
  else
    let avail := tLen - off
    let rSlice := sliceRegions off (min len avail) img.textRegions
    if len ≤ avail then rSlice
    else rSlice ++ sliceListChunks (fun c => 4 * c.length) words32ToBytesFast 0
      (len - avail) img.rodataChunks

/-- Ultra-fast chunk-skipping `SubImageAt (bioCryptoImageBytes img) subr 0#32 subrBase` checker
(never expands unaccessed 64-halfword or `.rodata` chunks!). -/
noncomputable def checkSubrInBioImg (img : BioCryptoImage) (subr : ByteArray)
    (subrBase : BitVec 32) : Bool :=
  let imgLen := bioImgByteLen img
  let off := subrBase.toNat
  match lenFast subr.data.toList with
  | some subrLen =>
    decide (imgLen ≤ 8192) &&
    decide (off + subrLen ≤ imgLen) &&
    listU8EqFast (sliceBioImg img off subrLen) subr.data.toList
  | none => false

private theorem sliceListChunks_eq {α : Type} (lenFn : α → Nat) (toBytes : α → List UInt8)
    (xs : List α)
    (hLen : ∀ c ∈ xs, (toBytes c).length = lenFn c)
    (hSmall : ∀ c ∈ xs, lenFn c ≤ 8192)
    (off len : Nat) (hLen8 : len ≤ 8192) :
    sliceListChunks lenFn toBytes off len xs = ((xs.map toBytes).flatten.drop off).take len := by
  induction xs generalizing off len with
  | nil => cases len <;> simp [sliceListChunks]
  | cons c cs ih =>
    cases len with
    | zero => simp [sliceListChunks]
    | succ l' =>
      have hcL : (toBytes c).length = lenFn c := hLen c (List.mem_cons_self ..)
      have hcS : lenFn c ≤ 8192 := hSmall c (List.mem_cons_self ..)
      have hRestL : ∀ x ∈ cs, (toBytes x).length = lenFn x :=
        fun x hx => hLen x (List.mem_cons_of_mem _ hx)
      have hRestS : ∀ x ∈ cs, lenFn x ≤ 8192 :=
        fun x hx => hSmall x (List.mem_cons_of_mem _ hx)
      simp only [sliceListChunks, List.map_cons, List.flatten_cons, List.drop_append]
      by_cases hge : lenFn c ≤ off
      · have hnil : (toBytes c).drop off = [] := List.drop_eq_nil_of_le (hcL.symm ▸ hge)
        simp only [hge, ↓reduceIte, hnil, List.nil_append, hcL]
        exact ih hRestL hRestS (off - lenFn c) (l' + 1) hLen8
      · have hlt : off < lenFn c := Nat.lt_of_not_ge hge
        have hdrop : dropFast off (toBytes c) = (toBytes c).drop off :=
          dropFast_eq off (toBytes c) (by omega)
        have hdropLen : ((toBytes c).drop off).length = lenFn c - off := by
          rw [List.length_drop, hcL]
        have hzero : off - (toBytes c).length = 0 := by omega
        simp only [hge, ↓reduceIte, hdrop, hzero, List.drop_zero]
        by_cases hle : l' + 1 ≤ lenFn c - off
        · simp only [hle, ↓reduceIte, takeFast_eq _ _ hLen8,
            List.take_append_of_le_length (by rw [hdropLen]; exact hle)]
        · simp only [hle, ↓reduceIte, List.take_append,
            List.take_of_length_le (show ((toBytes c).drop off).length ≤ l' + 1 by omega),
            hdropLen]
          have hrec := ih hRestL hRestS 0 (l' + 1 - (lenFn c - off)) (by omega)
          simpa using congrArg ((toBytes c).drop off ++ ·) hrec

private theorem hwChunksByteLen_eq (cs : List (List (BitVec 16))) :
    (cs.map halfwordsToBytes).flatten.length = hwChunksByteLen cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [hwChunksByteLen, ih, halfwordsToBytes_len]

private theorem wordChunksByteLen_eq (cs : List (List (BitVec 32))) :
    (cs.map words32ToBytesFast).flatten.length = wordChunksByteLen cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [wordChunksByteLen, ih, words32ToBytesFast_len]

private theorem regionByteLen_eq (r : BioTextRegion)
    (hs : match r with | .haltTrap n => 2 * n < 65536 | _ => True) :
    (regionToBytes r).length = regionByteLen r := by
  cases r with
  | exec cs => exact hwChunksByteLen_eq cs
  | haltTrap n => simp [regionToBytes, regionByteLen, zeroBytesFast_eq (2 * n) hs]
  | inlinePool ws => exact words32ToBytesFast_len ws

private theorem regionsByteLen_eq (rs : List BioTextRegion)
    (hs : ∀ r ∈ rs, match r with | .haltTrap n => 2 * n < 65536 | _ => True) :
    (rs.map regionToBytes).flatten.length = regionsByteLen rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, regionsByteLen,
      regionByteLen_eq r (hs r (List.mem_cons_self ..)),
      ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))]

private theorem sliceRegion_eq (r : BioTextRegion) (h8 : regionByteLen r ≤ 8192)
    (off len : Nat) (ho : off ≤ 8192) (hl : len ≤ 8192) :
    sliceRegion off len r = ((regionToBytes r).drop off).take len := by
  cases r with
  | exec cs =>
    have hcs8 : ∀ c ∈ cs, 2 * c.length ≤ 8192 := fun c hc => by
      dsimp only [regionByteLen] at h8
      have hle : 2 * c.length ≤ hwChunksByteLen cs := by
        clear h8
        induction cs with
        | nil => cases hc
        | cons x xs ih =>
          simp only [hwChunksByteLen]
          rcases List.mem_cons.mp hc with rfl | hm
          · omega
          · have := ih hm; omega
      omega
    exact sliceListChunks_eq (fun c => 2 * c.length) halfwordsToBytes cs
      (fun c _ => halfwordsToBytes_len c) hcs8 off len hl
  | haltTrap n =>
    simp only [sliceRegion, regionToBytes, dropFast_eq _ _ ho, takeFast_eq _ _ hl]
  | inlinePool ws =>
    simp only [sliceRegion, regionToBytes, dropFast_eq _ _ ho, takeFast_eq _ _ hl]

private theorem sliceRegions_eq (rs : List BioTextRegion) (h8 : regionsByteLen rs ≤ 8192)
    (off len : Nat) (hl : len ≤ 8192) :
    sliceRegions off len rs = ((rs.map regionToBytes).flatten.drop off).take len := by
  induction rs generalizing off len with
  | nil => cases len <;> simp [sliceRegions]
  | cons r rest ih =>
    cases len with
    | zero => simp [sliceRegions]
    | succ l' =>
      simp only [regionsByteLen] at h8
      have hr8 : regionByteLen r ≤ 8192 := by omega
      have hsmFn : ∀ r' : BioTextRegion, regionByteLen r' ≤ 8192 →
          match r' with | .haltTrap n => 2 * n < 65536 | _ => True := fun r' hr' => by
        cases r' with
        | haltTrap n => dsimp only [regionByteLen] at hr'; omega
        | _ => trivial
      have hrL : (regionToBytes r).length = regionByteLen r := regionByteLen_eq r (hsmFn r hr8)
      simp only [sliceRegions, List.map_cons, List.flatten_cons, List.drop_append]
      by_cases hge : regionByteLen r ≤ off
      · have hnil : (regionToBytes r).drop off = [] := List.drop_eq_nil_of_le (hrL.symm ▸ hge)
        simp only [hge, ↓reduceIte, hnil, List.nil_append, hrL]
        exact ih (by omega) (off - regionByteLen r) (l' + 1) hl
      · have hlt : off < regionByteLen r := Nat.lt_of_not_ge hge
        have hzero : off - (regionToBytes r).length = 0 := by omega
        have hdropLen : ((regionToBytes r).drop off).length = regionByteLen r - off := by
          rw [List.length_drop, hrL]
        simp only [hge, ↓reduceIte, hzero, List.drop_zero]
        by_cases hle : l' + 1 ≤ regionByteLen r - off
        · simp only [hle, ↓reduceIte, sliceRegion_eq r hr8 off (l' + 1) (by omega) hl,
            List.take_append_of_le_length (by rw [hdropLen]; exact hle)]
        · simp only [hle, ↓reduceIte,
            sliceRegion_eq r hr8 off (regionByteLen r - off) (by omega) (by omega),
            List.take_of_length_le
              (show ((regionToBytes r).drop off).length ≤ regionByteLen r - off by omega),
            List.take_append,
            List.take_of_length_le (show ((regionToBytes r).drop off).length ≤ l' + 1 by omega),
            hdropLen]
          have hrec := ih (by omega) 0 (l' + 1 - (regionByteLen r - off)) (by omega)
          simpa using congrArg ((regionToBytes r).drop off ++ ·) hrec

theorem subImageAt_of_checkSubrInBioImg {img : BioCryptoImage} {subr : ByteArray}
    {subrBase : BitVec 32} (h : checkSubrInBioImg img subr subrBase = true) :
    SubImageAt (bioCryptoImageBytes img) subr 0#32 subrBase := by
  unfold checkSubrInBioImg at h
  cases hsL : lenFast subr.data.toList with
  | none => rw [hsL] at h; cases h
  | some subrLen =>
    rw [hsL] at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨himg8, hhi⟩, heqB⟩
    have hSubrSz : subr.size = subrLen := lenFast_sound hsL
    have hfit : bioImgByteLen img ≤ 2 ^ 32 := by omega
    have hsl8 : subrLen ≤ 8192 := by omega
    have ht8 : regionsByteLen img.textRegions ≤ 8192 := by unfold bioImgByteLen at himg8; omega
    have hr8 : wordChunksByteLen img.rodataChunks ≤ 8192 := by unfold bioImgByteLen at himg8; omega
    have hRegLe : ∀ (rs : List BioTextRegion) (r : BioTextRegion),
        r ∈ rs → regionByteLen r ≤ regionsByteLen rs := by
      intro rs
      induction rs with
      | nil => intro _ hr; cases hr
      | cons x xs ih =>
        intro r hr
        simp only [regionsByteLen]
        rcases List.mem_cons.mp hr with rfl | hm
        · omega
        · have := ih r hm; omega
    have hsm : ∀ r ∈ img.textRegions, match r with | .haltTrap n => 2 * n < 65536 | _ => True := by
      intro r hr
      have hle := hRegLe img.textRegions r hr
      cases r with
      | haltTrap n => dsimp only [regionByteLen] at hle; omega
      | _ => trivial
    have htLen : (img.textRegions.map regionToBytes).flatten.length =
        regionsByteLen img.textRegions := regionsByteLen_eq img.textRegions hsm
    have hrLen : (img.rodataChunks.map words32ToBytesFast).flatten.length =
        wordChunksByteLen img.rodataChunks := wordChunksByteLen_eq img.rodataChunks
    have hImgSz : (bioCryptoImageBytes img).size = bioImgByteLen img := by
      change ((img.textRegions.map regionToBytes).flatten ++
        (img.rodataChunks.map words32ToBytesFast).flatten).length = _
      rw [List.length_append, htLen, hrLen, bioImgByteLen]
    have hRoLe : ∀ (cs : List (List (BitVec 32))) (c : List (BitVec 32)),
        c ∈ cs → 4 * c.length ≤ wordChunksByteLen cs := by
      intro cs
      induction cs with
      | nil => intro _ hc; cases hc
      | cons x xs ih =>
        intro c hc
        simp only [wordChunksByteLen]
        rcases List.mem_cons.mp hc with rfl | hm
        · omega
        · have := ih c hm; omega
    have hRo8 : ∀ c ∈ img.rodataChunks, 4 * c.length ≤ 8192 := fun c hc => by
      have := hRoLe img.rodataChunks c hc; omega
    have hSliceEq : sliceBioImg img subrBase.toNat subrLen =
        ((bioCryptoImageBytes img).data.toList.drop subrBase.toNat).take subrLen := by
      unfold sliceBioImg
      change _ = ((((img.textRegions.map regionToBytes).flatten ++
        (img.rodataChunks.map words32ToBytesFast).flatten).drop subrBase.toNat).take subrLen)
      rw [List.drop_append, htLen]
      by_cases hge : regionsByteLen img.textRegions ≤ subrBase.toNat
      · have hnil : (img.textRegions.map regionToBytes).flatten.drop subrBase.toNat = [] :=
          List.drop_eq_nil_of_le (htLen.symm ▸ hge)
        simp only [hge, ↓reduceIte, hnil, List.nil_append]
        exact sliceListChunks_eq (fun c => 4 * c.length) words32ToBytesFast img.rodataChunks
          (fun c _ => words32ToBytesFast_len c) hRo8
            (subrBase.toNat - regionsByteLen img.textRegions)
          subrLen hsl8
      · have hlt : subrBase.toNat < regionsByteLen img.textRegions := Nat.lt_of_not_ge hge
        have hzero : subrBase.toNat - regionsByteLen img.textRegions = 0 := by omega
        have htd : ((img.textRegions.map regionToBytes).flatten.drop subrBase.toNat).length =
            regionsByteLen img.textRegions - subrBase.toNat := by
          rw [List.length_drop, htLen]
        simp only [hge, ↓reduceIte, hzero, List.drop_zero]
        have hr1 := sliceRegions_eq img.textRegions ht8 subrBase.toNat
          (min subrLen (regionsByteLen img.textRegions - subrBase.toNat)) (by omega)
        rw [hr1]
        by_cases hle : subrLen ≤ regionsByteLen img.textRegions - subrBase.toNat
        · simp only [hle, ↓reduceIte, Nat.min_eq_left hle,
            List.take_append_of_le_length (by rw [htd]; exact hle)]
        · have hmin : min subrLen (regionsByteLen img.textRegions - subrBase.toNat) =
              regionsByteLen img.textRegions - subrBase.toNat := by omega
          simp only [hle, ↓reduceIte, hmin, List.take_append,
            List.take_of_length_le (show ((img.textRegions.map regionToBytes).flatten.drop
              subrBase.toNat).length ≤ regionsByteLen img.textRegions - subrBase.toNat by omega),
            List.take_of_length_le (show ((img.textRegions.map regionToBytes).flatten.drop
              subrBase.toNat).length ≤ subrLen by omega), htd]
          have hr2 := sliceListChunks_eq (fun c => 4 * c.length) words32ToBytesFast img.rodataChunks
            (fun c _ => words32ToBytesFast_len c) hRo8 0
            (subrLen - (regionsByteLen img.textRegions - subrBase.toNat)) (by omega)
          simpa using
            congrArg (((img.textRegions.map regionToBytes).flatten.drop subrBase.toNat) ++ ·) hr2
    have heq := listU8EqFast_sound heqB
    rw [hSliceEq, ← hSubrSz] at heq
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    refine ⟨by rw [h0, Nat.zero_add, hImgSz]; exact hfit, by rw [h0]; omega,
      by rw [h0, Nat.zero_add, hImgSz, hSubrSz]; exact hhi, fun i hi => ?_⟩
    have h1 : subrBase.toNat - (0#32 : BitVec 32).toNat + i < (bioCryptoImageBytes img).size := by
      rw [h0, Nat.sub_zero, hImgSz]; rw [hSubrSz] at hi; omega
    have hget := congrArg (fun l => l[i]?) heq
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop] at hget
    have h1' : subrBase.toNat + i < (bioCryptoImageBytes img).data.toList.length := by
      simpa [h0] using h1
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hi, Option.some.injEq] at hget
    unfold byteAt
    rw [dite_eq_left h1, dite_eq_left hi]
    have hidx : subrBase.toNat - (0#32 : BitVec 32).toNat + i = subrBase.toNat + i := by
      rw [h0, Nat.sub_zero]
    change (bioCryptoImageBytes img).data.toList[subrBase.toNat - (0#32 : BitVec 32).toNat + i]'h1 =
      subr.data.toList[i]'hi
    simpa [hidx] using hget

/-- Shared larger slices extracted via chunk-skipping `sliceBioImg` (`k4_1bio`, `k4_mlkem3`,
`mlkem_k0`). -/
noncomputable def subrFnRadix8Ct : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_768_c0 0x00e0 332))
noncomputable def subrNttCore : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_768_c0 0x022c 340))
noncomputable def subrInttCore : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_768_c0 0x0380 300))
noncomputable def subrCbd2Tail : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_768_c0 0x04d0 104))
noncomputable def subrCbd3Poly0 : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_512_c0 0x04c8 104))
noncomputable def rodata1BioTable : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_1bio_768_c0 0x0a8c 288))
noncomputable def subrMlkem3Radix8 : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_mlkem3_768_c0 0x01e8 268))
noncomputable def subrMlkem3ProdCore : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg k4_mlkem3_768_prod_c0 0x01f0 1020))
noncomputable def subrKeccakTail : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg mlkem_k0 0x0406 1766))
noncomputable def subrKeccakF1600 : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg mlkem_k0 0x0504 1512))
noncomputable def rodataKeccakTables : ByteArray :=
  ByteArray.mk (Array.mk (sliceBioImg mlkem_k0 0x0aec 212))

/-! ## 5. `k4_4bio_xp` Templates & Shared Subroutines (12 `k4_row4` + 12 `k4_split4` = 24 Bins) -/

/-- Exact `k4_row4` binary for `(p, c)`. -/
def k4_row4_img : MlKemParam → Fin 4 → BioCryptoImage
  | .k512,  0 => k4_row4_512_c0  | .k512,  1 => k4_row4_512_c1
  | .k512,  2 => k4_row4_512_c2  | .k512,  3 => k4_row4_512_c3
  | .k768,  0 => k4_row4_768_c0  | .k768,  1 => k4_row4_768_c1
  | .k768,  2 => k4_row4_768_c2  | .k768,  3 => k4_row4_768_c3
  | .k1024, 0 => k4_row4_1024_c0 | .k1024, 1 => k4_row4_1024_c1
  | .k1024, 2 => k4_row4_1024_c2 | .k1024, 3 => k4_row4_1024_c3

/-- Exact `k4_split4` binary for `(p, c)`. -/
def k4_split4_img : MlKemParam → Fin 4 → BioCryptoImage
  | .k512,  0 => k4_split4_512_c0  | .k512,  1 => k4_split4_512_c1
  | .k512,  2 => k4_split4_512_c2  | .k512,  3 => k4_split4_512_c3
  | .k768,  0 => k4_split4_768_c0  | .k768,  1 => k4_split4_768_c1
  | .k768,  2 => k4_split4_768_c2  | .k768,  3 => k4_split4_768_c3
  | .k1024, 0 => k4_split4_1024_c0 | .k1024, 1 => k4_split4_1024_c1
  | .k1024, 2 => k4_split4_1024_c2 | .k1024, 3 => k4_split4_1024_c3

/-- 2-byte `.rodata`-only template collapsing `k4_row4_768_c{0..3}` and `k4_row4_1024_c{0..3}`
(`du: 10→11, dv: 4→5`, 100% identical `.text`!). -/
noncomputable def k4_row4_768_1024_template (c : Fin 4) : CodeTemplate Bool :=
  let off : Nat := match c.val with | 0 => 2701 | 1 => 2681 | _ => 2697
  { base := bioCryptoImageBytes (k4_row4_img .k768 c)
    patches := fun is1024 => if is1024 then [(off, ByteArray.mk #[0x0b, 0x05])] else [] }

theorem k4_row4_768_1024_matches_template (c : Fin 4) (is1024 : Bool) :
    CodeMatchesTemplate
      (bioCryptoImageBytes (k4_row4_img (if is1024 then .k1024 else .k768) c))
      0#32 0#32 (k4_row4_768_1024_template c) is1024 := by
  have hchk : checkBioImgMatchesPatches
      (k4_row4_img (if is1024 then .k1024 else .k768) c) (k4_row4_img .k768 c)
      ((k4_row4_768_1024_template c).patches is1024) = true := by
    have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
    cases is1024 <;> rcases h4 with rfl | rfl | rfl | rfl <;> decide
  exact codeMatchesTemplate_of_bioImgPatches rfl hchk

/-- Shared `subrRow4BasemulCore` (88B @ `0x006c`) & `subrStoreMode` (68B @ `0x010c`) across all
12 `k4_row4_*` binaries, and `subrSplit4SwarGsPl` (40B @ `0x0064`) & `subrStoreMode` (68B @
`0x0178`) across all 12 `k4_split4_*` binaries. -/
theorem k4_4bio_shared_subimages (p : MlKemParam) (c : Fin 4) :
    let splitSmOff : BitVec 32 := if c.val == 2 then 0x0174#32 else 0x0178#32
    SubImageAt (bioCryptoImageBytes (k4_row4_img p c)) subrRow4BasemulCore 0#32 0x006c#32 ∧
    SubImageAt (bioCryptoImageBytes (k4_row4_img p c)) subrStoreMode 0#32 0x010c#32 ∧
    SubImageAt (bioCryptoImageBytes (k4_split4_img p c)) subrSplit4SwarGsPl 0#32 0x0064#32 ∧
    SubImageAt (bioCryptoImageBytes (k4_split4_img p c)) subrStoreMode 0#32 splitSmOff := by
  have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases p <;> rcases h4 with rfl | rfl | rfl | rfl <;> decide)

/-! ## 6. `k4_1bio` + `k4_mlkem3` Shared Kernels (24 Bins, incl. 3 BaoWeb `MLKEM-17-H01` Prod) -/

/-- Exact `k4_mlkem3` binary and `.L_swar_pl` base address across all 12 `k4_mlkem3_*` binaries
(9 core + 3 hardened live-deployed BaoWeb `MLKEM-17-H01` production binaries). -/
def allMlKem3WithSwarOff : List (BioCryptoImage × BitVec 32) :=
  [ (k4_mlkem3_512_c0, 0x01e8#32),  (k4_mlkem3_512_c1, 0x01d4#32),  (k4_mlkem3_512_c2, 0x01e0#32),
    (k4_mlkem3_768_c0, 0x01e8#32),  (k4_mlkem3_768_c1, 0x01d8#32),  (k4_mlkem3_768_c2, 0x01e0#32),
    (k4_mlkem3_1024_c0, 0x01e4#32), (k4_mlkem3_1024_c1, 0x01dc#32), (k4_mlkem3_1024_c2, 0x01e0#32),
    (k4_mlkem3_768_prod_c0, 0x01f0#32), (k4_mlkem3_768_prod_c1, 0x01dc#32),
    (k4_mlkem3_768_prod_c2, 0x01f4#32) ]

/-- Shared `subrFnSwarPl` (32B @ `0x002c`) & `subrDec12E2` (36B) across all 12 `k4_1bio_*` bins,
plus `subrScalePoly0` (28B @ `0x004c`), `subrFnRadix8Ct` (332B), `subrNttCore` (340B), and
`subrInttCore` (300B) across all 8 `k4_1bio_{768,1024}_c{0..3}` bins. -/
theorem k4_1bio_shared_subimages (p : MlKemParam) (c : Fin 4) :
    let d12Off : BitVec 32 := match p with
      | .k512 => 0x09a8#32 | .k768 => 0x099c#32 | .k1024 => 0x0994#32
    SubImageAt (bioCryptoImageBytes (k4_1bio_img p c)) subrFnSwarPl 0#32 0x002c#32 ∧
    SubImageAt (bioCryptoImageBytes (k4_1bio_img p c)) subrDec12E2 0#32 d12Off := by
  have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases p <;> rcases h4 with rfl | rfl | rfl | rfl <;> decide)

theorem k4_1bio_768_1024_ntt_subimages (is1024 : Bool) (c : Fin 4) :
    let img := bioCryptoImageBytes (k4_1bio_img (if is1024 then .k1024 else .k768) c)
    SubImageAt img subrScalePoly0 0#32 0x004c#32 ∧
    SubImageAt img subrFnRadix8Ct 0#32 0x00e0#32 ∧
    SubImageAt img subrNttCore 0#32 0x022c#32 ∧
    SubImageAt img subrInttCore 0#32 0x0380#32 := by
  have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl)) | 3, _ => exact .inr (.inr (.inr rfl))
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases is1024 <;> rcases h4 with rfl | rfl | rfl | rfl <;> decide)

theorem k4_mlkem3_swar_subimages :
    ∀ p ∈ allMlKem3WithSwarOff,
      SubImageAt (bioCryptoImageBytes p.1) subrFnSwarPl 0#32 p.2 := by
  have hall : allMlKem3WithSwarOff.all
      (fun p => checkSubrInBioImg p.1 subrFnSwarPl p.2) = true := by
    decide
  intro p hp
  exact subImageAt_of_checkSubrInBioImg (List.all_eq_true.mp hall p hp)

theorem k4_mlkem3_prod_core_subimages :
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c0) subrMlkem3ProdCore 0#32 0x01f0#32 ∧
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c1) subrMlkem3ProdCore 0#32 0x01dc#32 ∧
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c2) subrMlkem3ProdCore 0#32 0x01f4#32 :=
  ⟨subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide),
   subImageAt_of_checkSubrInBioImg (by decide)⟩

/-! ## 7. `k3_bio_only_turbo` Shared Keccak & Parameter Templates (9 Binaries) -/

/-- Shared 1,512B `keccak_f1600` + 212B `.rodata` tables across all 3 `mlkem_k{0,1,2}` bins. -/
theorem mlkem_k_keccak_subimages :
    SubImageAt (bioCryptoImageBytes mlkem_k0) subrKeccakF1600 0#32 0x0504#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_k1) subrKeccakF1600 0#32 0x0424#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_k2) subrKeccakF1600 0#32 0x03b4#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_k0) rodataKeccakTables 0#32 0x0aec#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_k1) rodataKeccakTables 0#32 0x0a0c#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_k2) rodataKeccakTables 0#32 0x099c#32 :=
  ⟨subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide),
   subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide),
   subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide)⟩

/-- 11-byte `.rodata`-only `CodeTemplate Bool` collapsing `mlkem_p768_{2,3}` and
`mlkem_p1024_{2,3}` (100% identical `.text`!). -/
noncomputable def mlkem_p_768_1024_template (isP3 : Bool) : CodeTemplate Bool :=
  let baseOff : Nat := if isP3 then 2108 else 1912
  { base := bioCryptoImageBytes (if isP3 then mlkem_p768_3 else mlkem_p768_2)
    patches := fun is1024 =>
      if is1024 then
        [ (baseOff, ByteArray.mk #[0x05]), (baseOff + 11, ByteArray.mk #[0x04]),
          (baseOff + 15, ByteArray.mk #[0x03, 0x0b]), (baseOff + 20, ByteArray.mk #[0xb8]),
          (baseOff + 24, ByteArray.mk #[0x23, 0xfc, 0x0f]),
          (baseOff + 28, ByteArray.mk #[0xb3, 0x9c, 0xe8]) ]
      else [] }

theorem mlkem_p_768_1024_matches_template (isP3 is1024 : Bool) :
    let img := match isP3, is1024 with
      | false, false => mlkem_p768_2 | false, true => mlkem_p1024_2
      | true, false => mlkem_p768_3 | true, true => mlkem_p1024_3
    CodeMatchesTemplate (bioCryptoImageBytes img) 0#32 0#32
      (mlkem_p_768_1024_template isP3) is1024 := by
  have hchk : checkBioImgMatchesPatches
      (match isP3, is1024 with
        | false, false => mlkem_p768_2 | false, true => mlkem_p1024_2
        | true, false => mlkem_p768_3 | true, true => mlkem_p1024_3)
      (if isP3 then mlkem_p768_3 else mlkem_p768_2)
      ((mlkem_p_768_1024_template isP3).patches is1024) = true := by
    cases isP3 <;> cases is1024 <;> decide
  exact codeMatchesTemplate_of_bioImgPatches rfl hchk

/-- Shared 44B `scale_poly` across all 6 `mlkem_p{512,768,1024}_{2,3}` binaries. -/
theorem mlkem_p_scalePoly_subimages :
    SubImageAt (bioCryptoImageBytes mlkem_p512_2) subrTurboScalePoly 0#32 0x00e8#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_p512_3) subrTurboScalePoly 0#32 0x00f4#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_p768_2) subrTurboScalePoly 0#32 0x00e8#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_p768_3) subrTurboScalePoly 0#32 0x00f4#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_p1024_2) subrTurboScalePoly 0#32 0x00e8#32 ∧
    SubImageAt (bioCryptoImageBytes mlkem_p1024_3) subrTurboScalePoly 0#32 0x00f4#32 :=
  ⟨subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide),
   subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide),
   subImageAt_of_checkSubrInBioImg (by decide), subImageAt_of_checkSubrInBioImg (by decide)⟩

/-! ## 8. All 24 `micro_stub*_c{0..3}` Hybrid APB Switch Templates & Byte-Identity Aliases -/

/-- Byte-payload equality predicate for two `BioCryptoImage`s (ignoring `name`). -/
def bioImgPayloadEq (a b : BioCryptoImage) : Prop :=
  a.textRegions = b.textRegions ∧ a.rodataChunks = b.rodataChunks ∧ a.binSha256 = b.binSha256

theorem bioCryptoImageBytes_eq_of_payloadEq {a b : BioCryptoImage} (h : bioImgPayloadEq a b) :
    bioCryptoImageBytes a = bioCryptoImageBytes b := by
  simp only [bioCryptoImageBytes, h.1, h.2.1]

/-- The 9 exact byte-identity alias equalities across the 24 `micro_stub*` binaries
(leaving only 15 distinct byte images, which collapse further via parameterized templates). -/
theorem micro_stub_9_aliases :
    bioImgPayloadEq micro_stub_extdma_c1 micro_stub_c1 ∧
    bioImgPayloadEq micro_stub_extdma_c2 micro_stub_c2 ∧
    bioImgPayloadEq micro_stub_extdma_c3 micro_stub_c3 ∧
    bioImgPayloadEq micro_stub_extdma_x31_c1 micro_stub_c1 ∧
    bioImgPayloadEq micro_stub_extdma_x31_c2 micro_stub_c2 ∧
    bioImgPayloadEq micro_stub_extdma_x31_c3 micro_stub_c3 ∧
    bioImgPayloadEq micro_stub_spmd_extdma_x31_c1 micro_stub_spmd_extdma_c1 ∧
    bioImgPayloadEq micro_stub_spmd_extdma_x31_c2 micro_stub_spmd_extdma_c2 ∧
    bioImgPayloadEq micro_stub_spmd_extdma_x31_c3 micro_stub_spmd_extdma_c3 := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- Parameterized `CodeTemplate Bool` collapsing `micro_stub_c1` and `micro_stub_c2`
(all 6 `micro_stub*{c1,c2}` binaries: only 7 bytes at `0x0f50` differ!). -/
noncomputable def microStubHetC12Template : CodeTemplate Bool :=
  { base := bioCryptoImageBytes micro_stub_c1
    patches := fun isC2 =>
      if isC2 then
        [ (0x0f50, ByteArray.mk #[0xca]), (0x0f52, ByteArray.mk #[0x4a]),
          (0x0f54, ByteArray.mk #[0xb2]), (0x0f5a, ByteArray.mk #[0xca]),
          (0x0f5e, ByteArray.mk #[0x4a]), (0x0f68, ByteArray.mk #[0x09]),
          (0x0f6e, ByteArray.mk #[0x11]) ]
      else [] }

/-- Parameterized `CodeTemplate Bool` collapsing `micro_stub_spmd_c1` and `micro_stub_spmd_c2`
(only 4 FIFO-reg bytes at `0x0f40` differ!). -/
noncomputable def microStubSpmdC12Template : CodeTemplate Bool :=
  { base := bioCryptoImageBytes micro_stub_spmd_c1
    patches := fun isC2 =>
      if isC2 then
        [ (0x0f40, ByteArray.mk #[0xca]), (0x0f42, ByteArray.mk #[0xae]),
          (0x0f46, ByteArray.mk #[0x4a]), (0x0f48, ByteArray.mk #[0xb2]) ]
      else [] }

/-- Parameterized `CodeTemplate Bool` collapsing `micro_stub_spmd_extdma_c1` and `c2`
(all 4 `micro_stub_spmd_extdma*{c1,c2}` binaries: only 10 FIFO-reg bytes at `0x0f40` differ!). -/
noncomputable def microStubSpmdExtdmaC12Template : CodeTemplate Bool :=
  { base := bioCryptoImageBytes micro_stub_spmd_extdma_c1
    patches := fun isC2 =>
      if isC2 then
        [ (0x0f40, ByteArray.mk #[0xca]), (0x0f42, ByteArray.mk #[0xae]),
          (0x0f46, ByteArray.mk #[0x4a]), (0x0f48, ByteArray.mk #[0xb2]),
          (0x0f4c, ByteArray.mk #[0x4a]), (0x0f4e, ByteArray.mk #[0xb2]),
          (0x0f52, ByteArray.mk #[0x4a]), (0x0f54, ByteArray.mk #[0xb2]),
          (0x0f58, ByteArray.mk #[0x4a]), (0x0f5a, ByteArray.mk #[0xb2]) ]
      else [] }

theorem micro_stub_templates_certified :
    CodeMatchesTemplate (bioCryptoImageBytes micro_stub_c2) 0#32 0#32
      microStubHetC12Template true ∧
    CodeMatchesTemplate (bioCryptoImageBytes micro_stub_spmd_c2) 0#32 0#32
      microStubSpmdC12Template true ∧
    CodeMatchesTemplate (bioCryptoImageBytes micro_stub_spmd_extdma_c2) 0#32 0#32
      microStubSpmdExtdmaC12Template true :=
  ⟨codeMatchesTemplate_of_bioImgPatches rfl (by decide),
   codeMatchesTemplate_of_bioImgPatches rfl (by decide),
   codeMatchesTemplate_of_bioImgPatches rfl (by decide)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
