/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas2
public import LeanQbe.T.Arm64.IselPairLemmas3
public import LeanQbe.T.Arm64.IselNarrowLemmas
public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.Arm64.Frame

/-!
# `pairMach` Bisimulation & Positional Lifting (`IselPairLemmas4`)

Assembles `pairMach : Machine` over `.single`/`.paired`/`.paired3`/`.block` chunks, proves
bidirectional execution bisimulation against `armMach` (`eventually_pair_of_arm`,
`arm_of_eventually_pair`), and proves positional/label/control-flow lifting for `IselPairLemmas5`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. `unitHost`, `PairAddr`, `PairHost`, `ChunkPos`, `mapChunksPos`, `pairAddrOf` -/

/-- Synthetic 1-byte-per-instruction layout for local straight-line evaluation. -/
@[instance_reducible] def unitLayout : Kraken.LayoutSpec Instr ConstExpr where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := by decide

private theorem unitLayout_sizeBefore_aux (n : Nat) (l : List Directive)
    (hl : ∀ d ∈ l, isPureDir d = true) (k : Nat) (hk : k ≤ l.length) :
    ((l.mapIdx fun idx d =>
      ({ directive := d, size := unitLayout.size d (n + idx) } :
        Kraken.Sized Directive)).take k |>.map (·.size)).sum = k := by
  induction l generalizing n k with
  | nil => simp [Nat.le_zero.mp hk]
  | cons d rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hd := hl d List.mem_cons_self
      cases d with
      | label _ | byteArray _ | word _ _ => simp [isPureDir] at hd
      | instr ins =>
        have hk' : k' ≤ rest.length := Nat.le_of_succ_le_succ hk
        have hih := ih (n + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) k' hk'
        simp only [List.mapIdx_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
          Kraken.LayoutSpec.size]
        have hshift :
            (rest.mapIdx fun idx d =>
              ({ directive := d,
                 size := unitLayout.size d (n + 1 + idx) } :
                Kraken.Sized Directive)) =
            (rest.mapIdx fun idx d =>
              ({ directive := d,
                 size := unitLayout.size d (n + (idx + 1)) } :
                Kraken.Sized Directive)) := by
          congr 1; funext idx d; simp [show n + 1 + idx = n + (idx + 1) from by omega]
        change unitLayout.instrSize (n + 0) +
          ((rest.mapIdx fun idx d =>
            ({ directive := d,
               size := unitLayout.size d (n + (idx + 1)) } :
              Kraken.Sized Directive)).take k' |>.map (·.size)).sum = k' + 1
        rw [← hshift, hih]
        have hsz : unitLayout.instrSize (n + 0) = 1 := rfl
        omega

private theorem unitLayout_sizeBefore_le (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (k : Nat) (hk : k ≤ c.length) : (unitLayout.apply c).sizeBefore k = k := by
  have h := unitLayout_sizeBefore_aux 0 c hc k hk
  simpa [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq] using h

/-- Construct a Kraken `Host` for a pure straight-line directive list `c` of bounded length. -/
@[instance_reducible] def unitHost (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) : Host :=
  Host.ofLayout c unitLayout (by
    simpa [unitLayout_sizeBefore_le c hc c.length (Nat.le_refl _)] using hlen)

theorem unitHost_size {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i : Nat} {d : Directive} (hi : c[i]? = some d) :
    (unitHost c hc hlen).layout.size i = 1 := by
  rw [Kraken.LayoutSpec.toLayout_size unitLayout hi]
  have hd := hc d (List.mem_of_getElem? hi)
  cases d with
  | label _ | byteArray _ | word _ _ => simp [isPureDir] at hd
  | instr _ => rfl

theorem unitHost_addrOf_inj {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i j : Nat} (hi : i ≤ c.length) (hj : j ≤ c.length)
    (heq : @Host.addrOf (unitHost c hc hlen) i = @Host.addrOf (unitHost c hc hlen) j) :
    i = j := by
  letI := unitHost c hc hlen
  have hsb := Host.sizeBefore_eq_of_addrOf_eq heq
  change (unitLayout.apply c).sizeBefore i = (unitLayout.apply c).sizeBefore j at hsb
  rw [unitLayout_sizeBefore_le c hc i hi, unitLayout_sizeBefore_le c hc j hj] at hsb
  omega

private theorem dropWhile_eq_nil_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem unitHost_step1_end {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {s : MachineData} {P : MachineState → Prop} :
    (letI := unitHost c hc hlen; step1 Host.exe ⟨s, Host.addrOf c.length⟩ P) ↔
      P ⟨s, @Host.addrOf (unitHost c hc hlen) c.length⟩ := by
  letI : Host := unitHost c hc hlen
  have hdw : Host.exe.withAddresses.dropWhile (·.addr ≠ Host.addrOf c.length) = [] := by
    refine dropWhile_eq_nil_of _ _ fun x hx => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hk
    have hprog : Host.prog[k]? = c[k]? := rfl
    rw [hprog] at hk
    cases hck : c[k]? with
    | none => simp [hck] at hk
    | some dk =>
      simp only [hck, Option.map_some, Option.some.injEq] at hk; subst hk
      have hlt : k < c.length := (List.getElem?_eq_some_iff.mp hck).1
      rw [decide_eq_true_iff]
      exact fun heq => Nat.ne_of_lt hlt
        (unitHost_addrOf_inj hc hlen (Nat.le_of_lt hlt) (Nat.le_refl _) heq)
  have hd : Host.exe.directivesAtAddress (Host.addrOf c.length) = [] := by
    rw [Kraken.Executable.directivesAtAddress, hdw]; rfl
  change step1 Host.exe ⟨s, Host.addrOf c.length⟩ P ↔ _
  simp [step1, _root_.Executable.step, hd, Directives.interp, Effects.All]

theorem host_addrOf_instr_inj (h : Host) {i j : Nat} {d1 d2 : Instr}
    (hi : h.prog[i]? = some (.instr d1)) (hj : h.prog[j]? = some (.instr d2))
    (heq : @Host.addrOf h i = @Host.addrOf h j) : i = j := by
  letI := h
  have hsb : Host.exe.sizeBefore i = Host.exe.sizeBefore j :=
    Host.sizeBefore_eq_of_addrOf_eq heq
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have hs1 : Host.exe.sizeBefore (i + 1) =
        Host.exe.sizeBefore i + Host.layout.instrSize i := by
      have hc : Host.exe.program[i]? = some ⟨.instr d1, Host.layout.instrSize i⟩ := by
        rw [Host.exe_getElem?, hi]; simp [Kraken.Layout.size, hi]
      exact Kraken.Executable.sizeBefore_succ Host.exe hc
    have hpos : 0 < Host.layout.instrSize i := Host.layout.instrSize_pos i
    have hmono : Host.exe.sizeBefore (i + 1) ≤ Host.exe.sizeBefore j :=
      Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hlt)
    omega
  · rfl
  · have hs2 : Host.exe.sizeBefore (j + 1) =
        Host.exe.sizeBefore j + Host.layout.instrSize j := by
      have hc : Host.exe.program[j]? = some ⟨.instr d2, Host.layout.instrSize j⟩ := by
        rw [Host.exe_getElem?, hj]; simp [Kraken.Layout.size, hj]
      exact Kraken.Executable.sizeBefore_succ Host.exe hc
    have hpos : 0 < Host.layout.instrSize j := Host.layout.instrSize_pos j
    have hmono : Host.exe.sizeBefore (j + 1) ≤ Host.exe.sizeBefore i :=
      Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hgt)
    omega

/-- Address type for the paired-code simulation machine: either a real address in the base
host executable or a virtual mid-point inside a `.paired`, `.paired3`, or `.block` chunk
(for `.block`, `.mid3_2 cIdx step` encodes virtual step `1 ≤ step < orig.length`). -/
inductive PairAddr
  | real (a : Int64)
  | mid (cIdx pIdx : Nat)
  | mid3_1 (cIdx pIdx : Nat)
  | mid3_2 (cIdx pIdx : Nat)
  deriving DecidableEq, Repr

/-- Machine state for `pairMach`. -/
structure PairState where
  data : MachineData
  pc : PairAddr

/-- A base Kraken host together with an embedded paired region `(pairDirs origCode)` at `k0`. -/
structure PairHost where
  base : armMach.Host
  origCode : List Directive
  k0 : Nat
  hk0 : k0 + (pairDirs origCode).length ≤ (armMach.prog base).length
  hInfix : (pairDirs origCode).IsInfixAt (armMach.prog base) k0

/-- Reconstruct the host directive list before pairing by replacing `(pairDirs origCode)` at `k0`
with `origCode`. -/
def origProg (hp : PairHost) : List Directive :=
  (armMach.prog hp.base).take hp.k0 ++ hp.origCode ++
    (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length)

theorem origCode_infix_origProg (hp : PairHost) :
    hp.origCode.IsInfixAt (origProg hp) hp.k0 := by
  have hle := hp.hk0
  rw [List.IsInfixAt, origProg, List.append_assoc,
    List.drop_left' (List.length_take_of_le (by omega))]
  exact ⟨_, rfl⟩

/-- Starting offset in `cs.flatMap PairChunk.out` of chunk `cIdx`. -/
def chunkOutPos (cs : List PairChunk) (cIdx : Nat) : Nat :=
  ((cs.take cIdx).flatMap PairChunk.out).length

theorem chunkOutPos_getElem_chunk {cs : List PairChunk} {cIdx : Nat} {ch : PairChunk}
    (hc : cs[cIdx]? = some ch) {j : Nat} (hj : j < ch.out.length) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx + j]? = ch.out[j]? := by
  induction cs generalizing cIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases cIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [chunkOutPos, List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add,
        List.flatMap_cons]
      exact List.getElem?_append_left hj
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hc
      have hsub := ih hc
      dsimp only [chunkOutPos] at hsub ⊢
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      rw [List.getElem?_append_right (by omega)]
      rw [show c.out.length + ((rest.take c').flatMap PairChunk.out).length + j - c.out.length =
          ((rest.take c').flatMap PairChunk.out).length + j from by omega]
      exact hsub

theorem chunkOutPos_getElem_paired {cs : List PairChunk} {cIdx : Nat} {d1 d2 dp : Directive}
    {hpair : pairStep? d1 d2 = some dp}
    (hc : cs[cIdx]? = some (.paired d1 d2 dp hpair)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp := by
  simpa [PairChunk.out] using chunkOutPos_getElem_chunk hc (j := 0) (by simp [PairChunk.out])

theorem chunkOutPos_getElem_paired3 {cs : List PairChunk} {cIdx : Nat}
    {d1 d2 d3 dp1 dp2 : Directive} {hpair3 : pairStep3? d1 d2 d3 = some (dp1, dp2)}
    (hc : cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 hpair3)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp1 ∧
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx + 1]? = some dp2 :=
  ⟨by simpa [PairChunk.out] using chunkOutPos_getElem_chunk hc (j := 0) (by simp [PairChunk.out]),
   by simpa [PairChunk.out] using chunkOutPos_getElem_chunk hc (j := 1) (by simp [PairChunk.out])⟩

/-- Position of an `orig` offset inside `cs`: either aligned with output index `pIdx`
(`.atBase pIdx`), or at a virtual mid-point inside chunk `cIdx` starting at `pIdx`. -/
inductive ChunkPos
  | atBase (pIdx : Nat)
  | inPair (cIdx pIdx : Nat)
  | inPair3_1 (cIdx pIdx : Nat)
  | inPair3_2 (cIdx pIdx : Nat)
  | inBlk (cIdx pIdx step : Nat)
  deriving DecidableEq, Repr

/-- Shift chunk and output indices of a `ChunkPos` by `(dc, dp)`. -/
def ChunkPos.shift (dc dp : Nat) : ChunkPos → ChunkPos
  | .atBase p => .atBase (p + dp)
  | .inPair c p => .inPair (c + dc) (p + dp)
  | .inPair3_1 c p => .inPair3_1 (c + dc) (p + dp)
  | .inPair3_2 c p => .inPair3_2 (c + dc) (p + dp)
  | .inBlk c p step => .inBlk (c + dc) (p + dp) step

/-- Output index associated with a `ChunkPos`. -/
def ChunkPos.basePos : ChunkPos → Nat
  | .atBase p => p
  | .inPair _ p => p
  | .inPair3_1 _ p => p
  | .inPair3_2 _ p => p
  | .inBlk _ p _ => p

/-- Map an offset `off` inside `cs.flatMap PairChunk.orig` (or past its end) to a `ChunkPos`. -/
def mapChunksPos : List PairChunk → Nat → Nat → Nat → ChunkPos
  | [], _, pIdx, off => .atBase (pIdx + off)
  | .single _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 1)
  | .paired _ _ _ _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx
    else if off = 1 then .inPair cIdx pIdx
    else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 2)
  | .paired3 _ _ _ _ _ _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx
    else if off = 1 then .inPair3_1 cIdx pIdx
    else if off = 2 then .inPair3_2 cIdx pIdx
    else mapChunksPos rest (cIdx + 1) (pIdx + 2) (off - 3)
  | .block orig out _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx
    else if off < orig.length then .inBlk cIdx pIdx off
    else mapChunksPos rest (cIdx + 1) (pIdx + out.length) (off - orig.length)

theorem mapChunksPos_shift (cs : List PairChunk) (cIdx dc pIdx dp off : Nat) :
    mapChunksPos cs (cIdx + dc) (pIdx + dp) off =
      (mapChunksPos cs cIdx pIdx off).shift dc dp := by
  induction cs generalizing cIdx pIdx off with
  | nil => simp [mapChunksPos, ChunkPos.shift]; omega
  | cons c rest ih =>
    cases c with
    | single _ =>
      dsimp only [mapChunksPos]
      split
      · rfl
      · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
        exact ih (cIdx + 1) (pIdx + 1) (off - 1)
    | paired _ _ _ _ =>
      dsimp only [mapChunksPos]
      split
      · rfl
      · split
        · rfl
        · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
          exact ih (cIdx + 1) (pIdx + 1) (off - 2)
    | paired3 _ _ _ _ _ _ =>
      dsimp only [mapChunksPos]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 2]
            exact ih (cIdx + 1) (pIdx + 2) (off - 3)
    | block orig out _ =>
      dsimp only [mapChunksPos]
      split
      · rfl
      · split
        · rfl
        · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp out.length]
          exact ih (cIdx + 1) (pIdx + out.length) (off - orig.length)

theorem mapChunksPos_zero (cs : List PairChunk) (cIdx pIdx : Nat) :
    mapChunksPos cs cIdx pIdx 0 = .atBase pIdx := by
  cases cs with
  | nil => simp [mapChunksPos]
  | cons x _ => cases x <;> simp [mapChunksPos]

theorem mapChunksPos_cons_ge (c : PairChunk) (rest : List PairChunk)
    (cIdx pIdx off : Nat) (hge : c.orig.length ≤ off) :
    mapChunksPos (c :: rest) cIdx pIdx off =
      (mapChunksPos rest 0 0 (off - c.orig.length)).shift (cIdx + 1) (pIdx + c.out.length) := by
  have hsh := mapChunksPos_shift rest 0 (cIdx + 1) 0 (pIdx + c.out.length) (off - c.orig.length)
  simp only [Nat.zero_add] at hsh
  cases c with
  | single _ =>
    simp only [PairChunk.orig, PairChunk.out, List.length_singleton] at hge hsh ⊢
    simp only [mapChunksPos, show ¬(off = 0) from by omega, ↓reduceIte, hsh]
  | paired _ _ _ _ =>
    simp only [PairChunk.orig, PairChunk.out, List.length_cons, List.length_nil] at hge hsh ⊢
    simp only [mapChunksPos, show ¬(off = 0) from by omega, show ¬(off = 1) from by omega,
      ↓reduceIte, hsh]
  | paired3 _ _ _ _ _ _ =>
    simp only [PairChunk.orig, PairChunk.out, List.length_cons, List.length_nil] at hge hsh ⊢
    simp only [mapChunksPos, show ¬(off = 0) from by omega, show ¬(off = 1) from by omega,
      show ¬(off = 2) from by omega, ↓reduceIte, hsh]
  | block orig out hb =>
    have hge2 := (pairBlock_props hb).1
    simp only [PairChunk.orig, PairChunk.out] at hge hsh ⊢
    simp only [mapChunksPos, show ¬(off = 0) from by omega, show ¬(off < orig.length) from by omega,
      ↓reduceIte, hsh]

theorem mapChunksPos_past (cs : List PairChunk) (off : Nat) :
    mapChunksPos cs 0 0 ((cs.flatMap PairChunk.orig).length + off) =
      .atBase ((cs.flatMap PairChunk.out).length + off) := by
  induction cs generalizing off with
  | nil => simp [mapChunksPos]
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [mapChunksPos_cons_ge c rest 0 0 _ (by omega)]
    rw [show c.orig.length + (rest.flatMap PairChunk.orig).length + off - c.orig.length =
        (rest.flatMap PairChunk.orig).length + off from by omega]
    rw [ih off]; simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega

theorem mapChunksPos_atBase_spec (cs : List PairChunk) (off pIdx : Nat)
    (hoff : off < (cs.flatMap PairChunk.orig).length)
    (hm : mapChunksPos cs 0 0 off = .atBase pIdx) :
    pIdx < (cs.flatMap PairChunk.out).length ∧
    ∃ cIdx, cIdx < cs.length ∧ pIdx = chunkOutPos cs cIdx ∧
      match cs[cIdx]? with
      | some (.single d) =>
        (cs.flatMap PairChunk.orig)[off]? = some d ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some d ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 1)
      | some (.paired d1 _ dp _) =>
        (cs.flatMap PairChunk.orig)[off]? = some d1 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair cIdx pIdx
      | some (.paired3 d1 _ _ dp1 dp2 _) =>
        (cs.flatMap PairChunk.orig)[off]? = some d1 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp1 ∧
        (cs.flatMap PairChunk.out)[pIdx + 1]? = some dp2 ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair3_1 cIdx pIdx
      | some (.block orig out _) =>
        (∀ j < orig.length, (cs.flatMap PairChunk.orig)[off + j]? = orig[j]?) ∧
        (∀ j < out.length, (cs.flatMap PairChunk.out)[pIdx + j]? = out[j]?) ∧
        mapChunksPos cs 0 0 (off + 1) = .inBlk cIdx pIdx 1
      | none => False := by
  induction cs generalizing off pIdx with
  | nil => simp at hoff
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single d =>
        have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
        subst h0; simp only [mapChunksPos, ↓reduceIte, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos, mapChunksPos_zero]
      | paired d1 d2 dp hp =>
        have h0 : off = 0 := by
          simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
          by_cases h0 : off = 0
          · exact h0
          · have h1 : off = 1 := by omega
            subst h1; simp [mapChunksPos] at hm
        subst h0; simp only [mapChunksPos, ↓reduceIte, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos]
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        have h0 : off = 0 := by
          simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
          by_cases h0 : off = 0
          · exact h0
          · by_cases h1 : off = 1
            · subst h1; simp [mapChunksPos] at hm
            · have h2 : off = 2 := by omega
              subst h2; simp [mapChunksPos] at hm
        subst h0; simp only [mapChunksPos, ↓reduceIte, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos]
      | block orig out hb =>
        have hpr := pairBlock_props hb
        simp only [PairChunk.orig] at hlt
        have h0 : off = 0 := by
          by_cases h0 : off = 0
          · exact h0
          · simp [mapChunksPos, h0, hlt] at hm
        subst h0; simp only [mapChunksPos, ↓reduceIte, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp only [List.flatMap_cons, PairChunk.out, List.length_append]; omega,
          0, by simp, rfl, ?_⟩
        refine ⟨fun j hj => by
            simp only [List.flatMap_cons, PairChunk.orig, Nat.zero_add]
            exact List.getElem?_append_left hj,
          fun j hj => by
            simp only [List.flatMap_cons, PairChunk.out, Nat.zero_add]
            exact List.getElem?_append_left hj,
          by simp [mapChunksPos, show 1 < orig.length from by omega]⟩
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ | inBlk _ _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | atBase p' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.atBase.injEq] at hm; subst hm
        simp only [List.flatMap_cons, List.length_append] at hoff
        obtain ⟨hplt, c', hclt, hp', hrest⟩ := ih (off - c.orig.length) p' (by omega) hsub
        refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega,
          c' + 1, by simp; omega, ?_, ?_⟩
        · simp only [chunkOutPos, List.take_succ_cons, List.flatMap_cons, List.length_append, hp']
          omega
        · have hnext : mapChunksPos (c :: rest) 0 0 (off + 1) =
              (mapChunksPos rest 0 0 (off - c.orig.length + 1)).shift 1 c.out.length := by
            rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (by omega)]
            simp only [Nat.zero_add, show off + 1 - c.orig.length = off - c.orig.length + 1 from
              by omega]
          have hflat : ∀ j, ((c :: rest).flatMap PairChunk.orig)[off + j]? =
              (rest.flatMap PairChunk.orig)[off - c.orig.length + j]? := fun j => by
            simp only [List.flatMap_cons]
            rw [List.getElem?_append_right (by omega)]
            congr 1; omega
          have hout : ∀ j, ((c :: rest).flatMap PairChunk.out)[p' + c.out.length + j]? =
              (rest.flatMap PairChunk.out)[p' + j]? := fun j => by
            simp only [List.flatMap_cons]
            rw [List.getElem?_append_right (by omega)]
            congr 1; omega
          cases hc : rest[c']? with
          | none => simp [hc] at hrest
          | some x =>
            rw [hc] at hrest
            simp only [List.getElem?_cons_succ, hc, hnext]
            cases x with
            | single d' =>
              rcases hrest with ⟨h1, h2, h3⟩
              refine ⟨by simpa using (hflat 0).trans h1, by simpa using (hout 0).trans h2, ?_⟩
              rw [h3]; simp only [ChunkPos.shift]; congr 1; omega
            | paired d1' d2' dp' hp' =>
              rcases hrest with ⟨h1, h2, h3⟩
              refine ⟨by simpa using (hflat 0).trans h1, by simpa using (hout 0).trans h2, ?_⟩
              rw [h3]; rfl
            | paired3 d1' d2' d3' dp1' dp2' hp' =>
              rcases hrest with ⟨h1, h2, h3, h4⟩
              refine ⟨by simpa using (hflat 0).trans h1, by simpa using (hout 0).trans h2,
                by simpa using (hout 1).trans h3, ?_⟩
              rw [h4]; rfl
            | block orig' out' hb' =>
              rcases hrest with ⟨h1, h2, h3⟩
              refine ⟨fun j hj => (hflat j).trans (h1 j hj), fun j hj => (hout j).trans (h2 j hj),
                ?_⟩
              rw [h3]; rfl

theorem mapChunksPos_inPair_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 dp h,
        cs[cIdx]? = some (.paired d1 d2 dp h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 1) := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
        subst h0; simp [mapChunksPos] at hm
      | paired d1 d2 dp hp =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        by_cases h0 : off = 0
        · subst h0; simp [mapChunksPos] at hm
        · have h1 : off = 1 := by omega
          subst h1; simp only [mapChunksPos, Nat.one_ne_zero, ↓reduceIte,
            ChunkPos.inPair.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
            d1, d2, dp, hp, rfl, rfl, rfl, ?_⟩
          simp [mapChunksPos, mapChunksPos_zero]
      | paired3 _ _ _ _ _ _ =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 ∨ off = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [mapChunksPos] at hm
      | block orig _ _ =>
        simp only [PairChunk.orig] at hlt
        by_cases h0 : off = 0 <;> simp [mapChunksPos, h0, hlt] at hm
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | atBase _ | inPair3_1 _ _ | inPair3_2 _ _ | inBlk _ _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | inPair c' p' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.inPair.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        obtain ⟨hoff', hclt, hplt, hp', d1, d2, dp, hp, hget, hflat, hout, hnext⟩ :=
          ih (off - c.orig.length) c' p' hsub
        simp only [List.flatMap_cons, List.length_append]
        refine ⟨by omega, by simp; omega, by omega,
          by simp only [chunkOutPos, List.take_succ_cons, List.flatMap_cons, List.length_append,
              hp']; omega,
          d1, d2, dp, hp, hget, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hflat
        · rw [List.getElem?_append_right (by omega)]
          rw [show p' + c.out.length - c.out.length = p' from by omega]; exact hout
        · rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (by omega),
            show off + 1 - c.orig.length = off - c.orig.length + 1 from by omega, hnext]
          simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega

theorem mapChunksPos_inPair3_1_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_1 cIdx pIdx) :
    off + 1 < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.orig)[off + 1]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair3_2 cIdx pIdx := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
        subst h0; simp [mapChunksPos] at hm
      | paired _ _ _ _ =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 := by omega
        rcases this with rfl | rfl <;> simp [mapChunksPos] at hm
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 ∨ off = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp [mapChunksPos] at hm
        · simp only [mapChunksPos, Nat.one_ne_zero, ↓reduceIte,
            ChunkPos.inPair3_1.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
            d1, d2, d3, dp1, dp2, hp, rfl, rfl, rfl, rfl⟩
        · simp [mapChunksPos] at hm
      | block orig _ _ =>
        simp only [PairChunk.orig] at hlt
        by_cases h0 : off = 0 <;> simp [mapChunksPos, h0, hlt] at hm
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | atBase _ | inPair _ _ | inPair3_2 _ _ | inBlk _ _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | inPair3_1 c' p' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.inPair3_1.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        obtain ⟨hoff', hclt, hplt, hp', d1, d2, d3, dp1, dp2, hp, hget, hf1, hf2, hnext⟩ :=
          ih (off - c.orig.length) c' p' hsub
        simp only [List.flatMap_cons, List.length_append]
        refine ⟨by omega, by simp; omega, by omega,
          by simp only [chunkOutPos, List.take_succ_cons, List.flatMap_cons, List.length_append,
              hp']; omega,
          d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hf1
        · rw [List.getElem?_append_right (by omega),
            show off + 1 - c.orig.length = off - c.orig.length + 1 from by omega]; exact hf2
        · rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (by omega),
            show off + 1 - c.orig.length = off - c.orig.length + 1 from by omega, hnext]
          simp only [ChunkPos.shift, Nat.zero_add]

theorem mapChunksPos_inPair3_2_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_2 cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 2) := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
        subst h0; simp [mapChunksPos] at hm
      | paired _ _ _ _ =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 := by omega
        rcases this with rfl | rfl <;> simp [mapChunksPos] at hm
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 ∨ off = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp [mapChunksPos] at hm
        · simp [mapChunksPos] at hm
        · simp only [mapChunksPos, show ¬((2 : Nat) = 0) from by decide,
            show ¬((2 : Nat) = 1) from by decide, ↓reduceIte, ChunkPos.inPair3_2.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
            d1, d2, d3, dp1, dp2, hp, rfl, rfl, ?_⟩
          simp [mapChunksPos, mapChunksPos_zero]
      | block orig _ _ =>
        simp only [PairChunk.orig] at hlt
        by_cases h0 : off = 0 <;> simp [mapChunksPos, h0, hlt] at hm
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | atBase _ | inPair _ _ | inPair3_1 _ _ | inBlk _ _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | inPair3_2 c' p' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.inPair3_2.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        obtain ⟨hoff', hclt, hplt, hp', d1, d2, d3, dp1, dp2, hp, hget, hf, hnext⟩ :=
          ih (off - c.orig.length) c' p' hsub
        simp only [List.flatMap_cons, List.length_append]
        refine ⟨by omega, by simp; omega, by omega,
          by simp only [chunkOutPos, List.take_succ_cons, List.flatMap_cons, List.length_append,
              hp']; omega,
          d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hf
        · rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (by omega),
            show off + 1 - c.orig.length = off - c.orig.length + 1 from by omega, hnext]
          simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega

theorem mapChunksPos_inBlk_spec (cs : List PairChunk) (off cIdx pIdx step : Nat)
    (hm : mapChunksPos cs 0 0 off = .inBlk cIdx pIdx step) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ orig out hb,
        cs[cIdx]? = some (.block orig out hb) ∧
        1 ≤ step ∧ step < orig.length ∧
        (∀ j < orig.length - step,
          (cs.flatMap PairChunk.orig)[off + j]? = orig[step + j]?) ∧
        mapChunksPos cs 0 0 (off + 1) =
          (if step + 1 < orig.length then .inBlk cIdx pIdx (step + 1)
           else .atBase (pIdx + out.length)) := by
  induction cs generalizing off cIdx pIdx step with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
        subst h0; simp [mapChunksPos] at hm
      | paired _ _ _ _ =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 := by omega
        rcases this with rfl | rfl <;> simp [mapChunksPos] at hm
      | paired3 _ _ _ _ _ _ =>
        simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
        have : off = 0 ∨ off = 1 ∨ off = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [mapChunksPos] at hm
      | block orig out hb =>
        have hpr := pairBlock_props hb
        simp only [PairChunk.orig] at hlt
        by_cases h0 : off = 0
        · subst h0; simp [mapChunksPos] at hm
        · simp only [mapChunksPos, h0, hlt, ↓reduceIte, ChunkPos.inBlk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp only [List.flatMap_cons, PairChunk.orig, List.length_append]; omega,
            by simp, by simp only [List.flatMap_cons, PairChunk.out, List.length_append]; omega,
            rfl, orig, out, hb, rfl, by omega, hlt, ?_, ?_⟩
          · intro j hj
            simp only [List.flatMap_cons, PairChunk.orig]
            exact List.getElem?_append_left (by omega)
          · by_cases hnxt : off + 1 < orig.length
            · simp [mapChunksPos, hnxt]
            · simp only [hnxt, ↓reduceIte, Nat.zero_add]
              rw [mapChunksPos_cons_ge (.block orig out hb) rest 0 0 (off + 1) (by
                simp only [PairChunk.orig]; omega)]
              have heq : off + 1 - orig.length = 0 := by omega
              simp only [PairChunk.orig, PairChunk.out, heq, mapChunksPos_zero, ChunkPos.shift,
                Nat.zero_add]
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | atBase _ | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | inBlk c' p' step' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.inBlk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        obtain ⟨hoff', hclt, hplt, hp', orig, out, hb, hget, hs1, hslt, hflat, hnext⟩ :=
          ih (off - c.orig.length) c' p' step' hsub
        simp only [List.flatMap_cons, List.length_append]
        refine ⟨by omega, by simp; omega, by omega,
          by simp only [chunkOutPos, List.take_succ_cons, List.flatMap_cons, List.length_append,
              hp']; omega,
          orig, out, hb, hget, hs1, hslt, ?_, ?_⟩
        · intro j hj
          rw [List.getElem?_append_right (by omega),
            show off + j - c.orig.length = off - c.orig.length + j from by omega]
          exact hflat j hj
        · rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (by omega),
            show off + 1 - c.orig.length = off - c.orig.length + 1 from by omega, hnext]
          split
          · simp only [ChunkPos.shift, Nat.zero_add]
          · simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega

theorem mapChunksPos_label_preimage (cs : List PairChunk) {pIdx : Nat} {l : Sym}
    (hc : (cs.flatMap PairChunk.out)[pIdx]? = some (.label l)) :
    ∃ off < (cs.flatMap PairChunk.orig).length,
      mapChunksPos cs 0 0 off = .atBase pIdx ∧
      (cs.flatMap PairChunk.orig)[off]? = some (.label l) := by
  induction cs generalizing pIdx with
  | nil => simp at hc
  | cons c rest ih =>
    by_cases hlt : pIdx < c.out.length
    · simp only [List.flatMap_cons] at hc
      rw [List.getElem?_append_left hlt] at hc
      cases c with
      | single d =>
        have h0 : pIdx = 0 := by simp [PairChunk.out] at hlt; omega
        subst h0; simp only [PairChunk.out, List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact ⟨0, by simp [PairChunk.orig], by simp [mapChunksPos], by simp [PairChunk.orig]⟩
      | paired d1 d2 dp hp =>
        have h0 : pIdx = 0 := by simp [PairChunk.out] at hlt; omega
        subst h0; simp only [PairChunk.out, List.getElem?_cons_zero, Option.some.injEq] at hc
        exact absurd hc (pairStep_not_label hp l).2.2
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        simp only [PairChunk.out, List.length_cons, List.length_nil] at hlt
        have : pIdx = 0 ∨ pIdx = 1 := by omega
        rcases this with rfl | rfl
        · simp only [PairChunk.out, List.getElem?_cons_zero, Option.some.injEq] at hc
          exact absurd hc (pairStep3_not_label hp l).2.2.2.1
        · simp only [PairChunk.out, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hc
          exact absurd hc (pairStep3_not_label hp l).2.2.2.2
      | block orig out hb =>
        have hout := (pairBlock_props hb).2.2.2.1
        obtain ⟨ins, hins⟩ := hout (.label l) (List.mem_of_getElem? hc)
        cases hins
    · have hge : c.out.length ≤ pIdx := Nat.le_of_not_lt hlt
      simp only [List.flatMap_cons] at hc
      rw [List.getElem?_append_right hge] at hc
      obtain ⟨off', hoff', hm', hget'⟩ := ih hc
      refine ⟨c.orig.length + off', by simp only [List.flatMap_cons, List.length_append]; omega,
        ?_, ?_⟩
      · rw [mapChunksPos_cons_ge c rest 0 0 _ (by omega), Nat.add_sub_cancel_left, hm']
        simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega
      · simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hget'

/-- Address of the `i`-th directive of `origProg hp` in `pairMach`. -/
def pairAddrOf (hp : PairHost) (i : Nat) : PairAddr :=
  letI := hp.base
  if i < hp.k0 then .real (Host.addrOf i)
  else
    match mapChunksPos (pairChunks hp.origCode) 0 0 (i - hp.k0) with
    | .atBase pIdx => .real (Host.addrOf (hp.k0 + pIdx))
    | .inPair cIdx pIdx => .mid cIdx pIdx
    | .inPair3_1 cIdx pIdx => .mid3_1 cIdx pIdx
    | .inPair3_2 cIdx pIdx => .mid3_2 cIdx pIdx
    | .inBlk cIdx _ step => .mid3_2 cIdx step

/-! ## 2. `pairMach` and Execution Bisimulation -/

/-- Small-step relation of `pairMach`. At `.real a`, allows either taking a real `armMach.step`
in `hp.base` or entering the virtual original sequence of a `.paired` (`2 -> 1`), `.paired3`
(`3 -> 2`), or `.block` (`m -> n`) chunk starting at `a`. -/
def pairStep (hp : PairHost) (st : PairState) (post : PairState → Prop) : Prop :=
  letI := hp.base
  match st.pc with
  | .mid cIdx pIdx =>
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired _ d2 _ _) =>
      (d2.interp st.data
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => post ⟨ms.data, .real ms.pc⟩)
    | _ => False
  | .mid3_1 cIdx pIdx =>
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired3 _ d2 _ _ _ _) =>
      (d2.interp st.data
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => post ⟨ms.data, .mid3_2 cIdx pIdx⟩)
    | _ => False
  | .mid3_2 cIdx arg =>
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired3 _ _ d3 _ _ _) =>
      (d3.interp st.data
        ⟨Host.addrOf (hp.k0 + arg), Host.addrOf (hp.k0 + arg + 2)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + arg + 2)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => post ⟨ms.data, .real ms.pc⟩)
    | some (.block orig out _) =>
      let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      match orig[arg]? with
      | some d =>
        let nextPc :=
          if arg + 1 < orig.length then PairAddr.mid3_2 cIdx (arg + 1)
          else PairAddr.real (Host.addrOf (hp.k0 + pIdx + out.length))
        (d.interp st.data
          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => post ⟨ms.data, nextPc⟩)
      | none => False
    | _ => False
  | .real a =>
    armMach.step hp.base ⟨st.data, a⟩ (fun ms => post ⟨ms.data, .real ms.pc⟩) ∨
    ∃ cIdx,
      let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      Host.addrOf (hp.k0 + pIdx) = a ∧
      match (pairChunks hp.origCode)[cIdx]? with
      | some (.paired d1 _ _ _) =>
        (d1.interp st.data
          ⟨a, Host.addrOf (hp.k0 + pIdx + 1)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => post ⟨ms.data, .mid cIdx pIdx⟩)
      | some (.paired3 d1 _ _ _ _ _) =>
        (d1.interp st.data
          ⟨a, Host.addrOf (hp.k0 + pIdx + 2)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => post ⟨ms.data, .mid3_1 cIdx pIdx⟩)
      | some (.block orig out _) =>
        match orig[0]? with
        | some d0 =>
          (d0.interp st.data
            ⟨a, Host.addrOf (hp.k0 + pIdx + out.length)⟩
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
            (fun a' s' => .done ⟨s', a'⟩)).All
              (fun ms => post ⟨ms.data, .mid3_2 cIdx 1⟩)
        | none => False
      | _ => False

/-- Paired-execution machine matching `armMach`'s data/register/memory/condition signatures. -/
@[reducible] def pairMach : Machine Reg Empty ArmCond Directive where
  MData := MachineData
  Addr := PairAddr
  State := PairState
  Host := PairHost
  getGpr := armMach.getGpr
  getVec := armMach.getVec
  evalCond := armMach.evalCond
  mem := armMach.mem
  mkState s a := ⟨s, a⟩
  pc st := st.pc
  data st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog := origProg
  addrOf := pairAddrOf
  labelAddr hp l := .real (armMach.labelAddr hp.base l)
  addrBits
    | .real a => a.toBitVec
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => 0#64
  ofBits bv := .real (Int64.ofBitVec bv)
  addrValid
    | .real _ => True
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => False
  addrBits_ofBits bv := Int64.toBitVec_ofBitVec bv
  ofBits_addrBits := fun {a} h => by
    cases a with
    | real a' => exact congrArg PairAddr.real (Int64.ofBitVec_toBitVec a')
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim h
  addrValid_ofBits _ := trivial
  addrValid_labelAddr _ _ := trivial
  step := pairStep

/-- Lift a base-machine postcondition to `pairMach` (requiring termination at a `.real` address). -/
def PairPost (P : MachineState → Prop) : PairState → Prop
  | ⟨d, .real a⟩ => P ⟨d, a⟩
  | ⟨_, .mid _ _⟩ | ⟨_, .mid3_1 _ _⟩ | ⟨_, .mid3_2 _ _⟩ => False

private def SimInv (hp : PairHost) (P : MachineState → Prop) : PairState → Prop
  | ⟨d, .real a⟩ => Eventually (armMach.step hp.base) P ⟨d, a⟩
  | ⟨d, .mid cIdx pIdx⟩ =>
    letI := hp.base
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired _ d2 _ _) =>
      (d2.interp d
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms)
    | _ => False
  | ⟨d, .mid3_1 cIdx pIdx⟩ =>
    letI := hp.base
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired3 _ d2 d3 _ _ _) =>
      (d2.interp d
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
        (fun s₂ => d3.interp s₂
          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
          (fun a' s' => .done ⟨s', a'⟩))
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms)
    | _ => False
  | ⟨d, .mid3_2 cIdx arg⟩ =>
    letI := hp.base
    match (pairChunks hp.origCode)[cIdx]? with
    | some (.paired3 _ _ d3 _ _ _) =>
      (d3.interp d
        ⟨Host.addrOf (hp.k0 + arg), Host.addrOf (hp.k0 + arg + 2)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + arg + 2)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms)
    | some (.block orig out _) =>
      let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      (interpList (orig.drop arg) d
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms)
    | _ => False

theorem pairChunks_out_prog (hp : PairHost) {pIdx : Nat} {d : Directive}
    (ho : ((pairChunks hp.origCode).flatMap PairChunk.out)[pIdx]? = some d) :
    hp.base.prog[hp.k0 + pIdx]? = some d := by
  rw [pairChunks_paired] at ho
  have hltp : pIdx < (pairDirs hp.origCode).length := (List.getElem?_eq_some_iff.mp ho).1
  have hin := List.isInfixAt_iff_getElem?.mp hp.hInfix pIdx hltp
  rw [List.getElem?_eq_getElem hltp, Option.some.injEq] at ho
  rw [hin, ho]

theorem effects_all_mono {eff : Effects} {P Q : MachineState → Prop}
    (h : eff.All P) (hm : ∀ st, P st → Q st) : eff.All Q := by
  induction eff with
  | done a => exact hm a h
  | unimplemented _ => exact h
  | unaligned_sp _ => exact h
  | nonmem_load _ _ _ _ => exact h
  | nonmem_store _ _ _ _ => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ _ ih => exact ih () h
  | require_write_access _ _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h

theorem step1_mono {e : Executable} {st : MachineState} {P Q : MachineState → Prop}
    (h : step1 e st P) (hm : ∀ st', P st' → Q st') : step1 e st Q :=
  effects_all_mono h hm

theorem pairStep_mono {hp : PairHost} {st : PairState} {P Q : PairState → Prop}
    (h : pairStep hp st P) (hm : ∀ st', P st' → Q st') : pairStep hp st Q := by
  letI := hp.base
  rcases st with ⟨d, pc⟩
  dsimp only [pairStep] at h ⊢
  cases pc with
  | mid cIdx pIdx =>
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => simp [hch] at h
    | some ch =>
      cases ch with
      | single _ | paired3 _ _ _ _ _ _ | block _ _ _ => simp [hch] at h
      | paired _ _ _ _ =>
        simp only [hch] at h ⊢
        exact effects_all_mono h fun ms hms => hm _ hms
  | mid3_1 cIdx pIdx =>
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => simp [hch] at h
    | some ch =>
      cases ch with
      | single _ | paired _ _ _ _ | block _ _ _ => simp [hch] at h
      | paired3 _ _ _ _ _ _ =>
        simp only [hch] at h ⊢
        exact effects_all_mono h fun ms hms => hm _ hms
  | mid3_2 cIdx arg =>
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => simp [hch] at h
    | some ch =>
      cases ch with
      | single _ | paired _ _ _ _ => simp [hch] at h
      | paired3 _ _ _ _ _ _ =>
        simp only [hch] at h ⊢
        exact effects_all_mono h fun ms hms => hm _ hms
      | block orig out _ =>
        simp only [hch] at h ⊢
        cases hget : orig[arg]? with
        | none => simp [hget] at h
        | some d' =>
          simp only [hget] at h ⊢
          exact effects_all_mono h fun ms hms => hm _ hms
  | real a =>
    rcases h with harm | ⟨cIdx, ha, hch⟩
    · exact Or.inl (step1_mono harm fun ms hms => hm _ hms)
    · refine Or.inr ⟨cIdx, ha, ?_⟩
      cases hc : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hc] at hch
      | some ch =>
        cases ch with
        | single _ => simp [hc] at hch
        | paired _ _ _ _ =>
          simp only [hc] at hch ⊢
          exact effects_all_mono hch fun ms hms => hm _ hms
        | paired3 _ _ _ _ _ _ =>
          simp only [hc] at hch ⊢
          exact effects_all_mono hch fun ms hms => hm _ hms
        | block orig out _ =>
          simp only [hc] at hch ⊢
          cases h0 : orig[0]? with
          | none => simp [h0] at hch
          | some d0 =>
            simp only [h0] at hch ⊢
            exact effects_all_mono hch fun ms hms => hm _ hms

theorem eventually_pair_of_arm (hp : PairHost) {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (armMach.step hp.base) P st) :
    Eventually (pairMach.step hp) (PairPost P) ⟨st.data, .real st.pc⟩ := by
  letI := hp.base
  induction h with
  | done st' hp' => exact Eventually.done _ hp'
  | step st' _ hs _ ih =>
    exact step_cps (pairMach.step hp) (PairPost P) ⟨st'.data, .real st'.pc⟩
      (Or.inl (step1_mono hs fun ms hms => ih ms hms))

private theorem eventually_of_interpList (hp : PairHost) {P : MachineState → Prop}
    (ds : List Directive) (k : Nat) (s : MachineData) (p : Std.Rco Int64)
    (hpure : ∀ d ∈ ds, isPureDir d = true)
    (hprog : ∀ j < ds.length, hp.base.prog[k + j]? = ds[j]?)
    (h : (letI := hp.base; interpList ds s p
      (fun s' => .done ⟨s', Host.addrOf (k + ds.length)⟩)
      (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => Eventually (armMach.step hp.base) P ms)) :
    Eventually (armMach.step hp.base) P ⟨s, @Host.addrOf hp.base k⟩ := by
  letI := hp.base
  induction ds generalizing k s with
  | nil => simpa [interpList, Effects.All] using h
  | cons d rest ih =>
    have hdP := hpure d List.mem_cons_self
    have hrestP : ∀ x ∈ rest, isPureDir x = true := fun x hx => hpure x (List.mem_cons_of_mem _ hx)
    have hdk : hp.base.prog[k]? = some d := by simpa using hprog 0 (by simp)
    have hpos : 0 < Host.layout.size k := by
      dsimp only [Kraken.Layout.size]
      rw [hdk]
      cases d with
      | label _ | byteArray _ | word _ _ => simp [isPureDir] at hdP
      | instr _ => exact Host.layout.instrSize_pos _
    have hsplit :
        (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
          (fun s₁ => .done ⟨s₁, Host.addrOf (k + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => ms.pc = Host.addrOf (k + 1) ∧
            (interpList rest ms.data p
              (fun s' => .done ⟨s', Host.addrOf (k + 1 + rest.length)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
      refine (isPureDir_all_iff hdP s p ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        _ _ _ _ _ _ fun s₁ => ?_).mp (by
          simpa [interpList, List.length_cons, show k + (rest.length + 1) = k + 1 + rest.length
            from by omega] using h)
      simp only [Effects.All, true_and]
    refine step_cps (armMach.step hp.base) P ⟨s, Host.addrOf k⟩ ?_
    dsimp only [armMach, hostStep]
    rw [Host.step1_iff_interp hdk hpos]
    refine effects_all_mono hsplit fun ms ⟨hpc, hr⟩ => ?_
    rcases ms with ⟨s₁, pc₁⟩; dsimp only at hpc; subst hpc
    exact ih (k + 1) s₁ hrestP
      (fun j hj => by
        simpa [show k + 1 + j = k + (j + 1) from by omega] using
          hprog (j + 1) (by simp; omega)) hr

private theorem arm_of_eventually_pair_aux (hp : PairHost) {P : MachineState → Prop}
    {st : PairState} (h : Eventually (pairMach.step hp) (PairPost P) st) : SimInv hp P st := by
  letI := hp.base
  induction h with
  | done st' hq =>
    rcases st' with ⟨d, pc⟩
    cases pc with
    | real a => exact Eventually.done (⟨d, a⟩ : MachineState) hq
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hq
  | step st' _ hs _ ih =>
    rcases st' with ⟨d, pc⟩
    cases pc with
    | mid cIdx pIdx =>
      dsimp only [pairMach, pairStep] at hs
      dsimp only [SimInv]
      cases hch : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hch] at hs
      | some ch =>
        cases ch with
        | single _ | paired3 _ _ _ _ _ _ | block _ _ _ => simp [hch] at hs
        | paired _ _ _ _ =>
          simp only [hch] at hs ⊢
          exact effects_all_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
    | mid3_1 cIdx pIdx =>
      dsimp only [pairMach, pairStep] at hs
      dsimp only [SimInv]
      cases hch : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hch] at hs
      | some ch =>
        cases ch with
        | single _ | paired _ _ _ _ | block _ _ _ => simp [hch] at hs
        | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
          simp only [hch] at hs ⊢
          have hpur := pairStep3_isPureDir hpair3
          have hcomp :
              (d2.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                (fun a' s' => .done ⟨s', a'⟩)).All
                  (fun ms =>
                    (d3.interp ms.data
                      ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                      (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                      (fun a' s' => .done ⟨s', a'⟩)).All
                        (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
            refine effects_all_mono hs fun ms hms => ?_
            have hm2 := ih ⟨ms.data, .mid3_2 cIdx pIdx⟩ hms
            dsimp only [SimInv] at hm2; rw [hch] at hm2; exact hm2
          refine (isPureDir_all_iff hpur.2.1 d
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
            _ _ _ _ _ _ fun _ => by rfl).mp hcomp
    | mid3_2 cIdx arg =>
      dsimp only [pairMach, pairStep] at hs
      dsimp only [SimInv]
      cases hch : (pairChunks hp.origCode)[cIdx]? with
      | none => simp [hch] at hs
      | some ch =>
        cases ch with
        | single _ | paired _ _ _ _ => simp [hch] at hs
        | paired3 _ _ _ _ _ _ =>
          simp only [hch] at hs ⊢
          exact effects_all_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
        | block orig out hb =>
          simp only [hch] at hs ⊢
          let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
          cases hget : orig[arg]? with
          | none => simp [hget] at hs
          | some d' =>
            simp only [hget] at hs
            have hlt : arg < orig.length := (List.getElem?_eq_some_iff.mp hget).1
            have hdEq : orig[arg] = d' := by
              have := List.getElem?_eq_getElem hlt; rw [hget] at this
              exact Option.some.inj this.symm
            have hdrop : orig.drop arg = d' :: orig.drop (arg + 1) := by
              rw [List.drop_eq_getElem_cons hlt, hdEq]
            have hdP : isPureDir d' = true :=
              (pairBlock_isPureDir hb).1 d' (List.mem_of_getElem? hget)
            rw [hdrop]; simp only [interpList]
            by_cases hnxt : arg + 1 < orig.length
            · simp only [hnxt, ↓reduceIte] at hs
              have hcomp :
                  (d'.interp d
                    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                    (fun a' s' => .done ⟨s', a'⟩)).All
                      (fun ms =>
                        (interpList (orig.drop (arg + 1)) ms.data
                          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                          (fun a' s' => .done ⟨s', a'⟩)).All
                            (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
                refine effects_all_mono hs fun ms hms => ?_
                have hnext := ih ⟨ms.data, .mid3_2 cIdx (arg + 1)⟩ hms
                dsimp only [SimInv] at hnext; rw [hch] at hnext; exact hnext
              exact (isPureDir_all_iff hdP d _ _ _ _ _ _ _ _ fun _ => by rfl).mp hcomp
            · simp only [hnxt, ↓reduceIte] at hs
              have hnil : orig.drop (arg + 1) = [] := List.drop_of_length_le (by omega)
              rw [hnil]; simp only [interpList]
              have hcomp :
                  (d'.interp d
                    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                    (fun a' s' => .done ⟨s', a'⟩)).All
                      (fun ms => Eventually (armMach.step hp.base) P
                        ⟨ms.data, Host.addrOf (hp.k0 + pIdx + out.length)⟩) :=
                effects_all_mono hs fun ms hms =>
                  ih ⟨ms.data, .real (Host.addrOf (hp.k0 + pIdx + out.length))⟩ hms
              exact (isPureDir_all_iff hdP d _ _ _ _ _ _ _ _ fun _ => by rfl).mp hcomp
    | real a =>
      dsimp only [SimInv]
      dsimp only [pairMach, pairStep] at hs
      rcases hs with harm | ⟨cIdx, ha, hch⟩
      · refine step_cps (armMach.step hp.base) P ⟨d, a⟩ ?_
        exact step1_mono harm fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
      · let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
        change Host.addrOf (hp.k0 + pIdx) = a at ha
        cases hc : (pairChunks hp.origCode)[cIdx]? with
        | none => simp [hc] at hch
        | some ch =>
          cases ch with
          | single _ => simp [hc] at hch
          | paired d1 d2 dp hpair =>
            simp only [hc] at hch
            have hpur := pairStep_isPureDir hpair
            have hp_at : hp.base.prog[hp.k0 + pIdx]? = some dp :=
              pairChunks_out_prog hp (chunkOutPos_getElem_paired hc)
            obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
            have hpos : 0 < Host.layout.size (hp.k0 + pIdx) := by
              dsimp only [Kraken.Layout.size]; rw [hp_at]; exact Host.layout.instrSize_pos _
            have hcomp :
                (d1.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + 1)⟩
                  (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + pIdx + 1)⟩)
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms =>
                      (d2.interp ms.data
                        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
                        (fun a' s' => .done ⟨s', a'⟩)).All
                          (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
              refine effects_all_mono hch fun ms hms => ?_
              have hmid := ih ⟨ms.data, .mid cIdx pIdx⟩ hms
              dsimp only [SimInv] at hmid; rw [hc] at hmid; exact hmid
            have hjoined :
                (d1.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                  (fun s₁ => d2.interp s₁
                    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
                    (fun a' s' => .done ⟨s', a'⟩))
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms => Eventually (armMach.step hp.base) P ms) :=
              (isPureDir_all_iff hpur.1 d
                ⟨a, Host.addrOf (hp.k0 + pIdx + 1)⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                _ _ _ _ _ _ fun _ => by rfl).mp hcomp
            have hdp := (pairStep_effects_iff hpair
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
              d (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
              (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
              (fun a' s' => .done ⟨s', a'⟩)
              (fun ms => Eventually (armMach.step hp.base) P ms)).mp hjoined
            refine step_cps (armMach.step hp.base) P ⟨d, a⟩ ?_
            rw [← ha]; exact (Host.step1_iff_interp hp_at hpos).mpr hdp
          | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
            simp only [hc] at hch
            have hpur := pairStep3_isPureDir hpair3
            obtain ⟨ho1, ho2⟩ := chunkOutPos_getElem_paired3 hc
            have hp_at1 : hp.base.prog[hp.k0 + pIdx]? = some dp1 := pairChunks_out_prog hp ho1
            have hp_at2 : hp.base.prog[hp.k0 + pIdx + 1]? = some dp2 := by
              simpa [Nat.add_assoc] using pairChunks_out_prog hp ho2
            obtain ⟨_, _, _, ⟨ip1, hdp1⟩, ⟨ip2, hdp2⟩⟩ := pairStep3_isInstr hpair3
            have hpos1 : 0 < Host.layout.size (hp.k0 + pIdx) := by
              dsimp only [Kraken.Layout.size]; rw [hp_at1, hdp1]; exact Host.layout.instrSize_pos _
            have hpos2 : 0 < Host.layout.size (hp.k0 + pIdx + 1) := by
              dsimp only [Kraken.Layout.size]; rw [hp_at2, hdp2]; exact Host.layout.instrSize_pos _
            have hcomp :
                (d1.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + 2)⟩
                  (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + pIdx + 2)⟩)
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms =>
                      (d2.interp ms.data
                        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                        (fun s₂ => d3.interp s₂
                          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                          (fun a' s' => .done ⟨s', a'⟩))
                        (fun a' s' => .done ⟨s', a'⟩)).All
                          (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
              refine effects_all_mono hch fun ms hms => ?_
              have hmid := ih ⟨ms.data, .mid3_1 cIdx pIdx⟩ hms
              dsimp only [SimInv] at hmid; rw [hc] at hmid; exact hmid
            have hjoined :
                (d1.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                  (fun s₁ => d2.interp s₁
                    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                    (fun s₂ => d3.interp s₂
                      ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                      (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                      (fun a' s' => .done ⟨s', a'⟩))
                    (fun a' s' => .done ⟨s', a'⟩))
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms => Eventually (armMach.step hp.base) P ms) :=
              (isPureDir_all_iff hpur.1 d
                ⟨a, Host.addrOf (hp.k0 + pIdx + 2)⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                _ _ _ _ _ _ fun _ => by rfl).mp hcomp
            have hdp12 := (pairStep3_effects_iff hpair3
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
              ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
              ⟨Host.addrOf (hp.k0 + pIdx + 1), Host.addrOf (hp.k0 + pIdx + 2)⟩
              d (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
              (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
              (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
              (fun a' s' => .done ⟨s', a'⟩)
              (fun ms => Eventually (armMach.step hp.base) P ms)).mp hjoined
            have hsplit :
                (dp1.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                  (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + pIdx + 1)⟩)
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms =>
                      ms.pc = Host.addrOf (hp.k0 + pIdx + 1) ∧
                      (dp2.interp ms.data
                        ⟨Host.addrOf (hp.k0 + pIdx + 1), Host.addrOf (hp.k0 + pIdx + 2)⟩
                        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                        (fun a' s' => .done ⟨s', a'⟩)).All
                          (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
              refine (isPureDir_all_iff hpur.2.2.2.1 d
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                _ _ _ _ _ _ fun _ => ?_).mp hdp12
              simp only [Effects.All, true_and]
            have hstep1 :
                (dp1.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                  (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + pIdx + 1)⟩)
                  (fun a' s' => .done ⟨s', a'⟩)).All
                    (fun ms => Eventually (armMach.step hp.base) P ms) := by
              refine effects_all_mono hsplit fun ms ⟨hpc, h2⟩ => ?_
              rcases ms with ⟨s₁, pc₁⟩; dsimp only at hpc; subst hpc
              exact step_cps (armMach.step hp.base) P ⟨s₁, Host.addrOf (hp.k0 + pIdx + 1)⟩
                ((Host.step1_iff_interp hp_at2 hpos2).mpr (by simpa [Nat.add_assoc] using h2))
            refine step_cps (armMach.step hp.base) P ⟨d, a⟩ ?_
            rw [← ha]; exact (Host.step1_iff_interp hp_at1 hpos1).mpr hstep1
          | block orig out hb =>
            simp only [hc] at hch
            cases h0 : orig[0]? with
            | none => simp [h0] at hch
            | some d0 =>
              simp only [h0] at hch
              have hpur := pairBlock_isPureDir hb
              have hlenO : 2 ≤ orig.length := (pairBlock_props hb).1
              have hd0Eq : orig[0] = d0 := by
                have := List.getElem?_eq_getElem (by omega : 0 < orig.length)
                rw [h0] at this; exact Option.some.inj this.symm
              have horigCons : orig = d0 :: orig.drop 1 := by
                have := List.drop_eq_getElem_cons (l := orig) (i := 0) (by omega)
                simpa [hd0Eq] using this
              have hcomp :
                  (d0.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + out.length)⟩
                    (fun s₁ => .done ⟨s₁, Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                    (fun a' s' => .done ⟨s', a'⟩)).All
                      (fun ms =>
                        (interpList (orig.drop 1) ms.data
                          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                          (fun a' s' => .done ⟨s', a'⟩)).All
                            (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
                refine effects_all_mono hch fun ms hms => ?_
                have hmid := ih ⟨ms.data, .mid3_2 cIdx 1⟩ hms
                dsimp only [SimInv] at hmid; rw [hc] at hmid; exact hmid
              have hjoined :
                  (interpList orig d
                    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                    (fun a' s' => .done ⟨s', a'⟩)).All
                      (fun ms => Eventually (armMach.step hp.base) P ms) := by
                rw [horigCons]; simp only [interpList]
                exact (isPureDir_all_iff (hpur.1 d0 (List.mem_of_getElem? h0)) d
                  ⟨a, Host.addrOf (hp.k0 + pIdx + out.length)⟩
                  ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                  _ _ _ _ _ _ fun _ => by rfl).mp hcomp
              have houtEv := (pairBlock_effects_iff hb d
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => Eventually (armMach.step hp.base) P ms)).mp hjoined
              rw [← ha]
              refine eventually_of_interpList hp out (hp.k0 + pIdx) d _ hpur.2
                (fun j hj => ?_) houtEv
              have hchOut := chunkOutPos_getElem_chunk hc (j := j) hj
              dsimp only [PairChunk.out] at hchOut
              have hget := List.getElem?_eq_getElem hj
              rw [hget] at hchOut
              simpa [Nat.add_assoc, hget] using pairChunks_out_prog hp hchOut

theorem arm_of_eventually_pair (hp : PairHost) {P : MachineState → Prop}
    {s : MachineData} {a : Int64} (h : Eventually (pairMach.step hp) (PairPost P) ⟨s, .real a⟩) :
    Eventually (armMach.step hp.base) P ⟨s, a⟩ :=
  arm_of_eventually_pair_aux hp h


/-! ## 3. Positional Correspondence, Straight-Line `FallsTo` Lifting, and Jump/Label Lifting -/

def baseIdxOf (hp : PairHost) (i : Nat) : Nat :=
  if i < hp.k0 then i
  else hp.k0 + (mapChunksPos (pairChunks hp.origCode) 0 0 (i - hp.k0)).basePos

private theorem block_contradicts_nonpair {hp : PairHost} {idx off step : Nat}
    {orig out : List Directive} {hb : pairBlock? orig = some out}
    (hoff_eq : idx - hp.k0 = off) (hge0 : hp.k0 ≤ idx)
    (hstep : step < orig.length)
    (hflat : ∀ j < orig.length - step,
      ((pairChunks hp.origCode).flatMap PairChunk.orig)[off + j]? = orig[step + j]?)
    {d : Directive} (hget_o : ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some d)
    (hmid : isPairMidDir d = false ∨
      ∃ r : Nat,
        (∀ j ≤ r, ∃ d', (origProg hp)[idx + j]? = some d' ∧ isPairMemDir d' = false) ∧
        ∃ dLast, (origProg hp)[idx + r]? = some dLast ∧ isPairMidDir dLast = false) :
    False := by
  have hpr := pairBlock_props hb
  have hlen_o : ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
    congrArg List.length (pairChunks_orig hp.origCode)
  have hgetOrigProg : ∀ j < orig.length - step, (origProg hp)[idx + j]? = orig[step + j]? := by
    intro j hj
    have hfj := hflat j hj
    have hlt_orig : step + j < orig.length := by omega
    have hgj := List.getElem?_eq_getElem hlt_orig
    rw [hgj] at hfj
    have hoff_j : off + j < hp.origCode.length := by
      have := (List.getElem?_eq_some_iff.mp hfj).1; omega
    have hinf := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) (off + j) hoff_j
    rw [pairChunks_orig, List.getElem?_eq_getElem hoff_j] at hfj
    rw [show hp.k0 + (off + j) = idx + j from by omega] at hinf
    simpa [hfj, hgj] using hinf
  rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
  · have h0 := hflat 0 (by omega)
    simp only [Nat.add_zero, hget_o] at h0
    have := (hpr.2.2.1 d (List.mem_of_getElem? h0.symm)).2
    simp [hmidF] at this
  · by_cases hlt : r < orig.length - step
    · have hr := hgetOrigProg r hlt
      rw [hlastGet] at hr
      have := (hpr.2.2.1 dLast (List.mem_of_getElem? hr.symm)).2
      simp [hlastMid] at this
    · let rem := orig.length - 1 - step
      have hrem_le : rem ≤ r := by omega
      obtain ⟨d', hd'Get, hd'Nm⟩ := hall rem hrem_le
      have hlastO := hgetOrigProg rem (by omega)
      rw [hd'Get] at hlastO
      have hne : orig ≠ [] := by intro he; rw [he] at hpr; simp at hpr
      have hgl : orig[step + rem]? = some (orig.getLast hne) := by
        rw [show step + rem = orig.length - 1 from by omega, List.getLast_eq_getElem,
          List.getElem?_eq_getElem (by omega)]
      rw [hgl, Option.some.injEq] at hlastO; subst hlastO
      have := hpr.2.2.2.2 hne
      simp [hd'Nm] at this

theorem origProg_single_step {hp : PairHost} {idx : Nat} {d : Directive}
    (hget : (origProg hp)[idx]? = some d)
    (hnm : isPairMemDir d = false)
    (hmid : isPairMidDir d = false ∨
      ∃ r : Nat,
        (∀ j ≤ r, ∃ d', (origProg hp)[idx + j]? = some d' ∧ isPairMemDir d' = false) ∧
        ∃ dLast, (origProg hp)[idx + r]? = some dLast ∧ isPairMidDir dLast = false) :
    hp.base.prog[baseIdxOf hp idx]? = some d ∧
      baseIdxOf hp (idx + 1) = baseIdxOf hp idx + 1 ∧
      pairAddrOf hp idx = .real (@Host.addrOf hp.base (baseIdxOf hp idx)) ∧
      pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (baseIdxOf hp (idx + 1))) := by
  have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
  have hlen_p : ((pairChunks hp.origCode).flatMap PairChunk.out).length =
      (pairDirs hp.origCode).length :=
    congrArg List.length (pairChunks_paired hp.origCode)
  have hlen_o : ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
    congrArg List.length (pairChunks_orig hp.origCode)
  by_cases hlt0 : idx < hp.k0
  · have hprog : hp.base.prog[idx]? = some d := by
      have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
      have hsub : (origProg hp)[idx]? = (hp.base.prog.take hp.k0)[idx]? := by
        rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt0)]
      rw [hget] at hsub
      simpa [List.getElem?_take_of_lt hlt0] using hsub.symm
    have h0 : mapChunksPos (pairChunks hp.origCode) 0 0 0 = .atBase 0 :=
      mapChunksPos_zero _ 0 0
    by_cases hlt1 : idx + 1 < hp.k0
    · simp [baseIdxOf, pairAddrOf, hlt0, hlt1, hprog]
    · have heq : idx + 1 = hp.k0 := by omega
      simp [baseIdxOf, pairAddrOf, ChunkPos.basePos, hlt0, heq, h0, hprog]
  · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
    let off := idx - hp.k0
    have hoff_eq : idx - hp.k0 = off := rfl
    by_cases hoff : off < hp.origCode.length
    · have hget_o : ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some d := by
        rw [pairChunks_orig]
        have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff
        rw [show hp.k0 + off = idx from by omega, hget] at this
        simpa [List.getElem?_eq_getElem hoff] using this.symm
      cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 off with
      | inPair cIdx pIdx =>
        obtain ⟨_, _, _, _, d1, d2, dp, hpair, _, hflat, _, _⟩ :=
          mapChunksPos_inPair_spec _ off cIdx pIdx hm
        rw [hget_o, Option.some.injEq] at hflat; subst hflat
        have := (pairStep_isPairMemDir hpair).2; simp [hnm] at this
      | inPair3_2 cIdx pIdx =>
        obtain ⟨_, _, _, _, d1, d2, d3, dp1, dp2, hpair3, _, hflat, _⟩ :=
          mapChunksPos_inPair3_2_spec _ off cIdx pIdx hm
        rw [hget_o, Option.some.injEq] at hflat; subst hflat
        have := (pairStep3_props hpair3).2.2.2.2.2.2.2; simp [hnm] at this
      | inPair3_1 cIdx pIdx =>
        obtain ⟨hoff1, _, _, _, d1, d2, d3, dp1, dp2, hpair3, _, hflat2, hflat3, _⟩ :=
          mapChunksPos_inPair3_1_spec _ off cIdx pIdx hm
        rw [hget_o, Option.some.injEq] at hflat2; subst hflat2
        have hprops := pairStep3_props hpair3
        rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
        · have := hprops.2.2.2.2.2.2.1; simp [hmidF] at this
        · cases r with
          | zero =>
            simp only [Nat.add_zero, hget, Option.some.injEq] at hlastGet; subst hlastGet
            have := hprops.2.2.2.2.2.2.1; simp [hlastMid] at this
          | succ r' =>
            obtain ⟨dNext, hnextGet, hnextNm⟩ := hall 1 (by omega)
            have hlt1 : off + 1 < hp.origCode.length := by omega
            have hget3 : (origProg hp)[idx + 1]? = some d3 := by
              have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) (off + 1) hlt1
              rw [pairChunks_orig, List.getElem?_eq_getElem hlt1] at hflat3
              rw [show hp.k0 + (off + 1) = idx + 1 from by omega] at this
              simpa [hflat3] using this
            rw [hnextGet, Option.some.injEq] at hget3; subst hget3
            have := hprops.2.2.2.2.2.2.2; simp [hnextNm] at this
      | inBlk cIdx pIdx step =>
        obtain ⟨_, _, _, _, orig, out, hb, _, _, hstepLt, hflat, _⟩ :=
          mapChunksPos_inBlk_spec _ off cIdx pIdx step hm
        exact False.elim (block_contradicts_nonpair (hb := hb) hoff_eq hge0 hstepLt hflat
          hget_o hmid)
      | atBase pIdx =>
        obtain ⟨_, cIdx, _, _, hspec⟩ := mapChunksPos_atBase_spec _ off pIdx (by omega) hm
        cases hch : (pairChunks hp.origCode)[cIdx]? with
        | none => simp [hch] at hspec
        | some ch =>
          cases ch with
          | paired d1 d2 dp hpair =>
            simp only [hch] at hspec
            rw [hget_o, Option.some.injEq] at hspec
            rcases hspec with ⟨hd1, _, hnext⟩; subst hd1
            have ⟨hm1_or, hm2⟩ := pairStep_isPairMemDir hpair
            rcases hm1_or with hm1 | hmid1
            · simp [hnm] at hm1
            obtain ⟨hoff1, _, _, _, _, _, _, _, hch', hflat2, _⟩ :=
              mapChunksPos_inPair_spec _ (off + 1) cIdx pIdx hnext
            rw [hch] at hch'; cases hch'
            rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
            · simp [hmidF] at hmid1
            cases r with
            | zero =>
              simp only [Nat.add_zero, hget, Option.some.injEq] at hlastGet; subst hlastGet
              simp [hlastMid] at hmid1
            | succ r' =>
              obtain ⟨dNext, hnextGet, hnextNm⟩ := hall 1 (by omega)
              have hlt1 : off + 1 < hp.origCode.length := by omega
              have hget2 : (origProg hp)[idx + 1]? = some d2 := by
                have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) (off + 1) hlt1
                rw [pairChunks_orig, List.getElem?_eq_getElem hlt1] at hflat2
                rw [show hp.k0 + (off + 1) = idx + 1 from by omega] at this
                simpa [hflat2] using this
              rw [hnextGet, Option.some.injEq] at hget2; subst hget2
              simp [hnextNm] at hm2
          | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
            simp only [hch] at hspec
            rw [hget_o, Option.some.injEq] at hspec
            rcases hspec with ⟨hd1, _, _, hnext⟩; subst hd1
            rcases (pairStep3_props hpair3).2.2.2.2.2.1 with hm1 | ⟨hmid1, hm2⟩
            · simp [hnm] at hm1
            obtain ⟨hoff1, _, _, _, _, _, _, _, _, _, hch', hflat2, _⟩ :=
              mapChunksPos_inPair3_1_spec _ (off + 1) cIdx pIdx hnext
            rw [hch] at hch'; cases hch'
            rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
            · simp [hmidF] at hmid1
            cases r with
            | zero =>
              simp only [Nat.add_zero, hget, Option.some.injEq] at hlastGet; subst hlastGet
              simp [hlastMid] at hmid1
            | succ r' =>
              obtain ⟨dNext, hnextGet, hnextNm⟩ := hall 1 (by omega)
              have hlt1 : off + 1 < hp.origCode.length := by omega
              have hget2 : (origProg hp)[idx + 1]? = some d2 := by
                have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) (off + 1) hlt1
                rw [pairChunks_orig, List.getElem?_eq_getElem hlt1] at hflat2
                rw [show hp.k0 + (off + 1) = idx + 1 from by omega] at this
                simpa [hflat2] using this
              rw [hnextGet, Option.some.injEq] at hget2; subst hget2
              simp [hnextNm] at hm2
          | block orig out hb =>
            simp only [hch] at hspec
            rcases hspec with ⟨hflat, _, _⟩
            have hpr := pairBlock_props hb
            exact False.elim (block_contradicts_nonpair (hb := hb) (step := 0) hoff_eq hge0
              (by omega) (fun j hj => by simpa using hflat j (by omega)) hget_o hmid)
          | single d' =>
            simp only [hch] at hspec
            rcases hspec with ⟨hflat, hout, hnext⟩
            rw [hget_o, Option.some.injEq] at hflat; subst hflat
            have hprog : hp.base.prog[hp.k0 + pIdx]? = some d := pairChunks_out_prog hp hout
            have hlt1 : ¬(idx + 1 < hp.k0) := by omega
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [baseIdxOf, pairAddrOf, ChunkPos.basePos, hlt0, hlt1, hoff_eq, hm, hsub1, hnext,
              hprog, Nat.add_assoc]
    · have hge_o : hp.origCode.length ≤ off := Nat.le_of_not_lt hoff
      let m := off - hp.origCode.length
      have hidx_eq : idx = hp.k0 + hp.origCode.length + m := by omega
      have hprog : hp.base.prog[hp.k0 + (pairDirs hp.origCode).length + m]? = some d := by
        have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
            hp.k0 + hp.origCode.length := by
          rw [List.length_append, List.length_take_of_le (by omega)]
        have hsub : (origProg hp)[idx]? =
            (hp.base.prog.drop (hp.k0 + (pairDirs hp.origCode).length))[m]? := by
          rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t, hidx_eq]
          simp [Nat.add_sub_cancel_left]
        rw [hget, List.getElem?_drop] at hsub
        exact hsub.symm
      have hm0 : mapChunksPos (pairChunks hp.origCode) 0 0 off =
          .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length + m) := by
        rw [show off = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m from by omega]
        exact mapChunksPos_past _ m
      have hm1 : mapChunksPos (pairChunks hp.origCode) 0 0 (idx + 1 - hp.k0) =
          .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length + (m + 1)) := by
        rw [show idx + 1 - hp.k0 =
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length + (m + 1)
          from by omega]
        exact mapChunksPos_past _ (m + 1)
      have hlt1 : ¬(idx + 1 < hp.k0) := by omega
      have hb0 : baseIdxOf hp idx = hp.k0 + (pairDirs hp.origCode).length + m := by
        dsimp only [baseIdxOf]
        simp only [hlt0, ↓reduceIte, hoff_eq, hm0, ChunkPos.basePos, hlen_p, Nat.add_assoc]
      have hb1 : baseIdxOf hp (idx + 1) = hp.k0 + (pairDirs hp.origCode).length + (m + 1) := by
        dsimp only [baseIdxOf]
        simp only [hlt1, ↓reduceIte, hm1, ChunkPos.basePos, hlen_p, Nat.add_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rwa [hb0]
      · rw [hb0, hb1]; omega
      · simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm0, hlen_p, Nat.add_assoc, hb0]
      · simp only [pairAddrOf, hlt1, ↓reduceIte, hm1, hlen_p, Nat.add_assoc, hb1]

theorem origProg_pure_step {hp : PairHost} {idx : Nat} {d : Directive}
    (hget : (origProg hp)[idx]? = some d) (hpure : isPureDir d = true)
    (L : Labels) (a0 a1 : Int64) (sd : MachineData) (post : PairState → Prop)
    (hrun : (letI := L; d.interp sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩)).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    pairMach.step hp ⟨sd, pairAddrOf hp idx⟩ post := by
  cases hd : d with
  | label _ | byteArray _ | word _ _ => simp [hd, isPureDir] at hpure
  | instr ins =>
    rw [hd] at hget hrun
    have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
    have hlen_p : ((pairChunks hp.origCode).flatMap PairChunk.out).length =
        (pairDirs hp.origCode).length :=
      congrArg List.length (pairChunks_paired hp.origCode)
    have hlen_o : ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
      congrArg List.length (pairChunks_orig hp.origCode)
    letI := hp.base
    have hpure' : isPureDir (.instr ins) = true := hd ▸ hpure
    by_cases hlt0 : idx < hp.k0
    · have hprog : hp.base.prog[idx]? = some (.instr ins) := by
        have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
        have hsub : (origProg hp)[idx]? = (hp.base.prog.take hp.k0)[idx]? := by
          rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt0)]
        rw [hget] at hsub
        simpa [List.getElem?_take_of_lt hlt0] using hsub.symm
      have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (idx + 1)) := by
        by_cases hlt1 : idx + 1 < hp.k0
        · simp [pairAddrOf, hlt1]
        · have heq : idx + 1 = hp.k0 := by omega
          simp [pairAddrOf, heq, mapChunksPos_zero]
      dsimp only [pairMach, pairStep, hostStep]
      simp only [pairAddrOf, hlt0, ↓reduceIte]
      left
      have hpos : 0 < Host.layout.size idx := by
        dsimp only [Kraken.Layout.size]; rw [hprog]; exact Host.layout.instrSize_pos _
      rw [Host.step1_iff_interp hprog hpos]
      exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
        ⟨Host.addrOf idx, Host.addrOf (idx + 1)⟩
        (fun s' => .done ⟨s', a1⟩) (fun s' => .done ⟨s', Host.addrOf (idx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
        (fun ms => post ⟨ms.data, .real ms.pc⟩)
        fun s' => by simp [ha1, Effects.All]).mp hrun
    · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
      let off := idx - hp.k0
      have hoff_eq : idx - hp.k0 = off := rfl
      by_cases hoff : off < hp.origCode.length
      · have hget_o :
            ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some (.instr ins) := by
          rw [pairChunks_orig]
          have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff
          rw [show hp.k0 + off = idx from by omega, hget] at this
          simpa [List.getElem?_eq_getElem hoff] using this.symm
        cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 off with
        | inPair cIdx pIdx =>
          obtain ⟨_, _, _, _, d1, d2, dp, hpair, hch, hflat, _, hnext⟩ :=
            mapChunksPos_inPair_spec _ off cIdx pIdx hm
          rw [hget_o, Option.some.injEq] at hflat; subst hflat
          have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (hp.k0 + pIdx + 1)) := by
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext, Nat.add_assoc]
          dsimp only [pairMach, pairStep, hostStep]
          simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hch]
          exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
            (fun s' => .done ⟨s', a1⟩)
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
            (fun ms => post ⟨ms.data, .real ms.pc⟩)
            fun s' => by simp [ha1, Effects.All]).mp hrun
        | inPair3_1 cIdx pIdx =>
          obtain ⟨_, _, _, _, d1, d2, d3, dp1, dp2, hpair3, hch, hflat, _, hnext⟩ :=
            mapChunksPos_inPair3_1_spec _ off cIdx pIdx hm
          rw [hget_o, Option.some.injEq] at hflat; subst hflat
          have ha1 : pairAddrOf hp (idx + 1) = .mid3_2 cIdx pIdx := by
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext]
          dsimp only [pairMach, pairStep, hostStep]
          simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hch]
          exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
            (fun s' => .done ⟨s', a1⟩)
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
            (fun ms => post ⟨ms.data, .mid3_2 cIdx pIdx⟩)
            fun s' => by simp [ha1, Effects.All]).mp hrun
        | inPair3_2 cIdx pIdx =>
          obtain ⟨_, _, _, _, d1, d2, d3, dp1, dp2, hpair3, hch, hflat, hnext⟩ :=
            mapChunksPos_inPair3_2_spec _ off cIdx pIdx hm
          rw [hget_o, Option.some.injEq] at hflat; subst hflat
          have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (hp.k0 + pIdx + 2)) := by
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext, Nat.add_assoc]
          dsimp only [pairMach, pairStep, hostStep]
          simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hch]
          exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
            (fun s' => .done ⟨s', a1⟩)
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
            (fun ms => post ⟨ms.data, .real ms.pc⟩)
            fun s' => by simp [ha1, Effects.All]).mp hrun
        | inBlk cIdx pIdx step =>
          obtain ⟨_, _, _, hpEq, orig, out, hb, hch, _, hstepLt, hflat, hnext⟩ :=
            mapChunksPos_inBlk_spec _ off cIdx pIdx step hm
          have hget0 := hflat 0 (by omega)
          simp only [Nat.add_zero, hget_o] at hget0
          have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
          have ha1 : pairAddrOf hp (idx + 1) =
              (if step + 1 < orig.length then PairAddr.mid3_2 cIdx (step + 1)
               else PairAddr.real (Host.addrOf (hp.k0 + pIdx + out.length))) := by
            dsimp only [pairAddrOf]
            simp only [show ¬(idx + 1 < hp.k0) from by omega, ↓reduceIte, hsub1, hnext]
            by_cases hlt : step + 1 < orig.length <;> simp [hlt, Nat.add_assoc]
          dsimp only [pairMach, pairStep, hostStep]
          simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm, hch, ← hpEq, hget0.symm]
          exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
            ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
            (fun s' => .done ⟨s', a1⟩)
            (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
            (fun ms => post ⟨ms.data,
              if step + 1 < orig.length then PairAddr.mid3_2 cIdx (step + 1)
              else PairAddr.real (Host.addrOf (hp.k0 + pIdx + out.length))⟩)
            fun s' => by simp [ha1, Effects.All]).mp hrun
        | atBase pIdx =>
          obtain ⟨_, cIdx, _, hpEq, hspec⟩ := mapChunksPos_atBase_spec _ off pIdx (by omega) hm
          cases hch : (pairChunks hp.origCode)[cIdx]? with
          | none => simp [hch] at hspec
          | some ch =>
            cases ch with
            | single d' =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, hout, hnext⟩
              rw [hget_o, Option.some.injEq] at hflat; subst hflat
              have hprog : hp.base.prog[hp.k0 + pIdx]? = some (.instr ins) :=
                pairChunks_out_prog hp hout
              have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (hp.k0 + pIdx + 1)) := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext,
                  Nat.add_assoc]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm]
              left
              have hpos : 0 < Host.layout.size (hp.k0 + pIdx) := by
                dsimp only [Kraken.Layout.size]; rw [hprog]; exact Host.layout.instrSize_pos _
              rw [Host.step1_iff_interp hprog hpos]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .real ms.pc⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
            | paired d1 d2 dp hpair =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, _, hnext⟩
              rw [hget_o, Option.some.injEq] at hflat; subst hflat
              have ha1 : pairAddrOf hp (idx + 1) = .mid cIdx pIdx := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm]
              right
              refine ⟨cIdx, by rw [← hpEq], ?_⟩
              simp only [hch, ← hpEq]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .mid cIdx pIdx⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
            | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, _, _, hnext⟩
              rw [hget_o, Option.some.injEq] at hflat; subst hflat
              have ha1 : pairAddrOf hp (idx + 1) = .mid3_1 cIdx pIdx := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm]
              right
              refine ⟨cIdx, by rw [← hpEq], ?_⟩
              simp only [hch, ← hpEq]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 2)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .mid3_1 cIdx pIdx⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
            | block orig out hb =>
              simp only [hch] at hspec
              rcases hspec with ⟨hflat, _, hnext⟩
              have hpr := pairBlock_props hb
              have hget0 := hflat 0 (by omega)
              simp only [Nat.add_zero, hget_o] at hget0
              have ha1 : pairAddrOf hp (idx + 1) = .mid3_2 cIdx 1 := by
                have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
                simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hsub1, hnext]
              dsimp only [pairMach, pairStep, hostStep]
              simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm]
              right
              refine ⟨cIdx, by rw [← hpEq], ?_⟩
              simp only [hch, ← hpEq, hget0.symm]
              exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
                ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
                (fun s' => .done ⟨s', a1⟩)
                (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
                (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
                (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
                (fun ms => post ⟨ms.data, .mid3_2 cIdx 1⟩)
                fun s' => by simp [ha1, Effects.All]).mp hrun
      · have hge_o : hp.origCode.length ≤ off := Nat.le_of_not_lt hoff
        let m := off - hp.origCode.length
        have hidx_eq : idx = hp.k0 + hp.origCode.length + m := by omega
        let j := hp.k0 + (pairDirs hp.origCode).length + m
        have hprog : hp.base.prog[j]? = some (.instr ins) := by
          have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
              hp.k0 + hp.origCode.length := by
            rw [List.length_append, List.length_take_of_le (by omega)]
          have hsub : (origProg hp)[idx]? =
              (hp.base.prog.drop (hp.k0 + (pairDirs hp.origCode).length))[m]? := by
            rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t, hidx_eq]
            simp [Nat.add_sub_cancel_left]
          rw [hget, List.getElem?_drop] at hsub
          exact hsub.symm
        have hm0 : mapChunksPos (pairChunks hp.origCode) 0 0 off =
            .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length + m) := by
          rw [show off = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m from by omega]
          exact mapChunksPos_past _ m
        have hm1 : mapChunksPos (pairChunks hp.origCode) 0 0 (idx + 1 - hp.k0) =
            .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length + (m + 1)) := by
          rw [show idx + 1 - hp.k0 =
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length + (m + 1) from by omega]
          exact mapChunksPos_past _ (m + 1)
        have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (j + 1)) := by
          simp [pairAddrOf, show ¬(idx + 1 < hp.k0) from by omega, hm1, j, hlen_p, Nat.add_assoc]
        have hj_eq : hp.k0 + (((pairChunks hp.origCode).flatMap PairChunk.out).length + m) = j := by
          omega
        dsimp only [pairMach, pairStep, hostStep]
        simp only [pairAddrOf, hlt0, ↓reduceIte, hoff_eq, hm0, hj_eq]
        left
        have hpos : 0 < Host.layout.size j := by
          dsimp only [Kraken.Layout.size]; rw [hprog]; exact Host.layout.instrSize_pos _
        rw [Host.step1_iff_interp hprog hpos]
        exact (isPureDir_all_iff_labels L (Executable.labels Host.exe) hpure' sd ⟨a0, a1⟩
          ⟨Host.addrOf j, Host.addrOf (j + 1)⟩
          (fun s' => .done ⟨s', a1⟩) (fun s' => .done ⟨s', Host.addrOf (j + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
          (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
          (fun ms => post ⟨ms.data, .real ms.pc⟩)
          fun s' => by simp [ha1, Effects.All]).mp hrun

theorem lift_local_fallsTo {hp : PairHost} {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hpure : ∀ d ∈ c, isPureDir d = true) (hlen : c.length < 2 ^ 64)
    (hfalls : ∀ {h : armMach.Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h k' c gClob vClob fClob s Q post') :
    pairMach.FallsTo armCondReads hp k c gClob vClob fClob s Q post := by
  intro hc hk
  let hl := unitHost c hpure hlen
  letI := hl
  have hc_hl : c.IsInfixAt (armMach.prog hl) 0 := by
    rw [List.isInfixAt_iff_getElem?]
    intro i hi; rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi
  let post' : MachineState → Prop := fun st =>
    ∃ s', st = ⟨s', Host.addrOf c.length⟩ ∧ Q s' ∧
      armMach.Frame armCondReads s s' gClob vClob fClob
  have hevt : Eventually (step1 Host.exe) post' ⟨s, Host.addrOf 0⟩ :=
    hfalls hc_hl fun s' hq hfr => Eventually.done _ ⟨s', by simp, hq, hfr⟩
  suffices hmain : ∀ (st : MachineState), Eventually (step1 Host.exe) post' st →
      ∀ i ≤ c.length, st.pc = Host.addrOf i →
        Eventually (pairMach.step hp) post ⟨st.data, pairAddrOf hp (k + i)⟩ from
    hmain ⟨s, Host.addrOf 0⟩ hevt 0 (Nat.zero_le _) rfl
  intro st he
  induction he with
  | done st' hpost =>
    obtain ⟨s', rfl, hq, hfr⟩ := hpost
    intro i hi hpc
    have hieq := unitHost_addrOf_inj hpure hlen hi (Nat.le_refl _) hpc.symm
    subst hieq; exact hk s' hq hfr
  | step st' mid_p hs _ ih =>
    intro i hi hpc
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hs' : step1 Host.exe ⟨st'.data, Host.addrOf c.length⟩ mid_p := by
        rcases st' with ⟨sd, sp⟩; cases hpc; exact hs
      have hmid := (unitHost_step1_end hpure hlen).mp hs'
      exact ih ⟨st'.data, Host.addrOf c.length⟩ hmid c.length (Nat.le_refl _) rfl
    · have hget_c := List.getElem?_eq_getElem hlt
      have hget_orig : (origProg hp)[k + i]? = some c[i] := by
        simpa [hget_c] using List.isInfixAt_iff_getElem?.mp hc i hlt
      have hd_pure := hpure c[i] (List.getElem_mem hlt)
      have hpos : 0 < Host.layout.size i := by
        rw [unitHost_size hpure hlen hget_c]; decide
      have hs' : step1 Host.exe ⟨st'.data, Host.addrOf i⟩ mid_p := by
        rcases st' with ⟨sd, sp⟩; cases hpc; exact hs
      rw [Host.step1_iff_interp (show Host.prog[i]? = some c[i] from hget_c) hpos] at hs'
      have hcont :
          (c[i].interp st'.data ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩)).All
              (fun ms =>
                Eventually (pairMach.step hp) post ⟨ms.data, pairAddrOf hp (k + i + 1)⟩) := by
        have hshift :
            (c[i].interp st'.data ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
              (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms => mid_p ⟨ms.data, Host.addrOf (i + 1)⟩) :=
          (isPureDir_all_iff hd_pure st'.data
            ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
            (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
            mid_p (fun ms => mid_p ⟨ms.data, Host.addrOf (i + 1)⟩)
            (fun _ => Iff.rfl)).mp hs'
        exact effects_all_mono hshift fun ms hm => by
          simpa [Nat.add_assoc] using ih ⟨ms.data, Host.addrOf (i + 1)⟩ hm (i + 1) hlt rfl
      refine step_cps (pairMach.step hp) post ⟨st'.data, pairAddrOf hp (k + i)⟩ ?_
      exact origProg_pure_step hget_orig hd_pure (inferInstance : Labels)
        (Host.addrOf i) (Host.addrOf (i + 1)) st'.data _ hcont

theorem nonpair_infix_map {hp : PairHost} {k : Nat} {c : List Directive}
    (hc : c.IsInfixAt (origProg hp) k) (hne : c ≠ [])
    (hnm : ∀ d ∈ c, isPairMemDir d = false)
    (hlast : isPairMidDir (c.getLast hne) = false) :
    c.IsInfixAt (armMach.prog hp.base) (baseIdxOf hp k) ∧
      pairAddrOf hp k = .real (@Host.addrOf hp.base (baseIdxOf hp k)) ∧
      pairAddrOf hp (k + c.length) = .real (@Host.addrOf hp.base (baseIdxOf hp k + c.length)) := by
  have hmidAt : ∀ (m : Nat) (hm : m < c.length),
      isPairMidDir c[m] = false ∨
        ∃ r : Nat,
          (∀ j ≤ r, ∃ d', (origProg hp)[k + m + j]? = some d' ∧ isPairMemDir d' = false) ∧
          ∃ dLast, (origProg hp)[k + m + r]? = some dLast ∧ isPairMidDir dLast = false := by
    intro m hm
    refine Or.inr ⟨c.length - 1 - m, fun j hj => ?_, c.getLast hne, ?_, hlast⟩
    · have hmj : m + j < c.length := by omega
      refine ⟨c[m + j], ?_, hnm c[m + j] (List.getElem_mem hmj)⟩
      have h1 := List.isInfixAt_iff_getElem?.mp hc (m + j) hmj
      rw [show k + (m + j) = k + m + j from by omega] at h1
      simpa [List.getElem?_eq_getElem hmj] using h1
    · have h1 := List.isInfixAt_iff_getElem?.mp hc (c.length - 1) (by omega)
      rw [show k + (c.length - 1) = k + m + (c.length - 1 - m) from by omega] at h1
      rw [List.getLast_eq_getElem]
      simpa [List.getElem?_eq_getElem (by omega : c.length - 1 < c.length)] using h1
  have hwalk : ∀ m ≤ c.length,
      baseIdxOf hp (k + m) = baseIdxOf hp k + m ∧
      pairAddrOf hp (k + m) = .real (@Host.addrOf hp.base (baseIdxOf hp k + m)) ∧
      (∀ hm : m < c.length, hp.base.prog[baseIdxOf hp k + m]? = some c[m]) := by
    intro m hm
    induction m with
    | zero =>
      have hpos : 0 < c.length := List.length_pos_iff.mpr hne
      have h0 : (origProg hp)[k]? = some c[0] := by
        simpa [List.getElem?_eq_getElem hpos] using List.isInfixAt_iff_getElem?.mp hc 0 hpos
      have hnm0 := hnm c[0] (List.getElem_mem hpos)
      obtain ⟨hp0, _, ha0, _⟩ := origProg_single_step h0 hnm0 (hmidAt 0 hpos)
      exact ⟨rfl, ha0, fun _ => hp0⟩
    | succ m' ih =>
      obtain ⟨hb', _, _⟩ := ih (by omega)
      have hm' : m' < c.length := by omega
      have hget_m : (origProg hp)[k + m']? = some c[m'] := by
        simpa [List.getElem?_eq_getElem hm'] using List.isInfixAt_iff_getElem?.mp hc m' hm'
      have hnmm := hnm c[m'] (List.getElem_mem hm')
      obtain ⟨_, hstep, _, ha1⟩ := origProg_single_step hget_m hnmm (hmidAt m' hm')
      have hb1 : baseIdxOf hp (k + (m' + 1)) = baseIdxOf hp k + (m' + 1) := by
        rw [show k + (m' + 1) = (k + m') + 1 from by omega, hstep, hb']; omega
      have ha1' : pairAddrOf hp (k + (m' + 1)) =
          .real (@Host.addrOf hp.base (baseIdxOf hp k + (m' + 1))) := by
        rw [show k + (m' + 1) = (k + m') + 1 from by omega, ha1, hstep, hb',
          show baseIdxOf hp k + m' + 1 = baseIdxOf hp k + (m' + 1) from by omega]
      refine ⟨hb1, ha1', fun hlt1 => ?_⟩
      have hget_s : (origProg hp)[k + (m' + 1)]? = some c[m' + 1] := by
        simpa [List.getElem?_eq_getElem hlt1] using List.isInfixAt_iff_getElem?.mp hc (m' + 1) hlt1
      have hnms := hnm c[m' + 1] (List.getElem_mem hlt1)
      obtain ⟨hps, _, _, _⟩ := origProg_single_step hget_s hnms (hmidAt (m' + 1) hlt1)
      rwa [hb1] at hps
  obtain ⟨_, ha0, _⟩ := hwalk 0 (Nat.zero_le _)
  obtain ⟨_, hac, _⟩ := hwalk c.length (Nat.le_refl _)
  refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi => ?_, ha0, hac⟩
  exact (hwalk i (Nat.le_of_lt hi)).2.2 hi

private theorem basePos_shift (cp : ChunkPos) (dc dp : Nat) :
    (cp.shift dc dp).basePos = cp.basePos + dp := by
  cases cp <;> rfl

private theorem mapChunksPos_basePos_lt (c : PairChunk) (rest : List PairChunk)
    (cIdx pIdx off : Nat) (hlt : off < c.orig.length) :
    (mapChunksPos (c :: rest) cIdx pIdx off).basePos = pIdx := by
  cases c with
  | single _ =>
    have h0 : off = 0 := by simp [PairChunk.orig] at hlt; omega
    subst h0; rfl
  | paired _ _ _ _ =>
    simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
    have : off = 0 ∨ off = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | paired3 _ _ _ _ _ _ =>
    simp only [PairChunk.orig, List.length_cons, List.length_nil] at hlt
    have : off = 0 ∨ off = 1 ∨ off = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  | block orig _ _ =>
    simp only [PairChunk.orig] at hlt
    by_cases h0 : off = 0 <;> simp [mapChunksPos, h0, hlt, ChunkPos.basePos]

private theorem mapChunksPos_ge (cs : List PairChunk) (cIdx pIdx off : Nat) :
    pIdx ≤ (mapChunksPos cs cIdx pIdx off).basePos := by
  induction cs generalizing cIdx pIdx off with
  | nil => simp [mapChunksPos, ChunkPos.basePos]
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · rw [mapChunksPos_basePos_lt c rest cIdx pIdx off hlt]; exact Nat.le_refl _
    · rw [mapChunksPos_cons_ge c rest cIdx pIdx off (Nat.le_of_not_lt hlt), basePos_shift]
      omega

private theorem mapChunksPos_mono (cs : List PairChunk) {cIdx pIdx off1 off2 : Nat}
    (hle : off1 ≤ off2) :
    (mapChunksPos cs cIdx pIdx off1).basePos ≤ (mapChunksPos cs cIdx pIdx off2).basePos := by
  induction cs generalizing cIdx pIdx off1 off2 with
  | nil => simpa [mapChunksPos, ChunkPos.basePos] using hle
  | cons c rest ih =>
    by_cases h1 : off1 < c.orig.length
    · rw [mapChunksPos_basePos_lt c rest cIdx pIdx off1 h1]
      exact mapChunksPos_ge (c :: rest) cIdx pIdx off2
    · have hge1 : c.orig.length ≤ off1 := Nat.le_of_not_lt h1
      have hge2 : c.orig.length ≤ off2 := by omega
      rw [mapChunksPos_cons_ge c rest cIdx pIdx off1 hge1,
        mapChunksPos_cons_ge c rest cIdx pIdx off2 hge2, basePos_shift, basePos_shift]
      have hsub := ih (cIdx := 0) (pIdx := 0)
        (by omega : off1 - c.orig.length ≤ off2 - c.orig.length)
      omega

private theorem baseIdxOf_lt_origCode_bound (hp : PairHost) {k : Nat}
    (hk : k < hp.k0 + hp.origCode.length) :
    baseIdxOf hp k < hp.k0 + (pairDirs hp.origCode).length := by
  by_cases hlt0 : k < hp.k0
  · simp [baseIdxOf, hlt0]
    have hzero : 0 ≤ (pairDirs hp.origCode).length := Nat.zero_le _
    omega
  · have hoff : k - hp.k0 < ((pairChunks hp.origCode).flatMap PairChunk.orig).length := by
      rw [pairChunks_orig]; omega
    have hlen_p : ((pairChunks hp.origCode).flatMap PairChunk.out).length =
        (pairDirs hp.origCode).length :=
      congrArg List.length (pairChunks_paired hp.origCode)
    dsimp only [baseIdxOf]
    simp only [hlt0, ↓reduceIte]
    cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 (k - hp.k0) with
    | atBase pIdx =>
      simp only [ChunkPos.basePos]
      obtain ⟨hlt, _⟩ := mapChunksPos_atBase_spec _ _ _ hoff hm; omega
    | inPair cIdx pIdx =>
      simp only [ChunkPos.basePos]
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair_spec _ _ _ _ hm; omega
    | inPair3_1 cIdx pIdx =>
      simp only [ChunkPos.basePos]
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair3_1_spec _ _ _ _ hm; omega
    | inPair3_2 cIdx pIdx =>
      simp only [ChunkPos.basePos]
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair3_2_spec _ _ _ _ hm; omega
    | inBlk cIdx pIdx step =>
      simp only [ChunkPos.basePos]
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inBlk_spec _ _ _ _ _ hm; omega

theorem origProg_labelAddr_eq {hp : PairHost} {k : Nat} {l : Sym}
    (hk : (origProg hp)[k]? = some (.label l))
    (hf : ∀ j < k, (origProg hp)[j]? ≠ some (.label l)) :
    pairMach.labelAddr hp l = pairMach.addrOf hp k := by
  obtain ⟨hbase, _, ha, _⟩ := origProg_single_step hk rfl (Or.inl rfl)
  have hf_base : ∀ j' < baseIdxOf hp k, hp.base.prog[j']? ≠ some (.label l) := by
    intro j' hj' heq
    have hle : hp.k0 + (pairDirs hp.origCode).length ≤ hp.base.prog.length := hp.hk0
    have hlen_p : ((pairChunks hp.origCode).flatMap PairChunk.out).length =
        (pairDirs hp.origCode).length :=
      congrArg List.length (pairChunks_paired hp.origCode)
    by_cases hj0 : j' < hp.k0
    · have hklt : j' < k := by
        by_cases hlt0 : k < hp.k0
        · simp [baseIdxOf, hlt0] at hj'; exact hj'
        · omega
      have ho : (origProg hp)[j']? = some (.label l) := by
        have ht : (hp.base.prog.take hp.k0).length = hp.k0 := List.length_take_of_le (by omega)
        have hsub : (origProg hp)[j']? = (hp.base.prog.take hp.k0)[j']? := by
          rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hj0)]
        rw [hsub, List.getElem?_take_of_lt hj0, heq]
      exact hf j' hklt ho
    · by_cases hjp : j' < hp.k0 + (pairDirs hp.origCode).length
      · have hnotk0 : ¬(k < hp.k0) := fun h => by simp [baseIdxOf, h] at hj'; omega
        let pIdx := j' - hp.k0
        have hp_lt : pIdx < (pairDirs hp.origCode).length := by omega
        have hget_p :
            ((pairChunks hp.origCode).flatMap PairChunk.out)[pIdx]? = some (.label l) := by
          rw [pairChunks_paired]
          have := List.isInfixAt_iff_getElem?.mp hp.hInfix pIdx hp_lt
          rw [show hp.k0 + pIdx = j' from by omega, heq] at this
          simpa [List.getElem?_eq_getElem hp_lt] using this.symm
        obtain ⟨off, hoff_lt, hmap_off, hoff_get⟩ := mapChunksPos_label_preimage _ hget_p
        have hlen_o :
            ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
          congrArg List.length (pairChunks_orig hp.origCode)
        have hoff_lt_o : off < hp.origCode.length := by omega
        have hmono : ¬(k - hp.k0 ≤ off) := by
          intro hle_ko
          have hm := mapChunksPos_mono (pairChunks hp.origCode) (cIdx := 0) (pIdx := 0) hle_ko
          rw [hmap_off, ChunkPos.basePos] at hm
          dsimp only [baseIdxOf] at hj'
          simp only [hnotk0, ↓reduceIte] at hj'
          omega
        have hj_lt_k : hp.k0 + off < k := by omega
        have ho : (origProg hp)[hp.k0 + off]? = some (.label l) := by
          have := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) off hoff_lt_o
          rw [pairChunks_orig, List.getElem?_eq_getElem hoff_lt_o] at hoff_get
          simpa [hoff_get] using this
        exact hf (hp.k0 + off) hj_lt_k ho
      · have hkge : hp.k0 + hp.origCode.length ≤ k := Nat.le_of_not_lt fun hlt => by
          have hlt_b := baseIdxOf_lt_origCode_bound hp hlt
          omega
        let m' := j' - (hp.k0 + (pairDirs hp.origCode).length)
        let m := k - (hp.k0 + hp.origCode.length)
        have hkm : k = hp.k0 + hp.origCode.length + m := by omega
        have hbm : baseIdxOf hp k = hp.k0 + (pairDirs hp.origCode).length + m := by
          dsimp only [baseIdxOf]
          simp only [show ¬(k < hp.k0) from by omega, ↓reduceIte]
          have hm1 : mapChunksPos (pairChunks hp.origCode) 0 0 (k - hp.k0) =
              .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length + m) := by
            rw [show k - hp.k0 = ((pairChunks hp.origCode).flatMap PairChunk.orig).length + m by
              rw [pairChunks_orig]; omega]
            exact mapChunksPos_past _ m
          rw [hm1]; simp only [ChunkPos.basePos]; rw [hlen_p]; omega
        have hm'_lt : m' < m := by omega
        have ho : (origProg hp)[hp.k0 + hp.origCode.length + m']? = some (.label l) := by
          have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
              hp.k0 + hp.origCode.length := by
            rw [List.length_append, List.length_take_of_le (by omega)]
          rw [origProg, List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t]
          simp only [Nat.add_sub_cancel_left, List.getElem?_drop]
          rw [show hp.k0 + (pairDirs hp.origCode).length + m' = j' from by omega]
          exact heq
        exact hf (hp.k0 + hp.origCode.length + m') (by omega) ho
  dsimp only [pairMach, pairStep, armMach, hostLabel]
  letI := hp.base
  rw [Host.label_eq_addrOf hbase hf_base, ha]

theorem origProg_label_spec {hp : PairHost} {k : Nat} {l : Sym}
    {s : MachineData} {post : PairState → Prop}
    (hk : (origProg hp)[k]? = some (.label l))
    (hrun : pairMach.Run hp (k + 1) s post) :
    pairMach.Run hp k s post := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ := origProg_single_step hk rfl (Or.inl rfl)
  letI := hp.base
  have had : Host.addrOf (baseIdxOf hp k + 1) = Host.addrOf (baseIdxOf hp k) := by
    rw [Host.addrOf_succ hbase]; simp [Kraken.Layout.size, hbase]
  change Eventually (pairMach.step hp) post ⟨s, pairAddrOf hp k⟩
  change Eventually (pairMach.step hp) post ⟨s, pairAddrOf hp (k + 1)⟩ at hrun
  rw [ha1, hstep, had] at hrun
  rw [ha0]
  exact hrun

def pairFramePreds : FramePreds pairMach where
  RetAddr sp ra m := match ra with
    | .real a => armFramePreds.RetAddr sp a m
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => False
  raReg s ra := match ra with
    | .real a => armFramePreds.raReg s a
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => False
  spEntry := armFramePreds.spEntry
  spOk := armFramePreds.spOk
  Saved sp ra ns m := match ra with
    | .real a => armFramePreds.Saved sp a ns m
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => False
  CsFrame sp ra ns savedVals m := match ra with
    | .real a => armFramePreds.CsFrame sp a ns savedVals m
    | .mid _ _ | .mid3_1 _ _ | .mid3_2 _ _ => False

end LeanQbe.T.Arm64
