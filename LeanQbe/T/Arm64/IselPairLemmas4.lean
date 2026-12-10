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

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

/-! ## 1. `unitHost`, `PairAddr`, `PairHost`, `ChunkPos`, `mapChunksPos`, `pairAddrOf` -/

/-- Synthetic 1-byte-per-instruction layout for local straight-line evaluation. -/
@[expose, instance_reducible] public def unitLayout : Kraken.LayoutSpec Instr ConstExpr where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := Nat.zero_lt_one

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
      | label _ | byteArray _ | word _ _ => nomatch hd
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
          congr 1; funext idx d
          rw [show n + 1 + idx = n + (idx + 1) from Nat.add_right_comm n 1 idx]
        change unitLayout.instrSize (n + 0) +
          ((rest.mapIdx fun idx d =>
            ({ directive := d,
               size := unitLayout.size d (n + (idx + 1)) } :
              Kraken.Sized Directive)).take k' |>.map (·.size)).sum = k' + 1
        rw [← hshift, hih]
        have hsz : unitLayout.instrSize (n + 0) = 1 := rfl
        rw [hsz, Nat.add_comm]

private theorem unitLayout_sizeBefore_le (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (k : Nat) (hk : k ≤ c.length) : (unitLayout.apply c).sizeBefore k = k := by
  have h := unitLayout_sizeBefore_aux 0 c hc k hk
  simpa [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq] using h

public theorem unitHost_bound (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) : (unitLayout.apply c).sizeBefore c.length < 2 ^ 64 :=
  (unitLayout_sizeBefore_le c hc c.length (Nat.le_refl _)).symm ▸ hlen

/-- Construct a Kraken `Host` for a pure straight-line directive list `c` of bounded length. -/
@[expose, instance_reducible] public def unitHost (c : List Directive)
    (hc : ∀ d ∈ c, isPureDir d = true) (hlen : c.length < 2 ^ 64) : Host :=
  Host.ofLayout c unitLayout (unitHost_bound c hc hlen)

public theorem unitHost_size {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i : Nat} {d : Directive} (hi : c[i]? = some d) :
    (unitHost c hc hlen).layout.size i = 1 := by
  rw [Kraken.LayoutSpec.toLayout_size unitLayout hi]
  have hd := hc d (List.mem_of_getElem? hi)
  cases d with
  | label _ | byteArray _ | word _ _ => nomatch hd
  | instr _ => rfl

public theorem unitHost_addrOf_inj {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i j : Nat} (hi : i ≤ c.length) (hj : j ≤ c.length)
    (heq : @Host.addrOf (unitHost c hc hlen) i = @Host.addrOf (unitHost c hc hlen) j) :
    i = j := by
  letI := unitHost c hc hlen
  have hsb := Host.sizeBefore_eq_of_addrOf_eq heq
  change (unitLayout.apply c).sizeBefore i = (unitLayout.apply c).sizeBefore j at hsb
  rw [unitLayout_sizeBefore_le c hc i hi, unitLayout_sizeBefore_le c hc j hj] at hsb
  exact hsb

private theorem dropWhile_eq_nil_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

public theorem unitHost_step1_end {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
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
  dsimp only [step1, _root_.Executable.step]
  rw [hd]; rfl

private theorem host_instr_size_pos {h : Host} {j : Nat} {ins : Instr}
    (hp : h.prog[j]? = some (.instr ins)) : 0 < h.layout.size j := by
  delta Kraken.Layout.size; rw [hp]; exact h.layout.instrSize_pos _

private theorem host_instr_size_eq {h : Host} {j : Nat} {ins : Instr}
    (hp : h.prog[j]? = some (.instr ins)) : h.layout.size j = h.layout.instrSize j := by
  delta Kraken.Layout.size; rw [hp]

public theorem host_addrOf_instr_inj (h : Host) {i j : Nat} {d1 d2 : Instr}
    (hi : h.prog[i]? = some (.instr d1)) (hj : h.prog[j]? = some (.instr d2))
    (heq : @Host.addrOf h i = @Host.addrOf h j) : i = j := by
  letI := h
  have hsb : Host.exe.sizeBefore i = Host.exe.sizeBefore j :=
    Host.sizeBefore_eq_of_addrOf_eq heq
  have hlt_contra : ∀ {a b : Nat} {da : Instr},
      h.prog[a]? = some (.instr da) → a < b →
      Host.exe.sizeBefore a = Host.exe.sizeBefore b → False := fun {a b da} ha hlt hEq => by
    have hc : Host.exe.program[a]? = some ⟨.instr da, Host.layout.instrSize a⟩ := by
      rw [Host.exe_getElem?, ha, host_instr_size_eq ha]; rfl
    have hs1 := Kraken.Executable.sizeBefore_succ Host.exe hc
    dsimp only at hs1
    have hpos : 0 < Host.layout.instrSize a := Host.layout.instrSize_pos a
    have hmono : Host.exe.sizeBefore (a + 1) ≤ Host.exe.sizeBefore b :=
      Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hlt)
    omega
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hlt_contra hi hlt hsb)
  · rfl
  · exact False.elim (hlt_contra hj hgt hsb.symm)

/-- Address type for the paired-code simulation machine: either a real address in the base
host executable or a virtual mid-point inside a `.paired`, `.paired3`, or `.block` chunk
(for `.block`, `.mid3_2 cIdx step` encodes virtual step `1 ≤ step < orig.length`). -/
public inductive PairAddr
  | real (a : Int64)
  | mid (cIdx pIdx : Nat)
  | mid3_1 (cIdx pIdx : Nat)
  | mid3_2 (cIdx pIdx : Nat)
  deriving DecidableEq

/-- Machine state for `pairMach`. -/
public structure PairState where
  data : MachineData
  pc : PairAddr

/-- A base Kraken host together with an embedded paired region `(pairDirs origCode)` at `k0`. -/
public structure PairHost where
  base : armMach.Host
  origCode : List Directive
  k0 : Nat
  hk0 : k0 + (pairDirs origCode).length ≤ (armMach.prog base).length
  hInfix : (pairDirs origCode).IsInfixAt (armMach.prog base) k0

/-- Reconstruct the host directive list before pairing by replacing `(pairDirs origCode)` at `k0`
with `origCode`. -/
@[expose] public def origProg (hp : PairHost) : List Directive :=
  (armMach.prog hp.base).take hp.k0 ++ hp.origCode ++
    (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length)

public theorem origCode_infix_origProg (hp : PairHost) :
    hp.origCode.IsInfixAt (origProg hp) hp.k0 := by
  have hle := hp.hk0
  rw [List.IsInfixAt, origProg, List.append_assoc,
    List.drop_left' (List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hle))]
  exact ⟨_, rfl⟩

/-- Starting offset in `cs.flatMap PairChunk.out` of chunk `cIdx`. -/
public def chunkOutPos (cs : List PairChunk) (cIdx : Nat) : Nat :=
  ((cs.take cIdx).flatMap PairChunk.out).length

private theorem chunkOutPos_succ (c : PairChunk) (rest : List PairChunk) (c' : Nat) :
    chunkOutPos (c :: rest) (c' + 1) = c.out.length + chunkOutPos rest c' := by
  dsimp only [chunkOutPos]
  rw [List.take_succ_cons, List.flatMap_cons, List.length_append]

private theorem flatMap_cons_getElem_ge {f : PairChunk → List Directive}
    {c : PairChunk} {rest : List PairChunk} {k : Nat} (hge : (f c).length ≤ k) :
    ((c :: rest).flatMap f)[k]? = (rest.flatMap f)[k - (f c).length]? := by
  rw [List.flatMap_cons, List.getElem?_append_right hge]

public theorem chunkOutPos_getElem_chunk {cs : List PairChunk} {cIdx : Nat} {ch : PairChunk}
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
      rw [chunkOutPos_succ, Nat.add_assoc,
        flatMap_cons_getElem_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih hc

public theorem chunkOutPos_getElem_paired {cs : List PairChunk} {cIdx : Nat}
    {d1 d2 dp : Directive} {hpair : pairStep? d1 d2 = some dp}
    (hc : cs[cIdx]? = some (.paired d1 d2 dp hpair)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp :=
  chunkOutPos_getElem_chunk hc (j := 0) Nat.zero_lt_one

public theorem chunkOutPos_getElem_paired3 {cs : List PairChunk} {cIdx : Nat}
    {d1 d2 d3 dp1 dp2 : Directive} {hpair3 : pairStep3? d1 d2 d3 = some (dp1, dp2)}
    (hc : cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 hpair3)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp1 ∧
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx + 1]? = some dp2 :=
  ⟨chunkOutPos_getElem_chunk hc (j := 0) (Nat.zero_lt_succ 1),
   chunkOutPos_getElem_chunk hc (j := 1) Nat.one_lt_two⟩

/-- Position of an `orig` offset inside `cs`: either aligned with output index `pIdx`
(`.atBase pIdx`), or at a virtual mid-point inside chunk `cIdx` starting at `pIdx`. -/
public inductive ChunkPos
  | atBase (pIdx : Nat)
  | inPair (cIdx pIdx : Nat)
  | inPair3_1 (cIdx pIdx : Nat)
  | inPair3_2 (cIdx pIdx : Nat)
  | inBlk (cIdx pIdx step : Nat)
  deriving DecidableEq

/-- Shift chunk and output indices of a `ChunkPos` by `(dc, dp)`. -/
public def ChunkPos.shift (dc dp : Nat) (cp : ChunkPos) : ChunkPos :=
  ChunkPos.casesOn (motive := fun _ => ChunkPos) cp
    (fun p => .atBase (p + dp))
    (fun c p => .inPair (c + dc) (p + dp))
    (fun c p => .inPair3_1 (c + dc) (p + dp))
    (fun c p => .inPair3_2 (c + dc) (p + dp))
    (fun c p step => .inBlk (c + dc) (p + dp) step)

/-- Output index associated with a `ChunkPos`. -/
public def ChunkPos.basePos : ChunkPos → Nat
  | .atBase p => p
  | .inPair _ p => p
  | .inPair3_1 _ p => p
  | .inPair3_2 _ p => p
  | .inBlk _ p _ => p

/-- Map an offset `off` inside `cs.flatMap PairChunk.orig` (or past its end) to a `ChunkPos`. -/
@[expose] public def mapChunksPos : List PairChunk → Nat → Nat → Nat → ChunkPos
  | [], _, pIdx, off => .atBase (pIdx + off)
  | c :: rest, cIdx, pIdx, off =>
    PairChunk.casesOn (motive := fun _ => ChunkPos) c
      (fun _ => if off = 0 then .atBase pIdx else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 1))
      (fun _ _ _ _ => if off = 0 then .atBase pIdx
        else if off = 1 then .inPair cIdx pIdx
        else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 2))
      (fun _ _ _ _ _ _ => if off = 0 then .atBase pIdx
        else if off = 1 then .inPair3_1 cIdx pIdx
        else if off = 2 then .inPair3_2 cIdx pIdx
        else mapChunksPos rest (cIdx + 1) (pIdx + 2) (off - 3))
      (fun orig out _ => if off = 0 then .atBase pIdx
        else if off < orig.length then .inBlk cIdx pIdx off
        else mapChunksPos rest (cIdx + 1) (pIdx + out.length) (off - orig.length))

private theorem eq_zero_of_lt_one {n : Nat} (h : n < 1) : n = 0 := Nat.lt_one_iff.mp h

private theorem eq_zero_or_one_of_lt_two {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega

private theorem eq_zero_one_two_of_lt_three {n : Nat} (h : n < 3) :
    n = 0 ∨ n = 1 ∨ n = 2 := by omega

private theorem list_len_2 {α : Type} (a b : α) : [a, b].length = 2 := rfl
private theorem list_len_3 {α : Type} (a b c : α) : [a, b, c].length = 3 := rfl

private theorem PairChunk_orig_single (d : Directive) : (PairChunk.single d).orig = [d] := rfl
private theorem PairChunk_orig_paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp) :
    (PairChunk.paired d1 d2 dp h).orig = [d1, d2] := rfl
private theorem PairChunk_orig_paired3 (d1 d2 d3 dp1 dp2 : Directive)
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (PairChunk.paired3 d1 d2 d3 dp1 dp2 h).orig = [d1, d2, d3] := rfl
private theorem PairChunk_orig_block (orig out : List Directive) (hb : pairBlock? orig = some out) :
    (PairChunk.block orig out hb).orig = orig := rfl

private theorem PairChunk_out_single (d : Directive) : (PairChunk.single d).out = [d] := rfl
private theorem PairChunk_out_paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp) :
    (PairChunk.paired d1 d2 dp h).out = [dp] := rfl
private theorem PairChunk_out_paired3 (d1 d2 d3 dp1 dp2 : Directive)
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (PairChunk.paired3 d1 d2 d3 dp1 dp2 h).out = [dp1, dp2] := rfl
private theorem PairChunk_out_block (orig out : List Directive) (hb : pairBlock? orig = some out) :
    (PairChunk.block orig out hb).out = out := rfl

private theorem mapChunksPos_nil (cIdx pIdx off : Nat) :
    mapChunksPos [] cIdx pIdx off = .atBase (pIdx + off) := rfl

private theorem mapChunksPos_single (d : Directive) (rest : List PairChunk)
    (cIdx pIdx off : Nat) :
    mapChunksPos (.single d :: rest) cIdx pIdx off =
      if off = 0 then .atBase pIdx else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 1) := rfl

private theorem mapChunksPos_paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)
    (rest : List PairChunk) (cIdx pIdx off : Nat) :
    mapChunksPos (.paired d1 d2 dp h :: rest) cIdx pIdx off =
      if off = 0 then .atBase pIdx
      else if off = 1 then .inPair cIdx pIdx
      else mapChunksPos rest (cIdx + 1) (pIdx + 1) (off - 2) := rfl

private theorem mapChunksPos_paired3 (d1 d2 d3 dp1 dp2 : Directive)
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (rest : List PairChunk) (cIdx pIdx off : Nat) :
    mapChunksPos (.paired3 d1 d2 d3 dp1 dp2 h :: rest) cIdx pIdx off =
      if off = 0 then .atBase pIdx
      else if off = 1 then .inPair3_1 cIdx pIdx
      else if off = 2 then .inPair3_2 cIdx pIdx
      else mapChunksPos rest (cIdx + 1) (pIdx + 2) (off - 3) := rfl

private theorem mapChunksPos_block (orig out : List Directive) (hb : pairBlock? orig = some out)
    (rest : List PairChunk) (cIdx pIdx off : Nat) :
    mapChunksPos (.block orig out hb :: rest) cIdx pIdx off =
      if off = 0 then .atBase pIdx
      else if off < orig.length then .inBlk cIdx pIdx off
      else mapChunksPos rest (cIdx + 1) (pIdx + out.length) (off - orig.length) := rfl

public theorem mapChunksPos_shift (cs : List PairChunk) (cIdx dc pIdx dp off : Nat) :
    mapChunksPos cs (cIdx + dc) (pIdx + dp) off =
      (mapChunksPos cs cIdx pIdx off).shift dc dp := by
  induction cs generalizing cIdx pIdx off with
  | nil =>
    rw [mapChunksPos_nil, mapChunksPos_nil]
    dsimp only [ChunkPos.shift]
    rw [Nat.add_right_comm]
  | cons c rest ih =>
    cases c with
    | single d =>
      rw [mapChunksPos_single, mapChunksPos_single]
      split
      · rfl
      · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
        exact ih (cIdx + 1) (pIdx + 1) (off - 1)
    | paired d1 d2 dp' hp =>
      rw [mapChunksPos_paired, mapChunksPos_paired]
      split
      · rfl
      · split
        · rfl
        · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
          exact ih (cIdx + 1) (pIdx + 1) (off - 2)
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      rw [mapChunksPos_paired3, mapChunksPos_paired3]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 2]
            exact ih (cIdx + 1) (pIdx + 2) (off - 3)
    | block orig out hb =>
      rw [mapChunksPos_block, mapChunksPos_block]
      split
      · rfl
      · split
        · rfl
        · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp out.length]
          exact ih (cIdx + 1) (pIdx + out.length) (off - orig.length)

public theorem mapChunksPos_zero (cs : List PairChunk) (cIdx pIdx : Nat) :
    mapChunksPos cs cIdx pIdx 0 = .atBase pIdx := by
  cases cs with
  | nil => rw [mapChunksPos_nil, Nat.add_zero]
  | cons x _ =>
    cases x with
    | single _ => rw [mapChunksPos_single]; rfl
    | paired _ _ _ _ => rw [mapChunksPos_paired]; rfl
    | paired3 _ _ _ _ _ _ => rw [mapChunksPos_paired3]; rfl
    | block _ _ _ => rw [mapChunksPos_block]; rfl

public theorem mapChunksPos_cons_ge (c : PairChunk) (rest : List PairChunk)
    (cIdx pIdx off : Nat) (hge : c.orig.length ≤ off) :
    mapChunksPos (c :: rest) cIdx pIdx off =
      (mapChunksPos rest 0 0 (off - c.orig.length)).shift (cIdx + 1) (pIdx + c.out.length) := by
  have hsh := mapChunksPos_shift rest 0 (cIdx + 1) 0 (pIdx + c.out.length) (off - c.orig.length)
  simp only [Nat.zero_add] at hsh
  cases c with
  | single _ =>
    rw [PairChunk_orig_single, List.length_singleton] at hge
    rw [PairChunk_out_single, List.length_singleton] at hsh ⊢
    rw [mapChunksPos_single, ite_eq_right (Nat.ne_of_gt hge)]; exact hsh
  | paired _ _ _ _ =>
    rw [PairChunk_orig_paired, list_len_2] at hge
    rw [PairChunk_out_paired, List.length_singleton] at hsh ⊢
    rw [mapChunksPos_paired, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsh
  | paired3 _ _ _ _ _ _ =>
    rw [PairChunk_orig_paired3, list_len_3] at hge
    rw [PairChunk_out_paired3, list_len_2] at hsh ⊢
    rw [mapChunksPos_paired3, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; exact hsh
  | block orig out hb =>
    have hge2 := (pairBlock_props hb).1
    rw [PairChunk_orig_block] at hge
    rw [PairChunk_out_block] at hsh ⊢
    rw [mapChunksPos_block, ite_eq_right (by omega), ite_eq_right (Nat.not_lt.mpr hge)]; exact hsh

private theorem mapChunksPos_cons_succ_shift (c : PairChunk) (rest : List PairChunk) {off : Nat}
    (hge : c.orig.length ≤ off) :
    mapChunksPos (c :: rest) 0 0 (off + 1) =
      (mapChunksPos rest 0 0 (off - c.orig.length + 1)).shift 1 c.out.length := by
  rw [mapChunksPos_cons_ge c rest 0 0 (off + 1) (Nat.le_trans hge (Nat.le_succ off)),
    Nat.sub_add_comm hge]
  simp only [Nat.zero_add]

public theorem mapChunksPos_past (cs : List PairChunk) (off : Nat) :
    mapChunksPos cs 0 0 ((cs.flatMap PairChunk.orig).length + off) =
      .atBase ((cs.flatMap PairChunk.out).length + off) := by
  induction cs generalizing off with
  | nil => rw [List.flatMap_nil, List.flatMap_nil, List.length_nil, mapChunksPos_nil,
              Nat.zero_add, Nat.zero_add]
  | cons c rest ih =>
    rw [List.flatMap_cons, List.length_append, Nat.add_assoc,
      mapChunksPos_cons_ge c rest 0 0 _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ih off]
    simp only [ChunkPos.shift, Nat.zero_add, List.flatMap_cons, List.length_append]
    rw [Nat.add_comm _ c.out.length, Nat.add_assoc]

public theorem mapChunksPos_atBase_spec (cs : List PairChunk) (off pIdx : Nat)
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
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [mapChunksPos_single, ite_eq_left rfl, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_out_single,
          List.length_singleton]; exact Nat.add_pos_left Nat.zero_lt_one _,
          0, Nat.zero_lt_succ _, rfl, ?_⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [mapChunksPos_single, ite_eq_right Nat.one_ne_zero]; exact mapChunksPos_zero rest 1 1
      | paired d1 d2 dp hp =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [mapChunksPos_paired, ite_eq_left rfl, ChunkPos.atBase.injEq] at hm; subst hm
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_out_paired,
            List.length_singleton]; exact Nat.add_pos_left Nat.zero_lt_one _,
            0, Nat.zero_lt_succ _, rfl, ?_⟩
          refine ⟨rfl, rfl, ?_⟩
          rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl]
        · rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm
          cases hm
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl
        · rw [mapChunksPos_paired3, ite_eq_left rfl, ChunkPos.atBase.injEq] at hm; subst hm
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_out_paired3, list_len_2]
                     omega,
            0, Nat.zero_lt_succ _, rfl, ?_⟩
          refine ⟨rfl, rfl, rfl, ?_⟩
          rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl]
        · rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm
          cases hm
        · rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl] at hm
          cases hm
      | block orig out hb =>
        have hpr := pairBlock_props hb
        rw [PairChunk_orig_block] at hlt
        have h0 : off = 0 := by
          by_cases h0 : off = 0
          · exact h0
          · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt] at hm; cases hm
        subst h0; rw [mapChunksPos_block, ite_eq_left rfl, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_out_block]; omega,
          0, Nat.zero_lt_succ _, rfl, ?_⟩
        refine ⟨fun j hj => by
            rw [List.flatMap_cons, PairChunk_orig_block, Nat.zero_add]
            exact List.getElem?_append_left hj,
          fun j hj => by
            rw [List.flatMap_cons, PairChunk_out_block, Nat.zero_add]
            exact List.getElem?_append_left hj,
          by rw [mapChunksPos_block, ite_eq_right Nat.one_ne_zero, ite_eq_left (by omega)]⟩
    · have hge : c.orig.length ≤ off := Nat.le_of_not_lt hlt
      rw [mapChunksPos_cons_ge c rest 0 0 off hge] at hm
      cases hsub : mapChunksPos rest 0 0 (off - c.orig.length) with
      | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ | inBlk _ _ _ =>
        simp [hsub, ChunkPos.shift] at hm
      | atBase p' =>
        simp only [hsub, ChunkPos.shift, Nat.zero_add, ChunkPos.atBase.injEq] at hm; subst hm
        rw [List.flatMap_cons, List.length_append] at hoff
        have hoff' : off - c.orig.length < (rest.flatMap PairChunk.orig).length :=
          Nat.sub_lt_left_of_lt_add hge hoff
        obtain ⟨hplt, c', hclt, hp', hrest⟩ := ih (off - c.orig.length) p' hoff' hsub
        refine ⟨by rw [List.flatMap_cons, List.length_append]
                   exact Nat.add_comm p' c.out.length ▸ Nat.add_lt_add_left hplt _,
          c' + 1, Nat.add_lt_add_right hclt 1, ?_, ?_⟩
        · rw [chunkOutPos_succ, hp', Nat.add_comm]
        · have hnext := mapChunksPos_cons_succ_shift c rest hge
          have hflat : ∀ j, ((c :: rest).flatMap PairChunk.orig)[off + j]? =
              (rest.flatMap PairChunk.orig)[off - c.orig.length + j]? := fun j => by
            rw [flatMap_cons_getElem_ge (Nat.le_trans hge (Nat.le_add_right _ _)),
              Nat.sub_add_comm hge]
          have hout : ∀ j, ((c :: rest).flatMap PairChunk.out)[p' + c.out.length + j]? =
              (rest.flatMap PairChunk.out)[p' + j]? := fun j => by
            rw [flatMap_cons_getElem_ge (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)),
              Nat.add_comm p' c.out.length, Nat.add_assoc, Nat.add_sub_cancel_left]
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
              refine ⟨fun j hj => (hflat j).trans (h1 j hj),
                fun j hj => (hout j).trans (h2 j hj), ?_⟩
              rw [h3]; rfl

public theorem mapChunksPos_inPair_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 dp h,
        cs[cIdx]? = some (.paired d1 d2 dp h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 1) := by
  induction cs generalizing off cIdx pIdx with
  | nil => rw [mapChunksPos_nil] at hm; cases hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [mapChunksPos_single, ite_eq_left rfl] at hm; cases hm
      | paired d1 d2 dp hp =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [mapChunksPos_paired, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
            ChunkPos.inPair.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_orig_paired, list_len_2]
                     omega,
            Nat.zero_lt_succ _,
            by rw [List.flatMap_cons, List.length_append, PairChunk_out_paired,
              List.length_singleton]; exact Nat.add_pos_left Nat.zero_lt_one _,
            rfl, d1, d2, dp, hp, rfl, rfl, rfl, ?_⟩
          rw [mapChunksPos_paired, ite_eq_right (by decide), ite_eq_right (by decide)]
          exact mapChunksPos_zero rest 1 1
      | paired3 _ _ _ _ _ _ =>
        rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl
        · rw [mapChunksPos_paired3, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl] at hm; cases hm
      | block orig _ _ =>
        rw [PairChunk_orig_block] at hlt
        by_cases h0 : off = 0
        · rw [mapChunksPos_block, ite_eq_left h0] at hm; cases hm
        · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt] at hm; cases hm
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
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
        refine ⟨(Nat.sub_lt_iff_lt_add' hge).mp hoff', Nat.add_lt_add_right hclt 1,
          Nat.add_comm p' c.out.length ▸ Nat.add_lt_add_left hplt _,
          by rw [chunkOutPos_succ, hp', Nat.add_comm],
          d1, d2, dp, hp, hget, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hflat
        · rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel_right]
          exact hout
        · have hn := mapChunksPos_cons_succ_shift c rest hge
          rw [hnext] at hn
          simpa [ChunkPos.shift, Nat.add_assoc, Nat.add_comm 1 c.out.length] using hn

public theorem mapChunksPos_inPair3_1_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_1 cIdx pIdx) :
    off + 1 < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.orig)[off + 1]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair3_2 cIdx pIdx := by
  induction cs generalizing off cIdx pIdx with
  | nil => rw [mapChunksPos_nil] at hm; cases hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [mapChunksPos_single, ite_eq_left rfl] at hm; cases hm
      | paired _ _ _ _ =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [mapChunksPos_paired, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl
        · rw [mapChunksPos_paired3, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
            ChunkPos.inPair3_1.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_orig_paired3, list_len_3]
                     omega,
            Nat.zero_lt_succ _,
            by rw [List.flatMap_cons, List.length_append, PairChunk_out_paired3, list_len_2]; omega,
            rfl, d1, d2, d3, dp1, dp2, hp, rfl, rfl, rfl, ?_⟩
          rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl]
        · rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl] at hm; cases hm
      | block orig _ _ =>
        rw [PairChunk_orig_block] at hlt
        by_cases h0 : off = 0
        · rw [mapChunksPos_block, ite_eq_left h0] at hm; cases hm
        · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt] at hm; cases hm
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
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
        refine ⟨by omega, Nat.add_lt_add_right hclt 1, by omega,
          by rw [chunkOutPos_succ, hp', Nat.add_comm],
          d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hf1
        · rw [List.getElem?_append_right (Nat.le_trans hge (Nat.le_succ off)),
            Nat.succ_eq_add_one, Nat.sub_add_comm hge]
          exact hf2
        · have hn := mapChunksPos_cons_succ_shift c rest hge
          rw [hnext] at hn
          simpa [ChunkPos.shift] using hn

public theorem mapChunksPos_inPair3_2_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_2 cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 2) := by
  induction cs generalizing off cIdx pIdx with
  | nil => rw [mapChunksPos_nil] at hm; cases hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [mapChunksPos_single, ite_eq_left rfl] at hm; cases hm
      | paired _ _ _ _ =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [mapChunksPos_paired, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl
        · rw [mapChunksPos_paired3, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl, ChunkPos.inPair3_2.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_orig_paired3, list_len_3]
                     omega,
            Nat.zero_lt_succ _,
            by rw [List.flatMap_cons, List.length_append, PairChunk_out_paired3, list_len_2]; omega,
            rfl, d1, d2, d3, dp1, dp2, hp, rfl, rfl, ?_⟩
          rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide)]
          exact mapChunksPos_zero rest 1 2
      | block orig _ _ =>
        rw [PairChunk_orig_block] at hlt
        by_cases h0 : off = 0
        · rw [mapChunksPos_block, ite_eq_left h0] at hm; cases hm
        · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt] at hm; cases hm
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
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
        refine ⟨(Nat.sub_lt_iff_lt_add' hge).mp hoff', Nat.add_lt_add_right hclt 1, by omega,
          by rw [chunkOutPos_succ, hp', Nat.add_comm],
          d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_⟩
        · rw [List.getElem?_append_right hge]; exact hf
        · have hn := mapChunksPos_cons_succ_shift c rest hge
          rw [hnext] at hn
          simpa [ChunkPos.shift, Nat.add_assoc, Nat.add_comm 2 c.out.length] using hn

public theorem mapChunksPos_inBlk_spec (cs : List PairChunk) (off cIdx pIdx step : Nat)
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
  | nil => rw [mapChunksPos_nil] at hm; cases hm
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · cases c with
      | single _ =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [mapChunksPos_single, ite_eq_left rfl] at hm; cases hm
      | paired _ _ _ _ =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [mapChunksPos_paired, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
      | paired3 _ _ _ _ _ _ =>
        rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl
        · rw [mapChunksPos_paired3, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_paired3, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl] at hm; cases hm
      | block orig out hb =>
        have hpr := pairBlock_props hb
        rw [PairChunk_orig_block] at hlt
        by_cases h0 : off = 0
        · subst h0; rw [mapChunksPos_block, ite_eq_left rfl] at hm; cases hm
        · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt, ChunkPos.inBlk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          refine ⟨by rw [List.flatMap_cons, List.length_append, PairChunk_orig_block]
                     exact Nat.lt_add_right _ hlt,
            Nat.zero_lt_succ _,
            by rw [List.flatMap_cons, List.length_append, PairChunk_out_block]
               exact Nat.lt_add_right _ hpr.2.1,
            rfl, orig, out, hb, rfl, Nat.pos_of_ne_zero h0, hlt, ?_, ?_⟩
          · intro j hj
            rw [List.flatMap_cons, PairChunk_orig_block]
            exact List.getElem?_append_left (by omega)
          · by_cases hnxt : off + 1 < orig.length
            · rw [mapChunksPos_block, ite_eq_right (Nat.succ_ne_zero off),
                ite_eq_left hnxt, ite_eq_left hnxt]
            · rw [ite_eq_right hnxt]
              rw [mapChunksPos_cons_ge (.block orig out hb) rest 0 0 (off + 1) (by
                rw [PairChunk_orig_block]; omega)]
              have heq : off + 1 - orig.length = 0 := by omega
              rw [PairChunk_orig_block, PairChunk_out_block, heq, mapChunksPos_zero]
              simp only [ChunkPos.shift, Nat.zero_add]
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
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
        refine ⟨(Nat.sub_lt_iff_lt_add' hge).mp hoff', Nat.add_lt_add_right hclt 1,
          Nat.add_comm p' c.out.length ▸ Nat.add_lt_add_left hplt _,
          by rw [chunkOutPos_succ, hp', Nat.add_comm],
          orig, out, hb, hget, hs1, hslt, ?_, ?_⟩
        · intro j hj
          rw [List.getElem?_append_right (Nat.le_trans hge (Nat.le_add_right _ _)),
            Nat.sub_add_comm hge]
          exact hflat j hj
        · rw [mapChunksPos_cons_succ_shift c rest hge, hnext]
          split
          · rfl
          · dsimp only [ChunkPos.shift]; congr 1; omega

public theorem mapChunksPos_label_preimage (cs : List PairChunk) {pIdx : Nat} {l : Sym}
    (hc : (cs.flatMap PairChunk.out)[pIdx]? = some (.label l)) :
    ∃ off < (cs.flatMap PairChunk.orig).length,
      mapChunksPos cs 0 0 off = .atBase pIdx ∧
      (cs.flatMap PairChunk.orig)[off]? = some (.label l) := by
  induction cs generalizing pIdx with
  | nil => simp at hc
  | cons c rest ih =>
    by_cases hlt : pIdx < c.out.length
    · rw [List.flatMap_cons, List.getElem?_append_left hlt] at hc
      cases c with
      | single d =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [PairChunk_out_single] at hc
        rw [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact ⟨0, by rw [List.flatMap_cons, List.length_append, PairChunk_orig_single,
          List.length_singleton]; exact Nat.add_pos_left Nat.zero_lt_one _,
          mapChunksPos_zero _ 0 0, rfl⟩
      | paired d1 d2 dp hp =>
        have h0 := eq_zero_of_lt_one hlt
        subst h0; rw [PairChunk_out_paired] at hc
        rw [List.getElem?_cons_zero, Option.some.injEq] at hc
        exact absurd hc (pairStep_not_label hp l).2.2
      | paired3 d1 d2 d3 dp1 dp2 hp =>
        rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl
        · rw [PairChunk_out_paired3] at hc
          rw [List.getElem?_cons_zero, Option.some.injEq] at hc
          exact absurd hc (pairStep3_not_label hp l).2.2.2.1
        · rw [PairChunk_out_paired3] at hc
          rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
          exact absurd hc (pairStep3_not_label hp l).2.2.2.2
      | block orig out hb =>
        have hout := (pairBlock_props hb).2.2.2.1
        obtain ⟨ins, hins⟩ := hout (.label l) (List.mem_of_getElem? hc)
        cases hins
    · have hge : c.out.length ≤ pIdx := Nat.le_of_not_lt hlt
      rw [List.flatMap_cons, List.getElem?_append_right hge] at hc
      obtain ⟨off', hoff', hm', hget'⟩ := ih hc
      refine ⟨c.orig.length + off',
        by rw [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hoff' _,
        ?_, ?_⟩
      · rw [mapChunksPos_cons_ge c rest 0 0 _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hm']
        simp only [ChunkPos.shift, Nat.zero_add]; congr 1; omega
      · rw [List.flatMap_cons, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact hget'

/-- Address of the `i`-th directive of `origProg hp` in `pairMach`. -/
@[expose] public def pairAddrOf (hp : PairHost) (i : Nat) : PairAddr :=
  letI := hp.base
  if i < hp.k0 then .real (Host.addrOf i)
  else
    ChunkPos.casesOn (motive := fun _ => PairAddr)
      (mapChunksPos (pairChunks hp.origCode) 0 0 (i - hp.k0))
      (fun pIdx => .real (Host.addrOf (hp.k0 + pIdx)))
      (fun cIdx pIdx => .mid cIdx pIdx)
      (fun cIdx pIdx => .mid3_1 cIdx pIdx)
      (fun cIdx pIdx => .mid3_2 cIdx pIdx)
      (fun cIdx _ step => .mid3_2 cIdx step)

/-! ## 2. `pairMach` and Execution Bisimulation -/

/-- Small-step relation of `pairMach`. At `.real a`, allows either taking a real `armMach.step`
in `hp.base` or entering the virtual original sequence of a `.paired` (`2 -> 1`), `.paired3`
(`3 -> 2`), or `.block` (`m -> n`) chunk starting at `a`. -/
public def pairStep (hp : PairHost) (st : PairState) (post : PairState → Prop) : Prop :=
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

public theorem pairMach_pc_mk (s : MachineData) (a : PairAddr) :
    (⟨s, a⟩ : PairState).pc = a := rfl

public theorem pairMach_data_mk (s : MachineData) (a : PairAddr) :
    (⟨s, a⟩ : PairState).data = s := rfl

public theorem pairMach_mk_eta (st : PairState) :
    (⟨st.data, st.pc⟩ : PairState) = st := rfl

public theorem pairMach_addrValid_true (_x : BitVec 64) : True := trivial

public theorem pairMach_addrValid_label (_hp : PairHost) (_l : Sym) : True := trivial

public theorem pairMach_ofBits_addrBits {a : PairAddr}
    (hv : PairAddr.casesOn (motive := fun _ => Prop) a
      (fun _ => True) (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)) :
    PairAddr.real (Int64.ofBitVec
      (PairAddr.casesOn (motive := fun _ => BitVec 64) a
        (fun a' => a'.toBitVec) (fun _ _ => 0#64) (fun _ _ => 0#64) (fun _ _ => 0#64))) = a := by
  cases a with
  | real a' => exact congrArg PairAddr.real (Int64.ofBitVec_toBitVec a')
  | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hv

/-- Paired-execution machine matching `armMach`'s data/register/memory/condition signatures. -/
@[expose, reducible] public def pairMach : Machine Reg Empty ArmCond Directive where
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
  pc_mk := @pairMach_pc_mk
  data_mk := @pairMach_data_mk
  mk_eta := @pairMach_mk_eta
  prog := origProg
  addrOf := pairAddrOf
  labelAddr hp l := .real (armMach.labelAddr hp.base l)
  addrBits a := PairAddr.casesOn (motive := fun _ => BitVec 64) a
    (fun a' => a'.toBitVec) (fun _ _ => 0#64) (fun _ _ => 0#64) (fun _ _ => 0#64)
  ofBits bv := .real (Int64.ofBitVec bv)
  addrValid a := PairAddr.casesOn (motive := fun _ => Prop) a
    (fun _ => True) (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
  addrBits_ofBits := @Int64.toBitVec_ofBitVec
  ofBits_addrBits := @pairMach_ofBits_addrBits
  addrValid_ofBits := @pairMach_addrValid_true
  addrValid_labelAddr := @pairMach_addrValid_label
  step := pairStep

/-- Lift a base-machine postcondition to `pairMach` (requiring termination at a `.real` address). -/
@[expose] public def PairPost (P : MachineState → Prop) : PairState → Prop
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

public theorem pairChunks_out_prog (hp : PairHost) {pIdx : Nat} {d : Directive}
    (ho : ((pairChunks hp.origCode).flatMap PairChunk.out)[pIdx]? = some d) :
    hp.base.prog[hp.k0 + pIdx]? = some d := by
  rw [pairChunks_paired] at ho
  have hltp : pIdx < (pairDirs hp.origCode).length := (List.getElem?_eq_some_iff.mp ho).1
  have hin := List.isInfixAt_iff_getElem?.mp hp.hInfix pIdx hltp
  rw [List.getElem?_eq_getElem hltp, Option.some.injEq] at ho
  rw [hin, ho]

public theorem effects_all_mono {eff : Effects} {P Q : MachineState → Prop}
    (h : eff.All P) (hm : ∀ st, P st → Q st) : eff.All Q := by
  induction eff with
  | done a => exact hm a h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () h

public theorem step1_mono {e : Executable} {st : MachineState} {P Q : MachineState → Prop}
    (h : step1 e st P) (hm : ∀ st', P st' → Q st') : step1 e st Q :=
  effects_all_mono h hm

public theorem pairStep_mono {hp : PairHost} {st : PairState} {P Q : PairState → Prop}
    (h : pairStep hp st P) (hm : ∀ st', P st' → Q st') : pairStep hp st Q := by
  letI := hp.base
  rcases st with ⟨d, pc⟩
  cases pc with
  | mid cIdx pIdx =>
    dsimp only [pairStep] at h ⊢
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => rw [hch] at h; exact False.elim h
    | some ch =>
      cases ch with
      | single _ | paired3 _ _ _ _ _ _ | block _ _ _ =>
        rw [hch] at h; exact False.elim h
      | paired _ _ _ _ =>
        rw [hch] at h; dsimp only at h ⊢; exact effects_all_mono h fun ms hms => hm _ hms
  | mid3_1 cIdx pIdx =>
    dsimp only [pairStep] at h ⊢
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => rw [hch] at h; exact False.elim h
    | some ch =>
      cases ch with
      | single _ | paired _ _ _ _ | block _ _ _ =>
        rw [hch] at h; exact False.elim h
      | paired3 _ _ _ _ _ _ =>
        rw [hch] at h; dsimp only at h ⊢; exact effects_all_mono h fun ms hms => hm _ hms
  | mid3_2 cIdx arg =>
    dsimp only [pairStep] at h ⊢
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => rw [hch] at h; exact False.elim h
    | some ch =>
      cases ch with
      | single _ | paired _ _ _ _ =>
        rw [hch] at h; exact False.elim h
      | paired3 _ _ _ _ _ _ =>
        rw [hch] at h; dsimp only at h ⊢; exact effects_all_mono h fun ms hms => hm _ hms
      | block orig out _ =>
        rw [hch] at h; dsimp only at h ⊢
        cases hget : orig[arg]? with
        | none => rw [hget] at h; exact False.elim h
        | some d' =>
          rw [hget] at h; dsimp only at h ⊢; exact effects_all_mono h fun ms hms => hm _ hms
  | real a =>
    dsimp only [pairStep] at h ⊢
    rcases h with harm | ⟨cIdx, ha, hch⟩
    · exact Or.inl (step1_mono harm fun ms hms => hm _ hms)
    · refine Or.inr ⟨cIdx, ha, ?_⟩
      cases hc : (pairChunks hp.origCode)[cIdx]? with
      | none => rw [hc] at hch; exact False.elim hch
      | some ch =>
        cases ch with
        | single _ => rw [hc] at hch; exact False.elim hch
        | paired _ _ _ _ =>
          rw [hc] at hch; dsimp only at hch ⊢; exact effects_all_mono hch fun ms hms => hm _ hms
        | paired3 _ _ _ _ _ _ =>
          rw [hc] at hch; dsimp only at hch ⊢; exact effects_all_mono hch fun ms hms => hm _ hms
        | block orig out _ =>
          rw [hc] at hch; dsimp only at hch ⊢
          cases h0 : orig[0]? with
          | none => rw [h0] at hch; exact False.elim hch
          | some d0 =>
            rw [h0] at hch; dsimp only at hch ⊢; exact effects_all_mono hch fun ms hms => hm _ hms

public theorem eventually_pair_of_arm (hp : PairHost) {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (armMach.step hp.base) P st) :
    Eventually (pairMach.step hp) (PairPost P) ⟨st.data, .real st.pc⟩ := by
  letI := hp.base
  induction h with
  | done st' hp' => exact Eventually.done _ hp'
  | step st' _ hs _ ih =>
    exact step_cps (pairMach.step hp) (PairPost P) ⟨st'.data, .real st'.pc⟩
      (Or.inl (step1_mono hs fun ms hms => ih ms hms))

private theorem pureDir_all_chain {L : Kraken.Labels} {d : Directive} (hd : isPureDir d = true)
    {s : MachineData} {a1 b1 : Int64} {p2 : Std.Rco Int64}
    {k : MachineData → Effects} {Q : MachineState → Prop}
    (h : (letI := L; d.interp s ⟨a1, b1⟩ (fun s₁ => .done ⟨s₁, b1⟩)
      (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => (k ms.data).All Q)) :
    (letI := L; d.interp s p2 k (fun a' s' => .done ⟨s', a'⟩)).All Q :=
  (isPureDir_all_iff hd s ⟨a1, b1⟩ p2
    (fun s₁ => .done ⟨s₁, b1⟩) k
    (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
    (fun ms => (k ms.data).All Q) Q fun _ => Iff.rfl).mp h

private theorem interpList_nil [L : Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    interpList [] s p next jmp = next s := rfl

private theorem interpList_cons [L : Kraken.Labels] (d : Directive) (rest : List Directive)
    (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    interpList (d :: rest) s p next jmp =
      d.interp s p (fun s' => interpList rest s' p next jmp) jmp := rfl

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
  | nil => exact h
  | cons d rest ih =>
    have hdP := hpure d List.mem_cons_self
    have hrestP : ∀ x ∈ rest, isPureDir x = true := fun x hx => hpure x (List.mem_cons_of_mem _ hx)
    have hdk : hp.base.prog[k]? = some d := by simpa using hprog 0 (by simp)
    have hpos : 0 < Host.layout.size k := by
      cases d with
      | label _ | byteArray _ | word _ _ => nomatch hdP
      | instr _ => exact host_instr_size_pos hdk
    have hsplit :
        (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
          (fun s₁ => .done ⟨s₁, Host.addrOf (k + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => ms.pc = Host.addrOf (k + 1) ∧
            (interpList rest ms.data p
              (fun s' => .done ⟨s', Host.addrOf (k + 1 + rest.length)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
      rw [show k + (d :: rest).length = k + 1 + rest.length from by
        rw [List.length_cons, Nat.add_assoc, Nat.add_comm rest.length 1], interpList_cons] at h
      exact (isPureDir_all_iff hdP s p ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        _ _ _ _ _ _ fun s₁ => by simp [Kraken.Effects.All]).mp h
    refine step_cps (armMach.step hp.base) P ⟨s, Host.addrOf k⟩ ?_
    dsimp only [armMach, hostStep]
    rw [Host.step1_iff_interp hdk hpos]
    refine effects_all_mono hsplit fun ms ⟨hpc, hr⟩ => ?_
    rcases ms with ⟨s₁, pc₁⟩; dsimp only at hpc; subst hpc
    exact ih (k + 1) s₁ hrestP
      (fun j hj => by
        rw [Nat.add_right_comm k 1 j]; exact hprog (j + 1) (Nat.add_lt_add_right hj 1)) hr

private theorem simInv_step_mid3_1 {hp : PairHost} {P : MachineState → Prop}
    {d : MachineData} {cIdx pIdx : Nat} {mid_p : PairState → Prop}
    (hs : pairStep hp ⟨d, .mid3_1 cIdx pIdx⟩ mid_p)
    (ih : ∀ st', mid_p st' → SimInv hp P st') :
    SimInv hp P ⟨d, .mid3_1 cIdx pIdx⟩ := by
  letI := hp.base
  dsimp only [pairStep] at hs
  dsimp only [SimInv]
  cases hch : (pairChunks hp.origCode)[cIdx]? with
  | none => rw [hch] at hs; exact False.elim hs
  | some ch =>
    cases ch with
    | single _ | paired _ _ _ _ | block _ _ _ => rw [hch] at hs; exact False.elim hs
    | paired3 _ _ d3 _ _ hpair3 =>
      rw [hch] at hs; dsimp only at hs ⊢
      refine pureDir_all_chain (pairStep3_isPureDir hpair3).2.1
        (effects_all_mono hs fun ms hms => ?_)
      have hm2 := ih ⟨ms.data, .mid3_2 cIdx pIdx⟩ hms
      dsimp only [SimInv] at hm2; rw [hch] at hm2; dsimp only at hm2; exact hm2

private theorem simInv_step_mid3_2 {hp : PairHost} {P : MachineState → Prop}
    {d : MachineData} {cIdx arg : Nat} {mid_p : PairState → Prop}
    (hs : pairStep hp ⟨d, .mid3_2 cIdx arg⟩ mid_p)
    (ih : ∀ st', mid_p st' → SimInv hp P st') :
    SimInv hp P ⟨d, .mid3_2 cIdx arg⟩ := by
  letI := hp.base
  dsimp only [pairStep] at hs
  dsimp only [SimInv]
  cases hch : (pairChunks hp.origCode)[cIdx]? with
  | none => rw [hch] at hs; exact False.elim hs
  | some ch =>
    cases ch with
    | single _ | paired _ _ _ _ => rw [hch] at hs; exact False.elim hs
    | paired3 _ _ _ _ _ _ =>
      rw [hch] at hs; dsimp only at hs ⊢
      exact effects_all_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
    | block orig out hb =>
      rw [hch] at hs; dsimp only at hs ⊢
      let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      cases hget : orig[arg]? with
      | none => rw [hget] at hs; exact False.elim hs
      | some d' =>
        rw [hget] at hs; dsimp only at hs
        have hlt : arg < orig.length := (List.getElem?_eq_some_iff.mp hget).1
        have hdEq : orig[arg] = d' := by
          have := List.getElem?_eq_getElem hlt; rw [hget] at this
          exact Option.some.inj this.symm
        rw [List.drop_eq_getElem_cons hlt, hdEq, interpList_cons]
        have hdP := (pairBlock_isPureDir hb).1 d' (List.mem_of_getElem? hget)
        by_cases hnxt : arg + 1 < orig.length
        · rw [ite_eq_left hnxt] at hs
          refine pureDir_all_chain hdP (effects_all_mono hs fun ms hms => ?_)
          have hnext := ih ⟨ms.data, .mid3_2 cIdx (arg + 1)⟩ hms
          dsimp only [SimInv] at hnext; rw [hch] at hnext; dsimp only at hnext; exact hnext
        · rw [ite_eq_right hnxt] at hs
          rw [List.drop_of_length_le (Nat.le_of_not_lt hnxt)]
          simp only [interpList_nil]
          exact pureDir_all_chain hdP
            (effects_all_mono hs fun ms hms =>
              ih ⟨ms.data, .real (Host.addrOf (hp.k0 + pIdx + out.length))⟩ hms)

private theorem simInv_step_real_paired {hp : PairHost} {P : MachineState → Prop}
    {d : MachineData} {a : Int64} {cIdx : Nat} {d1 d2 dp : Directive}
    {hpair : pairStep? d1 d2 = some dp}
    (hc : (pairChunks hp.origCode)[cIdx]? = some (.paired d1 d2 dp hpair))
    (ha : @Host.addrOf hp.base (hp.k0 + chunkOutPos (pairChunks hp.origCode) cIdx) = a)
    {mid_p : PairState → Prop}
    (hch : letI := hp.base; let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      (d1.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => mid_p ⟨ms.data, .mid cIdx pIdx⟩))
    (ih : ∀ st', mid_p st' → SimInv hp P st') :
    Eventually (armMach.step hp.base) P ⟨d, a⟩ := by
  letI := hp.base
  let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
  have hpur := pairStep_isPureDir hpair
  have hp_at : hp.base.prog[hp.k0 + pIdx]? = some dp :=
    pairChunks_out_prog hp (chunkOutPos_getElem_paired hc)
  obtain ⟨_, _, ip, rfl⟩ := pairStep_isInstr hpair
  have hpos : 0 < Host.layout.size (hp.k0 + pIdx) := host_instr_size_pos hp_at
  have hjoined :
      (d1.interp d ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
        (fun s₁ => d2.interp s₁
          ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
          (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩))
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms) :=
    pureDir_all_chain hpur.1 (effects_all_mono hch fun ms hms => by
      have hmid := ih ⟨ms.data, .mid cIdx pIdx⟩ hms
      dsimp only [SimInv] at hmid; rw [hc] at hmid; dsimp only at hmid; exact hmid)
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

private theorem simInv_step_real_paired3 {hp : PairHost} {P : MachineState → Prop}
    {d : MachineData} {a : Int64} {cIdx : Nat} {d1 d2 d3 dp1 dp2 : Directive}
    {hpair3 : pairStep3? d1 d2 d3 = some (dp1, dp2)}
    (hc : (pairChunks hp.origCode)[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 hpair3))
    (ha : @Host.addrOf hp.base (hp.k0 + chunkOutPos (pairChunks hp.origCode) cIdx) = a)
    {mid_p : PairState → Prop}
    (hch : letI := hp.base; let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      (d1.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + 2)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => mid_p ⟨ms.data, .mid3_1 cIdx pIdx⟩))
    (ih : ∀ st', mid_p st' → SimInv hp P st') :
    Eventually (armMach.step hp.base) P ⟨d, a⟩ := by
  letI := hp.base
  let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
  have hpur := pairStep3_isPureDir hpair3
  obtain ⟨ho1, ho2⟩ := chunkOutPos_getElem_paired3 hc
  have hp_at1 : hp.base.prog[hp.k0 + pIdx]? = some dp1 := pairChunks_out_prog hp ho1
  have hp_at2 : hp.base.prog[hp.k0 + pIdx + 1]? = some dp2 := by
    simpa [Nat.add_assoc] using pairChunks_out_prog hp ho2
  obtain ⟨_, _, _, ⟨ip1, hdp1⟩, ⟨ip2, hdp2⟩⟩ := pairStep3_isInstr hpair3
  have hpos1 : 0 < Host.layout.size (hp.k0 + pIdx) :=
    host_instr_size_pos (hdp1 ▸ hp_at1)
  have hpos2 : 0 < Host.layout.size (hp.k0 + pIdx + 1) :=
    host_instr_size_pos (hdp2 ▸ hp_at2)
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
    pureDir_all_chain hpur.1 (effects_all_mono hch fun ms hms => by
      have hmid := ih ⟨ms.data, .mid3_1 cIdx pIdx⟩ hms
      dsimp only [SimInv] at hmid; rw [hc] at hmid; dsimp only at hmid; exact hmid)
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
          (fun ms => ms.pc = Host.addrOf (hp.k0 + pIdx + 1) ∧
            (dp2.interp ms.data
              ⟨Host.addrOf (hp.k0 + pIdx + 1), Host.addrOf (hp.k0 + pIdx + 2)⟩
              (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + 2)⟩)
              (fun a' s' => .done ⟨s', a'⟩)).All
                (fun ms' => Eventually (armMach.step hp.base) P ms')) := by
    refine (isPureDir_all_iff hpur.2.2.2.1 d
      ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
      ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + 1)⟩
      _ _ _ _ _ _ fun _ => ?_).mp hdp12
    simp only [Kraken.Effects.All, true_and]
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

private theorem simInv_step_real_block {hp : PairHost} {P : MachineState → Prop}
    {d : MachineData} {a : Int64} {cIdx : Nat} {orig out : List Directive}
    {hb : pairBlock? orig = some out}
    (hc : (pairChunks hp.origCode)[cIdx]? = some (.block orig out hb))
    (ha : @Host.addrOf hp.base (hp.k0 + chunkOutPos (pairChunks hp.origCode) cIdx) = a)
    {d0 : Directive} (h0 : orig[0]? = some d0) {mid_p : PairState → Prop}
    (hch : letI := hp.base; let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
      (d0.interp d ⟨a, Host.addrOf (hp.k0 + pIdx + out.length)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => mid_p ⟨ms.data, .mid3_2 cIdx 1⟩))
    (ih : ∀ st', mid_p st' → SimInv hp P st') :
    Eventually (armMach.step hp.base) P ⟨d, a⟩ := by
  letI := hp.base
  let pIdx := chunkOutPos (pairChunks hp.origCode) cIdx
  have hpur := pairBlock_isPureDir hb
  have hlenO : 2 ≤ orig.length := (pairBlock_props hb).1
  have hd0Eq : orig[0] = d0 := by
    have := List.getElem?_eq_getElem (by omega : 0 < orig.length)
    rw [h0] at this; exact Option.some.inj this.symm
  have horigCons : orig = d0 :: orig.drop 1 := by
    simpa [hd0Eq] using List.drop_eq_getElem_cons (l := orig) (i := 0) (by omega)
  have hjoined :
      (interpList orig d
        ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
        (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (armMach.step hp.base) P ms) := by
    rw [horigCons, interpList_cons]
    exact pureDir_all_chain (hpur.1 d0 (List.mem_of_getElem? h0))
      (effects_all_mono hch fun ms hms => by
        have hmid := ih ⟨ms.data, .mid3_2 cIdx 1⟩ hms
        dsimp only [SimInv] at hmid; rw [hc] at hmid; dsimp only at hmid; exact hmid)
  have houtEv := (pairBlock_effects_iff hb d
    ⟨Host.addrOf (hp.k0 + pIdx), Host.addrOf (hp.k0 + pIdx + out.length)⟩
    (fun s' => .done ⟨s', Host.addrOf (hp.k0 + pIdx + out.length)⟩)
    (fun a' s' => .done ⟨s', a'⟩)
    (fun ms => Eventually (armMach.step hp.base) P ms)).mp hjoined
  rw [← ha]
  refine eventually_of_interpList hp out (hp.k0 + pIdx) d _ hpur.2 (fun j hj => ?_) houtEv
  have hchOut := chunkOutPos_getElem_chunk hc (j := j) hj
  rw [PairChunk_out_block] at hchOut
  have hget := List.getElem?_eq_getElem hj
  rw [hget] at hchOut
  simpa [Nat.add_assoc, hget] using pairChunks_out_prog hp hchOut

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
      | none => rw [hch] at hs; exact False.elim hs
      | some ch =>
        cases ch with
        | single _ | paired3 _ _ _ _ _ _ | block _ _ _ => rw [hch] at hs; exact False.elim hs
        | paired _ _ _ _ =>
          rw [hch] at hs; dsimp only at hs ⊢
          exact effects_all_mono hs fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms
    | mid3_1 cIdx pIdx => exact simInv_step_mid3_1 hs ih
    | mid3_2 cIdx arg => exact simInv_step_mid3_2 hs ih
    | real a =>
      dsimp only [SimInv]
      dsimp only [pairMach, pairStep] at hs
      rcases hs with harm | ⟨cIdx, ha, hch⟩
      · exact step_cps (armMach.step hp.base) P ⟨d, a⟩
          (step1_mono harm fun ms hms => ih ⟨ms.data, .real ms.pc⟩ hms)
      · cases hc : (pairChunks hp.origCode)[cIdx]? with
        | none => rw [hc] at hch; exact False.elim hch
        | some ch =>
          cases ch with
          | single _ => rw [hc] at hch; exact False.elim hch
          | paired _ _ _ _ =>
            rw [hc] at hch; dsimp only at hch; exact simInv_step_real_paired hc ha hch ih
          | paired3 _ _ _ _ _ _ =>
            rw [hc] at hch; dsimp only at hch; exact simInv_step_real_paired3 hc ha hch ih
          | block orig _ _ =>
            rw [hc] at hch; dsimp only at hch
            cases h0 : orig[0]? with
            | none => rw [h0] at hch; exact False.elim hch
            | some d0 =>
              rw [h0] at hch; dsimp only at hch; exact simInv_step_real_block hc ha h0 hch ih

public theorem arm_of_eventually_pair (hp : PairHost) {P : MachineState → Prop}
    {s : MachineData} {a : Int64} (h : Eventually (pairMach.step hp) (PairPost P) ⟨s, .real a⟩) :
    Eventually (armMach.step hp.base) P ⟨s, a⟩ :=
  arm_of_eventually_pair_aux hp h


/-! ## 3. Positional Correspondence, Straight-Line `FallsTo` Lifting, and Jump/Label Lifting -/

public def baseIdxOf (hp : PairHost) (i : Nat) : Nat :=
  if i < hp.k0 then i
  else hp.k0 + (mapChunksPos (pairChunks hp.origCode) 0 0 (i - hp.k0)).basePos

private theorem pairChunks_out_len (hp : PairHost) :
    ((pairChunks hp.origCode).flatMap PairChunk.out).length = (pairDirs hp.origCode).length :=
  congrArg List.length (pairChunks_paired hp.origCode)

private theorem pairChunks_orig_len (hp : PairHost) :
    ((pairChunks hp.origCode).flatMap PairChunk.orig).length = hp.origCode.length :=
  congrArg List.length (pairChunks_orig hp.origCode)

private theorem origProg_get_lt {hp : PairHost} {idx : Nat} (hlt : idx < hp.k0) :
    (origProg hp)[idx]? = hp.base.prog[idx]? := by
  have ht : (hp.base.prog.take hp.k0).length = hp.k0 :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hp.hk0)
  rw [origProg, List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt),
    List.getElem?_take_of_lt hlt]

private theorem origProg_get_mid {hp : PairHost} {idx : Nat}
    (hge : hp.k0 ≤ idx) (hoff : idx - hp.k0 < hp.origCode.length) :
    ((pairChunks hp.origCode).flatMap PairChunk.orig)[idx - hp.k0]? = (origProg hp)[idx]? := by
  rw [pairChunks_orig]
  have h := List.isInfixAt_iff_getElem?.mp (origCode_infix_origProg hp) (idx - hp.k0) hoff
  rw [Nat.add_sub_cancel' hge] at h
  rw [List.getElem?_eq_getElem hoff]
  exact h.symm

private theorem origProg_get_gt {hp : PairHost} {idx : Nat}
    (hge : hp.k0 + hp.origCode.length ≤ idx) :
    (origProg hp)[idx]? =
      hp.base.prog[hp.k0 + (pairDirs hp.origCode).length +
        (idx - (hp.k0 + hp.origCode.length))]? := by
  have hlen_t : ((hp.base.prog.take hp.k0) ++ hp.origCode).length =
      hp.k0 + hp.origCode.length := by
    rw [List.length_append,
      List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hp.hk0)]
  rw [origProg, List.getElem?_append_right (by rw [hlen_t]; exact hge), hlen_t, List.getElem?_drop]

private theorem baseIdxOf_gt {hp : PairHost} {idx : Nat}
    (hge : hp.k0 + hp.origCode.length ≤ idx) :
    baseIdxOf hp idx =
      hp.k0 + (pairDirs hp.origCode).length + (idx - (hp.k0 + hp.origCode.length)) := by
  have hnot : ¬(idx < hp.k0) := by omega
  have hm : mapChunksPos (pairChunks hp.origCode) 0 0 (idx - hp.k0) =
      .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length +
        (idx - (hp.k0 + hp.origCode.length))) := by
    rw [show idx - hp.k0 = ((pairChunks hp.origCode).flatMap PairChunk.orig).length +
      (idx - (hp.k0 + hp.origCode.length)) by rw [pairChunks_orig_len]; omega]
    exact mapChunksPos_past _ _
  dsimp only [baseIdxOf]
  rw [ite_eq_right hnot, hm, ChunkPos.basePos, pairChunks_out_len, Nat.add_assoc]

private theorem pairAddrOf_gt {hp : PairHost} {idx : Nat}
    (hge : hp.k0 + hp.origCode.length ≤ idx) :
    pairAddrOf hp idx = .real (@Host.addrOf hp.base (baseIdxOf hp idx)) := by
  have hnot : ¬(idx < hp.k0) := by omega
  have hm : mapChunksPos (pairChunks hp.origCode) 0 0 (idx - hp.k0) =
      .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length +
        (idx - (hp.k0 + hp.origCode.length))) := by
    rw [show idx - hp.k0 = ((pairChunks hp.origCode).flatMap PairChunk.orig).length +
      (idx - (hp.k0 + hp.origCode.length)) by rw [pairChunks_orig_len]; omega]
    exact mapChunksPos_past _ _
  delta pairAddrOf
  rw [ite_eq_right hnot, hm, pairChunks_out_len, baseIdxOf_gt hge, Nat.add_assoc]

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
  have hlen_o := pairChunks_orig_len hp
  have hgetOrigProg : ∀ j < orig.length - step, (origProg hp)[idx + j]? = orig[step + j]? := by
    intro j hj
    have hfj := hflat j hj
    have hgj := List.getElem?_eq_getElem (by omega : step + j < orig.length)
    rw [hgj] at hfj
    have hoff_j : off + j < hp.origCode.length := by
      have := (List.getElem?_eq_some_iff.mp hfj).1; omega
    have hinf := origProg_get_mid (hp := hp) (idx := idx + j) (Nat.le_add_right_of_le hge0)
      (by omega)
    rw [show idx + j - hp.k0 = off + j from by omega, hfj] at hinf
    exact hinf.symm.trans hgj.symm
  rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
  · have h0 := hflat 0 (Nat.sub_pos_of_lt hstep)
    rw [Nat.add_zero, hget_o] at h0
    have := (hpr.2.2.1 d (List.mem_of_getElem? h0.symm)).2
    simp [hmidF] at this
  · by_cases hlt : r < orig.length - step
    · have hr := hgetOrigProg r hlt
      rw [hlastGet] at hr
      have := (hpr.2.2.1 dLast (List.mem_of_getElem? hr.symm)).2
      simp [hlastMid] at this
    · let rem := orig.length - 1 - step
      obtain ⟨d', hd'Get, hd'Nm⟩ := hall rem (by omega)
      have hlastO := hgetOrigProg rem (by omega)
      rw [hd'Get] at hlastO
      have hne : orig ≠ [] := by intro he; rw [he] at hpr; simp at hpr
      have hgl : orig[step + rem]? = some (orig.getLast hne) := by
        rw [show step + rem = orig.length - 1 from by omega, List.getLast_eq_getElem,
          List.getElem?_eq_getElem (by omega)]
      rw [hgl, Option.some.injEq] at hlastO; subst hlastO
      have := hpr.2.2.2.2 hne
      simp [hd'Nm] at this

private theorem not_at_pairMid {hp : PairHost} {idx : Nat} {d : Directive}
    (hge : hp.k0 ≤ idx) (hget : (origProg hp)[idx]? = some d)
    (hmid : isPairMidDir d = false ∨
      ∃ r : Nat,
        (∀ j ≤ r, ∃ d', (origProg hp)[idx + j]? = some d' ∧ isPairMemDir d' = false) ∧
        ∃ dLast, (origProg hp)[idx + r]? = some dLast ∧ isPairMidDir dLast = false)
    {dNext : Directive} (hmid1 : isPairMidDir d = true) (hm2 : isPairMemDir dNext = true)
    (hoff1 : idx - hp.k0 + 1 < hp.origCode.length)
    (hflat : ((pairChunks hp.origCode).flatMap PairChunk.orig)[idx - hp.k0 + 1]? = some dNext) :
    False := by
  rcases hmid with hmidF | ⟨r, hall, dLast, hlastGet, hlastMid⟩
  · simp [hmidF] at hmid1
  · cases r with
    | zero =>
      simp only [Nat.add_zero, hget, Option.some.injEq] at hlastGet; subst hlastGet
      simp [hlastMid] at hmid1
    | succ r' =>
      obtain ⟨dNext', hnextGet, hnextNm⟩ := hall 1 (Nat.le_add_left 1 r')
      have hmidSucc := origProg_get_mid (hp := hp) (idx := idx + 1) (Nat.le_succ_of_le hge)
        (by rw [Nat.sub_add_comm hge]; exact hoff1)
      rw [Nat.sub_add_comm hge, hflat, hnextGet, Option.some.injEq] at hmidSucc
      subst hmidSucc
      simp [hnextNm] at hm2

public theorem origProg_single_step {hp : PairHost} {idx : Nat} {d : Directive}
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
  have hlen_o := pairChunks_orig_len hp
  by_cases hlt0 : idx < hp.k0
  · have hprog : hp.base.prog[idx]? = some d := by rw [← origProg_get_lt hlt0, hget]
    have h0 := mapChunksPos_zero (pairChunks hp.origCode) 0 0
    by_cases hlt1 : idx + 1 < hp.k0
    · have hbi : baseIdxOf hp idx = idx := by delta baseIdxOf; rw [ite_eq_left hlt0]
      have hbi1 : baseIdxOf hp (idx + 1) = idx + 1 := by delta baseIdxOf; rw [ite_eq_left hlt1]
      have hpa : pairAddrOf hp idx = .real (@Host.addrOf hp.base idx) := by
        delta pairAddrOf; rw [ite_eq_left hlt0]
      have hpa1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (idx + 1)) := by
        delta pairAddrOf; rw [ite_eq_left hlt1]
      rw [hbi, hbi1, hpa, hpa1]
      exact ⟨hprog, rfl, rfl, rfl⟩
    · have heq : idx + 1 = hp.k0 := by omega
      have hbi : baseIdxOf hp idx = idx := by delta baseIdxOf; rw [ite_eq_left hlt0]
      have hbi1 : baseIdxOf hp (idx + 1) = hp.k0 := by
        delta baseIdxOf; rw [ite_eq_right hlt1, heq, Nat.sub_self, h0]; rfl
      have hpa : pairAddrOf hp idx = .real (@Host.addrOf hp.base idx) := by
        delta pairAddrOf; rw [ite_eq_left hlt0]
      have hpa1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base hp.k0) := by
        delta pairAddrOf; rw [ite_eq_right hlt1, heq, Nat.sub_self, h0]; rfl
      rw [hbi, hbi1, hpa, hpa1, heq]
      exact ⟨hprog, rfl, rfl, rfl⟩
  · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
    let off := idx - hp.k0
    have hoff_eq : idx - hp.k0 = off := rfl
    by_cases hoff : off < hp.origCode.length
    · have hget_o : ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some d := by
        rw [← hoff_eq, origProg_get_mid hge0 hoff, hget]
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
        have hp3 := pairStep3_props hpair3
        exact False.elim (not_at_pairMid hge0 hget hmid hp3.2.2.2.2.2.2.1 hp3.2.2.2.2.2.2.2
          (by omega) hflat3)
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
            rw [hch] at hspec; dsimp only at hspec; rw [hget_o, Option.some.injEq] at hspec
            rcases hspec with ⟨hd1, _, hnext⟩; subst hd1
            have ⟨hm1_or, hm2⟩ := pairStep_isPairMemDir hpair
            rcases hm1_or with hm1 | hmid1
            · simp [hnm] at hm1
            obtain ⟨hoff1, _, _, _, _, _, _, _, hch', hflat2, _⟩ :=
              mapChunksPos_inPair_spec _ (off + 1) cIdx pIdx hnext
            rw [hch] at hch'; cases hch'
            exact False.elim (not_at_pairMid hge0 hget hmid hmid1 hm2 (by omega) hflat2)
          | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
            rw [hch] at hspec; dsimp only at hspec; rw [hget_o, Option.some.injEq] at hspec
            rcases hspec with ⟨hd1, _, _, hnext⟩; subst hd1
            rcases (pairStep3_props hpair3).2.2.2.2.2.1 with hm1 | ⟨hmid1, hm2⟩
            · simp [hnm] at hm1
            obtain ⟨hoff1, _, _, _, _, _, _, _, _, _, hch', hflat2, _⟩ :=
              mapChunksPos_inPair3_1_spec _ (off + 1) cIdx pIdx hnext
            rw [hch] at hch'; cases hch'
            exact False.elim (not_at_pairMid hge0 hget hmid hmid1 hm2 (by omega) hflat2)
          | block orig out hb =>
            rw [hch] at hspec
            rcases hspec with ⟨hflat, _, _⟩
            have hpr := pairBlock_props hb
            exact False.elim (block_contradicts_nonpair (hb := hb) (step := 0) hoff_eq hge0
              (by omega) (fun j hj => by simpa using hflat j (by omega)) hget_o hmid)
          | single d' =>
            rw [hch] at hspec; dsimp only at hspec
            rcases hspec with ⟨hflat, hout, hnext⟩
            rw [hget_o, Option.some.injEq] at hflat; subst hflat
            have hprog := pairChunks_out_prog hp hout
            have hlt1 : ¬(idx + 1 < hp.k0) := by omega
            have hsub1 : idx + 1 - hp.k0 = off + 1 := by omega
            have hbi : baseIdxOf hp idx = hp.k0 + pIdx := by
              delta baseIdxOf; rw [ite_eq_right hlt0, hoff_eq, hm]; rfl
            have hbi1 : baseIdxOf hp (idx + 1) = hp.k0 + (pIdx + 1) := by
              delta baseIdxOf; rw [ite_eq_right hlt1, hsub1, hnext]; rfl
            have hpa : pairAddrOf hp idx = .real (@Host.addrOf hp.base (hp.k0 + pIdx)) := by
              delta pairAddrOf; rw [ite_eq_right hlt0, hoff_eq, hm]
            have hpa1 : pairAddrOf hp (idx + 1) =
                .real (@Host.addrOf hp.base (hp.k0 + (pIdx + 1))) := by
              delta pairAddrOf; rw [ite_eq_right hlt1, hsub1, hnext]
            rw [hbi, hbi1, hpa, hpa1, Nat.add_assoc]
            exact ⟨hprog, rfl, rfl, rfl⟩
    · have hge_o : hp.k0 + hp.origCode.length ≤ idx := by omega
      have hget_gt := origProg_get_gt hge_o
      rw [hget] at hget_gt
      have hge1 : hp.k0 + hp.origCode.length ≤ idx + 1 := Nat.le_succ_of_le hge_o
      have hb0 := baseIdxOf_gt hge_o
      have hb1 := baseIdxOf_gt hge1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hb0]; exact hget_gt.symm
      · rw [hb0, hb1]; omega
      · exact pairAddrOf_gt hge_o
      · exact pairAddrOf_gt hge1

private theorem pureDir_all_lift {L1 L2 : Kraken.Labels} {d : Directive} (hd : isPureDir d = true)
    {sd : MachineData} {a0 a1 b0 b1 : Int64}
    {post : PairState → Prop} {idx : Nat} {hp : PairHost} {mkPc : Int64 → PairAddr}
    (hpc : pairAddrOf hp (idx + 1) = mkPc b1)
    (hrun : (letI := L1; d.interp sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩)).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    (letI := L2; d.interp sd ⟨b0, b1⟩
      (fun s' => .done ⟨s', b1⟩) (fun a' s' => .done ⟨s', a'⟩)).All
        (fun ms => post ⟨ms.data, mkPc ms.pc⟩) :=
  (isPureDir_all_iff_labels L1 L2 hd sd ⟨a0, a1⟩ ⟨b0, b1⟩
    (fun s' => .done ⟨s', a1⟩) (fun s' => .done ⟨s', b1⟩)
    (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
    (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)
    (fun ms => post ⟨ms.data, mkPc ms.pc⟩)
    fun s' => by simp [hpc, Kraken.Effects.All]).mp hrun

private theorem pureDir_real_step {L : Kraken.Labels} {hp : PairHost} {idx j : Nat} {ins : Instr}
    (hpure : isPureDir (.instr ins) = true)
    (hprog : hp.base.prog[j]? = some (.instr ins))
    {a0 a1 : Int64} {sd : MachineData} {post : PairState → Prop}
    (ha1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (j + 1)))
    (hrun : (letI := L; (Directive.interp (.instr ins) sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩))).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    armMach.step hp.base ⟨sd, @Host.addrOf hp.base j⟩
      (fun ms => post ⟨ms.data, .real ms.pc⟩) := by
  letI := hp.base
  have hpos : 0 < Host.layout.size j := host_instr_size_pos hprog
  dsimp only [armMach, hostStep]
  rw [Host.step1_iff_interp hprog hpos]
  exact pureDir_all_lift hpure ha1 hrun

private theorem pairAddrOf_at_ge_succ (hp : PairHost) {idx : Nat}
    (hge0 : hp.k0 ≤ idx) :
    pairAddrOf hp (idx + 1) =
      letI := hp.base
      match mapChunksPos (pairChunks hp.origCode) 0 0 (idx - hp.k0 + 1) with
      | .atBase pIdx => .real (Host.addrOf (hp.k0 + pIdx))
      | .inPair cIdx pIdx => .mid cIdx pIdx
      | .inPair3_1 cIdx pIdx => .mid3_1 cIdx pIdx
      | .inPair3_2 cIdx pIdx => .mid3_2 cIdx pIdx
      | .inBlk cIdx _ step => .mid3_2 cIdx step := by
  have hnot1 : ¬(idx + 1 < hp.k0) := by omega
  delta pairAddrOf
  rw [ite_eq_right hnot1, Nat.sub_add_comm hge0]
  cases mapChunksPos (pairChunks hp.origCode) 0 0 (idx - hp.k0 + 1) <;> rfl

private theorem origProg_pure_step_mid {hp : PairHost} {idx : Nat} {ins : Instr}
    (hget : (origProg hp)[idx]? = some (.instr ins))
    (hpure : isPureDir (.instr ins) = true)
    (hge0 : hp.k0 ≤ idx) (hoff : idx - hp.k0 < hp.origCode.length)
    (L : Kraken.Labels) (a0 a1 : Int64) (sd : MachineData) (post : PairState → Prop)
    (hrun : (letI := L; (Directive.interp (.instr ins) sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩))).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    pairMach.step hp ⟨sd, pairAddrOf hp idx⟩ post := by
  letI := hp.base
  let off := idx - hp.k0
  have hoff_eq : idx - hp.k0 = off := rfl
  have hnot0 : ¬(idx < hp.k0) := Nat.not_lt.mpr hge0
  have hget_o : ((pairChunks hp.origCode).flatMap PairChunk.orig)[off]? = some (.instr ins) := by
    rw [← hoff_eq, origProg_get_mid hge0 hoff, hget]
  have hlen_o := pairChunks_orig_len hp
  cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 off with
  | inPair cIdx pIdx =>
    obtain ⟨_, _, _, _, d1, d2, dp, hpair, hch, hflat, _, hnext⟩ :=
      mapChunksPos_inPair_spec _ off cIdx pIdx hm
    rw [hget_o, Option.some.injEq] at hflat; subst hflat
    have ha1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (hp.k0 + pIdx + 1)) := by
      rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]; dsimp only; rw [Nat.add_assoc]
    delta pairMach pairStep hostStep pairAddrOf
    rw [ite_eq_right hnot0, hoff_eq, hm]; dsimp only
    rw [hch]; dsimp only
    exact pureDir_all_lift hpure ha1 hrun
  | inPair3_1 cIdx pIdx =>
    obtain ⟨_, _, _, _, d1, d2, d3, dp1, dp2, hpair3, hch, hflat, _, hnext⟩ :=
      mapChunksPos_inPair3_1_spec _ off cIdx pIdx hm
    rw [hget_o, Option.some.injEq] at hflat; subst hflat
    have ha1 : pairAddrOf hp (idx + 1) = .mid3_2 cIdx pIdx := by
      rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]
    delta pairMach pairStep hostStep pairAddrOf
    rw [ite_eq_right hnot0, hoff_eq, hm]; dsimp only
    rw [hch]; dsimp only
    exact pureDir_all_lift (mkPc := fun _ => .mid3_2 cIdx pIdx) hpure ha1 hrun
  | inPair3_2 cIdx pIdx =>
    obtain ⟨_, _, _, _, d1, d2, d3, dp1, dp2, hpair3, hch, hflat, hnext⟩ :=
      mapChunksPos_inPair3_2_spec _ off cIdx pIdx hm
    rw [hget_o, Option.some.injEq] at hflat; subst hflat
    have ha1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (hp.k0 + pIdx + 2)) := by
      rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]; dsimp only; rw [Nat.add_assoc]
    delta pairMach pairStep hostStep pairAddrOf
    rw [ite_eq_right hnot0, hoff_eq, hm]; dsimp only
    rw [hch]; dsimp only
    exact pureDir_all_lift hpure ha1 hrun
  | inBlk cIdx pIdx step =>
    obtain ⟨_, _, _, hpEq, orig, out, hb, hch, _, hstepLt, hflat, hnext⟩ :=
      mapChunksPos_inBlk_spec _ off cIdx pIdx step hm
    have hget0 := hflat 0 (by omega)
    simp only [Nat.add_zero] at hget0
    rw [hget_o] at hget0
    have ha1 : pairAddrOf hp (idx + 1) =
        (if step + 1 < orig.length then PairAddr.mid3_2 cIdx (step + 1)
         else PairAddr.real (Host.addrOf (hp.k0 + pIdx + out.length))) := by
      rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]
      by_cases hlt : step + 1 < orig.length
      · simp [hlt]
      · simp [hlt, Nat.add_assoc]
    delta pairMach pairStep hostStep pairAddrOf
    rw [ite_eq_right hnot0, hoff_eq, hm]; dsimp only
    rw [hch]; dsimp only; rw [← hpEq, hget0.symm]; dsimp only
    exact pureDir_all_lift
      (mkPc := fun _ => if step + 1 < orig.length then .mid3_2 cIdx (step + 1)
        else .real (Host.addrOf (hp.k0 + pIdx + out.length)))
      (b0 := Host.addrOf (hp.k0 + pIdx)) hpure ha1 hrun
  | atBase pIdx =>
    obtain ⟨_, cIdx, _, hpEq, hspec⟩ := mapChunksPos_atBase_spec _ off pIdx (by omega) hm
    cases hch : (pairChunks hp.origCode)[cIdx]? with
    | none => simp [hch] at hspec
    | some ch =>
      cases ch with
      | single d' =>
        rw [hch] at hspec; dsimp only at hspec
        rcases hspec with ⟨hflat, hout, hnext⟩
        rw [hget_o, Option.some.injEq] at hflat; subst hflat
        have ha1 : pairAddrOf hp (idx + 1) = .real (@Host.addrOf hp.base (hp.k0 + pIdx + 1)) := by
          rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]; dsimp only; rw [Nat.add_assoc]
        delta pairMach pairStep pairAddrOf
        rw [ite_eq_right hnot0, hoff_eq, hm]
        exact Or.inl (pureDir_real_step hpure (pairChunks_out_prog hp hout) ha1 hrun)
      | paired d1 d2 dp hpair =>
        rw [hch] at hspec; dsimp only at hspec
        rcases hspec with ⟨hflat, _, hnext⟩
        rw [hget_o, Option.some.injEq] at hflat; subst hflat
        have ha1 : pairAddrOf hp (idx + 1) = .mid cIdx pIdx := by
          rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]
        delta pairMach pairStep hostStep pairAddrOf
        rw [ite_eq_right hnot0, hoff_eq, hm]
        refine Or.inr ⟨cIdx, by rw [← hpEq], ?_⟩
        rw [hch]; dsimp only; rw [← hpEq]
        exact pureDir_all_lift (mkPc := fun _ => .mid cIdx pIdx) hpure ha1 hrun
      | paired3 d1 d2 d3 dp1 dp2 hpair3 =>
        rw [hch] at hspec; dsimp only at hspec
        rcases hspec with ⟨hflat, _, _, hnext⟩
        rw [hget_o, Option.some.injEq] at hflat; subst hflat
        have ha1 : pairAddrOf hp (idx + 1) = .mid3_1 cIdx pIdx := by
          rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]
        delta pairMach pairStep hostStep pairAddrOf
        rw [ite_eq_right hnot0, hoff_eq, hm]
        refine Or.inr ⟨cIdx, by rw [← hpEq], ?_⟩
        rw [hch]; dsimp only; rw [← hpEq]
        exact pureDir_all_lift (mkPc := fun _ => .mid3_1 cIdx pIdx) hpure ha1 hrun
      | block orig out hb =>
        rw [hch] at hspec; dsimp only at hspec
        rcases hspec with ⟨hflat, _, hnext⟩
        have hpr := pairBlock_props hb
        have hget0 := hflat 0 (by omega)
        simp only [Nat.add_zero] at hget0
        rw [hget_o] at hget0
        have ha1 : pairAddrOf hp (idx + 1) = .mid3_2 cIdx 1 := by
          rw [pairAddrOf_at_ge_succ hp hge0, hoff_eq, hnext]
        delta pairMach pairStep hostStep pairAddrOf
        rw [ite_eq_right hnot0, hoff_eq, hm]
        refine Or.inr ⟨cIdx, by rw [← hpEq], ?_⟩
        rw [hch]; dsimp only; rw [← hpEq, hget0.symm]; dsimp only
        exact pureDir_all_lift (mkPc := fun _ => .mid3_2 cIdx 1) hpure ha1 hrun

public theorem origProg_pure_step {hp : PairHost} {idx : Nat} {d : Directive}
    (hget : (origProg hp)[idx]? = some d) (hpure : isPureDir d = true)
    (L : Kraken.Labels) (a0 a1 : Int64) (sd : MachineData) (post : PairState → Prop)
    (hrun : (letI := L; d.interp sd ⟨a0, a1⟩
      (fun s' => .done ⟨s', a1⟩) (fun a' s' => .done ⟨s', a'⟩)).All
        (fun ms => post ⟨ms.data, pairAddrOf hp (idx + 1)⟩)) :
    pairMach.step hp ⟨sd, pairAddrOf hp idx⟩ post := by
  cases hd : d with
  | label _ | byteArray _ | word _ _ => rw [hd] at hpure; nomatch hpure
  | instr ins =>
    rw [hd] at hget hrun
    letI := hp.base
    have hpure' : isPureDir (.instr ins) = true := hd ▸ hpure
    by_cases hlt0 : idx < hp.k0
    · have hprog : hp.base.prog[idx]? = some (.instr ins) := by rw [← origProg_get_lt hlt0, hget]
      have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (idx + 1)) := by
        delta pairAddrOf
        by_cases hlt1 : idx + 1 < hp.k0
        · rw [ite_eq_left hlt1]
        · have heq : idx + 1 = hp.k0 := by omega
          rw [ite_eq_right hlt1, heq, Nat.sub_self, mapChunksPos_zero]; rfl
      delta pairMach pairStep pairAddrOf
      rw [ite_eq_left hlt0]
      exact Or.inl (pureDir_real_step hpure' hprog ha1 hrun)
    · have hge0 : hp.k0 ≤ idx := Nat.le_of_not_lt hlt0
      by_cases hoff : idx - hp.k0 < hp.origCode.length
      · exact origProg_pure_step_mid hget hpure' hge0 hoff L a0 a1 sd post hrun
      · have hge_o : hp.k0 + hp.origCode.length ≤ idx := by omega
        let j := baseIdxOf hp idx
        have hprog : hp.base.prog[j]? = some (.instr ins) := by
          dsimp only [j]; rw [baseIdxOf_gt hge_o, ← origProg_get_gt hge_o, hget]
        have ha1 : pairAddrOf hp (idx + 1) = .real (Host.addrOf (j + 1)) := by
          rw [pairAddrOf_gt (Nat.le_succ_of_le hge_o),
            show baseIdxOf hp (idx + 1) = j + 1 from by
              dsimp only [j]
              rw [baseIdxOf_gt hge_o, baseIdxOf_gt (Nat.le_succ_of_le hge_o)]; omega]
        delta pairMach pairStep pairAddrOf
        rw [ite_eq_right hlt0]
        have hm0 : mapChunksPos (pairChunks hp.origCode) 0 0 (idx - hp.k0) =
            .atBase (((pairChunks hp.origCode).flatMap PairChunk.out).length +
              (idx - (hp.k0 + hp.origCode.length))) := by
          rw [show idx - hp.k0 = ((pairChunks hp.origCode).flatMap PairChunk.orig).length +
            (idx - (hp.k0 + hp.origCode.length)) by rw [pairChunks_orig_len]; omega]
          exact mapChunksPos_past _ _
        rw [hm0]; dsimp only
        rw [show hp.k0 + (((pairChunks hp.origCode).flatMap PairChunk.out).length +
            (idx - (hp.k0 + hp.origCode.length))) = j from by
          dsimp only [j]; rw [baseIdxOf_gt hge_o, pairChunks_out_len, Nat.add_assoc]]
        exact Or.inl (pureDir_real_step hpure' hprog ha1 hrun)

public theorem lift_local_fallsTo {hp : PairHost} {k : Nat} {c : List Directive}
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
      exact origProg_pure_step hget_orig hd_pure (inferInstance : Kraken.Labels)
        (Host.addrOf i) (Host.addrOf (i + 1)) st'.data _ hcont

public theorem nonpair_infix_map {hp : PairHost} {k : Nat} {c : List Directive}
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
      obtain ⟨hb', _, _⟩ := ih (Nat.le_of_lt hm)
      have hm' : m' < c.length := hm
      have hget_m : (origProg hp)[k + m']? = some c[m'] := by
        simpa [List.getElem?_eq_getElem hm'] using List.isInfixAt_iff_getElem?.mp hc m' hm'
      have hnmm := hnm c[m'] (List.getElem_mem hm')
      obtain ⟨_, hstep, _, ha1⟩ := origProg_single_step hget_m hnmm (hmidAt m' hm')
      have hb1 : baseIdxOf hp (k + (m' + 1)) = baseIdxOf hp k + (m' + 1) := by
        rw [← Nat.add_assoc, hstep, hb', Nat.add_assoc]
      have ha1' : pairAddrOf hp (k + (m' + 1)) =
          .real (@Host.addrOf hp.base (baseIdxOf hp k + (m' + 1))) := by
        rw [← Nat.add_assoc, ha1, hstep, hb', Nat.add_assoc]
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
    have h0 := eq_zero_of_lt_one hlt
    subst h0; rfl
  | paired _ _ _ _ =>
    rcases eq_zero_or_one_of_lt_two hlt with rfl | rfl <;> rfl
  | paired3 _ _ _ _ _ _ =>
    rcases eq_zero_one_two_of_lt_three hlt with rfl | rfl | rfl <;> rfl
  | block orig _ _ =>
    delta PairChunk.orig at hlt
    by_cases h0 : off = 0
    · subst h0; rw [mapChunksPos_block, ite_eq_left rfl]; rfl
    · rw [mapChunksPos_block, ite_eq_right h0, ite_eq_left hlt]; rfl

private theorem mapChunksPos_ge (cs : List PairChunk) (cIdx pIdx off : Nat) :
    pIdx ≤ (mapChunksPos cs cIdx pIdx off).basePos := by
  induction cs generalizing cIdx pIdx off with
  | nil => rw [mapChunksPos_nil]; exact Nat.le_add_right _ _
  | cons c rest ih =>
    by_cases hlt : off < c.orig.length
    · rw [mapChunksPos_basePos_lt c rest cIdx pIdx off hlt]; exact Nat.le_refl _
    · rw [mapChunksPos_cons_ge c rest cIdx pIdx off (Nat.le_of_not_lt hlt), basePos_shift]
      exact Nat.le_trans (Nat.le_add_right pIdx _) (Nat.le_add_left _ _)

private theorem mapChunksPos_mono (cs : List PairChunk) {cIdx pIdx off1 off2 : Nat}
    (hle : off1 ≤ off2) :
    (mapChunksPos cs cIdx pIdx off1).basePos ≤ (mapChunksPos cs cIdx pIdx off2).basePos := by
  induction cs generalizing cIdx pIdx off1 off2 with
  | nil => rw [mapChunksPos_nil, mapChunksPos_nil]; exact Nat.add_le_add_left hle _
  | cons c rest ih =>
    by_cases h1 : off1 < c.orig.length
    · rw [mapChunksPos_basePos_lt c rest cIdx pIdx off1 h1]
      exact mapChunksPos_ge (c :: rest) cIdx pIdx off2
    · have hge1 : c.orig.length ≤ off1 := Nat.le_of_not_lt h1
      have hge2 : c.orig.length ≤ off2 := Nat.le_trans hge1 hle
      rw [mapChunksPos_cons_ge c rest cIdx pIdx off1 hge1,
        mapChunksPos_cons_ge c rest cIdx pIdx off2 hge2, basePos_shift, basePos_shift]
      exact Nat.add_le_add_right
        (ih (cIdx := 0) (pIdx := 0) (Nat.sub_le_sub_right hle c.orig.length)) _

private theorem baseIdxOf_lt_origCode_bound (hp : PairHost) {k : Nat}
    (hk : k < hp.k0 + hp.origCode.length) :
    baseIdxOf hp k < hp.k0 + (pairDirs hp.origCode).length := by
  by_cases hlt0 : k < hp.k0
  · simp [baseIdxOf, hlt0]
    exact Nat.lt_of_lt_of_le hlt0 (Nat.le_add_right _ _)
  · have hoff : k - hp.k0 < ((pairChunks hp.origCode).flatMap PairChunk.orig).length := by
      rw [pairChunks_orig]; omega
    have hlen_p := pairChunks_out_len hp
    dsimp only [baseIdxOf]
    rw [ite_eq_right hlt0]
    cases hm : mapChunksPos (pairChunks hp.origCode) 0 0 (k - hp.k0) with
    | atBase pIdx =>
      obtain ⟨hlt, _⟩ := mapChunksPos_atBase_spec _ _ _ hoff hm
      dsimp only [ChunkPos.basePos]; omega
    | inPair cIdx pIdx =>
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair_spec _ _ _ _ hm
      dsimp only [ChunkPos.basePos]; omega
    | inPair3_1 cIdx pIdx =>
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair3_1_spec _ _ _ _ hm
      dsimp only [ChunkPos.basePos]; omega
    | inPair3_2 cIdx pIdx =>
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inPair3_2_spec _ _ _ _ hm
      dsimp only [ChunkPos.basePos]; omega
    | inBlk cIdx pIdx step =>
      obtain ⟨_, _, hlt, _⟩ := mapChunksPos_inBlk_spec _ _ _ _ _ hm
      dsimp only [ChunkPos.basePos]; omega

public theorem origProg_labelAddr_eq {hp : PairHost} {k : Nat} {l : Sym}
    (hk : (origProg hp)[k]? = some (.label l))
    (hf : ∀ j < k, (origProg hp)[j]? ≠ some (.label l)) :
    pairMach.labelAddr hp l = pairMach.addrOf hp k := by
  obtain ⟨hbase, _, ha, _⟩ := origProg_single_step hk rfl (Or.inl rfl)
  have hf_base : ∀ j' < baseIdxOf hp k, hp.base.prog[j']? ≠ some (.label l) := by
    intro j' hj' heq
    have hlen_p := pairChunks_out_len hp
    by_cases hj0 : j' < hp.k0
    · have hklt : j' < k := by
        by_cases hlt0 : k < hp.k0
        · simp [baseIdxOf, hlt0] at hj'; exact hj'
        · omega
      exact hf j' hklt (by rw [origProg_get_lt hj0]; exact heq)
    · by_cases hjp : j' < hp.k0 + (pairDirs hp.origCode).length
      · have hnotk0 : ¬(k < hp.k0) := fun h => by simp [baseIdxOf, h] at hj'; omega
        let pIdx := j' - hp.k0
        have hp_lt : pIdx < (pairDirs hp.origCode).length := by omega
        have hget_p :
            ((pairChunks hp.origCode).flatMap PairChunk.out)[pIdx]? = some (.label l) := by
          rw [pairChunks_paired]
          have := List.isInfixAt_iff_getElem?.mp hp.hInfix pIdx hp_lt
          rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hj0), heq] at this
          simpa [List.getElem?_eq_getElem hp_lt] using this.symm
        obtain ⟨off, hoff_lt, hmap_off, hoff_get⟩ := mapChunksPos_label_preimage _ hget_p
        have hlen_o := pairChunks_orig_len hp
        have hoff_lt_o : off < hp.origCode.length := by omega
        have hmono : ¬(k - hp.k0 ≤ off) := by
          intro hle_ko
          have hm := mapChunksPos_mono (pairChunks hp.origCode) (cIdx := 0) (pIdx := 0) hle_ko
          rw [hmap_off, ChunkPos.basePos] at hm
          dsimp only [baseIdxOf] at hj'; rw [ite_eq_right hnotk0] at hj'
          omega
        have ho : (origProg hp)[hp.k0 + off]? = some (.label l) := by
          have := origProg_get_mid (hp := hp) (idx := hp.k0 + off) (Nat.le_add_right _ _)
            (by rw [Nat.add_sub_cancel_left]; exact hoff_lt_o)
          rw [Nat.add_sub_cancel_left, hoff_get] at this
          exact this.symm
        exact hf (hp.k0 + off) (by omega) ho
      · have hkge : hp.k0 + hp.origCode.length ≤ k := Nat.le_of_not_lt fun hlt => by
          have hlt_b := baseIdxOf_lt_origCode_bound hp hlt; omega
        have hbm := baseIdxOf_gt hkge
        let m' := j' - (hp.k0 + (pairDirs hp.origCode).length)
        have hidx' : hp.k0 + hp.origCode.length + m' < k := by omega
        have ho : (origProg hp)[hp.k0 + hp.origCode.length + m']? = some (.label l) := by
          rw [origProg_get_gt (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            Nat.add_sub_cancel' (Nat.le_of_not_lt hjp), heq]
        exact hf _ hidx' ho
  dsimp only [pairMach, pairStep, armMach, hostLabel]
  letI := hp.base
  rw [Host.label!_eq_addrOf hbase hf_base, ha]

public theorem origProg_label_spec {hp : PairHost} {k : Nat} {l : Sym}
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

@[expose] public def pairFramePreds : FramePreds pairMach where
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
