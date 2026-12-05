/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.KInductionCore

/-!
# Pure `k`-Step BMC Unroller for AIGER 1.9 Safety (`Cec.Seq.AigerBmc`)

Deterministic `CEC2` unrolling `bmcProb g i k` of property `i` of an `Aiger19` model for cycles
`0 .. k`, reproduced byte-for-byte by the C0 `aig_bmc` unroller:
- Primary inputs: frame `t` input `v` ↦ node `1 + t·I + v`; latch `j` with `undef` reset ↦ node
  `1 + (k+1)·I + j` (`n_pi = (k+1)·I + L`). Constant resets ↦ literal `0/1`.
- Frame `t` block (`blk = A + C + 1` gates starting at node `base t = n_pi + 1 + t·blk`): `A`
  ANDs remapped through the frame latch map, `C` guard ANDs `g := g ∧ c_j^t` (`g_{-1} = 1`),
  then the bad gate `o_t := g_t ∧ bad_i^t`.
- Outputs: pairs `(o_t, 0)` for `t = 0 .. k`.

Main results: `bmcProb_frame_eval`, `bmcProb_equiv_iff` (`MiterEquiv ↔ SafeUpTo`),
`bmcProb_nonequiv`, `parseCecProb_bmcEnc`, and the bridge `safeUpTo_iff_kIndBase` to the
existing `k`-induction base condition `KIndBase` via the monitor circuit `Aiger19.monitor`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. Deterministic Unrolling -/

namespace Bmc

/-- Number of `CEC2` primary inputs: `(k+1)·I` frame inputs plus one per latch. -/
def nPi (g : Aiger19) (k : Nat) : Nat := (k + 1) * g.base.I + g.base.L

/-- Gates per frame: `A` ANDs, `C` guards, one bad gate. -/
def blk (g : Aiger19) : Nat := g.base.A + g.cons.size + 1

/-- Node of frame-`t` input `0`. -/
def pib (g : Aiger19) (t : Nat) : Nat := 1 + t * g.base.I

/-- Node of frame-`t` AND gate `0`. -/
def base (g : Aiger19) (k t : Nat) : Nat := nPi g k + 1 + t * blk g

/-- Frame-`t` literal of source literal `l` (`lm` = latch literals of frame `t`). -/
def remap (I L : Nat) (lm : Array UInt32) (pib base : Nat) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  let c := l &&& 1
  if v = 0 then c
  else if v ≤ I then UInt32.ofNat (2 * (pib + v - 1)) ^^^ c
  else if v ≤ I + L then lm.getD (v - I - 1) 0 ^^^ c
  else UInt32.ofNat (2 * (base + v - I - L - 1)) ^^^ c

/-- Frame-`t` remap for model `g`. -/
def remapAt (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) (l : UInt32) : UInt32 :=
  remap g.base.I g.base.L lm (pib g t) (base g k t) l

/-- Frame-`0` latch literal for a latch reset class. -/
def lmap0Lit (pi0 j : Nat) : LatchReset → UInt32
  | .zero => 0
  | .one => 1
  | .undef => UInt32.ofNat (2 * (pi0 + j))

/-- Generic frame-`0` latch map over reset classes `lrst` with first fresh input node `pi0`. -/
def lmap0Of (pi0 : Nat) (lrst : Array LatchReset) : Array UInt32 :=
  Array.ofFn (n := lrst.size) fun j => lmap0Lit pi0 j.val lrst[j]

/-- Generic remapped AND gates `(rm a, rm b)`. -/
def andGates (rm : UInt32 → UInt32) (ands : Array (UInt32 × UInt32)) : List (UInt32 × UInt32) :=
  ands.toList.map fun (a, b) => (rm a, rm b)

/-- Generic guard chain: gate `j` (node `base + A + j`) is `(g_{j-1}, rm cons[j])`,
`g_{-1} = gin`. -/
def guardGates (A base : Nat) (gin : UInt32) (rm : UInt32 → UInt32) (cons : Array UInt32) :
    List (UInt32 × UInt32) :=
  (List.range cons.size).map fun j =>
    (if j = 0 then gin else UInt32.ofNat (2 * (base + A + j - 1)), rm (cons.getD j 0))

/-- Generic guard literal after `C` guard gates starting at node `base + A`. -/
def guardEnd (A base : Nat) (gin : UInt32) (C : Nat) : UInt32 :=
  if C = 0 then gin else UInt32.ofNat (2 * (base + A + C - 1))

/-- Frame-`0` latch map: `0`, `1`, or fresh input node `1 + (k+1)·I + j`. -/
def lmap0 (g : Aiger19) (k : Nat) : Array UInt32 :=
  lmap0Of (1 + (k + 1) * g.base.I) g.base.latchReset

/-- Next-frame latch map `lnxt.map (remapAt t)`. -/
def lmapNext (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) : Array UInt32 :=
  g.base.latchNext.map (remapAt g k lm t)

/-- Latch map of frame `t`. -/
def lmapAt (g : Aiger19) (k : Nat) : Nat → Array UInt32
  | 0 => lmap0 g k
  | t + 1 => lmapNext g k (lmapAt g k t) t

/-- Guard literal after the `C` guard gates of frame `t`, given incoming guard `gin`. -/
def guardOut (g : Aiger19) (k t : Nat) (gin : UInt32) : UInt32 :=
  guardEnd g.base.A (base g k t) gin g.cons.size

/-- Incoming guard literal of frame `t` (`1` at frame `0`). -/
def guardIn (g : Aiger19) (k : Nat) : Nat → UInt32
  | 0 => 1
  | t + 1 => guardOut g k t (guardIn g k t)

/-- The `A` remapped AND gates of frame `t`. -/
def frameAnds (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) :
    List (UInt32 × UInt32) :=
  andGates (remapAt g k lm t) g.base.ands

/-- The `C` guard gates of frame `t`. -/
def frameGuards (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) (gin : UInt32) :
    List (UInt32 × UInt32) :=
  guardGates g.base.A (base g k t) gin (remapAt g k lm t) g.cons

/-- The bad gate `o_t = g_t ∧ bad_i^t` of frame `t`. -/
def frameBad (g : Aiger19) (i k : Nat) (lm : Array UInt32) (t : Nat) (gin : UInt32) :
    UInt32 × UInt32 :=
  (guardOut g k t gin, remapAt g k lm t (g.badLits.getD i 0))

/-- All `blk` gates of frame `t`. -/
def frameGates (g : Aiger19) (i k t : Nat) : List (UInt32 × UInt32) :=
  frameAnds g k (lmapAt g k t) t ++ frameGuards g k (lmapAt g k t) t (guardIn g k t) ++
    [frameBad g i k (lmapAt g k t) t (guardIn g k t)]

/-- Output literal `o_t` of frame `t`. -/
def outLit (g : Aiger19) (k t : Nat) : UInt32 :=
  UInt32.ofNat (2 * (base g k t + blk g - 1))

/-- All gates of frames `0 .. k`. -/
def gates (g : Aiger19) (i k : Nat) : List (UInt32 × UInt32) :=
  (List.range (k + 1)).flatMap (frameGates g i k)

/-- Output pairs `(o_t, 0)` for `t = 0 .. k`. -/
def outs (g : Aiger19) (k : Nat) : List (UInt32 × UInt32) :=
  (List.range (k + 1)).map fun t => (outLit g k t, 0)

/-- Input trace decoded from a `CEC2` assignment `ρ` (frame `t` input `v` = node `pib t + v`). -/
def trOf (g : Aiger19) (ρ : Nat → Bool) (t : Nat) : Bits g.base.I :=
  fun v => ρ (pib g t + v.val)

/-- Initial state decoded from `ρ`: constant resets, `undef` latch `j` = node
`1 + (k+1)·I + j`. -/
def initOf (g : Aiger19) (k : Nat) (ρ : Nat → Bool) : Bits g.base.L :=
  fun j => match g.base.latchReset.getD j.val .undef with
    | .zero => false
    | .one => true
    | .undef => ρ (1 + (k + 1) * g.base.I + j.val)

/-- Size/index guard of `bmcProb` (mirrors the C0 `bmc_setup` checks). -/
def ok (g : Aiger19) (i k : Nat) : Bool :=
  decide (i < g.badLits.size) && decide (k + 1 ≤ cecMaxOut) &&
    decide (nPi g k + 1 + (k + 1) * blk g < cecMaxNodes)

end Bmc

/-- Deterministic `k`-step BMC unrolling of property `i` as a `CEC2` miter (`none` if
`i ≥ |badLits|` or the node/output caps are exceeded). -/
def bmcProb (g : Aiger19) (i k : Nat) : Option CecProb :=
  if Bmc.ok g i k then
    some { orig := { A := Bmc.nPi g k, nodes := (Bmc.gates g i k).toArray },
           outs := Bmc.outs g k }
  else
    none

/-- Canonical `CEC2` bytes of `bmcProb g i k`. -/
def bmcEnc (g : Aiger19) (i k : Nat) : Option (List UInt8) :=
  (bmcProb g i k).map encodeCecProbOf

/-! ## 2. Monitor Circuit for the `KIndBase` Bridge -/

namespace Aiger19

/-- Conjunction of all constraint literals under `(inp, s)`. -/
def consOk (g : Aiger19) (inp : Bits g.base.I) (s : Bits g.base.L) : Bool :=
  g.cons.toList.all fun c => g.base.evalLit inp s c

/-- Safety monitor of property `i`: base latches plus one `ok` latch (index `L`, reset `1`,
`ok' = ok ∧ ⋀c`); single output `ok ∧ ⋀c ∧ bad_i`. -/
def monitor (g : Aiger19) (i : Nat) : SeqCircuit where
  nIn := g.base.I
  nOut := 1
  nReg := g.base.L + 1
  initOk s :=
    g.base.toSeqCircuit.initOk (fun j => s (Fin.castSucc j)) ∧ s (Fin.last g.base.L) = true
  nextState inp s r :=
    if h : r.val < g.base.L then
      g.base.toSeqCircuit.nextState inp (fun j => s (Fin.castSucc j)) ⟨r.val, h⟩
    else
      s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j))
  outFn inp s _ :=
    s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j)) &&
      g.base.evalLit inp (fun j => s (Fin.castSucc j)) (g.badLits.getD i 0)

end Aiger19

/-- Constant-`false` reference circuit with `nIn` inputs, no latches, one output. -/
def zeroCirc (nIn : Nat) : SeqCircuit where
  nIn := nIn
  nOut := 1
  nReg := 0
  nextState _ s := s
  outFn _ _ _ := false

/-! ## 3. Structural Lemmas -/

namespace Bmc

/-- The unrolled AIG of `bmcProb g i k`. -/
def aig (g : Aiger19) (i k : Nat) : Aig := { A := nPi g k, nodes := (gates g i k).toArray }

theorem bmcProb_eq {g : Aiger19} {i k : Nat} {p : CecProb} (hp : bmcProb g i k = some p) :
    ok g i k = true ∧ p = { orig := aig g i k, outs := outs g k } := by
  unfold bmcProb at hp
  split at hp
  · exact ⟨by assumption, (Option.some.inj hp).symm⟩
  · exact absurd hp (by simp)

theorem ok_iff {g : Aiger19} {i k : Nat} :
    ok g i k = true ↔ i < g.badLits.size ∧ k + 1 ≤ cecMaxOut ∧
      nPi g k + 1 + (k + 1) * blk g < cecMaxNodes := by
  simp [ok, and_assoc]

private theorem length_flatMap_range {α : Type} (f : Nat → List α) (n : Nat)
    (hf : ∀ t, (f t).length = n) (m : Nat) : ((List.range m).flatMap f).length = m * n := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, List.flatMap_append, ih, hf, Nat.succ_mul]

private theorem getElem?_flatMap_range {α : Type} (f : Nat → List α) (n : Nat)
    (hf : ∀ t, (f t).length = n) :
    ∀ m t j, t < m → j < n → ((List.range m).flatMap f)[t * n + j]? = (f t)[j]? := by
  intro m
  induction m with
  | zero => intro t j ht; omega
  | succ m ih =>
    intro t j ht hj
    rw [List.range_succ, List.flatMap_append]
    by_cases htm : t < m
    · have h1 : (t + 1) * n ≤ m * n := Nat.mul_le_mul_right n htm
      rw [Nat.succ_mul] at h1
      rw [List.getElem?_append_left (by rw [length_flatMap_range f n hf]; omega)]
      exact ih t j htm hj
    · have htm' : t = m := by omega
      subst htm'
      rw [List.getElem?_append_right (by rw [length_flatMap_range f n hf]; omega)]
      simp [length_flatMap_range f n hf]

theorem frameGates_length {g : Aiger19} (hwf : g.Wf) (i k t : Nat) :
    (frameGates g i k t).length = blk g := by
  simp [frameGates, frameAnds, andGates, frameGuards, guardGates, blk, hwf.base_wf.ands_sz]
  omega

theorem gates_length {g : Aiger19} (hwf : g.Wf) (i k : Nat) :
    (gates g i k).length = (k + 1) * blk g :=
  length_flatMap_range _ _ (frameGates_length hwf i k) _

theorem gates_getElem? {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (ht : t ≤ k)
    (hj : j < blk g) : (gates g i k)[t * blk g + j]? = (frameGates g i k t)[j]? :=
  getElem?_flatMap_range _ _ (frameGates_length hwf i k) _ _ _ (by omega) hj

theorem frameGates_and {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (hj : j < g.base.ands.size) :
    (frameGates g i k t)[j]? = some (remapAt g k (lmapAt g k t) t g.base.ands[j].1,
      remapAt g k (lmapAt g k t) t g.base.ands[j].2) := by
  have hA := hwf.base_wf.ands_sz
  unfold frameGates
  rw [List.getElem?_append_left (by simp [frameAnds, andGates, frameGuards, guardGates]; omega),
    List.getElem?_append_left (by simp [frameAnds, andGates]; omega)]
  simp [frameAnds, andGates, hj]

theorem frameGates_guard {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (hj : j < g.cons.size) :
    (frameGates g i k t)[g.base.A + j]? =
      some (if j = 0 then guardIn g k t else UInt32.ofNat (2 * (base g k t + g.base.A + j - 1)),
        remapAt g k (lmapAt g k t) t (g.cons.getD j 0)) := by
  have hA := hwf.base_wf.ands_sz
  unfold frameGates
  rw [List.getElem?_append_left (by simp [frameAnds, andGates, frameGuards, guardGates]; omega),
    List.getElem?_append_right (by simp [frameAnds, andGates]; omega)]
  simp [frameAnds, andGates, frameGuards, guardGates, hA, hj]

theorem frameGates_bad {g : Aiger19} (hwf : g.Wf) {i k t : Nat} :
    (frameGates g i k t)[g.base.A + g.cons.size]? =
      some (frameBad g i k (lmapAt g k t) t (guardIn g k t)) := by
  have hA := hwf.base_wf.ands_sz
  unfold frameGates
  rw [List.getElem?_append_right (by simp [frameAnds, andGates, frameGuards, guardGates]; omega)]
  simp [frameAnds, andGates, frameGuards, guardGates, hA]

theorem base_add_blk_le {g : Aiger19} {k t : Nat} (ht : t ≤ k) :
    base g k t + blk g ≤ nPi g k + 1 + (k + 1) * blk g := by
  have h := Nat.mul_le_mul_right (blk g) (show t + 1 ≤ k + 1 by omega)
  rw [Nat.succ_mul] at h
  unfold base; omega

theorem base_succ (g : Aiger19) (k t : Nat) : base g k (t + 1) = base g k t + blk g := by
  unfold base; rw [Nat.succ_mul]; omega

theorem pib_add_le {g : Aiger19} {k t : Nat} (ht : t ≤ k) : pib g t + g.base.I ≤ base g k t := by
  have h := Nat.mul_le_mul_right g.base.I (show t + 1 ≤ k + 1 by omega)
  rw [Nat.succ_mul] at h
  unfold pib base nPi; omega

/-! ### Literal helpers -/

private theorem evalLit_xor_and1 (P : Aig) (ρ : Nat → Bool) (x l : UInt32) :
    P.evalLit ρ (x ^^^ (l &&& 1)) = (P.evalLit ρ x ^^ ((l &&& 1) != 0)) := by
  unfold Aig.evalLit
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1, Bool.xor_assoc]

private theorem evalLit_ofNat_two_mul (P : Aig) (ρ : Nat → Bool) {n : Nat}
    (hn : 2 * n < 2 ^ 32) : P.evalLit ρ (UInt32.ofNat (2 * n)) = P.evalNode ρ n := by
  unfold Aig.evalLit
  rw [u32_ofNat_two_mul_lsr1 hn, u32_ofNat_two_mul_and1 hn]
  simp

private theorem evalNode_of_getElem? {P : Aig} (hwf : P.Wf) (ρ : Nat → Bool) {n : Nat}
    {a b : UInt32} (h : P.nodes[n]? = some (a, b)) :
    P.evalNode ρ (P.A + 1 + n) = (P.evalLit ρ a && P.evalLit ρ b) := by
  obtain ⟨hn, he⟩ := Array.getElem?_eq_some_iff.1 h
  rw [Aig.evalNode_gate hwf ρ hn, he]

private theorem lsr_lt_of_bd {g : Aiger19} {l : UInt32} (h : l.toNat ≤ 2 * g.base.M + 1) :
    (l >>> 1).toNat < g.base.I + g.base.L + 1 + g.base.A := by
  rw [u32_lsr1_toNat]; unfold AigerSeq.M at h; omega

theorem cons_getD_bd {g : Aiger19} (hwf : g.Wf) (j : Nat) :
    (g.cons.getD j 0).toNat ≤ 2 * g.base.M + 1 := by
  unfold Array.getD; split
  · exact hwf.cons_bd _ _
  · simp

theorem badLits_getD_bd {g : Aiger19} (hwf : g.Wf) (j : Nat) :
    (g.badLits.getD j 0).toNat ≤ 2 * g.base.M + 1 := by
  unfold Array.getD; split
  · exact hwf.badLits_bd _ _
  · simp

/-- Frame-`t` literal of source variable `v` (polarity bit cleared). -/
def nodeLit (I L : Nat) (lm : Array UInt32) (pib base v : Nat) : UInt32 :=
  if v = 0 then 0
  else if v ≤ I then UInt32.ofNat (2 * (pib + v - 1))
  else if v ≤ I + L then lm.getD (v - I - 1) 0
  else UInt32.ofNat (2 * (base + v - I - L - 1))

theorem remap_eq (I L : Nat) (lm : Array UInt32) (pib base : Nat) (l : UInt32) :
    remap I L lm pib base l = nodeLit I L lm pib base (l >>> 1).toNat ^^^ (l &&& 1) := by
  unfold remap nodeLit
  simp only
  split
  · simp
  · next h =>
    by_cases h1 : (l >>> 1).toNat ≤ I <;> by_cases h2 : (l >>> 1).toNat ≤ I + L <;>
      simp only [h1, h2, ↓reduceIte]

private theorem nodeLit_lsr_lt {I L : Nat} {lm : Array UInt32} {pib base v j : Nat}
    (hv : v < I + L + 1 + j) (hb : 0 < base) (hpib : pib + I ≤ base)
    (hlm : ∀ j, (lm.getD j 0 >>> 1).toNat < base) (hbd : 2 * (base + j) < 2 ^ 32) :
    (nodeLit I L lm pib base v >>> 1).toNat < base + j := by
  unfold nodeLit
  split
  · show ((0 : UInt32) >>> 1).toNat < base + j
    rw [u32_lsr1_toNat]; simp; omega
  · split
    · rw [u32_ofNat_two_mul_lsr1 (by omega)]; omega
    · split
      · have := hlm (v - I - 1); omega
      · rw [u32_ofNat_two_mul_lsr1 (by omega)]; omega

theorem remapAt_lsr_lt {g : Aiger19} {i k t j : Nat} {lm : Array UInt32} {l : UInt32}
    (hok : ok g i k = true) (ht : t ≤ k) (hj : j ≤ g.base.A)
    (hlm : ∀ j, (lm.getD j 0 >>> 1).toNat < base g k t)
    (hl : (l >>> 1).toNat < g.base.I + g.base.L + 1 + j) :
    (remapAt g k lm t l >>> 1).toNat < base g k t + j := by
  rw [remapAt, remap_eq, u32_xor_and1_lsr1]
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have h3 := pib_add_le (g := g) ht
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  refine nodeLit_lsr_lt hl (by unfold base; omega) h3 hlm ?_
  unfold cecMaxNodes at h2; omega

theorem guardEnd_lsr_lt {A base C : Nat} {gin : UInt32} (hgin : (gin >>> 1).toNat < base)
    (hbd : 2 * (base + A + C) < 2 ^ 32) :
    (guardEnd A base gin C >>> 1).toNat < base + A + C := by
  unfold guardEnd; split
  · omega
  · rw [u32_ofNat_two_mul_lsr1 (by omega)]; omega

theorem lmapAt_lsr_lt {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true) :
    ∀ t, t ≤ k → ∀ j, ((lmapAt g k t).getD j 0 >>> 1).toNat < base g k t
  | 0, _, j => by
    have h2 := (ok_iff.1 hok).2.2
    have hsz := hwf.base_wf.latchReset_sz
    have h1 := base_add_blk_le (g := g) (Nat.zero_le k)
    simp only [lmapAt, lmap0, lmap0Of, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    by_cases hj : j < g.base.latchReset.size
    · simp only [hj, ↓reduceDIte, Option.getD_some]
      cases g.base.latchReset[j] with
      | zero => show ((0 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat]; simp [base]
      | one => show ((1 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat]; simp [base]
      | undef =>
        simp only [lmap0Lit]
        unfold cecMaxNodes at h2
        have hb0 : base g k 0 = nPi g k + 1 := by simp [base]
        have hnPi : nPi g k = (k + 1) * g.base.I + g.base.L := rfl
        rw [u32_ofNat_two_mul_lsr1 (by omega)]
        omega
    · simp only [hj, ↓reduceDIte, Option.getD_none]
      rw [u32_lsr1_toNat]; simp [base]
  | t + 1, ht, j => by
    have ih := lmapAt_lsr_lt hwf hok t (by omega)
    simp only [lmapAt, lmapNext, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rw [base_succ]
    by_cases hj : j < g.base.latchNext.size
    · simp only [Array.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      have := remapAt_lsr_lt hok (by omega) (Nat.le_refl _) ih
        (lsr_lt_of_bd (hwf.base_wf.latchNext_bd j hj))
      have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
      omega
    · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none,
        Option.getD_none]
      rw [u32_lsr1_toNat]; simp [base]; omega

theorem guardIn_lsr_lt {g : Aiger19} {i k : Nat} (hok : ok g i k = true) :
    ∀ t, t ≤ k → (guardIn g k t >>> 1).toNat < base g k t
  | 0, _ => by
    show ((1 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat]; simp [base]
  | t + 1, ht => by
    have ih := guardIn_lsr_lt hok t (by omega)
    have h1 := base_add_blk_le (g := g) (show t ≤ k by omega)
    have h2 := (ok_iff.1 hok).2.2
    have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
    rw [guardIn, guardOut, base_succ]
    have := guardEnd_lsr_lt (A := g.base.A) (C := g.cons.size) ih
      (by unfold cecMaxNodes at h2; omega)
    omega

private theorem frameGates_lsr_lt {g : Aiger19} (hwf : g.Wf) {i k t j : Nat}
    (hok : ok g i k = true) (ht : t ≤ k) (hj : j < blk g) {a b : UInt32}
    (hab : (frameGates g i k t)[j]? = some (a, b)) :
    (a >>> 1).toNat < base g k t + j ∧ (b >>> 1).toNat < base g k t + j := by
  have hlm := lmapAt_lsr_lt hwf hok t ht
  have hgin := guardIn_lsr_lt hok t ht
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  unfold cecMaxNodes at h2
  have hA := hwf.base_wf.ands_sz
  by_cases hjA : j < g.base.A
  · rw [frameGates_and hwf (by omega)] at hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
    have hw := hwf.base_wf.ands_wf j (by omega)
    exact ⟨remapAt_lsr_lt hok ht (by omega) hlm hw.1,
      remapAt_lsr_lt hok ht (by omega) hlm hw.2.1⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = g.base.A + j' := ⟨j - g.base.A, by omega⟩
    have hbd := remapAt_lsr_lt hok ht (Nat.le_refl _) hlm
      (lsr_lt_of_bd (cons_getD_bd hwf j'))
    by_cases hjC : j' < g.cons.size
    · rw [frameGates_guard hwf hjC] at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
      refine ⟨?_, by omega⟩
      split
      · omega
      · rw [u32_ofNat_two_mul_lsr1 (by omega)]; omega
    · obtain rfl : j' = g.cons.size := by omega
      rw [frameGates_bad hwf] at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
      refine ⟨?_, ?_⟩
      · have := guardEnd_lsr_lt (A := g.base.A) (C := g.cons.size) hgin (by omega)
        unfold guardOut; omega
      · have := remapAt_lsr_lt hok ht (Nat.le_refl _) hlm
          (lsr_lt_of_bd (badLits_getD_bd hwf i))
        omega

theorem aig_wf {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true) :
    (aig g i k).Wf := by
  intro n hn
  have hsz : n < (k + 1) * blk g := by simpa [aig, gates_length hwf] using hn
  have hblk : 0 < blk g := by unfold blk; omega
  obtain ⟨t, j, ht, hj, hget, hA⟩ : ∃ t j, t ≤ k ∧ j < blk g ∧
      (aig g i k).nodes[n]? = (frameGates g i k t)[j]? ∧
      (aig g i k).A + 1 + n = base g k t + j := by
    have hn' : n = n / blk g * blk g + n % blk g := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod n (blk g)).symm
    have ht : n / blk g ≤ k := by
      have := (Nat.div_lt_iff_lt_mul hblk).2 hsz; omega
    refine ⟨n / blk g, n % blk g, ht, Nat.mod_lt _ hblk, ?_, ?_⟩
    · simp only [aig, List.getElem?_toArray]
      rw [hn']; rw [← hn']
      conv => lhs; rw [hn']
      exact gates_getElem? hwf ht (Nat.mod_lt _ hblk)
    · simp only [aig, base]; omega
  rw [hA]
  refine frameGates_lsr_lt hwf hok ht hj ?_
  rw [← hget]
  exact Array.getElem?_eq_getElem hn

/-! ### Frame semantics -/

theorem aig_getElem?_and {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (ht : t ≤ k)
    (hj : j < g.base.ands.size) :
    (aig g i k).nodes[t * blk g + j]? = some (remapAt g k (lmapAt g k t) t g.base.ands[j].1,
      remapAt g k (lmapAt g k t) t g.base.ands[j].2) := by
  have hA := hwf.base_wf.ands_sz
  simp only [aig, List.getElem?_toArray]
  rw [gates_getElem? hwf ht (by unfold blk; omega)]
  exact frameGates_and hwf hj

theorem remap_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool)
    (hlm : ∀ j : Fin g.base.L, (aig g i k).evalLit ρ ((lmapAt g k t).getD j.val 0) =
      stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t j) :
    ∀ l : UInt32, (l >>> 1).toNat ≤ g.base.M →
      (aig g i k).evalLit ρ (remapAt g k (lmapAt g k t) t l) =
        g.base.evalLit (trOf g ρ t)
          (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) l := by
  have hPwf := aig_wf hwf hok
  have hsrc := AigerSeq.toAig_wf hwf.base_wf
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have h3 := pib_add_le (g := g) ht
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  have hnPi : nPi g k = (k + 1) * g.base.I + g.base.L := rfl
  have hA := hwf.base_wf.ands_sz
  have hM : g.base.M = g.base.I + g.base.L + g.base.A := rfl
  have hpib : pib g t = 1 + t * g.base.I := rfl
  have h4 := Nat.mul_le_mul_right g.base.I (show t + 1 ≤ k + 1 by omega)
  rw [Nat.succ_mul] at h4
  unfold cecMaxNodes at h2
  suffices H : ∀ v, v ≤ g.base.M → (aig g i k).evalLit ρ
      (nodeLit g.base.I g.base.L (lmapAt g k t) (pib g t) (base g k t) v) =
      g.base.toAig.evalNode
        (AigerSeq.aigEnv (trOf g ρ t)
          (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)) v by
    intro l hl
    rw [remapAt, remap_eq, evalLit_xor_and1, H _ hl]
    rfl
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro hv
  unfold nodeLit
  split
  · next h0 => subst h0; rw [Aig.evalLit_zero, Aig.evalNode_zero]
  · next h0 =>
    split
    · next hI =>
      rw [evalLit_ofNat_two_mul _ _ (by omega),
        Aig.evalNode_atom _ _ (by omega) (by simp only [aig]; omega),
        Aig.evalNode_atom _ _ (by omega) (by simp only [AigerSeq.toAig]; omega)]
      unfold AigerSeq.aigEnv
      simp only [show 1 ≤ v ∧ v ≤ g.base.I from ⟨by omega, hI⟩]
      show ρ (pib g t + v - 1) = ρ (pib g t + (v - 1))
      congr 1; omega
    · split
      · next hI hL =>
        rw [hlm ⟨v - g.base.I - 1, by omega⟩,
          Aig.evalNode_atom _ _ (by omega) (by simp only [AigerSeq.toAig]; omega)]
        unfold AigerSeq.aigEnv
        have hn : g.base.toSeqCircuit.nReg = g.base.L := rfl
        split
        · exfalso; omega
        · split
          · congr 1
          · exfalso; omega
      · next hI hL =>
        obtain ⟨j, rfl⟩ : ∃ j, v = g.base.I + g.base.L + 1 + j :=
          ⟨v - g.base.I - g.base.L - 1, by omega⟩
        have hj : j < g.base.ands.size := by omega
        rw [evalLit_ofNat_two_mul _ _ (by omega)]
        have hnode : base g k t + (g.base.I + g.base.L + 1 + j) - g.base.I - g.base.L - 1 =
            (aig g i k).A + 1 + (t * blk g + j) := by simp only [aig, base]; omega
        rw [hnode, evalNode_of_getElem? hPwf ρ (aig_getElem?_and hwf ht hj),
          show g.base.I + g.base.L + 1 + j = g.base.toAig.A + 1 + j from rfl,
          Aig.evalNode_gate hsrc _ (by simpa [AigerSeq.toAig] using hj)]
        have key : ∀ l : UInt32, (l >>> 1).toNat < g.base.I + g.base.L + 1 + j →
            (aig g i k).evalLit ρ (remapAt g k (lmapAt g k t) t l) =
              g.base.toAig.evalLit (AigerSeq.aigEnv (trOf g ρ t)
                (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)) l := by
          intro l hl
          rw [remapAt, remap_eq, evalLit_xor_and1, ih _ hl (by omega)]
          rfl
        have hw := hwf.base_wf.ands_wf j hj
        rw [key _ hw.1, key _ hw.2.1]
        rfl

theorem lmapAt_eval {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true)
    (ρ : Nat → Bool) : ∀ t, t ≤ k → ∀ j : Fin g.base.L,
      (aig g i k).evalLit ρ ((lmapAt g k t).getD j.val 0) =
        stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t j
  | 0, _, j => by
    have hsz := hwf.base_wf.latchReset_sz
    have h2 := (ok_iff.1 hok).2.2
    have h1 := base_add_blk_le (g := g) (Nat.zero_le k)
    have hb0 : base g k 0 = nPi g k + 1 := by simp [base]
    have hnPi : nPi g k = (k + 1) * g.base.I + g.base.L := rfl
    unfold cecMaxNodes at h2
    have hj : j.val < g.base.latchReset.size := by omega
    have hl : (lmapAt g k 0).getD j.val 0 =
        lmap0Lit (1 + (k + 1) * g.base.I) j.val g.base.latchReset[j.val] := by
      simp [lmapAt, lmap0, lmap0Of, hj]
    have hget : g.base.latchReset.getD j.val .undef = g.base.latchReset[j.val] := by simp [hj]
    rw [hl]
    show _ = initOf g k ρ j
    unfold initOf
    rw [hget]
    cases g.base.latchReset[j.val] with
    | zero => simp [lmap0Lit]
    | one => simp [lmap0Lit]
    | undef =>
      simp only [lmap0Lit]
      rw [evalLit_ofNat_two_mul _ _ (by omega),
        Aig.evalNode_atom _ _ (by omega) (by simp only [aig]; omega)]
  | t + 1, ht, j => by
    have ih := lmapAt_eval hwf hok ρ t (by omega)
    have hsz := hwf.base_wf.latchNext_sz
    have hj : j.val < g.base.latchNext.size := by omega
    have hl : (lmapAt g k (t + 1)).getD j.val 0 =
        remapAt g k (lmapAt g k t) t g.base.latchNext[j.val] := by
      simp [lmapAt, lmapNext, hj]
    rw [hl, remap_eval hwf hok (by omega) ρ ih _
      (by have := hwf.base_wf.latchNext_bd j hj; rw [u32_lsr1_toNat]; omega)]
    show _ = g.base.evalLit (trOf g ρ t)
      (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) (g.base.latchNext.getD j.val 0)
    simp [hj]

/-! ### Guard chain and bad-gate semantics -/

/-- All constraints hold on cycle `t` of the trace decoded from `ρ`. -/
def ConsAt (g : Aiger19) (k : Nat) (ρ : Nat → Bool) (t : Nat) : Prop :=
  ∀ j < g.cons.size, g.base.evalLit (trOf g ρ t)
    (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) (g.cons.getD j 0) = true

theorem guard_step {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) (hj : j < g.cons.size) :
    (aig g i k).evalNode ρ (base g k t + g.base.A + j) =
      ((aig g i k).evalLit ρ
          (if j = 0 then guardIn g k t else UInt32.ofNat (2 * (base g k t + g.base.A + j - 1))) &&
        g.base.evalLit (trOf g ρ t) (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)
          (g.cons.getD j 0)) := by
  have hA := hwf.base_wf.ands_sz
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  have hget : (aig g i k).nodes[t * blk g + (g.base.A + j)]? = some
      (if j = 0 then guardIn g k t else UInt32.ofNat (2 * (base g k t + g.base.A + j - 1)),
        remapAt g k (lmapAt g k t) t (g.cons.getD j 0)) := by
    simp only [aig, List.getElem?_toArray]
    rw [gates_getElem? hwf ht (by omega)]
    exact frameGates_guard hwf hj
  have hnode : base g k t + g.base.A + j = (aig g i k).A + 1 + (t * blk g + (g.base.A + j)) := by
    simp only [aig, base]; omega
  have hev := evalNode_of_getElem? (aig_wf hwf hok) ρ hget
  rw [← hnode] at hev
  rw [hev, remap_eval hwf hok ht ρ (lmapAt_eval hwf hok ρ t ht) (g.cons.getD j 0)
      (by have := cons_getD_bd hwf j; rw [u32_lsr1_toNat]; omega)]

theorem guard_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) (j : Nat) (hj : j < g.cons.size) :
    (aig g i k).evalNode ρ (base g k t + g.base.A + j) = true ↔
      (aig g i k).evalLit ρ (guardIn g k t) = true ∧ ∀ j' ≤ j, g.base.evalLit (trOf g ρ t)
        (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) (g.cons.getD j' 0) = true := by
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  unfold cecMaxNodes at h2
  induction j with
  | zero =>
    rw [guard_step hwf hok ht ρ hj]
    simp only [↓reduceIte, Bool.and_eq_true]
    constructor
    · rintro ⟨hg, hc⟩
      exact ⟨hg, fun j' hj' => by obtain rfl : j' = 0 := by omega
                                  exact hc⟩
    · rintro ⟨hg, hc⟩; exact ⟨hg, hc 0 (Nat.le_refl 0)⟩
  | succ j ih =>
    rw [guard_step hwf hok ht ρ hj]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true]
    have e : base g k t + g.base.A + (j + 1) - 1 = base g k t + g.base.A + j := by omega
    have ih' := ih (Nat.lt_of_succ_lt hj)
    rw [evalLit_ofNat_two_mul _ _ (by omega), e]
    constructor
    · rintro ⟨hn, hl⟩
      obtain ⟨hg, hc⟩ := ih'.1 hn
      refine ⟨hg, fun j' hj' => ?_⟩
      by_cases hjj : j' ≤ j
      · exact hc j' hjj
      · obtain rfl : j' = j + 1 := by omega
        exact hl
    · rintro ⟨hg, hc⟩
      exact ⟨ih'.2 ⟨hg, fun j' hj' => hc j' (by omega)⟩, hc (j + 1) (Nat.le_refl _)⟩

theorem guardOut_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) :
    (aig g i k).evalLit ρ (guardOut g k t (guardIn g k t)) = true ↔
      (aig g i k).evalLit ρ (guardIn g k t) = true ∧ ConsAt g k ρ t := by
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  unfold cecMaxNodes at h2
  unfold guardOut guardEnd ConsAt
  split
  · next hC => simp [hC]
  · next hC =>
    rw [evalLit_ofNat_two_mul _ _ (by omega),
      show base g k t + g.base.A + g.cons.size - 1 = base g k t + g.base.A + (g.cons.size - 1)
        by omega, guard_eval hwf hok ht ρ _ (by omega)]
    constructor
    · rintro ⟨hg, hc⟩; exact ⟨hg, fun j hj => hc j (by omega)⟩
    · rintro ⟨hg, hc⟩; exact ⟨hg, fun j hj => hc j (by omega)⟩

theorem guardIn_eval {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true)
    (ρ : Nat → Bool) : ∀ t, t ≤ k →
      ((aig g i k).evalLit ρ (guardIn g k t) = true ↔ ∀ t' < t, ConsAt g k ρ t')
  | 0, _ => by simp [guardIn]
  | t + 1, ht => by
    rw [guardIn, guardOut_eval hwf hok (by omega) ρ, guardIn_eval hwf hok ρ t (by omega)]
    constructor
    · rintro ⟨hg, hc⟩ t' ht'
      by_cases htt : t' < t
      · exact hg t' htt
      · obtain rfl : t' = t := by omega
        exact hc
    · intro h; exact ⟨fun t' ht' => h t' (by omega), h t (by omega)⟩

/-- Output `o_t` fires iff all constraints held on cycles `0 .. t` and `bad_i` holds on `t`. -/
theorem out_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) :
    (aig g i k).evalLit ρ (outLit g k t) = true ↔ (∀ t' ≤ t, ConsAt g k ρ t') ∧
      g.base.evalLit (trOf g ρ t) (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)
        (g.badLits.getD i 0) = true := by
  have h1 := base_add_blk_le (g := g) ht
  have h2 := (ok_iff.1 hok).2.2
  have hblk : blk g = g.base.A + g.cons.size + 1 := rfl
  have hA := hwf.base_wf.ands_sz
  unfold cecMaxNodes at h2
  have hget : (aig g i k).nodes[t * blk g + (g.base.A + g.cons.size)]? = some
      (guardOut g k t (guardIn g k t),
        remapAt g k (lmapAt g k t) t (g.badLits.getD i 0)) := by
    simp only [aig, List.getElem?_toArray]
    rw [gates_getElem? hwf ht (by omega)]
    exact frameGates_bad hwf
  have hnode : base g k t + blk g - 1 =
      (aig g i k).A + 1 + (t * blk g + (g.base.A + g.cons.size)) := by
    simp only [aig, base]; omega
  rw [outLit, evalLit_ofNat_two_mul _ _ (by omega), hnode,
    evalNode_of_getElem? (aig_wf hwf hok) ρ hget,
    remap_eval hwf hok ht ρ (lmapAt_eval hwf hok ρ t ht) _
      (by have := badLits_getD_bd hwf i; rw [u32_lsr1_toNat]; omega),
    Bool.and_eq_true, guardOut_eval hwf hok ht ρ, guardIn_eval hwf hok ρ t ht]
  constructor
  · rintro ⟨⟨hg, hc⟩, hb⟩
    refine ⟨fun t' ht' => ?_, hb⟩
    by_cases htt : t' < t
    · exact hg t' htt
    · obtain rfl : t' = t := by omega
      exact hc
  · rintro ⟨hc, hb⟩
    exact ⟨⟨fun t' ht' => hc t' (by omega), hc t (Nat.le_refl _)⟩, hb⟩

/-! ### Witness encoding -/

private theorem all_getD_iff {f : UInt32 → Prop} (a : Array UInt32) :
    (∀ j < a.size, f (a.getD j 0)) ↔ ∀ c ∈ a.toList, f c := by
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < a.size := by simpa using hj
    have := h j hj'
    simpa [hj'] using this
  · intro h j hj
    have := h a[j] (by simp)
    simpa [hj] using this

theorem initOk_initOf (g : Aiger19) (k : Nat) (ρ : Nat → Bool) :
    g.base.toSeqCircuit.initOk (initOf g k ρ) := by
  intro j
  simp only [initOf]
  split <;> next h => simp [h]

/-- `CEC2` input assignment encoding initial state `s0` and input trace `tr`. -/
def encEnv (g : Aiger19) (k : Nat) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I)
    (n : Nat) : Bool :=
  if h : 1 ≤ n ∧ n ≤ (k + 1) * g.base.I then
    tr ((n - 1) / g.base.I) ⟨(n - 1) % g.base.I, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos g.base.I with h0 | h0
      · rw [h0, Nat.mul_zero] at h; omega
      · exact h0)⟩
  else if h' : (k + 1) * g.base.I < n ∧ n ≤ (k + 1) * g.base.I + g.base.L then
    s0 ⟨n - 1 - (k + 1) * g.base.I, by omega⟩
  else false

theorem trOf_encEnv {g : Aiger19} {k t : Nat} (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I)
    (ht : t ≤ k) : trOf g (encEnv g k s0 tr) t = tr t := by
  funext v
  have hv := v.isLt
  have hI : 0 < g.base.I := by omega
  have hm := Nat.mul_le_mul_right g.base.I (show t + 1 ≤ k + 1 by omega)
  rw [Nat.succ_mul] at hm
  unfold trOf encEnv pib
  have e1 : 1 + t * g.base.I + v.val - 1 = v.val + t * g.base.I := by omega
  split
  · next h =>
    have hd : (1 + t * g.base.I + v.val - 1) / g.base.I = t := by
      rw [e1, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : (1 + t * g.base.I + v.val - 1) % g.base.I = v.val := by
      rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    have key : ∀ (a : Nat) (b : Fin g.base.I), a = t → b = v → tr a b = tr t v := by
      intro a b h1 h2; subst h1; subst h2; rfl
    exact key _ _ hd (Fin.ext hmod)
  · next h => exfalso; omega

theorem initOf_encEnv {g : Aiger19} {k : Nat} {s0 : Bits g.base.L} (tr : Nat → Bits g.base.I)
    (h : g.base.toSeqCircuit.initOk s0) : initOf g k (encEnv g k s0 tr) = s0 := by
  funext j
  have hinit := h j
  unfold initOf
  split
  · next hc => rw [hc] at hinit; exact hinit.symm
  · next hc => rw [hc] at hinit; exact hinit.symm
  · next hc =>
    have hj := j.isLt
    unfold encEnv
    split
    · next h1 => exfalso; omega
    · split
      · next _ h2 => exact congrArg s0 (Fin.ext (by rw [Fin.val_mk]; omega))
      · next _ h2 => exfalso; omega

theorem stateAt_encEnv {g : Aiger19} {k t : Nat} {s0 : Bits g.base.L}
    (tr : Nat → Bits g.base.I) (h : g.base.toSeqCircuit.initOk s0) (ht : t ≤ k) :
    stateAt g.base.toSeqCircuit (initOf g k (encEnv g k s0 tr)) (trOf g (encEnv g k s0 tr)) t =
      stateAt g.base.toSeqCircuit s0 tr t := by
  rw [initOf_encEnv tr h]
  exact stateAt_congr_lt _ _ t (fun j hj => trOf_encEnv s0 tr (by omega))

/-- A firing output yields a reachable bad state. -/
theorem bad_of_out {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) {ρ : Nat → Bool} (h : (aig g i k).evalLit ρ (outLit g k t) = true) :
    g.BadReachableAt i t := by
  have hi := (ok_iff.1 hok).1
  obtain ⟨hc, hb⟩ := (out_eval hwf hok ht ρ).1 h
  refine ⟨hi, initOf g k ρ, trOf g ρ, initOk_initOf g k ρ, fun t' ht' => ?_, ?_⟩
  · exact (all_getD_iff g.cons).1 (hc t' ht')
  · simpa [hi] using hb

/-- A reachable bad state yields an assignment firing the output. -/
theorem out_of_bad {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (h : g.BadReachableAt i t) :
    ∃ ρ, (aig g i k).evalLit ρ (outLit g k t) = true := by
  obtain ⟨hi, s0, tr, hinit, hcons, hbad⟩ := h
  refine ⟨encEnv g k s0 tr, (out_eval hwf hok ht _).2 ⟨fun t' ht' => ?_, ?_⟩⟩
  · unfold ConsAt
    rw [trOf_encEnv s0 tr (by omega), stateAt_encEnv tr hinit (by omega)]
    exact (all_getD_iff g.cons).2 (hcons t' ht')
  · rw [trOf_encEnv s0 tr ht, stateAt_encEnv tr hinit ht]
    simpa [hi] using hbad

end Bmc

/-! ### Monitor circuit -/

namespace Aiger19

theorem consOk_iff (g : Aiger19) (inp : Bits g.base.I) (s : Bits g.base.L) :
    g.consOk inp s = true ↔ ∀ c ∈ g.cons.toList, g.base.evalLit inp s c = true := by
  unfold consOk; exact List.all_eq_true

theorem monitor_next_last (g : Aiger19) (i : Nat) (inp : Bits (g.monitor i).nIn)
    (s : Bits (g.monitor i).nReg) :
    (g.monitor i).nextState inp s (Fin.last g.base.L) =
      (s (Fin.last g.base.L) && g.consOk inp (fun j : Fin g.base.L => s (Fin.castSucc j))) := by
  simp [monitor]

theorem monitor_next_castSucc (g : Aiger19) (i : Nat) (inp : Bits (g.monitor i).nIn)
    (s : Bits (g.monitor i).nReg) (j : Fin g.base.L) :
    (g.monitor i).nextState inp s (Fin.castSucc j) =
      g.base.toSeqCircuit.nextState inp (fun j : Fin g.base.L => s (Fin.castSucc j)) j := by
  simp [monitor]; rfl

theorem monitor_stateAt_base (g : Aiger19) (i : Nat) (s0 : Bits (g.monitor i).nReg)
    (tr : Nat → Bits (g.monitor i).nIn) (t : Nat) :
    (fun j : Fin g.base.L => stateAt (g.monitor i) s0 tr t (Fin.castSucc j)) =
      stateAt g.base.toSeqCircuit (fun j : Fin g.base.L => s0 (Fin.castSucc j)) tr t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    show (g.monitor i).nextState (tr t) (stateAt (g.monitor i) s0 tr t) (Fin.castSucc j) =
      g.base.toSeqCircuit.nextState (tr t)
        (stateAt g.base.toSeqCircuit (fun j : Fin g.base.L => s0 (Fin.castSucc j)) tr t) j
    rw [monitor_next_castSucc, ← ih]

theorem monitor_stateAt_ok (g : Aiger19) (i : Nat) (s0 : Bits (g.monitor i).nReg)
    (tr : Nat → Bits (g.monitor i).nIn) : ∀ t,
      stateAt (g.monitor i) s0 tr t (Fin.last g.base.L) = true ↔
        s0 (Fin.last g.base.L) = true ∧ ∀ t' < t, g.consOk (tr t')
          (stateAt g.base.toSeqCircuit (fun j : Fin g.base.L => s0 (Fin.castSucc j)) tr t') = true
  | 0 => by
    show s0 (Fin.last g.base.L) = true ↔ _
    simp
  | t + 1 => by
    show (g.monitor i).nextState (tr t) (stateAt (g.monitor i) s0 tr t) (Fin.last g.base.L) =
      true ↔ _
    rw [monitor_next_last, Bool.and_eq_true, monitor_stateAt_ok g i s0 tr t,
      monitor_stateAt_base]
    constructor
    · rintro ⟨⟨h0, hc⟩, hl⟩
      refine ⟨h0, fun t' ht' => ?_⟩
      by_cases htt : t' < t
      · exact hc t' htt
      · obtain rfl : t' = t := by omega
        exact hl
    · rintro ⟨h0, hc⟩
      exact ⟨⟨h0, fun t' ht' => hc t' (by omega)⟩, hc t (by omega)⟩

end Aiger19

/-! ## 4. Main Theorems -/

/-- Frame evaluation: under the `CEC2` input assignment `ρ`, the unrolled literal of frame `t`
of any in-range source literal evaluates like the source literal on cycle `t` of the trace
decoded from `ρ`. -/
theorem bmcProb_frame_eval {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) (ρ : Nat → Bool) {t : Nat} (ht : t ≤ k) (l : UInt32)
    (hl : l.toNat ≤ 2 * g.base.M + 1) :
    p.orig.evalLit ρ (Bmc.remapAt g k (Bmc.lmapAt g k t) t l) =
      g.base.evalLit (Bmc.trOf g ρ t)
        (stateAt g.base.toSeqCircuit (Bmc.initOf g k ρ) (Bmc.trOf g ρ) t) l := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  exact Bmc.remap_eval hwf hok ht ρ (Bmc.lmapAt_eval hwf hok ρ t ht) l
    (by rw [u32_lsr1_toNat]; omega)

/-- `bmcProb` is a well-formed `CEC2` problem. -/
theorem bmcProb_wf {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) : ProbWf p := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  have h := Bmc.ok_iff.1 hok
  have hlen := Bmc.gates_length hwf i k
  unfold cecMaxNodes at h
  refine ⟨Bmc.aig_wf hwf hok, ?_, ?_, ?_, ?_⟩
  · simpa [Bmc.aig, hlen, cecMaxNodes] using h.2.2
  · simp [Bmc.outs]
  · simpa [Bmc.outs] using h.2.1
  · intro q hq
    simp only [Bmc.outs, List.mem_map, List.mem_range] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    have h1 := Bmc.base_add_blk_le (g := g) (show t ≤ k by omega)
    have hb : 0 < Bmc.blk g := by unfold Bmc.blk; omega
    simp only [Bmc.aig, List.size_toArray, hlen, Bmc.outLit]
    rw [u32_ofNat_two_mul_lsr1 (by omega)]
    refine ⟨by omega, ?_⟩
    rw [show ((0 : UInt32) >>> 1).toNat = 0 from rfl]; omega

/-- Soundness & completeness of the unrolling: `MiterEquiv ↔ SafeUpTo i k`. -/
theorem bmcProb_equiv_iff {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) :
    MiterEquiv p.toMiter ↔ g.SafeUpTo i k := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  unfold MiterEquiv
  constructor
  · intro hE t ht hbad
    obtain ⟨ρ, hρ⟩ := Bmc.out_of_bad hwf hok ht hbad
    have h := hE ρ (Bmc.outLit g k t, 0)
      (by simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range]
          exact ⟨t, by omega, rfl⟩)
    have h' : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) = (Bmc.aig g i k).evalLit ρ 0 := h
    rw [Aig.evalLit_zero, hρ] at h'
    exact Bool.noConfusion h'
  · intro hS ρ q hq
    simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    show (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) = (Bmc.aig g i k).evalLit ρ 0
    rw [Aig.evalLit_zero]
    cases h : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t)
    · rfl
    · exact absurd (Bmc.bad_of_out hwf hok (by omega) h) (hS t (by omega))

/-- A distinguishing input yields a reachable bad state within `k` cycles. -/
theorem bmcProb_nonequiv {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) (hne : MiterNonEquiv p.toMiter) :
    ∃ t ≤ k, g.BadReachableAt i t := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  obtain ⟨ρ, q, hq, hne⟩ := hne
  simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  refine ⟨t, by omega, Bmc.bad_of_out hwf hok (by omega) (ρ := ρ) ?_⟩
  have hne' : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) ≠ (Bmc.aig g i k).evalLit ρ 0 := hne
  rw [Aig.evalLit_zero] at hne'
  simpa using hne'

/-- `CEC2` round-trip of the canonical BMC encoding. -/
theorem parseCecProb_bmcEnc {g : Aiger19} {i k : Nat} {bs : List UInt8} (hwf : g.Wf)
    (h : bmcEnc g i k = some bs) : parseCecProb bs = bmcProb g i k := by
  unfold bmcEnc at h
  cases hp : bmcProb g i k with
  | none => rw [hp] at h; simp at h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact parseCecProb_encodeCecProbOf (bmcProb_wf hwf hp)

/-- Bounded safety is exactly the `(k+1)`-step `k`-induction base condition of the safety
monitor against the constant-`false` circuit. -/
theorem safeUpTo_iff_kIndBase (g : Aiger19) (i k : Nat) :
    g.SafeUpTo i k ↔
      KIndBase (g.monitor i) (zeroCirc g.base.I) rfl rfl (fun _ _ => True) (k + 1) := by
  constructor
  · intro hS sG0 _ inps hinit _ _ _ _ t
    refine ⟨?_, trivial⟩
    funext o
    show false = (stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.last g.base.L) &&
      g.consOk (padInputs inps t.val)
        (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.castSucc j)) &&
      g.base.evalLit (padInputs inps t.val)
        (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.castSucc j))
        (g.badLits.getD i 0))
    rw [Aiger19.monitor_stateAt_base]
    symm
    rw [Bool.eq_false_iff]
    intro hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨hok, hc⟩, hb⟩ := hv
    obtain ⟨_, hpast⟩ := (Aiger19.monitor_stateAt_ok g i sG0 (padInputs inps) t.val).1 hok
    have hi : i < g.badLits.size := by
      refine Nat.lt_of_not_le fun hi => ?_
      have h0 : g.badLits.getD i 0 = 0 := by simp [Nat.not_lt.2 hi]
      rw [h0] at hb
      exact absurd hb (by simp [AigerSeq.evalLit])
    refine hS t.val (by omega) ⟨hi, fun j => sG0 (Fin.castSucc j),
      padInputs (n := (g.monitor i).nIn) inps, hinit.1,
      fun t' ht' => ?_,
      by rw [show g.badLits[i] = g.badLits.getD i 0 by simp [hi]]; exact hb⟩
    by_cases htt : t' < t.val
    · exact (Aiger19.consOk_iff _ _ _).1 (hpast t' htt)
    · obtain rfl : t' = t.val := by omega
      exact (Aiger19.consOk_iff _ _ _).1 hc
  · rintro hK t ht ⟨hi, s0, tr, hinit, hcons, hbad⟩
    obtain ⟨sG0, hs0, hlast⟩ : ∃ sG0 : Bits (g.monitor i).nReg,
        (fun j => sG0 (Fin.castSucc j)) = s0 ∧ sG0 (Fin.last g.base.L) = true :=
      ⟨fun j => if h : j.val < g.base.L then s0 ⟨j.val, h⟩ else true,
        by funext j; simp, by simp⟩
    obtain ⟨inps, hpad⟩ : ∃ inps : Fin (k + 1) → Bits (g.monitor i).nIn,
        ∀ t', t' ≤ k → padInputs inps t' = tr t' :=
      ⟨fun t => tr t.val, fun t' ht' => padInputs_lt _ (show t' < k + 1 by omega)⟩
    have hst : ∀ t', t' ≤ k →
        stateAt g.base.toSeqCircuit s0 (padInputs (n := (g.monitor i).nIn) inps) t' =
        stateAt g.base.toSeqCircuit s0 tr t' :=
      fun t' ht' => stateAt_congr_lt _ _ _ (fun j hj => hpad j (by omega))
    have hinit' : g.base.toSeqCircuit.initOk (fun j : Fin g.base.L => sG0 (Fin.castSucc j)) := by
      rw [hs0]; exact hinit
    have h := (hK sG0 (fun j => j.elim0) inps ⟨hinit', hlast⟩ trivial trivial
      (fun _ => trivial) (fun _ => trivial) ⟨t, by omega⟩).1
    have h0 : false = (stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.last g.base.L) &&
        g.consOk (padInputs (n := (g.monitor i).nIn) inps t)
          (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.castSucc j)) &&
        g.base.evalLit (padInputs (n := (g.monitor i).nIn) inps t)
          (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.castSucc j))
          (g.badLits.getD i 0)) := congrFun h ⟨0, Nat.zero_lt_one⟩
    have hokt := (Aiger19.monitor_stateAt_ok g i sG0 (padInputs inps) t).2 ⟨hlast,
      fun t' ht' => by
        rw [hs0, hpad t' (by omega), hst t' (by omega)]
        exact (Aiger19.consOk_iff _ _ _).2 (hcons t' (by omega))⟩
    rw [Aiger19.monitor_stateAt_base, hs0, hokt, hpad t ht, hst t ht,
      (Aiger19.consOk_iff _ _ _).2 (hcons t (Nat.le_refl _)),
      show g.badLits.getD i 0 = g.badLits[i] by simp [hi], hbad] at h0
    exact Bool.noConfusion h0

end

end LeanQbe.T.Examples.Cec.Seq
