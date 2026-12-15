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
import LeanQbe.T.Examples.Cec.Seq.AigGrind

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
open LeanQbe.T.Examples.Cec.Seq.AigGrind

/-! ## 0. Compact Pure-Nat & Bit Helpers -/

private theorem u32_zero_xor (x : UInt32) : 0 ^^^ x = x :=
  UInt32.eq_of_toBitVec_eq (@BitVec.zero_xor 32 x.toBitVec)
private theorem u32_ofNat_two_mul_lsr1_le (n : Nat) :
    (UInt32.ofNat (2 * n) >>> 1).toNat ≤ n := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofNat']
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mod_le _ _))
    (Nat.le_of_eq (Nat.mul_div_right n (by decide : 0 < 2)))
private theorem two_mul_le_lt_u32 {x n : Nat} (hx : x ≤ n) (hb : n < cecMaxNodes) :
    2 * x < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hx)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide : 0 < 2))
      (by decide : 2 * cecMaxNodes ≤ 2 ^ 32))
private theorem add_sub1_lt {a b c : Nat} (hb : 1 ≤ b) (hbc : b ≤ c) : a + b - 1 < a + c := by
  rw [Nat.add_sub_assoc hb]
  exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hbc 1)
    (Nat.sub_lt (Nat.lt_of_lt_of_le hb hbc) Nat.zero_lt_one)) a
private theorem sub1_lt_of_pos {a : Nat} (ha : 0 < a) : a - 1 < a := Nat.sub_lt ha Nat.zero_lt_one
private theorem sub_sub_sub1_lt {b v I L j : Nat} (hgt : I + L < v) (hv : v < I + L + 1 + j) :
    b + v - I - L - 1 < b + j := by
  have hge : I + L + 1 ≤ v := hgt
  rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc I L 1, Nat.add_sub_assoc hge]
  exact Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add hge hv) b
private theorem mul_add_lt_mul {t m n j : Nat} (ht : t < m) (hj : j < n) : t * n + j < m * n :=
  Nat.lt_of_lt_of_le (Nat.succ_mul t n ▸ Nat.add_lt_add_left hj (t * n)) (Nat.mul_le_mul_right n ht)
private theorem eq_of_le_and_not_lt {a b : Nat} (hle : a ≤ b) (hnl : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem forall_lt_succ_iff {P : Nat → Prop} {n : Nat} :
    ((∀ j < n, P j) ∧ P n) ↔ ∀ j < n + 1, P j :=
  ⟨fun ⟨h, hn⟩ j hj => if hlt : j < n then h j hlt
     else eq_of_le_and_not_lt (Nat.le_of_lt_succ hj) hlt ▸ hn,
   fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩⟩
private theorem forall_le_iff {P : Nat → Prop} {n : Nat} :
    ((∀ j < n, P j) ∧ P n) ↔ ∀ j ≤ n, P j :=
  ⟨fun ⟨h, hn⟩ j hj => if hlt : j < n then h j hlt else eq_of_le_and_not_lt hj hlt ▸ hn,
   fun h => ⟨fun j hj => h j (Nat.le_of_lt hj), h n (Nat.le_refl n)⟩⟩
private theorem aigEnv_pi_eq {I L : Nat} (inp : Bits I) (s : Bits L) {v : Nat}
    (h1 : 1 ≤ v) (h2 : v ≤ I) :
    AigerSeq.aigEnv inp s v = inp ⟨v - 1, Nat.sub_lt_left_of_lt_add h1
      (Nat.add_comm I 1 ▸ Nat.lt_succ_of_le h2)⟩ := by
  unfold AigerSeq.aigEnv; simp only [h1, h2, and_self, ↓reduceDIte]
private theorem aigEnv_latch_eq {I L : Nat} (inp : Bits I) (s : Bits L) {v : Nat}
    (h1 : I + 1 ≤ v) (h2 : v ≤ I + L) :
    AigerSeq.aigEnv inp s v = s ⟨v - (I + 1), Nat.sub_lt_left_of_lt_add h1
      (Nat.add_right_comm I L 1 ▸ Nat.lt_succ_of_le h2)⟩ := by
  have hni : ¬ (1 ≤ v ∧ v ≤ I) := fun h => Nat.not_le_of_gt h1 h.2
  unfold AigerSeq.aigEnv; simp only [hni, h1, h2, and_self, ↓reduceDIte]
private theorem u32_lsr1_lt_M1 {I L A : Nat} {l : UInt32}
    (h : l.toNat ≤ 2 * (I + L + A) + 1) : (l >>> 1).toNat < I + L + 1 + A :=
  Nat.add_right_comm (I + L) 1 A ▸ Nat.lt_succ_of_le (u32_lsr1_le_of_toNat_le h)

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
  let v := (l >>> 1).toNat; let c := l &&& 1
  if v = 0 then c
  else if v ≤ I then UInt32.ofNat (2 * (pib + v - 1)) ^^^ c
  else if v ≤ I + L then lm.getD (v - I - 1) 0 ^^^ c
  else UInt32.ofNat (2 * (base + v - I - L - 1)) ^^^ c

/-- Frame-`t` remap for model `g`. -/
def remapAt (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) (l : UInt32) : UInt32 :=
  remap g.base.I g.base.L lm (pib g t) (base g k t) l

/-- Frame-`0` latch literal for a latch reset class. -/
def lmap0Lit (pi0 j : Nat) : LatchReset → UInt32
  | .zero => 0 | .one => 1 | .undef => UInt32.ofNat (2 * (pi0 + j))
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
  | 0 => lmap0 g k | t + 1 => lmapNext g k (lmapAt g k t) t
/-- Guard literal after the `C` guard gates of frame `t`, given incoming guard `gin`. -/
def guardOut (g : Aiger19) (k t : Nat) (gin : UInt32) : UInt32 :=
  guardEnd g.base.A (base g k t) gin g.cons.size
/-- Incoming guard literal of frame `t` (`1` at frame `0`). -/
def guardIn (g : Aiger19) (k : Nat) : Nat → UInt32
  | 0 => 1 | t + 1 => guardOut g k t (guardIn g k t)
/-- The `A` remapped AND gates of frame `t`. -/
def frameAnds (g : Aiger19) (k : Nat) (lm : Array UInt32) (t : Nat) : List (UInt32 × UInt32) :=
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
def outLit (g : Aiger19) (k t : Nat) : UInt32 := UInt32.ofNat (2 * (base g k t + blk g - 1))
/-- All gates of frames `0 .. k`. -/
def gates (g : Aiger19) (i k : Nat) : List (UInt32 × UInt32) :=
  (List.range (k + 1)).flatMap (frameGates g i k)
/-- Output pairs `(o_t, 0)` for `t = 0 .. k`. -/
def outs (g : Aiger19) (k : Nat) : List (UInt32 × UInt32) :=
  (List.range (k + 1)).map fun t => (outLit g k t, 0)
/-- Input trace decoded from a `CEC2` assignment `ρ` (frame `t` input `v` = node `pib t + v`). -/
def trOf (g : Aiger19) (ρ : Nat → Bool) (t : Nat) : Bits g.base.I := fun v => ρ (pib g t + v.val)
/-- Initial state decoded from `ρ`: constant resets, `undef` latch `j` = node
`1 + (k+1)·I + j`. -/
def initOf (g : Aiger19) (k : Nat) (ρ : Nat → Bool) : Bits g.base.L :=
  fun j => match g.base.latchReset.getD j.val .undef with
    | .zero => false | .one => true | .undef => ρ (1 + (k + 1) * g.base.I + j.val)
/-- Size/index guard of `bmcProb` (mirrors the C0 `bmc_setup` checks). -/
def ok (g : Aiger19) (i k : Nat) : Bool :=
  decide (i < g.badLits.size) && decide (k + 1 ≤ cecMaxOut) &&
    decide (nPi g k + 1 + (k + 1) * blk g < cecMaxNodes)

end Bmc

/-- Deterministic `k`-step BMC unrolling of property `i` as a `CEC2` miter (`none` if
`i ≥ |badLits|` or the node/output caps are exceeded). -/
def bmcProb (g : Aiger19) (i k : Nat) : Option CecProb :=
  if Bmc.ok g i k then
    some { orig := { A := Bmc.nPi g k, nodes := (Bmc.gates g i k).toArray }, outs := Bmc.outs g k }
  else none

/-- Canonical `CEC2` bytes of `bmcProb g i k`. -/
def bmcEnc (g : Aiger19) (i k : Nat) : Option (List UInt8) := (bmcProb g i k).map encodeCecProbOf

/-! ## 2. Monitor Circuit for the `KIndBase` Bridge -/

namespace Aiger19

/-- Conjunction of all constraint literals under `(inp, s)`. -/
def consOk (g : Aiger19) (inp : Bits g.base.I) (s : Bits g.base.L) : Bool :=
  g.cons.toList.all fun c => g.base.evalLit inp s c

/-- Safety monitor of property `i`: base latches plus one `ok` latch (index `L`, reset `1`,
`ok' = ok ∧ ⋀c`); single output `ok ∧ ⋀c ∧ bad_i`. -/
def monitor (g : Aiger19) (i : Nat) : SeqCircuit where
  nIn := g.base.I; nOut := 1; nReg := g.base.L + 1
  initOk s :=
    g.base.toSeqCircuit.initOk (fun j => s (Fin.castSucc j)) ∧ s (Fin.last g.base.L) = true
  nextState inp s r :=
    if h : r.val < g.base.L then
      g.base.toSeqCircuit.nextState inp (fun j => s (Fin.castSucc j)) ⟨r.val, h⟩
    else s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j))
  outFn inp s _ :=
    s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j)) &&
      g.base.evalLit inp (fun j => s (Fin.castSucc j)) (g.badLits.getD i 0)

end Aiger19

/-- Constant-`false` reference circuit with `nIn` inputs, no latches, one output. -/
def zeroCirc (nIn : Nat) : SeqCircuit where
  nIn := nIn; nOut := 1; nReg := 0; nextState _ s := s; outFn _ _ _ := false

/-! ## 3. Structural Lemmas -/

namespace Bmc

/-- The unrolled AIG of `bmcProb g i k`. -/
def aig (g : Aiger19) (i k : Nat) : Aig := { A := nPi g k, nodes := (gates g i k).toArray }

theorem bmcProb_eq {g : Aiger19} {i k : Nat} {p : CecProb} (hp : bmcProb g i k = some p) :
    ok g i k = true ∧ p = { orig := aig g i k, outs := outs g k } := by
  unfold bmcProb at hp; split at hp
  · exact ⟨by assumption, (Option.some.inj hp).symm⟩
  · cases hp

theorem ok_iff {g : Aiger19} {i k : Nat} :
    ok g i k = true ↔ i < g.badLits.size ∧ k + 1 ≤ cecMaxOut ∧
      nPi g k + 1 + (k + 1) * blk g < cecMaxNodes := by
  unfold ok; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem length_flatMap_range {α : Type} (f : Nat → List α) (n : Nat)
    (hf : ∀ t, (f t).length = n) (m : Nat) : ((List.range m).flatMap f).length = m * n := by
  induction m with
  | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | succ m ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, hf, Nat.succ_mul]

private theorem getElem?_flatMap_range {α : Type} (f : Nat → List α) (n : Nat)
    (hf : ∀ t, (f t).length = n) :
    ∀ m t j, t < m → j < n → ((List.range m).flatMap f)[t * n + j]? = (f t)[j]? := by
  intro m; induction m with
  | zero => intro _ _ ht; cases ht
  | succ m ih =>
    intro t j ht hj; rw [List.range_succ, List.flatMap_append]
    by_cases htm : t < m
    · rw [List.getElem?_append_left (by
        rw [length_flatMap_range f n hf]; exact mul_add_lt_mul htm hj)]
      exact ih t j htm hj
    · obtain rfl : t = m := eq_of_le_and_not_lt (Nat.le_of_lt_succ ht) htm
      rw [List.getElem?_append_right (by
          rw [length_flatMap_range f n hf]; exact Nat.le_add_right _ _),
        length_flatMap_range f n hf, Nat.add_sub_cancel_left, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]

theorem frameGates_length {g : Aiger19} (hwf : g.Wf) (i k t : Nat) :
    (frameGates g i k t).length = blk g := by
  simp only [frameGates, frameAnds, andGates, frameGuards, guardGates, blk,
    List.length_append, List.length_map, Array.length_toList, hwf.base_wf.ands_sz,
    List.length_range, List.length_cons, List.length_nil, Nat.zero_add]

theorem gates_length {g : Aiger19} (hwf : g.Wf) (i k : Nat) :
    (gates g i k).length = (k + 1) * blk g := length_flatMap_range _ _ (frameGates_length hwf i k) _

theorem gates_getElem? {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (ht : t ≤ k)
    (hj : j < blk g) : (gates g i k)[t * blk g + j]? = (frameGates g i k t)[j]? :=
  getElem?_flatMap_range _ _ (frameGates_length hwf i k) _ _ _ (Nat.lt_succ_of_le ht) hj

private theorem frameAnds_len {g : Aiger19} (hwf : g.Wf) (k lm t) :
    (frameAnds g k lm t).length = g.base.A := by
  simp only [frameAnds, andGates, List.length_map, Array.length_toList, hwf.base_wf.ands_sz]
private theorem frameGuards_len (g : Aiger19) (k lm t gin) :
    (frameGuards g k lm t gin).length = g.cons.size := by
  simp only [frameGuards, guardGates, List.length_map, List.length_range]

theorem frameGates_and {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (hj : j < g.base.ands.size) :
    (frameGates g i k t)[j]? = some (remapAt g k (lmapAt g k t) t g.base.ands[j].1,
      remapAt g k (lmapAt g k t) t g.base.ands[j].2) := by
  have hjA : j < g.base.A := hwf.base_wf.ands_sz ▸ hj; unfold frameGates
  rw [List.getElem?_append_left (by
        rw [List.length_append, frameAnds_len hwf, frameGuards_len]
        exact Nat.lt_of_lt_of_le hjA (Nat.le_add_right _ _)),
      List.getElem?_append_left (by rw [frameAnds_len hwf]; exact hjA)]
  simp only [frameAnds, andGates, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hj, Option.map_some]

theorem frameGates_guard {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (hj : j < g.cons.size) :
    (frameGates g i k t)[g.base.A + j]? =
      some (if j = 0 then guardIn g k t else UInt32.ofNat (2 * (base g k t + g.base.A + j - 1)),
        remapAt g k (lmapAt g k t) t (g.cons.getD j 0)) := by
  unfold frameGates
  rw [List.getElem?_append_left (by
        rw [List.length_append, frameAnds_len hwf, frameGuards_len]
        exact Nat.add_lt_add_left hj _),
      List.getElem?_append_right (by rw [frameAnds_len hwf]; exact Nat.le_add_right _ _),
      frameAnds_len hwf, Nat.add_sub_cancel_left]
  simp only [frameGuards, guardGates, List.getElem?_map, List.getElem?_range hj, Option.map_some]

theorem frameGates_bad {g : Aiger19} (hwf : g.Wf) {i k t : Nat} :
    (frameGates g i k t)[g.base.A + g.cons.size]? =
      some (frameBad g i k (lmapAt g k t) t (guardIn g k t)) := by
  unfold frameGates
  rw [List.getElem?_append_right (by
        rw [List.length_append, frameAnds_len hwf, frameGuards_len]; exact Nat.le_refl _),
      List.length_append, frameAnds_len hwf, frameGuards_len, Nat.sub_self]; rfl

theorem base_add_blk_le {g : Aiger19} {k t : Nat} (ht : t ≤ k) :
    base g k t + blk g ≤ nPi g k + 1 + (k + 1) * blk g := by
  have h := Nat.mul_le_mul_right (blk g) (Nat.succ_le_succ ht)
  rw [Nat.succ_mul] at h; unfold base; rw [Nat.add_assoc]; exact Nat.add_le_add_left h _

private theorem base_add_AC_le (g : Aiger19) (k t : Nat) :
    base g k t + g.base.A + g.cons.size ≤ base g k t + blk g := by
  unfold blk; rw [← Nat.add_assoc (base g k t), ← Nat.add_assoc (base g k t)]; exact Nat.le_succ _

theorem base_succ (g : Aiger19) (k t : Nat) : base g k (t + 1) = base g k t + blk g := by
  unfold base; rw [Nat.succ_mul, ← Nat.add_assoc]

theorem pib_add_le {g : Aiger19} {k t : Nat} (ht : t ≤ k) : pib g t + g.base.I ≤ base g k t := by
  have h := Nat.mul_le_mul_right g.base.I (Nat.succ_le_succ ht)
  rw [Nat.succ_mul] at h; unfold pib base nPi; rw [Nat.add_assoc 1, Nat.add_comm 1]
  exact Nat.le_trans (Nat.add_le_add_right h 1)
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ g.base.L) 1) (Nat.le_add_right _ _))

/-! ### Literal helpers -/

theorem cons_getD_bd {g : Aiger19} (hwf : g.Wf) (j : Nat) :
    (g.cons.getD j 0).toNat ≤ 2 * g.base.M + 1 := by
  unfold Array.getD; split; exact hwf.cons_bd _ _; exact Nat.zero_le _

theorem badLits_getD_bd {g : Aiger19} (hwf : g.Wf) (j : Nat) :
    (g.badLits.getD j 0).toNat ≤ 2 * g.base.M + 1 := by
  unfold Array.getD; split; exact hwf.badLits_bd _ _; exact Nat.zero_le _

/-- Frame-`t` literal of source variable `v` (polarity bit cleared). -/
def nodeLit (I L : Nat) (lm : Array UInt32) (pib base v : Nat) : UInt32 :=
  if v = 0 then 0
  else if v ≤ I then UInt32.ofNat (2 * (pib + v - 1))
  else if v ≤ I + L then lm.getD (v - I - 1) 0
  else UInt32.ofNat (2 * (base + v - I - L - 1))

theorem remap_eq (I L : Nat) (lm : Array UInt32) (pib base : Nat) (l : UInt32) :
    remap I L lm pib base l = nodeLit I L lm pib base (l >>> 1).toNat ^^^ (l &&& 1) := by
  unfold remap nodeLit; dsimp only; split
  · exact (u32_zero_xor _).symm
  · split; rfl; split <;> rfl

private theorem nodeLit_lsr_lt {I L : Nat} {lm : Array UInt32} {pib base v j : Nat}
    (hv : v < I + L + 1 + j) (hb : 0 < base) (hpib : pib + I ≤ base)
    (hlm : ∀ j, (lm.getD j 0 >>> 1).toNat < base) :
    (nodeLit I L lm pib base v >>> 1).toNat < base + j := by
  unfold nodeLit; split
  · rw [u32_zero_lsr1]; exact Nat.lt_of_lt_of_le hb (Nat.le_add_right base j)
  · next hv0 =>
    split
    · next hI =>
      exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _)
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (add_sub1_lt (Nat.pos_of_ne_zero hv0) hI) hpib)
          (Nat.le_add_right base j))
    · split
      · exact Nat.lt_of_lt_of_le (hlm _) (Nat.le_add_right base j)
      · next hgt =>
        exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _)
          (sub_sub_sub1_lt (Nat.lt_of_not_ge hgt) hv)

theorem remapAt_lsr_lt {g : Aiger19} {i k t j : Nat} {lm : Array UInt32} {l : UInt32}
    (hok : ok g i k = true) (ht : t ≤ k) (hj : j ≤ g.base.A)
    (hlm : ∀ j, (lm.getD j 0 >>> 1).toNat < base g k t)
    (hl : (l >>> 1).toNat < g.base.I + g.base.L + 1 + j) :
    (remapAt g k lm t l >>> 1).toNat < base g k t + j := by
  have _ : ok g i k = true ∧ j ≤ g.base.A := ⟨hok, hj⟩
  rw [remapAt, remap_eq, u32_xor_and1_lsr1]
  exact nodeLit_lsr_lt hl (Nat.add_pos_left (Nat.succ_pos _) _) (pib_add_le ht) hlm

theorem guardEnd_lsr_lt {A base C : Nat} {gin : UInt32} (hgin : (gin >>> 1).toNat < base)
    (hbd : 2 * (base + A + C) < 2 ^ 32) :
    (guardEnd A base gin C >>> 1).toNat < base + A + C := by
  have _ := hbd; unfold guardEnd; split
  · exact Nat.lt_of_lt_of_le hgin (Nat.le_trans (Nat.le_add_right _ A) (Nat.le_add_right _ C))
  · next hC =>
    exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _)
      (sub1_lt_of_pos (Nat.add_pos_right _ (Nat.pos_of_ne_zero hC)))

theorem lmapAt_lsr_lt {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true) :
    ∀ t, t ≤ k → ∀ j, ((lmapAt g k t).getD j 0 >>> 1).toNat < base g k t
  | 0, _, j => by
    have h0b : 0 < base g k 0 := Nat.add_pos_left (Nat.succ_pos _) _
    simp only [lmapAt, lmap0, lmap0Of]
    by_cases hj : j < g.base.latchReset.size
    · rw [aig_array_ofFn_getD_lt _ _ hj]
      cases g.base.latchReset[j] with
      | zero => rw [lmap0Lit, u32_zero_lsr1]; exact h0b
      | one => rw [lmap0Lit, u32_one_lsr1]; exact h0b
      | undef =>
        have hlt : 1 + (k + 1) * g.base.I + j < base g k 0 := by
          unfold base nPi; rw [Nat.zero_mul, Nat.add_zero, Nat.add_comm 1,
            Nat.add_right_comm ((k + 1) * g.base.I) 1 j]
          exact Nat.add_lt_add_right (Nat.add_lt_add_left (hwf.base_wf.latchReset_sz ▸ hj) _) 1
        exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _) hlt
    · rw [aig_array_getD_of_size_le (by rw [Array.size_ofFn]; exact Nat.le_of_not_lt hj),
        u32_zero_lsr1]; exact h0b
  | t + 1, ht, j => by
    have ih := lmapAt_lsr_lt hwf hok t (Nat.le_of_succ_le ht)
    simp only [lmapAt, lmapNext]; rw [base_succ]
    by_cases hj : j < g.base.latchNext.size
    · rw [aig_array_getD_eq_getElem (by rw [Array.size_map]; exact hj), Array.getElem_map]
      exact Nat.lt_of_lt_of_le (remapAt_lsr_lt (l := g.base.latchNext[j]) hok (Nat.le_of_succ_le ht)
        (Nat.le_refl _) ih (u32_lsr1_lt_M1 (hwf.base_wf.latchNext_bd j hj)))
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) _)
    · rw [aig_array_getD_of_size_le (by rw [Array.size_map]; exact Nat.le_of_not_lt hj),
        u32_zero_lsr1]; exact Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _

theorem guardIn_lsr_lt {g : Aiger19} {i k : Nat} (hok : ok g i k = true) :
    ∀ t, t ≤ k → (guardIn g k t >>> 1).toNat < base g k t
  | 0, _ => by rw [guardIn, u32_one_lsr1]; exact Nat.add_pos_left (Nat.succ_pos _) _
  | t + 1, ht => by
    have ht' := Nat.le_of_succ_le ht
    rw [guardIn, guardOut, base_succ]
    exact Nat.lt_of_lt_of_le (guardEnd_lsr_lt (A := g.base.A) (C := g.cons.size)
      (guardIn_lsr_lt hok t ht') (two_mul_le_lt_u32
        (Nat.le_trans (base_add_AC_le g k t) (base_add_blk_le ht')) (ok_iff.1 hok).2.2))
      (base_add_AC_le g k t)

private theorem frameGates_lsr_lt {g : Aiger19} (hwf : g.Wf) {i k t j : Nat}
    (hok : ok g i k = true) (ht : t ≤ k) (hj : j < blk g) {a b : UInt32}
    (hab : (frameGates g i k t)[j]? = some (a, b)) :
    (a >>> 1).toNat < base g k t + j ∧ (b >>> 1).toNat < base g k t + j := by
  have hlm := lmapAt_lsr_lt hwf hok t ht; have hgin := guardIn_lsr_lt hok t ht
  by_cases hjA : j < g.base.A
  · have hjSz : j < g.base.ands.size := hwf.base_wf.ands_sz.symm ▸ hjA
    rw [frameGates_and hwf hjSz] at hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
    have hw := hwf.base_wf.ands_wf j hjSz
    exact ⟨remapAt_lsr_lt hok ht (Nat.le_of_lt hjA) hlm hw.1,
      remapAt_lsr_lt hok ht (Nat.le_of_lt hjA) hlm hw.2.1⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = g.base.A + j' :=
      ⟨j - g.base.A, (Nat.add_sub_of_le (Nat.le_of_not_lt hjA)).symm⟩
    have hbd := remapAt_lsr_lt (l := g.cons.getD j' 0) hok ht (Nat.le_refl _) hlm
      (u32_lsr1_lt_M1 (cons_getD_bd hwf j'))
    by_cases hjC : j' < g.cons.size
    · rw [frameGates_guard hwf hjC] at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
      refine ⟨?_, Nat.lt_of_lt_of_le hbd (Nat.add_le_add_left (Nat.le_add_right _ j') _)⟩
      split
      · exact Nat.lt_of_lt_of_le hgin (Nat.le_add_right _ _)
      · next hj0 =>
        rw [← Nat.add_assoc]
        exact Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _)
          (sub1_lt_of_pos (Nat.add_pos_right _ (Nat.pos_of_ne_zero hj0)))
    · have hjLe : j' ≤ g.cons.size := Nat.le_of_lt_succ
        (Nat.lt_of_add_lt_add_left (by unfold blk at hj; rwa [Nat.add_assoc] at hj))
      obtain rfl : j' = g.cons.size := eq_of_le_and_not_lt hjLe hjC
      rw [frameGates_bad hwf] at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
      have hgLt := guardEnd_lsr_lt (A := g.base.A) (C := g.cons.size) hgin
        (two_mul_le_lt_u32 (Nat.le_trans (base_add_AC_le g k t) (base_add_blk_le ht))
          (ok_iff.1 hok).2.2)
      have hbLt := remapAt_lsr_lt (l := g.badLits.getD i 0) hok ht (Nat.le_refl _) hlm
        (u32_lsr1_lt_M1 (badLits_getD_bd hwf i))
      exact ⟨Nat.add_assoc (base g k t) g.base.A g.cons.size ▸ hgLt,
        Nat.lt_of_lt_of_le hbLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem aig_wf {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true) : (aig g i k).Wf := by
  intro n hn
  have hsz : n < (k + 1) * blk g := by
    dsimp only [aig] at hn; rw [List.size_toArray, gates_length hwf] at hn; exact hn
  have hblk : 0 < blk g := Nat.succ_pos _
  have hn' : n = n / blk g * blk g + n % blk g := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (blk g)).symm
  have ht : n / blk g ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hblk).2 hsz)
  have hj : n % blk g < blk g := Nat.mod_lt _ hblk
  have hget : (aig g i k).nodes[n]? = (frameGates g i k (n / blk g))[n % blk g]? := by
    simp only [aig, List.getElem?_toArray]; conv => lhs; rw [hn']
    exact gates_getElem? hwf ht hj
  rw [show (aig g i k).A + 1 + n = base g k (n / blk g) + n % blk g by
    dsimp only [aig, base]; rw [Nat.add_assoc (nPi g k + 1), ← hn']]
  exact frameGates_lsr_lt hwf hok ht hj (hget ▸ Array.getElem?_eq_getElem hn)

/-! ### Frame semantics -/

theorem aig_getElem?_and {g : Aiger19} (hwf : g.Wf) {i k t j : Nat} (ht : t ≤ k)
    (hj : j < g.base.ands.size) :
    (aig g i k).nodes[t * blk g + j]? = some (remapAt g k (lmapAt g k t) t g.base.ands[j].1,
      remapAt g k (lmapAt g k t) t g.base.ands[j].2) := by
  simp only [aig, List.getElem?_toArray]
  rw [gates_getElem? hwf ht (Nat.lt_of_lt_of_le (hwf.base_wf.ands_sz ▸ hj)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))]
  exact frameGates_and hwf hj

theorem remap_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool)
    (hlm : ∀ j : Fin g.base.L, (aig g i k).evalLit ρ ((lmapAt g k t).getD j.val 0) =
      stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t j) :
    ∀ l : UInt32, (l >>> 1).toNat ≤ g.base.M →
      (aig g i k).evalLit ρ (remapAt g k (lmapAt g k t) t l) =
        g.base.evalLit (trOf g ρ t)
          (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) l := by
  have hPwf := aig_wf hwf hok; have hsrc := AigerSeq.toAig_wf hwf.base_wf
  have h2 := (ok_iff.1 hok).2.2
  have h4 := Nat.mul_le_mul_right g.base.I (Nat.succ_le_succ ht); rw [Nat.succ_mul] at h4
  suffices H : ∀ v, v ≤ g.base.M → (aig g i k).evalLit ρ
      (nodeLit g.base.I g.base.L (lmapAt g k t) (pib g t) (base g k t) v) =
      g.base.toAig.evalNode (AigerSeq.aigEnv (trOf g ρ t)
        (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)) v by
    intro l hl; rw [remapAt, remap_eq, evalLit_xor_and_one, H _ hl]
    unfold AigerSeq.evalLit Aig.evalLit; cases ((l &&& 1) != 0) <;> rfl
  intro v; induction v using Nat.strongRecOn with
  | _ v ih =>
  intro hv; unfold nodeLit; split
  · next h0 => subst h0; rw [Aig.evalLit_zero, Aig.evalNode_zero]
  · next h0 =>
    have h1v := Nat.pos_of_ne_zero h0; split
    · next hI =>
      have hPiLe : pib g t + v - 1 ≤ nPi g k := by
        unfold pib nPi
        rw [show 1 + t * g.base.I + v - 1 = t * g.base.I + v by
          rw [Nat.add_comm 1, Nat.add_right_comm, Nat.add_sub_cancel]]
        exact Nat.le_trans (Nat.add_le_add_left hI _) (Nat.le_trans h4 (Nat.le_add_right _ _))
      have hPi1 : 1 ≤ pib g t + v - 1 := by
        unfold pib; rw [Nat.add_sub_assoc h1v]
        exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
      have h2m := two_mul_le_lt_u32
        (Nat.le_trans hPiLe (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))) h2
      rw [evalLit_atom_two_mul _ _ hPi1 hPiLe h2m,
        Aig.evalNode_atom _ _ h1v (Nat.le_trans hI (Nat.le_add_right _ _)), aigEnv_pi_eq _ _ h1v hI]
      exact congrArg ρ (Nat.add_sub_assoc h1v (pib g t))
    · split
      · next hI hL =>
        have hI1 : g.base.I + 1 ≤ v := Nat.lt_of_not_ge hI
        have hvL : v - g.base.I - 1 < g.base.L :=
          (Nat.sub_sub v g.base.I 1).symm ▸ Nat.sub_lt_left_of_lt_add hI1
            (Nat.add_right_comm g.base.I g.base.L 1 ▸ Nat.lt_succ_of_le hL)
        rw [hlm ⟨v - g.base.I - 1, hvL⟩, Aig.evalNode_atom _ _ h1v hL]
        have hEnv := aigEnv_latch_eq (L := g.base.L) (trOf g ρ t)
          (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) hI1 hL
        exact (congrArg (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)
          (Fin.ext (Nat.sub_sub v g.base.I 1))).trans hEnv.symm
      · next hI hL =>
        have hIL1 : g.base.I + g.base.L + 1 ≤ v := Nat.lt_of_not_ge hL
        obtain ⟨j, rfl⟩ : ∃ j, v = g.base.I + g.base.L + 1 + j :=
          ⟨v - (g.base.I + g.base.L + 1), (Nat.add_sub_of_le hIL1).symm⟩
        have hjA : j < g.base.A := (Nat.add_sub_cancel_left _ j) ▸
          Nat.sub_lt_left_of_lt_add hIL1
            (Nat.add_right_comm (g.base.I + g.base.L) g.base.A 1 ▸ Nat.lt_succ_of_le hv)
        have hj : j < g.base.ands.size := hwf.base_wf.ands_sz.symm ▸ hjA
        have hnode : base g k t + (g.base.I + g.base.L + 1 + j) - g.base.I - g.base.L - 1 =
            (aig g i k).A + 1 + (t * blk g + j) := by
          dsimp only [aig, base]
          rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc g.base.I g.base.L 1,
            Nat.add_sub_assoc (Nat.le_add_right _ j), Nat.add_sub_cancel_left,
            Nat.add_assoc (nPi g k + 1)]
        have h2m : 2 * (base g k t + (g.base.I + g.base.L + 1 + j) - g.base.I - g.base.L - 1) <
            2 ^ 32 := two_mul_le_lt_u32 (by
          rw [hnode]; dsimp only [aig]
          exact Nat.add_le_add_left (Nat.le_of_lt (mul_add_lt_mul (Nat.lt_succ_of_le ht)
            (Nat.lt_of_lt_of_le hjA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))) _) h2
        rw [evalNode_ofNat2_eq _ _ _ h2m, hnode,
          evalNode_of_getElem? hPwf ρ (aig_getElem?_and hwf ht hj),
          show g.base.I + g.base.L + 1 + j = g.base.toAig.A + 1 + j from rfl,
          Aig.evalNode_gate hsrc _ hj]
        have key {l : UInt32} (hl : (l >>> 1).toNat < g.base.I + g.base.L + 1 + j) :
            (aig g i k).evalLit ρ (remapAt g k (lmapAt g k t) t l) =
              g.base.toAig.evalLit (AigerSeq.aigEnv (trOf g ρ t)
                (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)) l := by
          rw [remapAt, remap_eq, evalLit_xor_and_one, ih _ hl (Nat.le_trans (Nat.le_of_lt hl) hv)]
          unfold Aig.evalLit; cases ((l &&& 1) != 0) <;> rfl
        have hw := hwf.base_wf.ands_wf j hj; rw [key hw.1, key hw.2.1]; rfl

theorem lmapAt_eval {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true)
    (ρ : Nat → Bool) : ∀ t, t ≤ k → ∀ j : Fin g.base.L,
      (aig g i k).evalLit ρ ((lmapAt g k t).getD j.val 0) =
        stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t j
  | 0, _, j => by
    have hj : j.val < g.base.latchReset.size := hwf.base_wf.latchReset_sz.symm ▸ j.isLt
    simp only [lmapAt, lmap0, lmap0Of, stateAt, initOf, hj, aig_array_ofFn_getD_lt,
      aig_array_getD_eq_getElem, Fin.getElem_fin]
    cases g.base.latchReset[j.val] with
    | zero => exact Aig.evalLit_zero _ _
    | one => exact Aig.evalLit_one _ _
    | undef =>
      have hle : 1 + (k + 1) * g.base.I + j.val ≤ (aig g i k).A := by
        dsimp only [aig, nPi]
        rw [Nat.add_comm 1, Nat.add_right_comm ((k + 1) * g.base.I) 1 j.val]
        exact Nat.add_le_add_left j.isLt _
      exact evalLit_atom_two_mul _ _ (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _))
        hle (two_mul_le_lt_u32
          (Nat.le_trans hle (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
          (ok_iff.1 hok).2.2)
  | t + 1, ht, j => by
    have ht' := Nat.le_of_succ_le ht
    have hj : j.val < g.base.latchNext.size := hwf.base_wf.latchNext_sz.symm ▸ j.isLt
    simp only [lmapAt, lmapNext, stateAt_succ, AigerSeq.toSeqCircuit]
    rw [aig_array_getD_eq_getElem (by rw [Array.size_map]; exact hj), Array.getElem_map,
      aig_array_getD_eq_getElem hj]
    exact remap_eval hwf hok ht' ρ (lmapAt_eval hwf hok ρ t ht') g.base.latchNext[j.val]
      (u32_lsr1_le_of_toNat_le (hwf.base_wf.latchNext_bd j hj))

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
  have hget : (aig g i k).nodes[t * blk g + (g.base.A + j)]? = some
      (if j = 0 then guardIn g k t else UInt32.ofNat (2 * (base g k t + g.base.A + j - 1)),
        remapAt g k (lmapAt g k t) t (g.cons.getD j 0)) := by
    simp only [aig, List.getElem?_toArray]
    rw [gates_getElem? hwf ht (Nat.lt_succ_of_lt (Nat.add_lt_add_left hj g.base.A))]
    exact frameGates_guard hwf hj
  have hev := evalNode_of_getElem? (aig_wf hwf hok) ρ hget
  rw [show (aig g i k).A + 1 + (t * blk g + (g.base.A + j)) = base g k t + g.base.A + j by
    dsimp only [aig, base]; rw [← Nat.add_assoc, ← Nat.add_assoc]] at hev
  rw [hev, remap_eval hwf hok ht ρ (lmapAt_eval hwf hok ρ t ht) (g.cons.getD j 0)
    (u32_lsr1_le_of_toNat_le (cons_getD_bd hwf j))]

theorem guard_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) (j : Nat) (hj : j < g.cons.size) :
    (aig g i k).evalNode ρ (base g k t + g.base.A + j) = true ↔
      (aig g i k).evalLit ρ (guardIn g k t) = true ∧ ∀ j' ≤ j, g.base.evalLit (trOf g ρ t)
        (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t) (g.cons.getD j' 0) = true := by
  induction j with
  | zero =>
    rw [guard_step hwf hok ht ρ hj]; simp only [↓reduceIte, Bool.and_eq_true]
    exact ⟨fun ⟨hg, hc⟩ => ⟨hg, fun j' hj' => Nat.eq_zero_of_le_zero hj' ▸ hc⟩,
      fun ⟨hg, hc⟩ => ⟨hg, hc 0 (Nat.le_refl 0)⟩⟩
  | succ j ih =>
    rw [guard_step hwf hok ht ρ hj]; simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true]
    have e : base g k t + g.base.A + (j + 1) - 1 = base g k t + g.base.A + j := by
      rw [← Nat.add_assoc (base g k t + g.base.A), Nat.add_sub_cancel]
    have h2m : 2 * (base g k t + g.base.A + (j + 1) - 1) < 2 ^ 32 := two_mul_le_lt_u32 (by
      rw [e]; exact Nat.le_trans (Nat.le_trans
        (Nat.add_le_add_left (Nat.le_of_lt (Nat.lt_of_succ_lt hj)) _) (base_add_AC_le g k t))
        (base_add_blk_le ht)) (ok_iff.1 hok).2.2
    rw [evalNode_ofNat2_eq _ _ _ h2m, e, ih (Nat.lt_of_succ_lt hj), and_assoc]
    exact ⟨fun ⟨hg, hc, hl⟩ => ⟨hg, fun j' hj' => if hjj : j' ≤ j then hc j' hjj
        else eq_of_le_and_not_lt hj' (fun hlt => hjj (Nat.le_of_lt_succ hlt)) ▸ hl⟩,
      fun ⟨hg, hc⟩ => ⟨hg, fun j' hj' => hc j' (Nat.le_succ_of_le hj'), hc (j + 1) (Nat.le_refl _)⟩⟩

theorem guardOut_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) :
    (aig g i k).evalLit ρ (guardOut g k t (guardIn g k t)) = true ↔
      (aig g i k).evalLit ρ (guardIn g k t) = true ∧ ConsAt g k ρ t := by
  unfold guardOut guardEnd ConsAt; split
  · next hC =>
    exact ⟨fun h => ⟨h, fun _ hj => absurd (hC ▸ hj) (Nat.not_lt_zero _)⟩, fun h => h.1⟩
  · next hC =>
    have hpos := Nat.pos_of_ne_zero hC
    have h2m := two_mul_le_lt_u32 (Nat.le_trans (Nat.le_trans (Nat.sub_le _ 1)
      (base_add_AC_le g k t)) (base_add_blk_le ht)) (ok_iff.1 hok).2.2
    rw [evalNode_ofNat2_eq _ _ _ h2m, Nat.add_sub_assoc hpos,
      guard_eval hwf hok ht ρ _ (sub1_lt_of_pos hpos)]
    exact ⟨fun ⟨hg, hc⟩ => ⟨hg, fun j hj => hc j (Nat.le_sub_one_of_lt hj)⟩,
      fun ⟨hg, hc⟩ => ⟨hg, fun j hj => hc j (Nat.lt_of_le_of_lt hj (sub1_lt_of_pos hpos))⟩⟩

theorem guardIn_eval {g : Aiger19} (hwf : g.Wf) {i k : Nat} (hok : ok g i k = true)
    (ρ : Nat → Bool) : ∀ t, t ≤ k →
      ((aig g i k).evalLit ρ (guardIn g k t) = true ↔ ∀ t' < t, ConsAt g k ρ t')
  | 0, _ => by
    rw [guardIn, Aig.evalLit_one]
    exact ⟨fun _ _ ht' => absurd ht' (Nat.not_lt_zero _), fun _ => rfl⟩
  | t + 1, ht => by
    have ht' := Nat.le_of_succ_le ht
    rw [guardIn, guardOut_eval hwf hok ht' ρ, guardIn_eval hwf hok ρ t ht', forall_lt_succ_iff]

/-- Output `o_t` fires iff all constraints held on cycles `0 .. t` and `bad_i` holds on `t`. -/
theorem out_eval {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (ρ : Nat → Bool) :
    (aig g i k).evalLit ρ (outLit g k t) = true ↔ (∀ t' ≤ t, ConsAt g k ρ t') ∧
      g.base.evalLit (trOf g ρ t) (stateAt g.base.toSeqCircuit (initOf g k ρ) (trOf g ρ) t)
        (g.badLits.getD i 0) = true := by
  have hget : (aig g i k).nodes[t * blk g + (g.base.A + g.cons.size)]? = some
      (guardOut g k t (guardIn g k t), remapAt g k (lmapAt g k t) t (g.badLits.getD i 0)) := by
    simp only [aig, List.getElem?_toArray]
    rw [gates_getElem? hwf ht (Nat.lt_succ_self _)]; exact frameGates_bad hwf
  have hnode : base g k t + blk g - 1 =
      (aig g i k).A + 1 + (t * blk g + (g.base.A + g.cons.size)) := by
    dsimp only [aig, base, blk]
    rw [← Nat.add_assoc (nPi g k + 1 + t * _), Nat.add_sub_cancel, Nat.add_assoc (nPi g k + 1)]
  have h2m := two_mul_le_lt_u32 (Nat.le_trans (Nat.sub_le _ 1) (base_add_blk_le ht))
    (ok_iff.1 hok).2.2
  rw [outLit, evalNode_ofNat2_eq _ _ _ h2m, hnode, evalNode_of_getElem? (aig_wf hwf hok) ρ hget,
    remap_eval hwf hok ht ρ (lmapAt_eval hwf hok ρ t ht) _
      (u32_lsr1_le_of_toNat_le (badLits_getD_bd hwf i)),
    Bool.and_eq_true, guardOut_eval hwf hok ht ρ, guardIn_eval hwf hok ρ t ht, forall_le_iff]

/-! ### Witness encoding -/

private theorem all_getD_iff {f : UInt32 → Prop} (a : Array UInt32) :
    (∀ j < a.size, f (a.getD j 0)) ↔ ∀ c ∈ a.toList, f c :=
  ⟨fun h c hc => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < a.size := Array.length_toList ▸ hj
    have h' := h j hj'; rw [aig_array_getD_eq_getElem hj'] at h'
    exact Array.getElem_toList (h := hj) ▸ h',
   fun h j hj => by
    rw [aig_array_getD_eq_getElem hj]
    exact h a[j] (Array.getElem_toList (h := Array.length_toList.symm ▸ hj) ▸
      List.getElem_mem (Array.length_toList.symm ▸ hj))⟩

theorem initOk_initOf (g : Aiger19) (k : Nat) (ρ : Nat → Bool) :
    g.base.toSeqCircuit.initOk (initOf g k ρ) := fun j => by
  dsimp only [AigerSeq.toSeqCircuit, initOf]
  cases g.base.latchReset.getD j.val .undef <;> first | rfl | trivial

/-- `CEC2` input assignment encoding initial state `s0` and input trace `tr`. -/
def encEnv (g : Aiger19) (k : Nat) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I)
    (n : Nat) : Bool :=
  if h : 1 ≤ n ∧ n ≤ (k + 1) * g.base.I then
    tr ((n - 1) / g.base.I) ⟨(n - 1) % g.base.I, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le h.1 (Nat.mul_zero (k + 1) ▸ h0 ▸ h.2)))⟩
  else if h' : (k + 1) * g.base.I < n ∧ n ≤ (k + 1) * g.base.I + g.base.L then
    s0 ⟨n - 1 - (k + 1) * g.base.I,
      (Nat.add_comm ((k + 1) * g.base.I) 1 ▸ Nat.sub_sub n 1 ((k + 1) * g.base.I)).symm ▸
        Nat.sub_lt_left_of_lt_add h'.1
          (Nat.add_right_comm ((k + 1) * g.base.I) g.base.L 1 ▸ Nat.lt_succ_of_le h'.2)⟩
  else false

theorem trOf_encEnv {g : Aiger19} {k t : Nat} (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I)
    (ht : t ≤ k) : trOf g (encEnv g k s0 tr) t = tr t := funext fun v => by
  have hv := v.isLt; have hI : 0 < g.base.I := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have hm := Nat.mul_le_mul_right g.base.I (Nat.succ_le_succ ht); rw [Nat.succ_mul] at hm
  unfold trOf encEnv pib
  have e1 : 1 + t * g.base.I + v.val - 1 = v.val + t * g.base.I := by
    rw [Nat.add_comm 1, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_comm]
  have hIn : 1 ≤ 1 + t * g.base.I + v.val ∧ 1 + t * g.base.I + v.val ≤ (k + 1) * g.base.I :=
    ⟨Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _), by
      rw [Nat.add_comm 1, Nat.add_right_comm (t * g.base.I) 1 v.val]
      exact Nat.le_trans (Nat.add_le_add_left hv _) hm⟩
  rw [dite_eq_left hIn]
  have hd : (1 + t * g.base.I + v.val - 1) / g.base.I = t := by
    rw [e1, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hv, Nat.zero_add]
  have hmod : (1 + t * g.base.I + v.val - 1) % g.base.I = v.val := by
    rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have key : ∀ (a : Nat) (b : Fin g.base.I), a = t → b = v → tr a b = tr t v := by
    intro a b h1 h2; subst h1; subst h2; rfl
  exact key _ _ hd (Fin.ext hmod)

theorem initOf_encEnv {g : Aiger19} {k : Nat} {s0 : Bits g.base.L} (tr : Nat → Bits g.base.I)
    (h : g.base.toSeqCircuit.initOk s0) : initOf g k (encEnv g k s0 tr) = s0 := funext fun j => by
  have hinit := h j; unfold initOf; split
  · next hc => rw [hc] at hinit; exact hinit.symm
  · next hc => rw [hc] at hinit; exact hinit.symm
  · unfold encEnv
    have hGt : (k + 1) * g.base.I < 1 + (k + 1) * g.base.I + j.val := by
      rw [Nat.add_comm 1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    have hn1 : ¬ (1 ≤ 1 + (k + 1) * g.base.I + j.val ∧
        1 + (k + 1) * g.base.I + j.val ≤ (k + 1) * g.base.I) := fun h1 => Nat.not_le_of_gt hGt h1.2
    have h2 : (k + 1) * g.base.I < 1 + (k + 1) * g.base.I + j.val ∧
        1 + (k + 1) * g.base.I + j.val ≤ (k + 1) * g.base.I + g.base.L :=
      ⟨hGt, by rw [Nat.add_comm 1, Nat.add_right_comm]; exact Nat.add_le_add_left j.isLt _⟩
    rw [dite_eq_right hn1, dite_eq_left h2]
    exact congrArg s0 (Fin.ext (by
      rw [Fin.val_mk, Nat.add_comm 1, Nat.add_right_comm, Nat.add_sub_cancel,
        Nat.add_sub_cancel_left]))

theorem stateAt_encEnv {g : Aiger19} {k t : Nat} {s0 : Bits g.base.L}
    (tr : Nat → Bits g.base.I) (h : g.base.toSeqCircuit.initOk s0) (ht : t ≤ k) :
    stateAt g.base.toSeqCircuit (initOf g k (encEnv g k s0 tr)) (trOf g (encEnv g k s0 tr)) t =
      stateAt g.base.toSeqCircuit s0 tr t := by
  rw [initOf_encEnv tr h]
  exact stateAt_congr_lt _ _ t (fun j hj => trOf_encEnv s0 tr (Nat.le_trans (Nat.le_of_lt hj) ht))

/-- A firing output yields a reachable bad state. -/
theorem bad_of_out {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) {ρ : Nat → Bool} (h : (aig g i k).evalLit ρ (outLit g k t) = true) :
    g.BadReachableAt i t := by
  have hi := (ok_iff.1 hok).1; obtain ⟨hc, hb⟩ := (out_eval hwf hok ht ρ).1 h
  exact ⟨hi, initOf g k ρ, trOf g ρ, initOk_initOf g k ρ,
    fun t' ht' => (all_getD_iff g.cons).1 (hc t' ht'), aig_array_getD_eq_getElem hi ▸ hb⟩

/-- A reachable bad state yields an assignment firing the output. -/
theorem out_of_bad {g : Aiger19} (hwf : g.Wf) {i k t : Nat} (hok : ok g i k = true)
    (ht : t ≤ k) (h : g.BadReachableAt i t) :
    ∃ ρ, (aig g i k).evalLit ρ (outLit g k t) = true := by
  obtain ⟨hi, s0, tr, hinit, hcons, hbad⟩ := h
  refine ⟨encEnv g k s0 tr, (out_eval hwf hok ht _).2 ⟨fun t' ht' => ?_, ?_⟩⟩
  · unfold ConsAt
    rw [trOf_encEnv s0 tr (Nat.le_trans ht' ht), stateAt_encEnv tr hinit (Nat.le_trans ht' ht)]
    exact (all_getD_iff g.cons).2 (hcons t' ht')
  · rw [trOf_encEnv s0 tr ht, stateAt_encEnv tr hinit ht, aig_array_getD_eq_getElem hi]; exact hbad

end Bmc

/-! ### Monitor circuit -/

namespace Aiger19

theorem consOk_iff (g : Aiger19) (inp : Bits g.base.I) (s : Bits g.base.L) :
    g.consOk inp s = true ↔ ∀ c ∈ g.cons.toList, g.base.evalLit inp s c = true := List.all_eq_true

theorem monitor_next_last (g : Aiger19) (i : Nat) (inp : Bits (g.monitor i).nIn)
    (s : Bits (g.monitor i).nReg) :
    (g.monitor i).nextState inp s (Fin.last g.base.L) =
      (s (Fin.last g.base.L) && g.consOk inp (fun j : Fin g.base.L => s (Fin.castSucc j))) := by
  dsimp only [monitor, Fin.last]; rw [dite_eq_right (Nat.lt_irrefl _)]

theorem monitor_next_castSucc (g : Aiger19) (i : Nat) (inp : Bits (g.monitor i).nIn)
    (s : Bits (g.monitor i).nReg) (j : Fin g.base.L) :
    (g.monitor i).nextState inp s (Fin.castSucc j) =
      g.base.toSeqCircuit.nextState inp (fun j : Fin g.base.L => s (Fin.castSucc j)) j := by
  dsimp only [monitor]; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl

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
  | 0 => ⟨fun h => ⟨h, fun _ ht' => absurd ht' (Nat.not_lt_zero _)⟩, fun h => h.1⟩
  | t + 1 => by
    show (g.monitor i).nextState (tr t) (stateAt (g.monitor i) s0 tr t) (Fin.last g.base.L) =
      true ↔ _
    rw [monitor_next_last, Bool.and_eq_true, monitor_stateAt_ok g i s0 tr t, monitor_stateAt_base,
      and_assoc, forall_lt_succ_iff]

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
  exact Bmc.remap_eval hwf hok ht ρ (Bmc.lmapAt_eval hwf hok ρ t ht) l (u32_lsr1_le_of_toNat_le hl)

/-- `bmcProb` is a well-formed `CEC2` problem. -/
theorem bmcProb_wf {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) : ProbWf p := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp; have h := Bmc.ok_iff.1 hok
  have hlen := Bmc.gates_length hwf i k
  refine ⟨Bmc.aig_wf hwf hok, by dsimp only [Bmc.aig]; rw [List.size_toArray, hlen]; exact h.2.2,
    by simp only [Bmc.outs, List.length_map, List.length_range]; exact Nat.succ_pos k,
    by simp only [Bmc.outs, List.length_map, List.length_range]; exact h.2.1, ?_⟩
  intro q hq; simp only [Bmc.outs, List.mem_map, List.mem_range] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have hlt : Bmc.base g k t + Bmc.blk g - 1 < Bmc.nPi g k + 1 + (k + 1) * Bmc.blk g :=
    Nat.lt_of_lt_of_le (sub1_lt_of_pos (Nat.add_pos_right _ (Nat.succ_pos _)))
      (Bmc.base_add_blk_le (Nat.le_of_lt_succ ht))
  simp only [Bmc.aig, List.size_toArray, hlen, Bmc.outLit]
  exact ⟨Nat.lt_of_le_of_lt (u32_ofNat_two_mul_lsr1_le _) hlt,
    by rw [u32_zero_lsr1]; exact Nat.add_pos_left (Nat.succ_pos _) _⟩

/-- Soundness & completeness of the unrolling: `MiterEquiv ↔ SafeUpTo i k`. -/
theorem bmcProb_equiv_iff {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) : MiterEquiv p.toMiter ↔ g.SafeUpTo i k := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp; unfold MiterEquiv; constructor
  · intro hE t ht hbad
    obtain ⟨ρ, hρ⟩ := Bmc.out_of_bad hwf hok ht hbad
    have h' : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) = (Bmc.aig g i k).evalLit ρ 0 :=
      hE ρ (Bmc.outLit g k t, 0) (by
        simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range]
        exact ⟨t, Nat.lt_succ_of_le ht, rfl⟩)
    rw [Aig.evalLit_zero, hρ] at h'; exact Bool.noConfusion h'
  · intro hS ρ q hq; simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    show (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) = (Bmc.aig g i k).evalLit ρ 0
    rw [Aig.evalLit_zero]
    cases h : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t)
    · rfl
    · exact absurd (Bmc.bad_of_out hwf hok (Nat.le_of_lt_succ ht) h) (hS t (Nat.le_of_lt_succ ht))

/-- A distinguishing input yields a reachable bad state within `k` cycles. -/
theorem bmcProb_nonequiv {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) (hne : MiterNonEquiv p.toMiter) :
    ∃ t ≤ k, g.BadReachableAt i t := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp; obtain ⟨ρ, q, hq, hne⟩ := hne
  simp only [CecProb.toMiter, Bmc.outs, List.mem_map, List.mem_range] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  refine ⟨t, Nat.le_of_lt_succ ht, Bmc.bad_of_out hwf hok (Nat.le_of_lt_succ ht) (ρ := ρ) ?_⟩
  have hne' : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t) ≠ (Bmc.aig g i k).evalLit ρ 0 := hne
  rw [Aig.evalLit_zero] at hne'
  cases h : (Bmc.aig g i k).evalLit ρ (Bmc.outLit g k t); exact absurd h hne'; rfl

/-- `CEC2` round-trip of the canonical BMC encoding. -/
theorem parseCecProb_bmcEnc {g : Aiger19} {i k : Nat} {bs : List UInt8} (hwf : g.Wf)
    (h : bmcEnc g i k = some bs) : parseCecProb bs = bmcProb g i k := by
  unfold bmcEnc at h; cases hp : bmcProb g i k with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact parseCecProb_encodeCecProbOf (bmcProb_wf hwf hp)

/-- Bounded safety is exactly the `(k+1)`-step `k`-induction base condition of the safety
monitor against the constant-`false` circuit. -/
theorem safeUpTo_iff_kIndBase (g : Aiger19) (i k : Nat) :
    g.SafeUpTo i k ↔
      KIndBase (g.monitor i) (zeroCirc g.base.I) rfl rfl (fun _ _ => True) (k + 1) := by
  constructor
  · intro hS sG0 _ inps hinit _ _ _ _ t; refine ⟨?_, trivial⟩; funext o
    show false = (stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.last g.base.L) &&
      g.consOk (padInputs inps t.val)
        (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.castSucc j)) &&
      g.base.evalLit (padInputs inps t.val)
        (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t.val (Fin.castSucc j))
        (g.badLits.getD i 0))
    rw [Aiger19.monitor_stateAt_base]; symm; rw [Bool.eq_false_iff]; intro hv
    simp only [Bool.and_eq_true] at hv; obtain ⟨⟨hok, hc⟩, hb⟩ := hv
    obtain ⟨_, hpast⟩ := (Aiger19.monitor_stateAt_ok g i sG0 (padInputs inps) t.val).1 hok
    have hi : i < g.badLits.size := Nat.lt_of_not_le fun hi => by
      rw [aig_array_getD_of_size_le hi] at hb
      unfold AigerSeq.evalLit at hb; rw [Aig.evalLit_zero] at hb; exact Bool.noConfusion hb
    refine hS t.val (Nat.le_of_lt_succ t.isLt) ⟨hi, fun j => sG0 (Fin.castSucc j),
      padInputs (n := (g.monitor i).nIn) inps, hinit.1, fun t' ht' => ?_,
      aig_array_getD_eq_getElem hi ▸ hb⟩
    exact (Aiger19.consOk_iff _ _ _).1
      (if htt : t' < t.val then hpast t' htt else eq_of_le_and_not_lt ht' htt ▸ hc)
  · rintro hK t ht ⟨hi, s0, tr, hinit, hcons, hbad⟩
    obtain ⟨sG0, hs0, hlast⟩ : ∃ sG0 : Bits (g.monitor i).nReg,
        (fun j => sG0 (Fin.castSucc j)) = s0 ∧ sG0 (Fin.last g.base.L) = true :=
      ⟨fun j => if h : j.val < g.base.L then s0 ⟨j.val, h⟩ else true,
        funext fun j => by simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte],
        by dsimp only [Fin.last]; rw [dite_eq_right (Nat.lt_irrefl _)]⟩
    obtain ⟨inps, hpad⟩ : ∃ inps : Fin (k + 1) → Bits (g.monitor i).nIn,
        ∀ t', t' ≤ k → padInputs inps t' = tr t' :=
      ⟨fun t => tr t.val, fun t' ht' => padInputs_lt _ (Nat.lt_succ_of_le ht')⟩
    have hst (t' : Nat) (ht' : t' ≤ k) :
        stateAt g.base.toSeqCircuit s0 (padInputs (n := (g.monitor i).nIn) inps) t' =
        stateAt g.base.toSeqCircuit s0 tr t' :=
      stateAt_congr_lt _ _ _ fun j hj => hpad j (Nat.le_trans (Nat.le_of_lt hj) ht')
    have h := (hK sG0 (fun j => j.elim0) inps ⟨hs0.symm ▸ hinit, hlast⟩ trivial trivial
      (fun _ => trivial) (fun _ => trivial) ⟨t, Nat.lt_succ_of_le ht⟩).1
    have h0 : false = (stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.last g.base.L) &&
        g.consOk (padInputs (n := (g.monitor i).nIn) inps t)
          (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.castSucc j)) &&
        g.base.evalLit (padInputs (n := (g.monitor i).nIn) inps t)
          (fun j => stateAt (g.monitor i) sG0 (padInputs inps) t (Fin.castSucc j))
          (g.badLits.getD i 0)) := congrFun h ⟨0, Nat.zero_lt_one⟩
    have hokt := (Aiger19.monitor_stateAt_ok g i sG0 (padInputs inps) t).2 ⟨hlast,
      fun t' ht' => by
        have ht'le := Nat.le_trans (Nat.le_of_lt ht') ht
        rw [hs0, hpad t' ht'le, hst t' ht'le]
        exact (Aiger19.consOk_iff _ _ _).2 (hcons t' (Nat.le_of_lt ht'))⟩
    rw [Aiger19.monitor_stateAt_base, hs0, hokt, hpad t ht, hst t ht,
      (Aiger19.consOk_iff _ _ _).2 (hcons t (Nat.le_refl _)),
      aig_array_getD_eq_getElem hi, hbad] at h0
    exact Bool.noConfusion h0

end

end LeanQbe.T.Examples.Cec.Seq
