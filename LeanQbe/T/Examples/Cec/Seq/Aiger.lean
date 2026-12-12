/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.CircuitLib.AigStrash
public import LeanQbe.T.Examples.CircuitLib.Aiger19
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Pure-Lean Binary AIGER 1.0/1.9 Sequential Semantics & `RMAP1` Specification (`Cec.Seq.Aiger`)

Re-exports the canonical binary AIGER 1.0/1.9 data types and parsers (`LatchReset`, `AigerSeq`,
`AigerSeq.Wf`, `AigerHdr`, `parseAigerHdr`, `parseAigerSeq`, `parseAigerSeq_wf`) from
`CircuitLib.Aiger19`, attaches `SeqCircuit` semantics (`AigerSeq.toSeqCircuit`, `evalComb`), and
defines the register-correspondence format `RMAP1` (`RMapEntry`, `RMap`, `parseRMap`,
`parseRMap_wf`) and shared little-endian `u32LE`/`rd32LE` round-trip lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

export LeanQbe.T.Examples.CircuitLib.AigStrash (aigerMaxM)

export LeanQbe.T.Examples.CircuitLib.Aiger19
  (parseDecAux parseDec parseCh parseVarintAux parseVarint
   parseAigerHdr parseLatchesAux parseAigOutsAux parseAigAndsAux parseAigerSeq
   parseLatchesAux_wf parseAigOutsAux_wf parseAigAndsAux_wf parseAigerSeq_wf
   parseDecAux_step parseVarintAux_step parseLatchesAux_step parseAigAndsAux_step)

namespace AigerSeq

/-- Atom valuation embedding primary inputs (`1..I`) and latch state (`I+1..I+L`). -/
@[expose] public def aigEnv {I L : Nat} (inp : Bits I) (s : Bits L) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ I then inp ⟨n - 1, by omega⟩
  else if h2 : I + 1 ≤ n ∧ n ≤ I + L then s ⟨n - (I + 1), by omega⟩
  else false

/-- Evaluate AIGER literal `l` under input vector `inp` and latch state `s`. -/
@[expose] public def evalLit (g : AigerSeq) (inp : Bits g.I) (s : Bits g.L) (l : UInt32) : Bool :=
  g.toAig.evalLit (aigEnv inp s) l

/-- Combinational output vector of an AIGER circuit (`L = 0` or zero-initialized latches),
evaluating all `O` primary outputs on primary-input valuation `iv : Nat → Bool`. -/
@[expose] public def evalComb (g : AigerSeq) (iv : Nat → Bool) : List Bool :=
  List.ofFn fun j : Fin g.O =>
    g.evalLit (fun i => iv i.val) (Bits.zero g.L) (g.outs.getD j.val 0)

/-- Sequential circuit semantics of an AIGER 1.0/1.9 design with optional PI constants. -/
@[expose] public def toSeqCircuit (g : AigerSeq)
    (piConsts : List (Nat × Bool) := []) : SeqCircuit where
  nIn := g.I
  nOut := g.O
  nReg := g.L
  initOk s := ∀ i : Fin g.L,
    match g.latchReset.getD i.val .undef with
    | .zero => s i = false
    | .one => s i = true
    | .undef => True
  assume inp _ := ∀ c ∈ piConsts, (h : c.1 < g.I) → inp ⟨c.1, h⟩ = c.2
  nextState inp s i := g.evalLit inp s (g.latchNext.getD i.val 0)
  outFn inp s j := g.evalLit inp s (g.outs.getD j.val 0)
  blackboxes := []

end AigerSeq

/-! ## 1. `RMAP1` Register-Correspondence & PI-Constant Format -/

/-- Decoded `RMAP1` latch-mapping entry. -/
public inductive RMapEntry where
  | goldBit (idx : Nat) (inv : Bool)
  | constVal (val : Bool)
  | free
  deriving DecidableEq, Repr

/-- Decoded `RMAP1` register correspondence and primary-input constant constraints. -/
public structure RMap where
  entries : Array RMapEntry
  piConsts : List (Nat × Bool)
  deriving DecidableEq, Repr

namespace RMap

/-- Well-formedness of `RMap` relative to `(I0, L0, L1)`. -/
public structure Wf (rm : RMap) (I0 L0 L1 : Nat) : Prop where
  entries_sz : rm.entries.size = L1
  entries_bd : ∀ i (_h : i < rm.entries.size),
    match rm.entries[i] with
    | .goldBit idx _ => idx < L0
    | _ => True
  pi_bd : ∀ c ∈ rm.piConsts, c.1 < I0
  pi_sorted : (rm.piConsts.map Prod.fst).Pairwise (· < ·)

/-- Convert `RMap` to `Cec.Seq.RegCorr L0 L1`. -/
@[expose] public def toRegCorr (rm : RMap) {I0 : Nat} (L0 L1 : Nat) (hwf : rm.Wf I0 L0 L1) :
    RegCorr L0 L1 where
  bitMap i :=
    match h : rm.entries[i.val]'(by rw [hwf.entries_sz]; exact i.isLt) with
    | .goldBit idx inv =>
      have hidx : idx < L0 := by
        have hb := hwf.entries_bd i.val (by rw [hwf.entries_sz]; exact i.isLt)
        rw [h] at hb
        exact hb
      .goldBit ⟨idx, hidx⟩ inv
    | .constVal v => .constVal v
    | .free => .free
  stateInv := fun _ _ => True

end RMap

section RMapDefs
@[expose] public section

/-- `RMAP1` magic `"RMP1"` little-endian (`0x31504D52`). -/
def rmapMagic : UInt32 := 0x31504D52
/-- `RMAP1` wire version (`1`). -/
def rmapVersion : UInt32 := 1
/-- `RMAP1` latch entry sentinel: unmapped/free impl latch. -/
def rmapFree : UInt32 := 0xFFFFFFFF
/-- `RMAP1` latch entry sentinel: constant `false` impl latch. -/
def rmapConst0 : UInt32 := 0xFFFFFFFE
/-- `RMAP1` latch entry sentinel: constant `true` impl latch. -/
def rmapConst1 : UInt32 := 0xFFFFFFFD

/-- Parse `L1` `RMAP1` latch entries starting at `pos`. -/
def parseRMapEntriesAux (bs : List UInt8) (L0 : Nat) :
    Nat → Nat → Array RMapEntry → Option (Array RMapEntry × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | none => none
    | some (w, pos') =>
      if w == rmapFree then
        parseRMapEntriesAux bs L0 k pos' (acc.push .free)
      else if w == rmapConst0 then
        parseRMapEntriesAux bs L0 k pos' (acc.push (.constVal false))
      else if w == rmapConst1 then
        parseRMapEntriesAux bs L0 k pos' (acc.push (.constVal true))
      else
        let idx := (w >>> 1).toNat
        if L0 ≤ idx then none
        else
          let inv := (w &&& 1) != 0
          parseRMapEntriesAux bs L0 k pos' (acc.push (.goldBit idx inv))

/-- Parse `nPiConst` strictly ascending `(pi_idx, val)` pairs starting at `pos`. -/
def parseRMapPiConstsAux (bs : List UInt8) (I0 : Nat) :
    Nat → Nat → Option Nat → List (Nat × Bool) → Option (List (Nat × Bool) × Nat)
  | 0, pos, _, acc => some (acc.reverse, pos)
  | k + 1, pos, prev, acc =>
    match rd32LE bs pos with
    | none => none
    | some (pi32, pos1) =>
      match rd32LE bs pos1 with
      | none => none
      | some (val32, pos2) =>
        let pi := pi32.toNat
        if I0 ≤ pi then none
        else if val32 != 0 && val32 != 1 then none
        else
          let monoOk := match prev with | none => true | some p => p < pi
          if !monoOk then none
          else parseRMapPiConstsAux bs I0 k pos2 (some pi) ((pi, val32 == 1) :: acc)

/-- Parse an `RMAP1` buffer (`rmap_len == 0` shorthand for `RegCorr.id` when `L0 == L1`). -/
def parseRMap (bs : List UInt8) (I0 L0 L1 : Nat) : Option RMap :=
  if bs.isEmpty then
    if L0 == L1 then
      some { entries := Array.ofFn (n := L1) fun i => .goldBit i.val false, piConsts := [] }
    else
      none
  else
    match rd32List bs 4 0 #[] with
    | none => none
    | some (hdr, pos1) =>
      let magic := hdr.getD 0 0
      let ver := hdr.getD 1 0
      let nRegImpl := (hdr.getD 2 0).toNat
      let nPiConst := (hdr.getD 3 0).toNat
      if magic == rmapMagic && ver == rmapVersion && nRegImpl == L1 &&
          bs.length == 16 + 4 * L1 + 8 * nPiConst then
        match parseRMapEntriesAux bs L0 L1 pos1 #[] with
        | none => none
        | some (entries, pos2) =>
          match parseRMapPiConstsAux bs I0 nPiConst pos2 none [] with
          | none => none
          | some (piConsts, posEnd) =>
            if posEnd == bs.length then some { entries := entries, piConsts := piConsts }
            else none
      else
        none

end
end RMapDefs

/-! ## 2. `UInt32` Bit Lemmas, `parseRMap` Well-Formedness, & `u32LE` Round-Trips -/

private theorem parseRMapEntriesAux_wf {bs : List UInt8} {L0 k pos : Nat}
    {acc res : Array RMapEntry} {pos' : Nat}
    (h : parseRMapEntriesAux bs L0 k pos acc = some (res, pos'))
    (hbd : ∀ i (hi : i < acc.size),
      match acc[i] with | .goldBit idx _ => idx < L0 | _ => True) :
    res.size = acc.size + k ∧
      ∀ i (hi : i < res.size),
        match res[i] with | .goldBit idx _ => idx < L0 | _ => True := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseRMapEntriesAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact ⟨rfl, hbd⟩
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    have step (e : RMapEntry) (he : match e with | .goldBit idx _ => idx < L0 | _ => True)
        {p' : Nat} (h' : parseRMapEntriesAux bs L0 k p' (acc.push e) = some (res, pos')) :
        res.size = acc.size + (k + 1) ∧
          ∀ i (hi : i < res.size), match res[i] with | .goldBit idx _ => idx < L0 | _ => True := by
      obtain ⟨hs, hb⟩ := ih h' fun i hi => by
        by_cases hi' : i < acc.size <;> simp only [Array.getElem_push, hi', ↓reduceDIte]
        · exact hbd i hi'
        · exact he
      exact ⟨by simp at hs; omega, hb⟩
    rcases hr : rd32LE bs pos with _ | ⟨w, pos1⟩ <;> simp only [hr] at h
    · contradiction
    split at h; · exact step .free trivial h
    split at h; · exact step (.constVal false) trivial h
    split at h; · exact step (.constVal true) trivial h
    split at h; · contradiction
    exact step (.goldBit (w >>> 1).toNat ((w &&& 1) != 0)) (by omega) h

private theorem parseRMapPiConstsAux_wf {bs : List UInt8} {I0 k pos : Nat}
    {prev : Option Nat} {acc res : List (Nat × Bool)} {pos' : Nat}
    (h : parseRMapPiConstsAux bs I0 k pos prev acc = some (res, pos'))
    (hbd : ∀ c ∈ acc, c.1 < I0)
    (hsorted : (acc.reverse.map Prod.fst).Pairwise (· < ·))
    (hprev : match prev with | none => acc = [] | some p => ∀ c ∈ acc, c.1 ≤ p) :
    (∀ c ∈ res, c.1 < I0) ∧ (res.map Prod.fst).Pairwise (· < ·) := by
  induction k generalizing pos prev acc with
  | zero =>
    simp only [parseRMapPiConstsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨fun c hc => hbd c (List.mem_reverse.mp hc), hsorted⟩
  | succ k ih =>
    unfold parseRMapPiConstsAux at h
    rcases hr1 : rd32LE bs pos with _ | ⟨pi32, pos1⟩ <;> simp only [hr1] at h; · contradiction
    rcases hr2 : rd32LE bs pos1 with _ | ⟨val32, pos2⟩ <;> simp only [hr2] at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    cases prev with
    | none =>
      subst hprev
      exact ih h (fun _ hc => by simp at hc; rcases hc with rfl; omega) (by simp)
        (fun _ hc => by simp at hc; rcases hc with rfl; exact Nat.le_refl _)
    | some p =>
      dsimp only at h
      split at h; · contradiction
      next hmono =>
      have hlt : p < pi32.toNat := by simpa using hmono
      refine ih h
        (fun c hc => (List.mem_cons.mp hc).elim (fun e => by subst e; omega) (hbd c))
        ?_
        (fun c hc => (List.mem_cons.mp hc).elim (fun e => by subst e; exact Nat.le_refl _)
          (fun hm => Nat.le_of_lt (Nat.lt_of_le_of_lt (hprev c hm) hlt)))
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨hsorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
      exact Nat.lt_of_le_of_lt (hprev c (List.mem_reverse.mp hc)) hlt

public section

theorem u32_lsr1_toNat (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 :=
  AigGrind.u32_lsr1_toNat x

theorem u32_ofNat_two_mul_lsr1 {n : Nat} (hn : 2 * n < 2 ^ 32) :
    ((UInt32.ofNat (2 * n)) >>> 1).toNat = n :=
  AigGrind.u32_ofNat_two_mul_lsr1 n hn

theorem u32_ofNat_two_mul_and1 {n : Nat} (hn : 2 * n < 2 ^ 32) :
    (UInt32.ofNat (2 * n) &&& 1) = 0 :=
  AigGrind.u32_ofNat_two_mul_and1 n hn

theorem u32_xor1_lsr1 (l : UInt32) : ((l ^^^ 1) >>> 1) = (l >>> 1) :=
  AigGrind.u32_xor1_lsr1 l

theorem u32_xor_and1_lsr1 (a b : UInt32) :
    ((a ^^^ (b &&& 1)) >>> 1) = (a >>> 1) :=
  AigGrind.u32_xor_and1_lsr1 a b

theorem u32_and1_ne0 (x : UInt32) : ((x &&& 1) != 0) = x.toBitVec.getLsbD 0 :=
  AigGrind.u32_and1_ne0 x

theorem u32_xor_and1_and1 (a b : UInt32) :
    (((a ^^^ (b &&& 1)) &&& 1) != 0) = (((a &&& 1) != 0) ^^ ((b &&& 1) != 0)) :=
  AigGrind.u32_xor_and1_and1 a b

theorem u32_xor1_and1 (a : UInt32) :
    (((a ^^^ 1) &&& 1) != 0) = !((a &&& 1) != 0) :=
  AigGrind.u32_xor1_and1 a

theorem u32_lsr1_lt_of_toNat_lt {l : UInt32} {N : Nat} (h : l.toNat < 2 * N) :
    (l >>> 1).toNat < N :=
  AigGrind.u32_lsr1_lt_of_toNat_lt h

/-- Every successfully parsed `RMap` satisfies `rm.Wf I0 L0 L1`. -/
theorem parseRMap_wf {bs : List UInt8} {I0 L0 L1 : Nat} {rm : RMap}
    (h : parseRMap bs I0 L0 L1 = some rm) : rm.Wf I0 L0 L1 := by
  unfold parseRMap at h
  split at h
  · split at h; · (
      next heq =>
      simp only [Option.some.injEq] at h; subst h
      obtain rfl : L0 = L1 := beq_iff_eq.mp heq
      exact ⟨by simp, fun i hi => by simpa using hi, fun _ hc => by simp at hc, by simp⟩)
    · contradiction
  · rcases hr : rd32List bs 4 0 #[] with _ | ⟨hdr, pos1⟩ <;> simp only [hr] at h; · contradiction
    split at h; · (
      rcases he : parseRMapEntriesAux bs L0 L1 pos1 #[] with _ | ⟨entries, pos2⟩ <;>
        simp only [he] at h; · contradiction
      rcases hp : parseRMapPiConstsAux bs I0 (hdr.getD 3 0).toNat pos2 none [] with
        _ | ⟨piConsts, posEnd⟩ <;> simp only [hp] at h; · contradiction
      split at h; · (
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hesz, hebd⟩ := parseRMapEntriesAux_wf he (fun _ hi => by simp at hi)
        obtain ⟨hpbd, hpsorted⟩ := parseRMapPiConstsAux_wf hp
          (fun _ hc => by simp at hc) (by simp) rfl
        exact ⟨by simpa using hesz, hebd, hpbd, hpsorted⟩)
      · contradiction)
    · contradiction

/-- An empty `RMAP1` buffer (`[]`) imposes no primary-input constant constraints. -/
theorem parseRMap_empty_piConsts {I0 L0 L1 : Nat} {rm : RMap}
    (h : parseRMap [] I0 L0 L1 = some rm) : rm.piConsts = [] := by
  unfold parseRMap at h
  simp only [List.isEmpty_nil, ↓reduceIte] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

theorem u32LE_len (n : Nat) : (u32LE n).length = 4 := rfl

theorem u32sLE_len (ws : List Nat) : (u32sLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ rest ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, u32LE_len, ih]; simp; omega

theorem rd32LE_u32LE (n : Nat) (hn : n < 2 ^ 32) (pfx sfx : List UInt8) :
    rd32LE (pfx ++ u32LE n ++ sfx) pfx.length = some (UInt32.ofNat n, pfx.length + 4) := by
  have hlen : pfx.length + 4 ≤ (pfx ++ u32LE n ++ sfx).length := by simp [u32LE_len]
  have hget (k : Nat) (hk : k < 4) :
      (pfx ++ u32LE n ++ sfx)[pfx.length + k]'(by omega) =
        (u32LE n)[k]'(by simp [u32LE_len, hk]) := by
    rw [List.getElem_append_left (by simp [u32LE_len]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  unfold rd32LE
  simp only [hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
  have h0 := hget 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  dsimp only [u32LE, List.getElem_cons_zero, List.getElem_cons_succ]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((UInt8.ofNat (n &&& 0xFF)).toUInt32.toBitVec |||
    ((UInt8.ofNat ((n >>> 8) &&& 0xFF)).toUInt32.toBitVec <<< 8) |||
    ((UInt8.ofNat ((n >>> 16) &&& 0xFF)).toUInt32.toBitVec <<< 16) |||
    ((UInt8.ofNat ((n >>> 24) &&& 0xFF)).toUInt32.toBitVec <<< 24)).getLsbD i =
    Nat.testBit (n % 2 ^ 32) i
  have hbyte (s k : Nat) :
      ((UInt8.ofNat ((n >>> s) &&& 0xFF)).toUInt32.toBitVec).getLsbD k =
        (decide (k < 8) && n.testBit (s + k)) := by
    have hbv (m : Nat) : (UInt8.ofNat m).toUInt32.toNat = m % 2 ^ 8 := by simp [UInt8.toUInt32]
    change Nat.testBit (UInt8.ofNat ((n >>> s) &&& 0xFF)).toUInt32.toNat k = _
    rw [hbv, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hbyte0 := hbyte 0
  simp only [Nat.shiftRight_zero, Nat.zero_add] at hbyte0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hbyte0, hbyte, Nat.mod_eq_of_lt hn]
  grind

theorem rd32List_u32sLE (ws : List Nat) (hws : ∀ x ∈ ws, x < 2 ^ 32)
    (pfx sfx : List UInt8) (acc : Array UInt32) :
    rd32List (pfx ++ u32sLE ws ++ sfx) ws.length pfx.length acc =
      some (acc ++ ws.toArray.map UInt32.ofNat, pfx.length + 4 * ws.length) := by
  induction ws generalizing pfx acc with
  | nil => simp [u32sLE, rd32List]
  | cons x xs ih =>
    have hx : x < 2 ^ 32 := hws x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < 2 ^ 32 := fun y hy => hws y (List.mem_cons_of_mem x hy)
    have heq : pfx ++ u32sLE (x :: xs) ++ sfx = pfx ++ u32LE x ++ (u32sLE xs ++ sfx) := by
      simp [u32sLE, List.flatMap_cons, List.append_assoc]
    rw [heq, List.length_cons]
    unfold rd32List
    rw [rd32LE_u32LE x hx pfx (u32sLE xs ++ sfx)]
    dsimp only
    have hlen : (pfx ++ u32LE x).length = pfx.length + 4 := by simp [u32LE_len]
    rw [show pfx ++ u32LE x ++ (u32sLE xs ++ sfx) = (pfx ++ u32LE x) ++ u32sLE xs ++ sfx by
      simp [List.append_assoc], ← hlen, ih hxs (pfx ++ u32LE x) (acc.push (UInt32.ofNat x))]
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨Array.toList_inj.mp (by simp [Array.toList_append]), by rw [hlen]; omega⟩

end

end LeanQbe.T.Examples.Cec.Seq
