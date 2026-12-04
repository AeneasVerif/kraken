/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model

/-!
# Pure-Lean Binary AIGER 1.0/1.9 & `RMAP1` Specification (`Cec.Seq.Aiger`)

Defines:
- Binary AIGER 1.0/1.9 sequential circuit representation (`LatchReset`, `AigerSeq`, `AigerSeq.Wf`)
  and exact parser `parseAigerSeq` (`aig M I L O A\n`, latches with 0/1/undef reset, outputs,
  7-bit delta-varint AND gates, trailing symbol table/comments ignored).
- Exact semantics as `SeqCircuit` (`AigerSeq.toSeqCircuit`).
- Untrusted register-correspondence & PI-constant format `RMAP1` (`RMapEntry`, `RMap`,
  `parseRMap`, `RMap.toRegCorr`) and parser well-formedness theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. Binary AIGER 1.0/1.9 Data Model & Semantics -/

/-- Reset behavior of an AIGER latch (`0` = false, `1` = true, `undef` = nondeterministic). -/
inductive LatchReset where
  | zero
  | one
  | undef
  deriving DecidableEq, Repr

/-- Parsed binary AIGER 1.0/1.9 sequential circuit (`M = I + L + A`). -/
structure AigerSeq where
  I : Nat
  L : Nat
  O : Nat
  A : Nat
  latchNext : Array UInt32
  latchReset : Array LatchReset
  outs : Array UInt32
  ands : Array (UInt32 × UInt32)
  deriving DecidableEq, Repr

namespace AigerSeq

/-- Maximum variable index `M = I + L + A`. -/
def M (g : AigerSeq) : Nat := g.I + g.L + g.A

/-- Well-formedness of `AigerSeq`: sizes match, `M ≤ 0x03FFFFFE`, literals bounded by `2*M+1`,
and AND gates strictly topological. -/
structure Wf (g : AigerSeq) : Prop where
  m_le : g.M ≤ 0x03FFFFFE
  latchNext_sz : g.latchNext.size = g.L
  latchReset_sz : g.latchReset.size = g.L
  outs_sz : g.outs.size = g.O
  ands_sz : g.ands.size = g.A
  latchNext_bd : ∀ i (_h : i < g.latchNext.size), g.latchNext[i].toNat ≤ 2 * g.M + 1
  outs_bd : ∀ j (_h : j < g.outs.size), g.outs[j].toNat ≤ 2 * g.M + 1
  ands_wf : ∀ j (_h : j < g.ands.size),
    (g.ands[j].1 >>> 1).toNat < g.I + g.L + 1 + j ∧
    (g.ands[j].2 >>> 1).toNat < g.I + g.L + 1 + j ∧
    g.ands[j].1.toNat ≤ g.ands[j].2.toNat

/-- View `AigerSeq` as a combinational `Bitblast.Ref.Aig` with `I + L` atoms. -/
def toAig (g : AigerSeq) : Aig where
  A := g.I + g.L
  nodes := g.ands

theorem toAig_wf {g : AigerSeq} (hwf : g.Wf) : g.toAig.Wf := by
  intro j hj
  have h := hwf.ands_wf j hj
  exact ⟨h.1, h.2.1⟩

/-- Atom valuation embedding primary inputs (`1..I`) and latch state (`I+1..I+L`). -/
def aigEnv {I L : Nat} (inp : Bits I) (s : Bits L) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ I then inp ⟨n - 1, by omega⟩
  else if h2 : I + 1 ≤ n ∧ n ≤ I + L then s ⟨n - (I + 1), by omega⟩
  else false

/-- Evaluate AIGER literal `l` under input vector `inp` and latch state `s`. -/
def evalLit (g : AigerSeq) (inp : Bits g.I) (s : Bits g.L) (l : UInt32) : Bool :=
  g.toAig.evalLit (aigEnv inp s) l

/-- Combinational output vector of an AIGER circuit (`L = 0` or zero-initialized latches),
evaluating all `O` primary outputs on primary-input valuation `iv : Nat → Bool`. -/
def evalComb (g : AigerSeq) (iv : Nat → Bool) : List Bool :=
  List.ofFn fun j : Fin g.O =>
    g.evalLit (fun i => iv i.val) (Bits.zero g.L) (g.outs.getD j.val 0)

/-- Sequential circuit semantics of an AIGER 1.0/1.9 design with optional PI constants. -/
def toSeqCircuit (g : AigerSeq) (piConsts : List (Nat × Bool) := []) : SeqCircuit where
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

/-! ## 2. Pure Binary AIGER 1.0/1.9 Parser -/

/-- Maximum supported AIGER `M` (`< 2^26 - 1` so `M + 1 < cecMaxNodes` and `2*M+1 < 2^32`). -/
def aigerMaxM : Nat := 0x03FFFFFE

/-- Parse unsigned 32-bit ASCII decimal integer (`1..10` digits, `≤ 0xFFFFFFFF`). -/
def parseDecAux (bs : List UInt8) (pos v nd : Nat) : Option (UInt32 × Nat) :=
  if h : pos < bs.length then
    let c := bs[pos].toNat
    if 48 ≤ c && c ≤ 57 then
      let v' := v * 10 + (c - 48)
      let nd' := nd + 1
      if 10 < nd' || 0xFFFFFFFF < v' then none
      else parseDecAux bs (pos + 1) v' nd'
    else
      if nd == 0 then none else some (UInt32.ofNat v, pos)
  else
    if nd == 0 then none else some (UInt32.ofNat v, pos)
termination_by bs.length - pos

/-- Parse an unsigned 32-bit ASCII decimal integer starting at `pos`. -/
def parseDec (bs : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  parseDecAux bs pos 0 0

/-- Require exact byte `c` at `pos` and advance `pos + 1`. -/
def parseCh (bs : List UInt8) (pos : Nat) (c : UInt8) : Option Nat :=
  if h : pos < bs.length then
    if bs[pos] == c then some (pos + 1) else none
  else
    none

/-- Parse unsigned 32-bit LEB128 varint (at most 5 bytes, value `≤ 0xFFFFFFFF`). -/
def parseVarintAux (bs : List UInt8) (pos x i : Nat) : Option (UInt32 × Nat) :=
  if i < 5 then
    if h : pos < bs.length then
      let c := bs[pos].toNat
      let x' := x ||| ((c &&& 0x7F) <<< (7 * i))
      if (c &&& 0x80) == 0 then
        if 0xFFFFFFFF < x' then none else some (UInt32.ofNat x', pos + 1)
      else
        parseVarintAux bs (pos + 1) x' (i + 1)
    else
      none
  else
    none
termination_by 5 - i

/-- Parse an unsigned 32-bit LEB128 varint starting at `pos`. -/
def parseVarint (bs : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  parseVarintAux bs pos 0 0

/-- Parsed binary AIGER header `(M, I, L, O, A)`. -/
structure AigerHdr where
  M : Nat
  I : Nat
  L : Nat
  O : Nat
  A : Nat
  deriving DecidableEq, Repr

/-- Parse `"aig M I L O A\n"` header starting at byte 0. -/
def parseAigerHdr (bs : List UInt8) : Option (AigerHdr × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 105
  let p3 ← parseCh bs p2 103
  let p4 ← parseCh bs p3 32
  let (m32, p5) ← parseDec bs p4
  let p6 ← parseCh bs p5 32
  let (i32, p7) ← parseDec bs p6
  let p8 ← parseCh bs p7 32
  let (l32, p9) ← parseDec bs p8
  let p10 ← parseCh bs p9 32
  let (o32, p11) ← parseDec bs p10
  let p12 ← parseCh bs p11 32
  let (a32, p13) ← parseDec bs p12
  let p14 ← parseCh bs p13 10
  let M := m32.toNat
  let I := i32.toNat
  let L := l32.toNat
  let O := o32.toNat
  let A := a32.toNat
  if M ≤ aigerMaxM && M == I + L + A then
    some ({ M := M, I := I, L := L, O := O, A := A }, p14)
  else
    none

/-- Parse `k` AIGER 1.0/1.9 latch lines starting at `idx`. -/
def parseLatchesAux (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) :
    Option (Array UInt32 × Array LatchReset × Nat) :=
  if idx < total then
    match parseDec bs pos with
    | none => none
    | some (nxt, pos1) =>
      if 2 * M + 1 < nxt.toNat then none
      else if h : pos1 < bs.length then
        let b := bs[pos1]
        if b == 10 then
          parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
            (accNxt.push nxt) (accRst.push .zero)
        else if b == 32 then
          match parseDec bs (pos1 + 1) with
          | none => none
          | some (rst, pos2) =>
            match parseCh bs pos2 10 with
            | none => none
            | some pos3 =>
              let lr :=
                if rst == 0 then some LatchReset.zero
                else if rst == 1 then some LatchReset.one
                else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                else none
              match lr with
              | none => none
              | some r =>
                parseLatchesAux bs I M total (idx + 1) pos3
                  (accNxt.push nxt) (accRst.push r)
        else
          none
      else
        none
  else
    some (accNxt, accRst, pos)
termination_by total - idx

/-- Parse `k` AIGER output literal lines (`<lit>\n`, `lit ≤ 2*M+1`). -/
def parseAigOutsAux (bs : List UInt8) (M : Nat) :
    Nat → Nat → Array UInt32 → Option (Array UInt32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match parseDec bs pos with
    | none => none
    | some (lit, pos1) =>
      if 2 * M + 1 < lit.toNat then none
      else
        match parseCh bs pos1 10 with
        | none => none
        | some pos2 => parseAigOutsAux bs M k pos2 (acc.push lit)

/-- Parse `A` delta-varint AND gates starting at index `j`. -/
def parseAigAndsAux (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) : Option (Array (UInt32 × UInt32) × Nat) :=
  if j < total then
    let lhs := 2 * (I + L + 1 + j)
    match parseVarint bs pos with
    | none => none
    | some (d0, pos1) =>
      if d0 == 0 || lhs < d0.toNat then none
      else
        let r0 := lhs - d0.toNat
        match parseVarint bs pos1 with
        | none => none
        | some (d1, pos2) =>
          if r0 < d1.toNat then none
          else
            let r1 := r0 - d1.toNat
            parseAigAndsAux bs I L total (j + 1) pos2
              (acc.push (UInt32.ofNat r1, UInt32.ofNat r0))
  else
    some (acc, pos)
termination_by total - j

/-- Parse a complete binary AIGER 1.0/1.9 buffer (`aig M I L O A\n`, latches, outputs, ANDs). -/
def parseAigerSeq (bs : List UInt8) : Option AigerSeq := do
  let (hdr, p1) ← parseAigerHdr bs
  let (lnxt, lrst, p2) ← parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseAigOutsAux bs hdr.M hdr.O p2 #[]
  let (ands, _) ← parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[]
  some {
    I := hdr.I
    L := hdr.L
    O := hdr.O
    A := hdr.A
    latchNext := lnxt
    latchReset := lrst
    outs := outs
    ands := ands
  }

/-! ## 3. `RMAP1` Register-Correspondence & PI-Constant Format -/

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

/-- Decoded `RMAP1` latch-mapping entry. -/
inductive RMapEntry where
  | goldBit (idx : Nat) (inv : Bool)
  | constVal (val : Bool)
  | free
  deriving DecidableEq, Repr

/-- Decoded `RMAP1` register correspondence and primary-input constant constraints. -/
structure RMap where
  entries : Array RMapEntry
  piConsts : List (Nat × Bool)
  deriving DecidableEq, Repr

namespace RMap

/-- Well-formedness of `RMap` relative to `(I0, L0, L1)`. -/
structure Wf (rm : RMap) (I0 L0 L1 : Nat) : Prop where
  entries_sz : rm.entries.size = L1
  entries_bd : ∀ i (_h : i < rm.entries.size),
    match rm.entries[i] with
    | .goldBit idx _ => idx < L0
    | _ => True
  pi_bd : ∀ c ∈ rm.piConsts, c.1 < I0
  pi_sorted : (rm.piConsts.map Prod.fst).Pairwise (· < ·)

/-- Convert `RMap` to `Cec.Seq.RegCorr L0 L1`. -/
def toRegCorr (rm : RMap) {I0 : Nat} (L0 L1 : Nat) (hwf : rm.Wf I0 L0 L1) :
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

/-! ## 4. `UInt32` Bit Lemmas & Parser Well-Formedness -/

theorem u32_lsr1_toNat (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  have h1 : (x.toBitVec >>> 1).toNat = x.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rfl
  exact h1

theorem u32_ofNat_two_mul_lsr1 {n : Nat} (hn : 2 * n < 2 ^ 32) :
    ((UInt32.ofNat (2 * n)) >>> 1).toNat = n := by
  rw [u32_lsr1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]
  omega

theorem u32_ofNat_two_mul_and1 {n : Nat} (hn : 2 * n < 2 ^ 32) :
    (UInt32.ofNat (2 * n) &&& 1) = 0 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat (2 * n)).toNat &&& (1 : UInt32).toNat = 0
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn, show (1 : UInt32).toNat = 1 from rfl,
    Nat.and_one_is_mod]
  omega

theorem u32_xor1_lsr1 (l : UInt32) : ((l ^^^ 1) >>> 1) = (l >>> 1) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  change ((l.toBitVec ^^^ 1#32) >>> 1).getLsbD i = (l.toBitVec >>> 1).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  have h0 : (1#32 : BitVec 32).getLsbD (i + 1) = false := by
    rw [BitVec.getLsbD_one]; simp
  rw [Nat.add_comm 1 i, h0, Bool.xor_false]

theorem u32_xor_and1_lsr1 (a b : UInt32) :
    ((a ^^^ (b &&& 1)) >>> 1) = (a >>> 1) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  change ((a.toBitVec ^^^ (b.toBitVec &&& 1#32)) >>> 1).getLsbD i = (a.toBitVec >>> 1).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  have h0 : (1#32 : BitVec 32).getLsbD (i + 1) = false := by
    rw [BitVec.getLsbD_one]; simp
  rw [Nat.add_comm 1 i, h0, Bool.and_false, Bool.xor_false]

theorem u32_and1_ne0 (x : UInt32) : ((x &&& 1) != 0) = x.toBitVec.getLsbD 0 := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  change ((x &&& 1) != 0) = x.toBitVec.toNat.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
  · have h0 : x &&& 1 = 0 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 1).toNat = 0; omega))
    simp [h0, hm]
  · have h1 : x &&& 1 = 1 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 1).toNat = 1; omega))
    simp [h1, hm]

theorem u32_xor_and1_and1 (a b : UInt32) :
    (((a ^^^ (b &&& 1)) &&& 1) != 0) = (((a &&& 1) != 0) ^^ ((b &&& 1) != 0)) := by
  rw [u32_and1_ne0, u32_and1_ne0, u32_and1_ne0]
  change (a.toBitVec ^^^ (b.toBitVec &&& 1#32)).getLsbD 0 =
    (a.toBitVec.getLsbD 0 ^^ b.toBitVec.getLsbD 0)
  simp

theorem u32_xor1_and1 (a : UInt32) :
    (((a ^^^ 1) &&& 1) != 0) = !((a &&& 1) != 0) := by
  have h := u32_xor_and1_and1 a 1
  have h1 : ((1 : UInt32) &&& 1) = 1 := rfl
  rw [h1] at h
  simpa using h

theorem u32_lsr1_lt_of_toNat_lt {l : UInt32} {N : Nat} (h : l.toNat < 2 * N) :
    (l >>> 1).toNat < N := by
  rw [u32_lsr1_toNat]; omega

private theorem parseAigerHdr_wf {bs : List UInt8} {hdr : AigerHdr} {p1 : Nat}
    (h : parseAigerHdr bs = some (hdr, p1)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A := by
  unfold parseAigerHdr at h
  simp only [bind, Option.bind] at h
  rcases h0 : parseCh bs 0 97 with _ | pa <;> simp only [h0] at h
  · simp at h
  rcases h1 : parseCh bs pa 105 with _ | pi <;> simp only [h1] at h
  · simp at h
  rcases h2 : parseCh bs pi 103 with _ | pg <;> simp only [h2] at h
  · simp at h
  rcases h3 : parseCh bs pg 32 with _ | ps1 <;> simp only [h3] at h
  · simp at h
  rcases h4 : parseDec bs ps1 with _ | ⟨m32, p5⟩ <;> simp only [h4] at h
  · simp at h
  rcases h5 : parseCh bs p5 32 with _ | p6 <;> simp only [h5] at h
  · simp at h
  rcases h6 : parseDec bs p6 with _ | ⟨i32, p7⟩ <;> simp only [h6] at h
  · simp at h
  rcases h7 : parseCh bs p7 32 with _ | p8 <;> simp only [h7] at h
  · simp at h
  rcases h8 : parseDec bs p8 with _ | ⟨l32, p9⟩ <;> simp only [h8] at h
  · simp at h
  rcases h9 : parseCh bs p9 32 with _ | p10 <;> simp only [h9] at h
  · simp at h
  rcases h10 : parseDec bs p10 with _ | ⟨o32, p11⟩ <;> simp only [h10] at h
  · simp at h
  rcases h11 : parseCh bs p11 32 with _ | p12 <;> simp only [h11] at h
  · simp at h
  rcases h12 : parseDec bs p12 with _ | ⟨a32, p13⟩ <;> simp only [h12] at h
  · simp at h
  rcases h13 : parseCh bs p13 10 with _ | p14 <;> simp only [h13] at h
  · simp at h
  by_cases hc : m32.toNat ≤ aigerMaxM ∧ m32.toNat = i32.toNat + l32.toNat + a32.toNat
  · have h1 : decide (m32.toNat ≤ aigerMaxM) = true := decide_eq_true hc.1
    have h2 : (m32.toNat == i32.toNat + l32.toNat + a32.toNat) = true := beq_iff_eq.mpr hc.2
    simp only [h1, h2, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hc
  · have hb : (decide (m32.toNat ≤ aigerMaxM) &&
        (m32.toNat == i32.toNat + l32.toNat + a32.toNat)) = false := by
      cases hb1 : decide (m32.toNat ≤ aigerMaxM) <;>
        cases hb2 : (m32.toNat == i32.toNat + l32.toNat + a32.toNat) <;>
        simp_all
    simp [hb] at h

private theorem parseLatchesAux_wf {bs : List UInt8} {I M total : Nat} :
    ∀ k idx pos accNxt accRst resNxt resRst pos',
      k = total - idx →
      idx ≤ total →
      accNxt.size = idx →
      accRst.size = idx →
      (∀ i (hi : i < accNxt.size), accNxt[i].toNat ≤ 2 * M + 1) →
      parseLatchesAux bs I M total idx pos accNxt accRst = some (resNxt, resRst, pos') →
      resNxt.size = total ∧ resRst.size = total ∧
        ∀ i (hi : i < resNxt.size), resNxt[i].toNat ≤ 2 * M + 1 := by
  intro k
  induction k with
  | zero =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hsz hszR hbd h
    have heq : idx = total := by omega
    subst heq
    unfold parseLatchesAux at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩
    exact ⟨hsz, hszR, hbd⟩
  | succ k ih =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hsz hszR hbd h
    have hlt : idx < total := by omega
    unfold parseLatchesAux at h
    simp only [hlt, ↓reduceIte] at h
    rcases hd : parseDec bs pos with _ | ⟨nxt, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    by_cases hM : 2 * M + 1 < nxt.toNat
    · simp [hM] at h
    simp only [hM, ↓reduceIte] at h
    split at h
    · next hpos1 =>
      by_cases hb10 : bs[pos1] = 10
      · simp only [hb10, beq_self_eq_true, ↓reduceIte] at h
        refine ih (idx + 1) (pos1 + 1) (accNxt.push nxt) (accRst.push .zero)
          resNxt resRst pos' (by omega) hlt (by simp [hsz]) (by simp [hszR]) ?_ h
        intro i hi
        simp only [Array.size_push] at hi
        rw [Array.getElem_push]
        split
        · exact hbd i (by assumption)
        · omega
      · have hne10 : (bs[pos1] == 10) = false := beq_false_of_ne hb10
        simp only [hne10, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb32 : bs[pos1] = 32
        · simp only [hb32, beq_self_eq_true, ↓reduceIte] at h
          rcases hd2 : parseDec bs (pos1 + 1) with _ | ⟨rst, pos2⟩
          · simp [hd2] at h
          simp only [hd2] at h
          rcases hc : parseCh bs pos2 10 with _ | pos3
          · simp [hc] at h
          simp only [hc] at h
          split at h
          · simp at h
          · next r _ =>
            refine ih (idx + 1) pos3 (accNxt.push nxt) (accRst.push r)
              resNxt resRst pos' (by omega) hlt (by simp [hsz]) (by simp [hszR]) ?_ h
            intro i hi
            simp only [Array.size_push] at hi
            rw [Array.getElem_push]
            split
            · exact hbd i (by assumption)
            · omega
        · have hne32 : (bs[pos1] == 32) = false := beq_false_of_ne hb32
          simp [hne32] at h
    · simp at h

private theorem parseAigOutsAux_wf {bs : List UInt8} {M k pos : Nat}
    {acc res : Array UInt32} {pos' : Nat}
    (h : parseAigOutsAux bs M k pos acc = some (res, pos'))
    (hbd : ∀ i (hi : i < acc.size), acc[i].toNat ≤ 2 * M + 1) :
    res.size = acc.size + k ∧ ∀ i (hi : i < res.size), res[i].toNat ≤ 2 * M + 1 := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseAigOutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, hbd⟩
  | succ k ih =>
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    split at h
    · simp at h
    · next hleM =>
      rcases hc : parseCh bs pos1 10 with _ | pos2
      · simp [hc] at h
      simp only [hc] at h
      have hbd' : ∀ i (hi : i < (acc.push lit).size), (acc.push lit)[i].toNat ≤ 2 * M + 1 := by
        intro i hi
        simp only [Array.size_push] at hi
        rw [Array.getElem_push]
        split
        · exact hbd i (by assumption)
        · omega
      obtain ⟨hs, hb⟩ := ih h hbd'
      simp only [Array.size_push] at hs
      exact ⟨by omega, hb⟩

private theorem parseAigAndsAux_wf {bs : List UInt8} {I L total : Nat}
    (hIL : I + L + total ≤ aigerMaxM) :
    ∀ k j pos acc res pos',
      k = total - j →
      j ≤ total →
      acc.size = j →
      (∀ i (hi : i < acc.size),
        ((acc[i]'hi).1 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
        ((acc[i]'hi).2 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
        (acc[i]'hi).1.toNat ≤ (acc[i]'hi).2.toNat) →
      parseAigAndsAux bs I L total j pos acc = some (res, pos') →
      res.size = total ∧
        ∀ i (hi : i < res.size),
          ((res[i]'hi).1 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
          ((res[i]'hi).2 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
          (res[i]'hi).1.toNat ≤ (res[i]'hi).2.toNat := by
  intro k
  induction k with
  | zero =>
    intro j pos acc res pos' hk hle hsz hbd h
    have heq : j = total := by omega
    subst heq
    unfold parseAigAndsAux at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨hsz, hbd⟩
  | succ k ih =>
    intro j pos acc res pos' hk hle hsz hbd h
    have hlt : j < total := by omega
    unfold parseAigAndsAux at h
    simp only [hlt, ↓reduceIte] at h
    rcases hv0 : parseVarint bs pos with _ | ⟨d0, pos1⟩
    · simp [hv0] at h
    simp only [hv0] at h
    by_cases hbad0 : d0 == 0 || decide (2 * (I + L + 1 + j) < d0.toNat)
    · simp [hbad0] at h
    simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at h
    rcases hv1 : parseVarint bs pos1 with _ | ⟨d1, pos2⟩
    · simp [hv1] at h
    simp only [hv1] at h
    by_cases hbad1 : 2 * (I + L + 1 + j) - d0.toNat < d1.toNat
    · simp [hbad1] at h
    simp only [hbad1, ↓reduceIte] at h
    let r0 := 2 * (I + L + 1 + j) - d0.toNat
    let r1 := r0 - d1.toNat
    refine ih (j + 1) pos2 (acc.push (UInt32.ofNat r1, UInt32.ofNat r0)) res pos'
      (by omega) hlt (by simp [hsz]) ?_ h
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hi' : i < acc.size
    · simp only [Array.getElem_push, hi', ↓reduceDIte]
      exact hbd i hi'
    · have heq : i = j := by omega
      subst heq
      simp only [Array.getElem_push, hi', ↓reduceDIte]
      have hd0_ne : d0 ≠ 0 := by intro h0; simp [h0] at hbad0
      have hd0_pos : 0 < d0.toNat :=
        Nat.pos_of_ne_zero fun h0 => hd0_ne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
      have hd0_le : d0.toNat ≤ 2 * (I + L + 1 + i) := by
        cases hlt0 : decide (2 * (I + L + 1 + i) < d0.toNat)
        · exact Nat.le_of_not_lt (of_decide_eq_false hlt0)
        · simp [hlt0] at hbad0
      have hr0_lt : r0 < 2 * (I + L + 1 + i) := by omega
      have hr1_le : r1 ≤ r0 := by omega
      have hmax : I + L + 1 + i ≤ aigerMaxM + 1 := by omega
      have hr0_32 : r0 < 2 ^ 32 := by unfold aigerMaxM at hmax; omega
      have hr1_32 : r1 < 2 ^ 32 := by omega
      rw [u32_lsr1_toNat, u32_lsr1_toNat, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt hr1_32, Nat.mod_eq_of_lt hr0_32]
      exact ⟨by omega, by omega, hr1_le⟩

/-- Every successfully parsed `AigerSeq` is well-formed (`g.Wf`). -/
theorem parseAigerSeq_wf {bs : List UInt8} {g : AigerSeq}
    (h : parseAigerSeq bs = some g) : g.Wf := by
  unfold parseAigerSeq at h
  simp only [bind, Option.bind] at h
  rcases hhdr : parseAigerHdr bs with _ | ⟨hdr, p1⟩
  · simp [hhdr] at h
  simp only [hhdr] at h
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩
  · simp [hl] at h
  simp only [hl] at h
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩
  · simp [ho] at h
  simp only [ho] at h
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] with _ | ⟨ands, p4⟩
  · simp [ha] at h
  simp only [ha, Option.some.injEq] at h
  subst h
  obtain ⟨hm_le, hm_eq⟩ := parseAigerHdr_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseLatchesAux_wf (hdr.L - 0) 0 p1 #[] #[] lnxt lrst p2 rfl (Nat.zero_le _) rfl rfl
      (fun _ hi => by simp at hi) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf ho (fun _ hi => by simp at hi)
  obtain ⟨ha_sz, ha_bd⟩ :=
    parseAigAndsAux_wf (by unfold aigerMaxM at *; omega) (hdr.A - 0) 0 p3 #[] ands p4 rfl
      (Nat.zero_le _) rfl (fun _ hi => by simp at hi) ha
  exact {
    m_le := by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega
    latchNext_sz := hln_sz
    latchReset_sz := hlr_sz
    outs_sz := by simpa using ho_sz
    ands_sz := ha_sz
    latchNext_bd := fun i hi => by
      have := hln_bd i hi
      simpa [AigerSeq.M, ← hm_eq] using this
    outs_bd := fun j hj => by
      have := ho_bd j hj
      simpa [AigerSeq.M, ← hm_eq] using this
    ands_wf := ha_bd
  }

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
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, hbd⟩
  | succ k ih =>
    unfold parseRMapEntriesAux at h
    rcases hr : rd32LE bs pos with _ | ⟨w, pos1⟩
    · simp [hr] at h
    simp only [hr] at h
    have step_bd : ∀ e : RMapEntry,
        (match e with | .goldBit idx _ => idx < L0 | _ => True) →
        ∀ i (hi : i < (acc.push e).size),
          match (acc.push e)[i] with | .goldBit idx _ => idx < L0 | _ => True := by
      intro e he i hi
      simp only [Array.size_push] at hi
      by_cases hi' : i < acc.size
      · simp only [Array.getElem_push, hi', ↓reduceDIte]
        exact hbd i hi'
      · simp only [Array.getElem_push, hi', ↓reduceDIte]
        exact he
    by_cases h1 : w = rmapFree
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨hs, hb⟩ := ih h (step_bd .free trivial)
      simp only [Array.size_push] at hs
      exact ⟨by omega, hb⟩
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : w = rmapConst0
      · simp only [h2, beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨hs, hb⟩ := ih h (step_bd (.constVal false) trivial)
        simp only [Array.size_push] at hs
        exact ⟨by omega, hb⟩
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : w = rmapConst1
        · simp only [h3, beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨hs, hb⟩ := ih h (step_bd (.constVal true) trivial)
          simp only [Array.size_push] at hs
          exact ⟨by omega, hb⟩
        · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · simp at h
          · next hlt =>
            obtain ⟨hs, hb⟩ := ih h (step_bd (.goldBit (w >>> 1).toNat ((w &&& 1) != 0)) (by omega))
            simp only [Array.size_push] at hs
            exact ⟨by omega, hb⟩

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
    rcases hr1 : rd32LE bs pos with _ | ⟨pi32, pos1⟩
    · simp [hr1] at h
    simp only [hr1] at h
    rcases hr2 : rd32LE bs pos1 with _ | ⟨val32, pos2⟩
    · simp [hr2] at h
    simp only [hr2] at h
    by_cases hpi : I0 ≤ pi32.toNat
    · simp [hpi] at h
    simp only [hpi, ↓reduceIte] at h
    by_cases hval : val32 != 0 && val32 != 1
    · simp [hval] at h
    simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
    cases prev with
    | none =>
      simp only at h
      subst hprev
      exact ih h
        (fun c hc => by simp at hc; rcases hc with rfl; omega)
        (by simp)
        (fun c hc => by simp at hc; rcases hc with rfl; exact Nat.le_refl _)
    | some p =>
      by_cases hlt : p < pi32.toNat
      · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hbd' : ∀ c ∈ (pi32.toNat, val32 == 1) :: acc, c.1 < I0 := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · omega
          · exact hbd c hmem
        have hsorted' :
            (((pi32.toNat, val32 == 1) :: acc).reverse.map Prod.fst).Pairwise (· < ·) := by
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨hsorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          simp only [List.mem_map, List.mem_reverse] at ha
          rcases ha with ⟨c, hc, rfl⟩
          exact Nat.lt_of_le_of_lt (hprev c hc) hlt
        have hprev' : ∀ c ∈ (pi32.toNat, val32 == 1) :: acc, c.1 ≤ pi32.toNat := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hprev c hmem) hlt)
        exact ih h hbd' hsorted' hprev'
      · simp [hlt] at h

/-- Every successfully parsed `RMap` satisfies `rm.Wf I0 L0 L1`. -/
theorem parseRMap_wf {bs : List UInt8} {I0 L0 L1 : Nat} {rm : RMap}
    (h : parseRMap bs I0 L0 L1 = some rm) : rm.Wf I0 L0 L1 := by
  unfold parseRMap at h
  by_cases hemp : bs.isEmpty
  · simp only [hemp, ↓reduceIte] at h
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h
      subst h
      have heq' : L0 = L1 := by simpa using heq
      subst heq'
      refine ⟨by simp, fun i hi => ?_, fun _ hc => by simp at hc, by simp⟩
      simp at hi ⊢
      exact hi
    · simp at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    rcases hr : rd32List bs 4 0 #[] with _ | ⟨hdr, pos1⟩
    · simp [hr] at h
    simp only [hr] at h
    split at h
    · rcases he : parseRMapEntriesAux bs L0 L1 pos1 #[] with _ | ⟨entries, pos2⟩
      · simp [he] at h
      simp only [he] at h
      rcases hp : parseRMapPiConstsAux bs I0 (hdr.getD 3 0).toNat pos2 none [] with
          _ | ⟨piConsts, posEnd⟩
      · simp only [hp] at h; simp at h
      simp only [hp] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hesz, hebd⟩ := parseRMapEntriesAux_wf he (fun _ hi => by simp at hi)
        obtain ⟨hpbd, hpsorted⟩ := parseRMapPiConstsAux_wf hp
          (fun _ hc => by simp at hc) (by simp) rfl
        exact ⟨by simpa using hesz, hebd, hpbd, hpsorted⟩
      · simp at h
    · simp at h

/-- An empty `RMAP1` buffer (`[]`) imposes no primary-input constant constraints. -/
theorem parseRMap_empty_piConsts {I0 L0 L1 : Nat} {rm : RMap}
    (h : parseRMap [] I0 L0 L1 = some rm) : rm.piConsts = [] := by
  unfold parseRMap at h
  simp only [List.isEmpty_nil, ↓reduceIte] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp at h


/-! ## 5. One-Step Equation Unfoldings for Downstream Proofs & Tests -/

/-- One-step unfolding of `parseDecAux`. -/
theorem parseDecAux_step (bs : List UInt8) (pos v nd : Nat) :
    parseDecAux bs pos v nd =
      if h : pos < bs.length then
        let c := bs[pos].toNat
        if 48 ≤ c && c ≤ 57 then
          let v' := v * 10 + (c - 48)
          let nd' := nd + 1
          if 10 < nd' || 0xFFFFFFFF < v' then none
          else parseDecAux bs (pos + 1) v' nd'
        else
          if nd == 0 then none else some (UInt32.ofNat v, pos)
      else
        if nd == 0 then none else some (UInt32.ofNat v, pos) := by
  rw [parseDecAux]

/-- One-step unfolding of `parseVarintAux`. -/
theorem parseVarintAux_step (bs : List UInt8) (pos x i : Nat) :
    parseVarintAux bs pos x i =
      if i < 5 then
        if h : pos < bs.length then
          let c := bs[pos].toNat
          let x' := x ||| ((c &&& 0x7F) <<< (7 * i))
          if (c &&& 0x80) == 0 then
            if 0xFFFFFFFF < x' then none else some (UInt32.ofNat x', pos + 1)
          else
            parseVarintAux bs (pos + 1) x' (i + 1)
        else none
      else none := by
  rw [parseVarintAux]

/-- One-step unfolding of `parseLatchesAux`. -/
theorem parseLatchesAux_step (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      if idx < total then
        match parseDec bs pos with
        | none => none
        | some (nxt, pos1) =>
          if 2 * M + 1 < nxt.toNat then none
          else if h : pos1 < bs.length then
            let b := bs[pos1]
            if b == 10 then
              parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
                (accNxt.push nxt) (accRst.push .zero)
            else if b == 32 then
              match parseDec bs (pos1 + 1) with
              | none => none
              | some (rst, pos2) =>
                match parseCh bs pos2 10 with
                | none => none
                | some pos3 =>
                  let lr :=
                    if rst == 0 then some LatchReset.zero
                    else if rst == 1 then some LatchReset.one
                    else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                    else none
                  match lr with
                  | none => none
                  | some r =>
                    parseLatchesAux bs I M total (idx + 1) pos3
                      (accNxt.push nxt) (accRst.push r)
            else none
          else none
      else some (accNxt, accRst, pos) := by
  rw [parseLatchesAux]

/-- One-step unfolding of `parseAigAndsAux`. -/
theorem parseAigAndsAux_step (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) :
    parseAigAndsAux bs I L total j pos acc =
      if j < total then
        let lhs := 2 * (I + L + 1 + j)
        match parseVarint bs pos with
        | none => none
        | some (d0, pos1) =>
          if d0 == 0 || lhs < d0.toNat then none
          else
            let r0 := lhs - d0.toNat
            match parseVarint bs pos1 with
            | none => none
            | some (d1, pos2) =>
              if r0 < d1.toNat then none
              else
                let r1 := r0 - d1.toNat
                parseAigAndsAux bs I L total (j + 1) pos2
                  (acc.push (UInt32.ofNat r1, UInt32.ofNat r0))
      else some (acc, pos) := by
  rw [parseAigAndsAux]

end

end LeanQbe.T.Examples.Cec.Seq
