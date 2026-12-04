/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter

/-!
# Pure Two-Buffer `CEC2` Problem & `CEH2` Hints Wire Format (`Cec.Ref.Wire`)

Defines the cleanly separated two-buffer wire format for CEC v2:
- Immutable problem buffer `CEC2` (`parseCecProb`):
  `[magic=0x32434543, ver=2, n_pi, n_gates, n_out]`
  (`20 B`, zero `n_ops`/`opsPos`) + topological gates + output pairs (`1 ≤ n_out ≤ 1048576`).
- Untrusted guidance stream `CEH2` (`parseCecHints`): `[magic=0x32484543, n_ops]` followed by
  length-prefixed `[tag:u32, len:u32, payload...]` records (`STRASH`, `EQUIV_SAT`, `EQUIV_ART_CUT`,
  `OUTPUT_SAT`, `CEX_PI`, `EQUIV_SIM`) — zero LRAT opcodes.

Strictly pure (`0` theorems/lemmas, `P-Ref = 0`, `0` C0/WP/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Ref

open LeanQbe.T.Examples.Bitblast.Ref

@[expose] public section

/-! ## 1. `CEC2` / `CEH2` Wire Constants & Return Codes -/

/-- `CEC2` problem buffer magic (`"CEC2"` little-endian). -/
def cec2Magic : UInt32 := 0x32434543
/-- `CEC2` wire format version (`2`). -/
def cec2Version : UInt32 := 2
/-- `CEH2` untrusted hints stream magic (`"CEH2"` little-endian). -/
def ceh2Magic : UInt32 := 0x32484543

/-- Maximum node count (`orig_len < 2^26`). -/
def cecMaxNodes : Nat := 0x04000000
/-- Maximum output pair count (`1 ≤ n_out ≤ 1048576`). -/
def cecMaxOut : Nat := 1048576
/-- Maximum ARiSCA cut width (`1 ≤ w ≤ 128`). -/
def cecMaxArtWidth : Nat := 128
/-- Maximum exhaustive cut-simulation width (`k ≤ 12`). -/
def cecSimMaxCut : Nat := 12

/-- `CEH2` opcode: advance structural hashing up to `stop_node`. -/
def cecOpStrash : UInt32 := 1
/-- `CEH2` opcode: refute `t ≠ r` on a local AIG cone via Kitten/Kissat. -/
def cecOpEquivSat : UInt32 := 2
/-- `CEH2` opcode: refute a `w`-bit cut-cone miter via bundled ARiSCA (`M3`). -/
def cecOpEquivArtCut : UInt32 := 3
/-- `CEH2` opcode: refute final miter root on a local AIG cone via Kitten/Kissat. -/
def cecOpOutputSat : UInt32 := 4
/-- `CEH2` opcode: verify a candidate primary-input counterexample on `orig`. -/
def cecOpCexPi : UInt32 := 5
/-- `CEH2` opcode: verify `t = r` on a local cut-cone (`k ≤ 12`) via 64-bit truth-table sim. -/
def cecOpEquivSim : UInt32 := 6
/-- `CEH2` opcode: re-strash specified original gates under the current `subst` map. -/
def cecOpReStrash : UInt32 := 7
/-- `CEH2` opcode: refute a `(w_lo + w_hi)`-bit cut-cone miter with auxiliary AND gates. -/
def cecOpEquivArtCutAux : UInt32 := 8

/-- Return code for parse failure, OOM, fuel limit, or rejected check. -/
def cecReject : UInt64 := 0
/-- Return code for verified counterexample (`∃ ρ, outputs differ`). -/
def cecSat : UInt64 := 10
/-- Return code for verified combinational equivalence (`MiterEquiv`). -/
def cecAccept : UInt64 := 20

/-! ## 2. Little-Endian Decoders & `CEC2` Problem Parser -/

/-- Read a 32-bit little-endian `UInt32` at byte offset `pos`. -/
def rd32LE (bs : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  if h : pos + 4 ≤ bs.length then
    let b0 := (bs[pos]'(by omega)).toUInt32
    let b1 := (bs[pos + 1]'(by omega)).toUInt32
    let b2 := (bs[pos + 2]'(by omega)).toUInt32
    let b3 := (bs[pos + 3]'(by omega)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), pos + 4)
  else
    none

/-- Read `n` consecutive 32-bit little-endian `UInt32` values starting at `pos`. -/
def rd32List (bs : List UInt8) : Nat → Nat → Array UInt32 → Option (Array UInt32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | some (w, pos') => rd32List bs k pos' (acc.push w)
    | none => none

/-- Read `n` consecutive 32-bit little-endian `Nat` values starting at `pos`. -/
def rdNatList (bs : List UInt8) : Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | some (w, pos') => rdNatList bs k pos' (w.toNat :: acc)
    | none => none

/-- Read `len` consecutive bytes starting at `pos`. -/
def rdBytesSlice (bs : List UInt8) (len pos : Nat) : Option (List UInt8 × Nat) :=
  if pos + len ≤ bs.length then
    some ((bs.drop pos).take len, pos + len)
  else
    none

/-- Parsed `CEC2` combinational miter problem (`orig` AIG and output literal pairs). -/
structure CecProb where
  orig : Aig
  outs : List (UInt32 × UInt32)

/-- Project `CecProb` to its `CecMiter` semantic target. -/
def CecProb.toMiter (p : CecProb) : CecMiter :=
  ⟨p.orig, p.outs⟩

/-- Well-formedness properties guaranteed by `parseCecProb`. -/
structure ProbWf (p : CecProb) : Prop where
  orig_wf : p.orig.Wf
  orig_bd : p.orig.A + 1 + p.orig.nodes.size < cecMaxNodes
  outs_ne : 1 ≤ p.outs.length
  outs_le : p.outs.length ≤ cecMaxOut
  outs_bd : ∀ q ∈ p.outs,
    (q.1 >>> 1).toNat < p.orig.A + 1 + p.orig.nodes.size ∧
    (q.2 >>> 1).toNat < p.orig.A + 1 + p.orig.nodes.size

/-- Parse `total` topological `(lhs, rhs)` AND gate pairs starting at byte offset `pos`. -/
def parseGates (bs : List UInt8) (nPi total pos idx : Nat) (acc : Array (UInt32 × UInt32)) :
    Option (Array (UInt32 × UInt32) × Nat) :=
  if idx < total then
    match rd32LE bs pos with
    | none => none
    | some (lhs, pos1) =>
      match rd32LE bs pos1 with
      | none => none
      | some (rhs, pos2) =>
        let nd := nPi + 1 + idx
        if (lhs >>> 1).toNat < nd && (rhs >>> 1).toNat < nd then
          parseGates bs nPi total pos2 (idx + 1) (acc.push (lhs, rhs))
        else
          none
  else
    some (acc, pos)
termination_by total - idx

/-- Parse `k` output literal pairs `(lhs, rhs)` referencing nodes strictly `< origLen`. -/
def parseOutPairs (bs : List UInt8) (origLen : Nat) :
    Nat → Nat → List (UInt32 × UInt32) → Option (List (UInt32 × UInt32) × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | none => none
    | some (lhs, pos1) =>
      match rd32LE bs pos1 with
      | none => none
      | some (rhs, pos2) =>
        if (lhs >>> 1).toNat < origLen && (rhs >>> 1).toNat < origLen then
          parseOutPairs bs origLen k pos2 ((lhs, rhs) :: acc)
        else
          none

/-- Parse the `CEC2` binary problem buffer `[magic=0x32434543, ver=2, n_pi, n_gates, n_out]`
followed by `n_gates` topological AND gates and `n_out` output pairs (exact length match). -/
def parseCecProb (bs : List UInt8) : Option CecProb :=
  match rd32List bs 5 0 #[] with
  | none => none
  | some (hdr, pos0) =>
    let magic := hdr.getD 0 0
    let ver := hdr.getD 1 0
    let nPi := (hdr.getD 2 0).toNat
    let nGates := (hdr.getD 3 0).toNat
    let nOut := (hdr.getD 4 0).toNat
    let origLen := nPi + 1 + nGates
    if magic == cec2Magic && ver == cec2Version &&
        origLen < cecMaxNodes && 1 ≤ nOut && nOut ≤ cecMaxOut then
      match parseGates bs nPi nGates pos0 0 #[] with
      | none => none
      | some (gates, pos1) =>
        match parseOutPairs bs origLen nOut pos1 [] with
        | none => none
        | some (outs, pos2) =>
          if pos2 == bs.length then
            some { orig := { A := nPi, nodes := gates }, outs := outs }
          else
            none
    else
      none

/-! ## 3. Untrusted `CEH2` Guidance Stream Parser & Wire Builders -/

/-- Decoded `CEH2` guidance record (length-prefixed, zero LRAT opcodes). -/
inductive Ceh2Op where
  | strash (stopNode : Nat)
  | equivSat (target : Nat) (refLit flags : UInt32) (cone : List Nat)
  | equivArtCut (lhs rhs : List UInt32) (cutNodes cone origTargets : List Nat)
  | outputSat (cone : List Nat)
  | cexPi (piBits : Array UInt32)
  | equivSim (target : Nat) (refLit flags : UInt32) (cutNodes cone : List Nat)
  | reStrash (nodes : List Nat)
  | equivArtCutAux (wLo : Nat) (lhs rhs : List UInt32) (cutNodes cone : List Nat)
      (auxGates auxOlits : List UInt32) (origTargets : List Nat)
  deriving Repr, DecidableEq

/-- Decode one length-prefixed `CEH2` payload (`tag`, `payload` slice of exact byte length). -/
def parseCeh2Payload (tag : UInt32) (payload : List UInt8) : Option Ceh2Op :=
  if tag == cecOpStrash then
    if payload.length == 4 then
      match rd32LE payload 0 with
      | some (stopNode, _) => some (.strash stopNode.toNat)
      | none => none
    else none
  else if tag == cecOpEquivSat then
    match rd32List payload 4 0 #[] with
    | none => none
    | some (hdr, p1) =>
      let target := (hdr.getD 0 0).toNat
      let refLit := hdr.getD 1 0
      let flags := hdr.getD 2 0
      let nCone := (hdr.getD 3 0).toNat
      if payload.length == 16 + 4 * nCone then
        match rdNatList payload nCone p1 [] with
        | some (cone, _) => some (.equivSat target refLit flags cone)
        | none => none
      else none
  else if tag == cecOpEquivArtCut then
    match rd32List payload 3 0 #[] with
    | none => none
    | some (hdr, p1) =>
      let w := (hdr.getD 0 0).toNat
      let nCut := (hdr.getD 1 0).toNat
      let nCone := (hdr.getD 2 0).toNat
      if 1 ≤ w && w ≤ cecMaxArtWidth &&
          payload.length == 12 + 4 * (3 * w + nCut + nCone) then
        match rd32List payload w p1 #[] with
        | none => none
        | some (lhs, p2) =>
          match rd32List payload w p2 #[] with
          | none => none
          | some (rhs, p3) =>
            match rdNatList payload nCut p3 [] with
            | none => none
            | some (cutNodes, p4) =>
              match rdNatList payload nCone p4 [] with
              | none => none
              | some (cone, p5) =>
                match rdNatList payload w p5 [] with
                | none => none
                | some (origTargets, _) =>
                  some (.equivArtCut lhs.toList rhs.toList cutNodes cone origTargets)
      else none
  else if tag == cecOpOutputSat then
    match rd32LE payload 0 with
    | none => none
    | some (nCone32, p1) =>
      let nCone := nCone32.toNat
      if payload.length == 4 + 4 * nCone then
        match rdNatList payload nCone p1 [] with
        | some (cone, _) => some (.outputSat cone)
        | none => none
      else none
  else if tag == cecOpCexPi then
    match rd32LE payload 0 with
    | none => none
    | some (nWords32, p1) =>
      let nWords := nWords32.toNat
      if payload.length == 4 + 4 * nWords then
        match rd32List payload nWords p1 #[] with
        | some (words, _) => some (.cexPi words)
        | none => none
      else none
  else if tag == cecOpEquivSim then
    match rd32List payload 5 0 #[] with
    | none => none
    | some (hdr, p1) =>
      let target := (hdr.getD 0 0).toNat
      let refLit := hdr.getD 1 0
      let flags := hdr.getD 2 0
      let nCut := (hdr.getD 3 0).toNat
      let nCone := (hdr.getD 4 0).toNat
      if nCut ≤ cecSimMaxCut && payload.length == 20 + 4 * (nCut + nCone) then
        match rdNatList payload nCut p1 [] with
        | none => none
        | some (cutNodes, p2) =>
          match rdNatList payload nCone p2 [] with
          | none => none
          | some (cone, _) =>
            some (.equivSim target refLit flags cutNodes cone)
      else none
  else if tag == cecOpReStrash then
    match rd32LE payload 0 with
    | none => none
    | some (nNodes32, p1) =>
      let nNodes := nNodes32.toNat
      if payload.length == 4 + 4 * nNodes then
        match rdNatList payload nNodes p1 [] with
        | some (nodes, _) => some (.reStrash nodes)
        | none => none
      else none
  else if tag == cecOpEquivArtCutAux then
    match rd32List payload 5 0 #[] with
    | none => none
    | some (hdr, p1) =>
      let wLo := (hdr.getD 0 0).toNat
      let wHi := (hdr.getD 1 0).toNat
      let nCut := (hdr.getD 2 0).toNat
      let nCone := (hdr.getD 3 0).toNat
      let nAux := (hdr.getD 4 0).toNat
      if wLo ≤ cecMaxArtWidth && 1 ≤ wHi && wHi ≤ cecMaxArtWidth &&
          wLo + wHi ≤ cecMaxArtWidth &&
          payload.length == 20 + 4 * (3 * wHi + 2 * wLo + nCut + nCone + 2 * nAux) then
        match rd32List payload wHi p1 #[] with
        | none => none
        | some (lhs, p2) =>
          match rd32List payload wHi p2 #[] with
          | none => none
          | some (rhs, p3) =>
            match rdNatList payload nCut p3 [] with
            | none => none
            | some (cutNodes, p4) =>
              match rdNatList payload nCone p4 [] with
              | none => none
              | some (cone, p5) =>
                match rd32List payload (2 * nAux) p5 #[] with
                | none => none
                | some (auxGates, p6) =>
                  match rd32List payload (2 * wLo) p6 #[] with
                  | none => none
                  | some (auxOlits, p7) =>
                    match rdNatList payload wHi p7 [] with
                    | none => none
                    | some (origTargets, _) =>
                      some (.equivArtCutAux wLo lhs.toList rhs.toList cutNodes cone
                        auxGates.toList auxOlits.toList origTargets)
      else none
  else
    none

/-- Decode `k` length-prefixed `[tag:u32, len:u32, payload]` records from `bs` at `pos`. -/
def parseCeh2OpsAux (bs : List UInt8) : Nat → Nat → List Ceh2Op → Option (List Ceh2Op × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | none => none
    | some (tag, pos1) =>
      match rd32LE bs pos1 with
      | none => none
      | some (len32, pos2) =>
        match rdBytesSlice bs len32.toNat pos2 with
        | none => none
        | some (payload, pos3) =>
          match parseCeh2Payload tag payload with
          | none => none
          | some op => parseCeh2OpsAux bs k pos3 (op :: acc)

/-- Parse a `CEH2` guidance stream `[magic=0x32484543, n_ops]` followed by `n_ops` records. -/
def parseCecHints (bs : List UInt8) : Option (List Ceh2Op) :=
  match rd32LE bs 0 with
  | none => none
  | some (magic, pos1) =>
    if magic == ceh2Magic then
      match rd32LE bs pos1 with
      | none => none
      | some (nOps32, pos2) =>
        match parseCeh2OpsAux bs nOps32.toNat pos2 [] with
        | none => none
        | some (ops, posEnd) =>
          if posEnd == bs.length then some ops else none
    else
      none

/-- Encode a 32-bit unsigned word in little-endian byte order. -/
def u32LE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n &&& 0xFF)
  , UInt8.ofNat ((n >>> 8) &&& 0xFF)
  , UInt8.ofNat ((n >>> 16) &&& 0xFF)
  , UInt8.ofNat ((n >>> 24) &&& 0xFF) ]

/-- Encode a list of 32-bit unsigned words in little-endian byte order. -/
def u32sLE (xs : List Nat) : List UInt8 :=
  xs.flatMap u32LE

/-- Encode a `CEC2` problem buffer from `(nPi, gates, outs)`. -/
def encodeCecProb (nPi : Nat) (gates outs : List (Nat × Nat)) : List UInt8 :=
  u32sLE [cec2Magic.toNat, cec2Version.toNat, nPi, gates.length, outs.length] ++
  u32sLE (gates.flatMap fun p => [p.1, p.2]) ++
  u32sLE (outs.flatMap fun p => [p.1, p.2])

/-- Wrap `(tag, payloadWords)` into a length-prefixed `CEH2` record. -/
def encodeCeh2Record (tag : UInt32) (payloadWords : List Nat) : List UInt8 :=
  u32sLE [tag.toNat, 4 * payloadWords.length] ++ u32sLE payloadWords

/-- Encode one `Ceh2Op` into its length-prefixed `CEH2` record bytes. -/
def encodeCeh2Op : Ceh2Op → List UInt8
  | .strash stopNode => encodeCeh2Record cecOpStrash [stopNode]
  | .equivSat target refLit flags cone =>
    encodeCeh2Record cecOpEquivSat ([target, refLit.toNat, flags.toNat, cone.length] ++ cone)
  | .equivArtCut lhs rhs cutNodes cone origTargets =>
    encodeCeh2Record cecOpEquivArtCut
      ([lhs.length, cutNodes.length, cone.length] ++
        lhs.map UInt32.toNat ++ rhs.map UInt32.toNat ++ cutNodes ++ cone ++ origTargets)
  | .outputSat cone =>
    encodeCeh2Record cecOpOutputSat ([cone.length] ++ cone)
  | .cexPi piBits =>
    encodeCeh2Record cecOpCexPi ([piBits.size] ++ piBits.toList.map UInt32.toNat)
  | .equivSim target refLit flags cutNodes cone =>
    encodeCeh2Record cecOpEquivSim
      ([target, refLit.toNat, flags.toNat, cutNodes.length, cone.length] ++ cutNodes ++ cone)
  | .reStrash nodes =>
    encodeCeh2Record cecOpReStrash ([nodes.length] ++ nodes)
  | .equivArtCutAux wLo lhs rhs cutNodes cone auxGates auxOlits origTargets =>
    encodeCeh2Record cecOpEquivArtCutAux
      ([wLo, lhs.length, cutNodes.length, cone.length, auxGates.length / 2] ++
        lhs.map UInt32.toNat ++ rhs.map UInt32.toNat ++ cutNodes ++ cone ++
        auxGates.map UInt32.toNat ++ auxOlits.map UInt32.toNat ++ origTargets)

/-- Encode a `CEH2` guidance stream from a list of `Ceh2Op` records. -/
def encodeCecHints (ops : List Ceh2Op) : List UInt8 :=
  u32sLE [ceh2Magic.toNat, ops.length] ++ ops.flatMap encodeCeh2Op

end

end LeanQbe.T.Examples.Cec.Ref
