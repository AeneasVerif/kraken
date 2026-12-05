/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Target

/-!
# Shared Oracle Hints Decoder (`OracleDecoder`)

Base64 / delta-trie / symbol-table decoder shared across all generated `Oracle/{Amd64,Arm64}/*.lean`
modules so each arch oracle file imports `LeanQbe.T.OracleDecoder` instead of re-emitting `~151`
lines of identical decoder boilerplate.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.OracleDecoder

open LeanQbe.T

@[expose] def d64 (c : Char) : Nat :=
  let n := c.toNat
  if n >= 97 then n - 61
  else if n >= 65 then n - 55
  else if n >= 48 then n - 48
  else if n == 43 then 62 else 63

@[expose] def rNatAux (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    let v := d64 c; let acc' := acc * 32 + v % 32
    if v >= 32 then rNatAux acc' cs else (acc', cs)

@[expose] def rNat (cs : List Char) : Nat × List Char := rNatAux 0 cs

@[expose] def rList {α : Type} (f : List Char → α × List Char) :
    Nat → List Char → List α × List Char
  | 0, cs => ([], cs)
  | n + 1, cs =>
    let (x, cs1) := f cs; let (xs, cs2) := rList f n cs1; (x :: xs, cs2)

@[expose] def rDeltas {α : Type} (f : List Char → α × List Char) :
    Nat → Bool → Nat → List Char → List (Nat × α) × List Char
  | 0, _, _, cs => ([], cs)
  | n + 1, isF, prev, cs =>
    let (d, cs1) := rNat cs
    let k := if isF then d else prev + 1 + d
    let (v, cs2) := f cs1
    let (rest, cs3) := rDeltas f n false k cs2
    ((k, v) :: rest, cs3)

@[expose] def rTrie {α : Type} (f : List Char → α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := rNat cs
  let (ps, cs2) := rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, v) => t.insert k v) .empty, cs2)

@[expose] def rTrieOpt {α : Type} (f : List Char → Option α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := rNat cs
  let (ps, cs2) := rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, vo) => match vo with | some v => t.insert k v | none => t) .empty,
    cs2)

@[expose] def mkBTGo : Nat → Nat → Nat → Nat → Trie Bool → Trie Bool
  | 0, _, _, _, acc => acc
  | k + 1, i, t, f, acc =>
    if t = 0 ∧ f = 0 then acc
    else
      let acc' := if t % 2 == 1 then acc.insert i true
        else if f % 2 == 1 then acc.insert i false else acc
      mkBTGo k (i + 1) (t / 2) (f / 2) acc'

@[expose] def rBTrie (cs : List Char) : Trie Bool × List Char :=
  let (tm, cs1) := rNat cs; let (fm, cs2) := rNat cs1
  (mkBTGo (tm + fm + 1) 0 tm fm .empty, cs2)

@[expose] def rBoolsAux : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: rBoolsAux n (m / 2)

@[expose] def rBools (cs : List Char) : List Bool × List Char :=
  let (n, cs1) := rNat cs; let (m, cs2) := rNat cs1
  (rBoolsAux n m, cs2)

@[expose] def sw : Nat → SlotWidth
  | 0 => .w64 | 1 => .w128 | 2 => .w256 | _ => .w512

@[expose] def rSymArg (cs : List Char) : SymArg × List Char :=
  let (t, cs1) := rNat cs
  match t with
  | 0 => (.immBool false, cs1)
  | 1 => (.immBool true, cs1)
  | 2 => let (w, c2) := rNat cs1; let (c, c3) := rNat c2
    (.immBits w (BitVec.ofNat 64 c), c3)
  | 3 => let (w, c2) := rNat cs1; let (c, c3) := rNat c2
    (.immVec (sw w) (BitVec.ofNat 512 c), c3)
  | k + 4 => (.var k, cs1)

@[expose] def rLoc {R V C : Type} (locs : Array (Loc R V C))
    (cs : List Char) : Option (Loc R V C) × List Char :=
  let (i, cs1) := rNat cs; (locs[i]?, cs1)

@[expose] def rMove {R V C : Type} (regs : Array R) (vregs : Array V) (conds : Array C)
    (cs : List Char) : Option (Move R V C) × List Char :=
  let (t, cs1) := rNat cs
  match t with
  | 0 => let (d, c2) := rNat cs1; let (s, c3) := rNat c2
    ((regs[d]?.bind fun dr => regs[s]?.map (.mov dr ·)), c3)
  | 1 => let (d, c2) := rNat cs1; let (c, c3) := rNat c2
    (regs[d]?.map (.movi · (BitVec.ofNat 64 c)), c3)
  | 2 => let (d, c2) := rNat cs1; let (i, c3) := rNat c2
    (regs[d]?.map (.ld · i), c3)
  | 3 => let (i, c2) := rNat cs1; let (s, c3) := rNat c2
    (regs[s]?.map (.st i ·), c3)
  | 4 => let (d, c2) := rNat cs1; let (c, c3) := rNat c2
    ((regs[d]?.bind fun dr => conds[c]?.map (.setcc dr ·)), c3)
  | 5 => let (w, c2) := rNat cs1; let (d, c3) := rNat c2; let (s, c4) := rNat c3
    ((vregs[d]?.bind fun dv => vregs[s]?.map (.vmov (sw w) dv ·)), c4)
  | 6 => let (w, c2) := rNat cs1; let (d, c3) := rNat c2; let (c, c4) := rNat c3
    (vregs[d]?.map (.vmovi (sw w) · (BitVec.ofNat 512 c)), c4)
  | 7 => let (w, c2) := rNat cs1; let (d, c3) := rNat c2; let (i, c4) := rNat c3
    (vregs[d]?.map (.vld (sw w) · i), c4)
  | _ => let (w, c2) := rNat cs1; let (i, c3) := rNat c2; let (s, c4) := rNat c3
    (vregs[s]?.map (.vst (sw w) i ·), c4)

@[expose] def rEntry {R V C : Type} (locs : Array (Loc R V C))
    (cs : List Char) : Entry R V C × List Char :=
  let (nl, c1) := rNat cs
  let (lv, c2) := rList (fun s => let (sa, s1) := rSymArg s
    let (lo, s2) := rLoc locs s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := rNat c2
  let (pl, c4) := rList (rLoc locs) np c3
  let (lz, c5) := rBools c4; let (pz, c6) := rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def rPre {R V C : Type} (regs : Array R) (vregs : Array V) (conds : Array C)
    (cs : List Char) : PreStep R V C × List Char :=
  let (pk, c1) := rNat cs
  let (ms, c2) := rList (rMove regs vregs conds) (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def decHints {R V C : Type} (regs : Array R) (vregs : Array V) (conds : Array C)
    (locs : Array (Loc R V C)) (chunks : Array String) : Hints R V C :=
  let cs := (chunks.foldl (· ++ ·) "").toList
  let (dt, c1) := rTrieOpt (rLoc locs) cs
  let (et, c2) := rTrie (rEntry locs) c1
  let (pt, c3) := rTrie (rPre regs vregs conds) c2
  let (vt, c4) := rTrie rVar c3
  let (el, c5) := rBTrie c4; let (ij, c6) := rBTrie c5
  let (dj, c7) := rBTrie c6; let (dl, c8) := rBTrie c7
  let (df, c9) := rBTrie c8; let (mh, c10) := rBTrie c9
  let (ns, c11) := rNat c10; let (sn, c12) := rNat c11
  let (sv, c13) := rList (fun s => let (i, s1) := rNat s; (regs[i]?, s1)) sn c12
  let fb := if c13.isEmpty then .empty else (rBTrie c13).1
  { dest := dt, entry := et, pre := pt, variant := vt, elide := el, invertJnz := ij
    deferJnz := dj, deferLea := dl, deadFlags := df, mulHiIps := mh, flagOnlyBool := fb
    nslots := ns, saved := sv.filterMap id }

end LeanQbe.T.OracleDecoder
