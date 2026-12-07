/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger

/-!
# Gate-Level `QuartzCec` & `Arisca` Verification for 32-Bit RV32I Subsystems
  (`Quartz.Examples.Rv32iGates`)

Proves `<= std3` (`0` behavioral Verilog/SV semantics, `0` unsafe axioms):
1. Combinational equivalence of `rv32iDecodeFns` (`32 → 61`) and `rv32iBranchFns` (`67 → 1`)
   against structural standard-cell `ElabNetlist`s (`rv32iDec_eq_netlist`, `rv32iBr_eq_netlist`).
2. `Arisca` `parseAig` round-trip (`rv32iAlu_arisca_parse_roundtrip`) and `SPEC_MITER` equivalence
   bridge (`rv32iAlu_eq_of_ariscaMiter`) on the full 32-bit 10-operation ALU `rv32iAluFns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iCore

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (u32Bound)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section GateSubsystems

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

@[expose] public section

def gF (y : Nat) : CombNetDriver := ⟨y, .const false⟩
def gT (y : Nat) : CombNetDriver := ⟨y, .const true⟩
def gB (y a : Nat) : CombNetDriver := ⟨y, .net a⟩
def gN (y a : Nat) : CombNetDriver := ⟨y, .not (.net a)⟩
def gA (y a b : Nat) : CombNetDriver := ⟨y, .and (.net a) (.net b)⟩
def gO (y a b : Nat) : CombNetDriver := ⟨y, .or (.net a) (.net b)⟩
def gX (y a b : Nat) : CombNetDriver := ⟨y, .xor (.net a) (.net b)⟩
def gI (y s t f : Nat) : CombNetDriver := ⟨y, .ite (.net s) (.net t) (.net f)⟩

def optGet {α : Type} : (o : Option α) → o.isSome = true → α
  | some a, _ => a

def exceptGet {ε α : Type} : (r : Except ε α) → r.isOk = true → α
  | .ok a, _ => a

def decDrvs : List CombNetDriver := [
  gN 93 2, gN 94 3, gN 95 6, gA 96 0 1, gA 97 96 93, gA 98 97 94, gA 99 98 4, gA 100 99 5
  , gA 101 100 95, gN 102 2, gN 103 3, gN 104 5, gN 105 6, gA 106 0 1, gA 107 106 102
  , gA 108 107 103, gA 109 108 4, gA 110 109 104, gA 111 110 105, gN 112 2, gN 113 3, gN 114 4
  , gA 115 0 1, gA 116 115 112, gA 117 116 113, gA 118 117 114, gA 119 118 5, gA 120 119 6
  , gN 121 3, gN 122 6, gA 123 0 1, gA 124 123 2, gA 125 124 121, gA 126 125 4, gA 127 126 5
  , gA 128 127 122, gN 129 3, gN 130 5, gN 131 6, gA 132 0 1, gA 133 132 2, gA 134 133 129
  , gA 135 134 4, gA 136 135 130, gA 137 136 131, gN 138 4, gA 139 0 1, gA 140 139 2
  , gA 141 140 3, gA 142 141 138, gA 143 142 5, gA 144 143 6, gN 145 3, gN 146 4, gA 147 0 1
  , gA 148 147 2, gA 149 148 145, gA 150 149 146, gA 151 150 5, gA 152 151 6, gN 153 12
  , gN 154 13, gN 155 14, gA 156 153 154, gA 157 156 155, gN 158 13, gA 159 12 158
  , gA 160 159 14, gO 161 101 111, gA 162 101 157, gA 163 161 160, gO 164 162 163, gA 165 164 30
  , gF 166, gF 167, gF 168, gF 169, gF 170, gF 171, gF 172, gF 173, gF 174, gF 175, gF 176
  , gF 177, gF 178, gF 179, gF 180, gF 181, gF 182, gF 183, gF 184, gI 185 161 12 169
  , gI 186 161 13 170, gI 187 161 14 171, gI 188 161 165 172, gI 189 120 12 166
  , gI 190 120 13 167, gI 191 120 14 168, gN 192 7, gN 193 8, gN 194 9, gN 195 10, gN 196 11
  , gA 197 192 193, gA 198 197 194, gA 199 198 195, gA 200 199 196, gN 201 200, gO 202 128 137
  , gO 203 144 152, gO 204 161 202, gO 205 204 203, gA 206 205 201, gF 207, gF 208
  , gI 209 120 207 20, gI 210 120 8 21, gI 211 120 9 22, gI 212 120 10 23, gI 213 120 11 24
  , gI 214 120 25 25, gI 215 120 26 26, gI 216 120 27 27, gI 217 120 28 28, gI 218 120 29 29
  , gI 219 120 30 30, gI 220 120 7 31, gI 221 120 31 31, gI 222 120 31 31, gI 223 120 31 31
  , gI 224 120 31 31, gI 225 120 31 31, gI 226 120 31 31, gI 227 120 31 31, gI 228 120 31 31
  , gI 229 120 31 31, gI 230 120 31 31, gI 231 120 31 31, gI 232 120 31 31, gI 233 120 31 31
  , gI 234 120 31 31, gI 235 120 31 31, gI 236 120 31 31, gI 237 120 31 31, gI 238 120 31 31
  , gI 239 120 31 31, gI 240 120 31 31, gI 241 144 208 209, gI 242 144 21 210, gI 243 144 22 211
  , gI 244 144 23 212, gI 245 144 24 213, gI 246 144 25 214, gI 247 144 26 215
  , gI 248 144 27 216, gI 249 144 28 217, gI 250 144 29 218, gI 251 144 30 219
  , gI 252 144 20 220, gI 253 144 12 221, gI 254 144 13 222, gI 255 144 14 223
  , gI 256 144 15 224, gI 257 144 16 225, gI 258 144 17 226, gI 259 144 18 227
  , gI 260 144 19 228, gI 261 144 31 229, gI 262 144 31 230, gI 263 144 31 231
  , gI 264 144 31 232, gI 265 144 31 233, gI 266 144 31 234, gI 267 144 31 235
  , gI 268 144 31 236, gI 269 144 31 237, gI 270 144 31 238, gI 271 144 31 239
  , gI 272 144 31 240, gI 273 202 173 241, gI 274 202 174 242, gI 275 202 175 243
  , gI 276 202 176 244, gI 277 202 177 245, gI 278 202 178 246, gI 279 202 179 247
  , gI 280 202 180 248, gI 281 202 181 249, gI 282 202 182 250, gI 283 202 183 251
  , gI 284 202 184 252, gI 285 202 12 253, gI 286 202 13 254, gI 287 202 14 255
  , gI 288 202 15 256, gI 289 202 16 257, gI 290 202 17 258, gI 291 202 18 259
  , gI 292 202 19 260, gI 293 202 20 261, gI 294 202 21 262, gI 295 202 22 263
  , gI 296 202 23 264, gI 297 202 24 265, gI 298 202 25 266, gI 299 202 26 267
  , gI 300 202 27 268, gI 301 202 28 269, gI 302 202 29 270, gI 303 202 30 271
  , gI 304 202 31 272, gB 32 273, gB 33 274, gB 34 275, gB 35 276, gB 36 277, gB 37 278
  , gB 38 279, gB 39 280, gB 40 281, gB 41 282, gB 42 283, gB 43 284, gB 44 285, gB 45 286
  , gB 46 287, gB 47 288, gB 48 289, gB 49 290, gB 50 291, gB 51 292, gB 52 293, gB 53 294
  , gB 54 295, gB 55 296, gB 56 297, gB 57 298, gB 58 299, gB 59 300, gB 60 301, gB 61 302
  , gB 62 303, gB 63 304, gB 64 20, gB 65 21, gB 66 22, gB 67 23, gB 68 24, gB 69 15, gB 70 16
  , gB 71 17, gB 72 18, gB 73 19, gB 74 7, gB 75 8, gB 76 9, gB 77 10, gB 78 11, gB 79 206
  , gB 80 152, gB 81 144, gB 82 137, gB 83 128, gB 84 120, gB 85 111, gB 86 189, gB 87 190
  , gB 88 191, gB 89 185, gB 90 186, gB 91 187, gB 92 188 ]

def gRangeGo (cur : Nat) : Nat → List Nat
  | 0 => [] | k + 1 => cur :: gRangeGo (cur + 1) k

def gCmpBit (base a nb cin : Nat) : List CombNetDriver :=
  [gX base a nb, gX (base + 1) base cin, gA (base + 2) a nb, gA (base + 3) cin base,
   gO (base + 4) (base + 2) (base + 3)]

/-- Structural gate drivers (`465` standard cells) for 32-bit RV32I branch comparator. -/
def brDrvs : List CombNetDriver :=
  (gRangeGo 0 32).map (fun i => gX (68 + i) (32 + i) i)
  ++ [gO 100 68 69] ++ (gRangeGo 0 30).map (fun k => gO (101 + k) (100 + k) (70 + k))
  ++ [gN 131 130] ++ (gRangeGo 0 32).map (fun i => gN (132 + i) i) ++ [gT 164]
  ++ (gRangeGo 0 32).flatMap (fun i => gCmpBit (165 + 5 * i) (32 + i) (132 + i) (164 + 5 * i))
  ++ [gN 325 324, gN 326 63, gN 327 31] ++ (gRangeGo 0 31).map (fun i => gN (328 + i) i)
  ++ [gN 359 327, gT 360]
  ++ (gRangeGo 0 32).flatMap (fun i =>
    let a := if i < 31 then 32 + i else 326
    let nb := if i < 31 then 328 + i else 359
    gCmpBit (361 + 5 * i) a nb (360 + 5 * i))
  ++ [gN 521 520, gI 522 65 325 521, gN 523 522, gI 524 64 523 522, gN 525 65, gN 526 66,
      gA 527 64 525, gA 528 527 526, gN 529 131, gI 530 528 529 131, gI 531 66 524 530,
      gB 67 531]


/-- Structural standard-cell `ElabNetlist` (`273` gate drivers) for the full 32-bit RV32I
instruction decoder `rv32iDecodeFns`. -/
def rv32iDecElab : ElabNetlist :=
  { numNets := 305, piIds := (List.range 32).toArray
  , poSigs := ((List.range 61).map fun j => NetSig.net (32 + j)).toArray
  , flops := #[], drivers := decDrvs }

/-- Structural standard-cell `ElabNetlist` (`465` gate drivers) for the full 32-bit RV32I
branch comparator `rv32iBranchFns`. -/
def rv32iBrElab : ElabNetlist :=
  { numNets := 532, piIds := (List.range 67).toArray
  , poSigs := #[NetSig.net 67], flops := #[], drivers := brDrvs }


def aluOpt : Option AigerSeq := fastCompileQFnsToAigSeq (fun _ _ => rv32iAluFns)

end

public section

private def z (n : Nat) : List Nat := List.replicate n 0
private def r (lo hi : Nat) : List Nat := if lo ≤ hi then gRangeGo lo (hi - lo + 1) else []
private def fsS (c : Nat) (hs : List Nat) : FraigStep := .strash c hs
private def fsE (t ref : Nat) (cs : List Nat) : FraigStep := .equivSat t (UInt32.ofNat ref) cs
private def fsO (cs : List Nat) : FraigStep := .outputSat cs

private theorem optGet_eq {α : Type} :
    ∀ (o : Option α) (h : o.isSome = true), o = some (optGet o h)
  | some _, _ => rfl

private theorem exceptGet_eq {ε α : Type} :
    ∀ (r : Except ε α) (h : r.isOk = true), r = .ok (exceptGet r h)
  | .ok _, _ => rfl


private def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match Nat.add n 0 with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

private theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  unfold forceNat
  split <;> rename_i h
  · have : n = 0 := by omega
    subst this; rfl
  · rename_i m
    have : n = Nat.succ m := by omega
    rw [← this]

private def fastShiftGates (a0 n0 : Nat) : List (UInt32 × UInt32) → List (UInt32 × UInt32)
  | [] => []
  | (g1, g2) :: gs => (shiftLit a0 n0 g1, shiftLit a0 n0 g2) :: fastShiftGates a0 n0 gs

private theorem fastShiftGates_eq (a0 n0 : Nat) (gs : List (UInt32 × UInt32)) :
    fastShiftGates a0 n0 gs =
      gs.map fun gate => (shiftLit a0 n0 gate.1, shiftLit a0 n0 gate.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g; simp only [fastShiftGates, List.map_cons, ih]

private def fastCheckOutsBound (lim : Nat) : List UInt32 → Bool
  | [] => true
  | l :: ls => decide ((l >>> 1).toNat < lim) && fastCheckOutsBound lim ls

private theorem fastCheckOutsBound_eq (lim : Nat) (os : List UInt32) :
    fastCheckOutsBound lim os = os.all (fun l => decide ((l >>> 1).toNat < lim)) := by
  induction os with
  | nil => rfl
  | cons l ls ih => simp only [fastCheckOutsBound, List.all_cons, ih]

private def fastCheckMergePairWf (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : Bool :=
  forceNat g0.A fun a0 =>
  forceNat g1.A fun a1 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
  forceNat l1.length fun n1 =>
  forceNat outs0.length fun lo0 =>
  forceNat outs1.length fun lo1 =>
    checkAigWfList a0 0 l0 && checkAigWfList a1 0 l1 &&
    (a0 == a1) &&
    decide (a0 + 1 + n0 + n1 < cecMaxNodes) &&
    decide (1 ≤ lo0) && decide (lo0 ≤ cecMaxOut) &&
    (lo0 == lo1) &&
    fastCheckOutsBound (a0 + 1 + n0) outs0 &&
    fastCheckOutsBound (a1 + 1 + n1) outs1

private theorem fastCheckMergePairWf_eq (g0 : Aig) (o0 : List UInt32)
    (g1 : Aig) (o1 : List UInt32) :
    fastCheckMergePairWf g0 o0 g1 o1 = checkMergePairWf g0 o0 g1 o1 := by
  unfold fastCheckMergePairWf
  rw [forceNat_eq, forceNat_eq]
  dsimp only
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
  simp only [fastCheckOutsBound_eq, checkMergePairWf, checkAigWf, Array.size]

private def fastMergeMiter (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb :=
  forceNat g0.A fun a0 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
    { orig := { A := a0, nodes := ⟨l0 ++ fastShiftGates a0 n0 l1⟩ }
    , outs := outs0.zip (outs1.map (shiftLit a0 n0)) }

private theorem fastMergeMiter_eq {a0 : Aig} {o0 : List UInt32} {a1 : Aig} {o1 : List UInt32}
    {lim : Nat} {steps : List FraigStep}
    (h : verifyCecFraig lim (fastMergeMiter a0 o0 a1 o1) steps = true) :
    verifyCecFraig lim (mergeMiterProb a0 o0 a1 o1) steps = true := by
  have heq : fastMergeMiter a0 o0 a1 o1 = mergeMiterProb a0 o0 a1 o1 := by
    rw [← fastMergeMiterProb_eq]
    unfold fastMergeMiter
    rw [forceNat_eq]
    dsimp only
    rw [forceNat_eq, fastShiftGates_eq]
    rfl
  rwa [← heq]

private def runCombCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (lim : Nat) (steps : List FraigStep) : Bool :=
  match optGold, resLow with
  | some gold, .ok (aig, _, outs) =>
    fastCheckMergePairWf gold.toAig gold.outs.toList aig outs.toList &&
    verifyCecFraig lim (fastMergeMiter gold.toAig gold.outs.toList aig outs.toList) steps
  | _, _ => false

private theorem runCombCec_sound {In Out : QType}
    (fs : ∀ var fn, QFns var fn In Out) (hwf : QFns.Wf fs)
    (nl : ElabNetlist) (hnlBd : nl.numNets < u32Bound)
    (hElabWf : fastCheckElabWf nl = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = 0)
    (hOut : nl.poSigs.size = Out.size)
    (lim : Nat) (steps : List FraigStep)
    (hcec : runCombCec (fastCompileQFnsToAigSeq fs) (fastLowerElabToAig nl) lim steps = true)
    (x : In.interp) (st : Bits nl.flops.size) :
    qtypeOfBits Out (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) =
      (fs QType.interp QType.interpFn).interp x := by
  unfold runCombCec at hcec
  cases hgold : fastCompileQFnsToAigSeq fs with
  | none => simp [hgold] at hcec
  | some gold =>
    cases hlow : fastLowerElabToAig nl with
    | error _ => simp [hgold, hlow] at hcec
    | ok lowT =>
      rcases lowT with ⟨aig, nx, outs⟩
      simp only [hgold, hlow, Bool.and_eq_true] at hcec
      have hchk : checkMergePairWf gold.toAig gold.outs.toList aig outs.toList = true := by
        rw [← fastCheckMergePairWf_eq]; exact hcec.1
      exact quartzComb_eq_netlist fs hwf (fastCompileQFnsToAigSeq_eq fs hgold)
        (fastCheckElabWf_sound hElabWf) (fastLowerElabToAig_eq hnlBd hlow)
        hIn hReg hOut hchk lim steps (fastMergeMiter_eq hcec.2) x st

private def decSteps : List FraigStep := [
  fsS 153 (
    z 6 ++ [33,34,35,36] ++ z 2 ++ [33,34,35] ++ z 3 ++ [33] ++ z 5 ++ [33,44,45,46] ++ z 2
    ++ [33,44] ++ z 4 ++ [33,44,45] ++ z 39 ++ [91,0,93,91,94,93,91,94,93,91,94,93]
    ++ [91,94,93,91,94,93,91,94,93,91,94,93] ++ [91,94,93,91,94,93,91,94,93,91,94,93]
    ++ [91,94,93,91,94,93,91,94,93,91,94,93] ++ [91,94,93,91,94,93,91,94,93,91,94] ++ z 16)
  , fsE 185 148 ([53,54] ++ r 72 74 ++ r 108 110), fsS 3 (z 3)
  , fsE 188 154 ([53,54] ++ r 75 77 ++ r 111 113), fsS 3 (z 3)
  , fsE 191 160 ([53,54] ++ r 78 80 ++ r 114 116), fsS 3 (z 3)
  , fsE 194 166 ([53,54] ++ r 81 83 ++ r 117 119), fsS 3 (z 3)
  , fsE 197 172 ([53,54] ++ r 84 86 ++ r 120 122), fsS 3 (z 3)
  , fsE 200 178 ([53,54] ++ r 87 89 ++ r 123 125),
  fsS 30 (
    z 7 ++ [130] ++ z 2 ++ [130] ++ z 2 ++ [130] ++ z 2 ++ [130] ++ z 2 ++ [130] ++ z 2 ++ [130]
    ++ z 2 ++ [130] ++ z 2 ++ [130,0])
  , fsE 230 188 [53,54,91,93,94,130,146,147], fsS 3 [146,130,0]
  , fsE 233 188 [53,54,91,93,94,130,146,148], fsS 3 [146,130,0]
  , fsE 236 188 [53,54,91,93,94,130,146,149], fsS 3 [146,130,0]
  , fsE 239 188 [53,54,91,93,94,130,146,150], fsS 3 [146,130,0]
  , fsE 242 188 [53,54,91,93,94,130,146,151], fsS 3 [146,130,0]
  , fsE 245 188 [53,54,91,93,94,130,146,152], fsS 3 [146,130,0]
  , fsE 248 188 [53,54,91,93,94,130,146,153], fsS 3 [146,130,0]
  , fsE 251 188 [53,54,91,93,94,130,146,154], fsS 3 [146,130,0]
  , fsE 254 188 [53,54,91,93,94,130,146,155], fsS 3 [146,130,0]
  , fsE 257 188 [53,54,91,93,94,130,146,156], fsS 3 [146,130,0]
  , fsE 260 188 [53,54,91,93,94,130,146,157], fsS 3 [146,130,0]
  , fsE 263 188 [53,54,91,93,94,130,146,158],
  fsS 72 (
    z 40 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2
    ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196] ++ z 2 ++ [196,0])
  , fsE 335 188 [48,50,58,91,93,94,196,218,219],
  fsS 93 (
    z 4 ++ [220] ++ z 12 ++ [220] ++ z 9 ++ [33,34,35,36,37,38,33,34,35,36,39,40]
    ++ [33,34,35,41,42,43,33,44,45,46,47,48] ++ [33,44,45,46,49,50,33,44,51,52,53,54]
    ++ [33,44,45,55,56,57,221,222,224,225,220,223]
    ++ [226,227,228,229,230,231,232,233,234,235,240,241] ++ [242,243,58,236] ++ z 2)
  , fsE 428 478 ([58] ++ r 237 239 ++ [245,246]),
  fsS 111 (
    [244,59,60,61,62,63,64,65,66,67,68,69] ++ [70,71,72,73,74,75,76,77,78,79,80,81]
    ++ [82,83,84,85,86,87,88,89,90,91,92,93] ++ [91,94,93,91,94,93,91,94,93,91,94,93]
    ++ [91,94,93,91,94,93,91,94,93,91,94,93] ++ [91,94,93,91,94,93,91,94,93,91,94,93]
    ++ [91,94,93,91,94,93,91,94,93,91,94,93] ++ [91,94,93,91,94,93,91,94,93,91,94,95]
    ++ [96,97,98,99,100,101,102,103,104,105,106,107] ++ [108,109,0])
  , fsE 539 148 ([53,54] ++ r 72 74 ++ [108,109,247]), fsS 3 [111,112,0]
  , fsE 542 154 ([53,54] ++ r 75 77 ++ [111,112,248]), fsS 3 [114,115,0]
  , fsE 545 160 ([53,54] ++ r 78 80 ++ [114,115,249]), fsS 3 [117,118,0]
  , fsE 548 166 ([53,54] ++ r 81 83 ++ [117,118,250]), fsS 3 [120,121,0]
  , fsE 551 172 ([53,54] ++ r 84 86 ++ [120,121,251]), fsS 3 [123,124,0]
  , fsE 554 178 ([53,54] ++ r 87 89 ++ [123,124,252]),
  fsS 30 (
    [126,127,128,129,130,131,132,130,133,134,130,135]
    ++ [136,130,137,138,130,139,140,130,141,142,130,143] ++ [144,130,145,146,130,0])
  , fsE 584 188 [53,54,91,93,94,130,146,253], fsS 3 [146,130,0]
  , fsE 587 188 [53,54,91,93,94,130,146,254], fsS 3 [146,130,0]
  , fsE 590 188 [53,54,91,93,94,130,146,255], fsS 3 [146,130,0]
  , fsE 593 188 [53,54,91,93,94,130,146,256], fsS 3 [146,130,0]
  , fsE 596 188 [53,54,91,93,94,130,146,257], fsS 3 [146,130,0]
  , fsE 599 188 [53,54,91,93,94,130,146,258], fsS 3 [146,130,0]
  , fsE 602 188 [53,54,91,93,94,130,146,259], fsS 3 [146,130,0]
  , fsE 605 188 [53,54,91,93,94,130,146,260], fsS 3 [146,130,0]
  , fsE 608 188 [53,54,91,93,94,130,146,261], fsS 3 [146,130,0]
  , fsE 611 188 [53,54,91,93,94,130,146,262], fsS 3 [146,130,0]
  , fsE 614 188 [53,54,91,93,94,130,146,263], fsS 3 [146,130,0]
  , fsE 617 188 [53,54,91,93,94,130,146,264],
  fsS 72 (
    [159,160,161,162,163,164,165,166,167,168,169,170]
    ++ [171,172,173,174,175,176,177,178,179,180,181,182]
    ++ [183,184,185,186,187,188,189,190,191,192,193,194]
    ++ [195,196,197,198,196,199,200,196,201,202,196,203]
    ++ [204,196,205,206,196,207,208,196,209,210,196,211]
    ++ [212,196,213,214,196,215,216,196,217,218,196,0])
  , fsE 689 188 [48,50,58,91,93,94,196,218,265], fsO []
]

private def brLoop1 (i : Nat) : List FraigStep :=
  [ fsS 9 (z 3 ++ [199 + 7 * i, 202 + 7 * i] ++ z 4)
  , fsE (211 + 9 * i) (155 + 8 * i) (r (75 + 4 * i) (77 + 4 * i) ++ r (206 + 7 * i) (208 + 7 * i)) ]

private def brLoop2 (bOff kOff : Nat) (i : Nat) : List FraigStep :=
  [ fsE (bOff + 9 * i) (147 + 8 * i)
      (r (71 + 4 * i) (73 + 4 * i) ++ [199 + 7 * i, 200 + 7 * i, kOff + i])
  , fsS 9 [202 + 7 * i, 203 + 7 * i, 204 + 7 * i, 199 + 7 * i,
           202 + 7 * i, 205 + 7 * i, 206 + 7 * i, 207 + 7 * i, 0] ]

private def brLoop3 (i : Nat) : List FraigStep :=
  [ fsS 9 [202 + 7 * i, 203 + 7 * i, 204 + 7 * i, 199 + 7 * i,
           202 + 7 * i, 205 + 7 * i, 206 + 7 * i, 207 + 7 * i, 0]
  , fsE (920 + 9 * i) (155 + 8 * i)
      (r (75 + 4 * i) (77 + 4 * i) ++ [206 + 7 * i, 207 + 7 * i, 467 + i]) ]

private def brSteps : List FraigStep :=
  [ fsS 130 (z 130), fsE 197 141 (r 68 70 ++ r 195 197), fsS 2 [195, 0]
  , fsE 199 392 (r 68 70 ++ [195, 196, 198]), fsS 3 (z 3), fsE 202 147 (r 71 73 ++ r 199 201) ]
  ++ (gRangeGo 0 30).flatMap brLoop1
  ++ [ fsS 9 (z 3 ++ [409, 412, 0, 195, 196, 0]), fsE 481 141 (r 68 70 ++ [195, 196, 416])
     , fsS 2 [195, 0], fsE 483 392 (r 68 70 ++ [195, 196, 417]), fsS 3 [199, 200, 0] ]
  ++ (gRangeGo 0 29).flatMap (brLoop2 486 418)
  ++ [ fsE 747 379 (r 187 189 ++ [402, 403, 447]), fsS 9 [405, 406, 407, 402, 405, 408, 410, 409, 0]
     , fsE 756 387 (r 191 193 ++ [409, 410, 448])
     , fsS 150 ([412, 413, 414, 410, 412] ++ z 15
       ++ [68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81]
       ++ [83, 84, 85, 87, 88, 89, 91, 92, 93, 95, 96, 97]
       ++ [99, 100, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113]
       ++ [115, 116, 117, 119, 120, 121, 123, 124, 125, 127, 128, 129]
       ++ [131, 132, 133, 135, 136, 137, 139, 140, 141, 143, 144, 145]
       ++ [147, 148, 149, 151, 152, 153, 155, 156, 157, 159, 160, 161]
       ++ [163, 164, 165, 167, 168, 169, 171, 172, 173, 175, 176, 177]
       ++ [179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193]
       ++ [74, 78, 82, 86, 90, 94, 98, 102, 106, 110, 114, 118]
       ++ [122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166]
       ++ [170, 174, 178, 182, 186, 190, 194, 195, 196, 0])
     , fsE 906 141 (r 68 70 ++ [195, 196, 464]), fsS 2 [195, 0]
     , fsE 908 392 (r 68 70 ++ [195, 196, 465]), fsS 3 [199, 200, 0]
     , fsE 911 147 (r 71 73 ++ [199, 200, 466]) ]
  ++ (gRangeGo 0 29).flatMap brLoop3
  ++ [ fsS 9 [405, 406, 407, 402, 405, 408, 410, 409, 0]
     , fsE 1181 387 (r 191 193 ++ [409, 410, 496])
     , fsS 9 [412, 413, 414, 410, 412, 449, 195, 196, 0], fsE 1190 141 (r 68 70 ++ [195, 196, 497])
     , fsS 2 [195, 0], fsE 1192 392 (r 68 70 ++ [195, 196, 498]), fsS 3 [199, 200, 0] ]
  ++ (gRangeGo 0 30).flatMap (brLoop2 1195 499)
  ++ [ fsE 1465 387 (r 191 193 ++ [409, 410, 529])
     , fsS 20 ([412, 413, 414, 409, 412, 415, 450, 451, 452, 453, 454, 455]
       ++ [456, 457, 458, 459, 460, 461, 462, 463])
     , fsO [] ]


private theorem dec_elab_wf : fastCheckElabWf rv32iDecElab = true := by decide +kernel
private theorem dec_cec_ok :
    runCombCec (fastCompileQFnsToAigSeq (fun _ _ => rv32iDecodeFns))
      (fastLowerElabToAig rv32iDecElab) 256 decSteps = true := by decide +kernel

theorem dec_in_sz : rv32iDecElab.piIds.size = (QType.bits 32).size := rfl
theorem dec_out_sz : rv32iDecElab.poSigs.size = rv32iDecOutTy.size := rfl

/-- End-to-end `<= std3` combinational gate-level netlist equivalence (`QuartzCec`) for the
32-bit RV32I instruction decoder `rv32iDecodeFns` against `rv32iDecElab`. -/
theorem rv32iDec_eq_netlist (x : (QType.bits 32).interp) (st : Bits rv32iDecElab.flops.size) :
    qtypeOfBits rv32iDecOutTy (Bits.cast dec_out_sz
      (evalNetlistOut rv32iDecElab
        (Bits.cast dec_in_sz.symm (qtypeToBits (.bits 32) x)) st)) =
      (@rv32iDecodeFns QType.interp QType.interpFn).interp x :=
  runCombCec_sound (fun _ _ => rv32iDecodeFns) rv32iDecodeFns_wf rv32iDecElab (by decide)
    dec_elab_wf dec_in_sz rfl dec_out_sz 256 decSteps dec_cec_ok x st

private theorem br_elab_wf : fastCheckElabWf rv32iBrElab = true := by decide +kernel
private theorem br_cec_ok :
    runCombCec (fastCompileQFnsToAigSeq (fun _ _ => rv32iBranchFns))
      (fastLowerElabToAig rv32iBrElab) 256 brSteps = true := by decide +kernel

theorem br_in_sz : rv32iBrElab.piIds.size = rv32iBranchInTy.size := rfl
theorem br_out_sz : rv32iBrElab.poSigs.size = QType.bool.size := rfl

/-- End-to-end `<= std3` combinational gate-level netlist equivalence (`QuartzCec`) for the
32-bit RV32I branch comparator `rv32iBranchFns` against `rv32iBrElab`. -/
theorem rv32iBr_eq_netlist (x : rv32iBranchInTy.interp) (st : Bits rv32iBrElab.flops.size) :
    qtypeOfBits .bool (Bits.cast br_out_sz
      (evalNetlistOut rv32iBrElab
        (Bits.cast br_in_sz.symm (qtypeToBits rv32iBranchInTy x)) st)) =
      (@rv32iBranchFns QType.interp QType.interpFn).interp x :=
  runCombCec_sound (fun _ _ => rv32iBranchFns) rv32iBranchFns_wf rv32iBrElab (by decide)
    br_elab_wf br_in_sz rfl br_out_sz 256 brSteps br_cec_ok x st

theorem aluOpt_ok : aluOpt.isSome = true := by decide +kernel

end

@[expose] public section

/-- Compiled gold 32-bit RV32I ALU `AigerSeq` (`I=68, L=0, O=32`) for `Arisca` miter bridging. -/
def rv32iAluGoldAig : AigerSeq := optGet aluOpt aluOpt_ok

end

public section

private theorem rv32iAlu_compile :
    compileWordToAigSeq (flattenQFns (fun _ _ => rv32iAluFns)) = some rv32iAluGoldAig :=
  fastCompileQFnsToAigSeq_eq _ (optGet_eq aluOpt aluOpt_ok)

/-- Symbolic `Arisca.parseAig` round-trip (`<= std3`) on the 32-bit RV32I ALU `encodeAigerSeq`. -/
theorem rv32iAlu_arisca_parse_roundtrip :
    Arisca.parseAig ((encodeAigerSeq rv32iAluGoldAig).map UInt8.toNat) =
      some rv32iAluGoldAig.toArisca :=
  arisca_parseAig_encode_compileWordToAigSeq (flattenQFns (fun _ _ => rv32iAluFns))
    (flattenQFns_checkWf (fun _ _ => rv32iAluFns) rv32iAluFns_wf) rv32iAlu_compile (by decide)

/-- End-to-end `<= std3` `Arisca` `SPEC_MITER` equivalence bridge for the 32-bit RV32I ALU
`rv32iAluFns` (with symbolic `Arisca.parseAig` elimination via `buildAriscaMiterAiger_spec`). -/
theorem rv32iAlu_eq_of_ariscaMiter {g1 gM : AigerSeq}
    (hg1 : g1.Wf) (hm : buildAriscaMiterAiger rv32iAluGoldAig g1 = some gM)
    (har : ariscaCircuitProp (2#32) gM.toArisca) :
    ∃ (hI : g1.I = rv32iAluInTy.size) (hO : g1.O = 32),
      ∀ x : rv32iAluInTy.interp,
        qtypeOfBits (.bits 32) (Bits.cast hO
          (evalCombBits g1 (Bits.cast hI.symm (qtypeToBits rv32iAluInTy x)))) =
          (@rv32iAluFns QType.interp QType.interpFn).interp x := by
  have hs := compileWordToAigSeq_sound _ (flattenQFns_checkWf _ rv32iAluFns_wf) rv32iAlu_compile
  have hO0 : rv32iAluGoldAig.O = 32 := hs.2.2.2.1.trans (sum_singleton 32)
  have hms := buildAriscaMiterAiger_spec hs.1 hg1 hm
  have hOlt : gM.O < 2 ^ 32 := by rw [hms.2.2.2.2.2.2.2.1, hO0]; decide
  exact quartzComb_eq_of_ariscaMiter (fun _ _ => rv32iAluFns) rv32iAluFns_wf (by decide)
    rv32iAlu_compile hg1 hm ⟨gM.toArisca, arisca_parseAig_encodeAigerSeq hms.1 hms.2.1 hOlt, har⟩

end

end GateSubsystems

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
