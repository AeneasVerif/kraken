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
open FraigDSL
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section GateSubsystems

@[expose] public section

def gF (y : Nat) : CombNetDriver := ⟨y, .const false⟩
def gT (y : Nat) : CombNetDriver := ⟨y, .const true⟩
def gB (y a : Nat) : CombNetDriver := ⟨y, .net a⟩
def gN (y a : Nat) : CombNetDriver := ⟨y, .not (.net a)⟩
def gA (y a b : Nat) : CombNetDriver := ⟨y, .and (.net a) (.net b)⟩
def gO (y a b : Nat) : CombNetDriver := ⟨y, .or (.net a) (.net b)⟩
def gX (y a b : Nat) : CombNetDriver := ⟨y, .xor (.net a) (.net b)⟩
def gI (y s t f : Nat) : CombNetDriver := ⟨y, .ite (.net s) (.net t) (.net f)⟩

end

public section

private def gFs (y n : Nat) : List CombNetDriver := (List.range n).map fun i => gF (y + i)
private def gNs (y a n : Nat) : List CombNetDriver := (List.range n).map fun i => gN (y + i) (a + i)
private def gBs (y a n : Nat) : List CombNetDriver := (List.range n).map fun i => gB (y + i) (a + i)
private def gMux (y s t dt f df n : Nat) : List CombNetDriver :=
  (List.range n).map fun i => gI (y + i) s (t + dt * i) (f + df * i)

def decDrvs0 : List CombNetDriver :=
  [ gN 93 2, gN 94 3, gN 95 6, gA 96 0 1, gA 97 96 93, gA 98 97 94, gA 99 98 4, gA 100 99 5
  , gA 101 100 95, gN 102 2, gN 103 3, gN 104 5, gN 105 6, gA 106 0 1, gA 107 106 102
  , gA 108 107 103, gA 109 108 4, gA 110 109 104, gA 111 110 105 ] ++ gNs 112 2 3
  ++ [ gA 115 0 1, gA 116 115 112, gA 117 116 113, gA 118 117 114, gA 119 118 5, gA 120 119 6
     , gN 121 3, gN 122 6, gA 123 0 1, gA 124 123 2, gA 125 124 121, gA 126 125 4, gA 127 126 5
     , gA 128 127 122, gN 129 3, gN 130 5, gN 131 6, gA 132 0 1, gA 133 132 2, gA 134 133 129
     , gA 135 134 4, gA 136 135 130, gA 137 136 131, gN 138 4, gA 139 0 1, gA 140 139 2
     , gA 141 140 3, gA 142 141 138, gA 143 142 5, gA 144 143 6, gN 145 3, gN 146 4, gA 147 0 1
     , gA 148 147 2, gA 149 148 145, gA 150 149 146, gA 151 150 5, gA 152 151 6 ] ++ gNs 153 12 3
  ++ [ gA 156 153 154, gA 157 156 155, gN 158 13, gA 159 12 158, gA 160 159 14, gO 161 101 111
     , gA 162 101 157, gA 163 161 160, gO 164 162 163, gA 165 164 30 ] ++ gFs 166 19
  ++ gMux 185 161 12 1 169 1 3 ++ [gI 188 161 165 172] ++ gMux 189 120 12 1 166 1 3 ++ gNs 192 7 5
  ++ [ gA 197 192 193, gA 198 197 194, gA 199 198 195, gA 200 199 196, gN 201 200, gO 202 128 137
     , gO 203 144 152, gO 204 161 202, gO 205 204 203, gA 206 205 201, gF 207, gF 208 ]

def decDrvs1 : List CombNetDriver :=
  [gI 209 120 207 20] ++ gMux 210 120 8 1 21 1 4 ++ gMux 214 120 25 1 25 1 6 ++ [gI 220 120 7 31]
  ++ gMux 221 120 31 0 31 0 20 ++ [gI 241 144 208 209] ++ gMux 242 144 21 1 210 1 10
  ++ [gI 252 144 20 220] ++ gMux 253 144 12 1 221 1 8 ++ gMux 261 144 31 0 229 1 12

def decDrvs2 : List CombNetDriver :=
  gMux 273 202 173 1 241 1 12 ++ gMux 285 202 12 1 253 1 20 ++ gBs 32 273 32
  ++ gBs 64 20 5 ++ gBs 69 15 5 ++ gBs 74 7 5
  ++ [gB 79 206, gB 80 152, gB 81 144, gB 82 137, gB 83 128, gB 84 120, gB 85 111]
  ++ gBs 86 189 3 ++ gBs 89 185 4

def decDrvs : List CombNetDriver := decDrvs0 ++ decDrvs1 ++ decDrvs2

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

private theorem quartzComb_eq_of_runCombCec {In Out : QType}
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
  obtain ⟨_, _, _, _, hgold, hlow, hchk, hver⟩ := runCombCec_sound hcec
  exact quartzComb_eq_netlist fs hwf (fastCompileQFnsToAigSeq_eq fs hgold)
    (fastCheckElabWf_sound hElabWf) (fastLowerElabToAig_eq hnlBd hlow)
    hIn hReg hOut hchk lim steps hver x st

private noncomputable def repL (n : Nat) (xs : List Nat) : List Nat :=
  (List.replicate n xs).flatten

private noncomputable def decSteps : List FraigStep :=
  [ fsS 153 (z 6 ++ r 33 36 ++ z 2 ++ r 33 35 ++ z 3 ++ [33] ++ z 5 ++ [33] ++ r 44 46
      ++ z 2 ++ [33, 44] ++ z 4 ++ [33, 44, 45] ++ z 39 ++ [91, 0, 93]
      ++ repL 18 [91, 94, 93] ++ [91, 94] ++ z 16) ]
  ++ (gRangeGo 0 5).flatMap (fun i =>
    [ fsE (185 + 3 * i) (148 + 6 * i)
        ([53, 54] ++ r (72 + 3 * i) (74 + 3 * i) ++ r (108 + 3 * i) (110 + 3 * i))
    , fsS 3 (z 3) ])
  ++ [ fsE 200 178 ([53, 54] ++ r 87 89 ++ r 123 125)
     , fsS 30 (z 7 ++ repL 7 [130, 0, 0] ++ [130, 0]) ]
  ++ (gRangeGo 0 11).flatMap (fun i =>
    [ fsE (230 + 3 * i) 188 [53, 54, 91, 93, 94, 130, 146, 147 + i], fsS 3 [146, 130, 0] ])
  ++ [ fsE 263 188 [53, 54, 91, 93, 94, 130, 146, 158]
     , fsS 72 (z 40 ++ repL 10 [196, 0, 0] ++ [196, 0])
     , fsE 335 188 [48, 50, 58, 91, 93, 94, 196, 218, 219]
     , fsS 93 (z 4 ++ [220] ++ z 12 ++ [220] ++ z 9 ++ r 33 38 ++ r 33 36 ++ [39, 40]
         ++ r 33 35 ++ r 41 43 ++ [33] ++ r 44 48 ++ [33] ++ r 44 46 ++ [49, 50, 33, 44]
         ++ r 51 54 ++ [33, 44, 45] ++ r 55 57 ++ [221, 222, 224, 225, 220, 223]
         ++ r 226 235 ++ r 240 243 ++ [58, 236] ++ z 2)
     , fsE 428 478 ([58] ++ r 237 239 ++ [245, 246])
     , fsS 111 ([244] ++ r 59 93 ++ repL 19 [91, 94, 93] ++ [91, 94] ++ r 95 109 ++ [0]) ]
  ++ (gRangeGo 0 5).flatMap (fun i =>
    [ fsE (539 + 3 * i) (148 + 6 * i)
        ([53, 54] ++ r (72 + 3 * i) (74 + 3 * i) ++ [108 + 3 * i, 109 + 3 * i, 247 + i])
    , fsS 3 [111 + 3 * i, 112 + 3 * i, 0] ])
  ++ [ fsE 554 178 ([53, 54] ++ r 87 89 ++ [123, 124, 252])
     , fsS 30 (r 126 130 ++ (gRangeGo 0 8).flatMap (fun i => [131 + 2 * i, 132 + 2 * i, 130])
         ++ [0]) ]
  ++ (gRangeGo 0 11).flatMap (fun i =>
    [ fsE (584 + 3 * i) 188 [53, 54, 91, 93, 94, 130, 146, 253 + i], fsS 3 [146, 130, 0] ])
  ++ [ fsE 617 188 [53, 54, 91, 93, 94, 130, 146, 264]
     , fsS 72 (r 159 196 ++ (gRangeGo 0 11).flatMap (fun i => [197 + 2 * i, 198 + 2 * i, 196])
         ++ [0])
     , fsE 689 188 [48, 50, 58, 91, 93, 94, 196, 218, 265], fsO [] ]

private noncomputable def brLoop1 (i : Nat) : List FraigStep :=
  [ fsS 9 (z 3 ++ [199 + 7 * i, 202 + 7 * i] ++ z 4)
  , fsE (211 + 9 * i) (155 + 8 * i)
      (r (75 + 4 * i) (77 + 4 * i) ++ r (206 + 7 * i) (208 + 7 * i)) ]

private noncomputable def brLoop2 (bOff kOff : Nat) (i : Nat) : List FraigStep :=
  [ fsE (bOff + 9 * i) (147 + 8 * i)
      (r (71 + 4 * i) (73 + 4 * i) ++ [199 + 7 * i, 200 + 7 * i, kOff + i])
  , fsS 9 [202 + 7 * i, 203 + 7 * i, 204 + 7 * i, 199 + 7 * i,
           202 + 7 * i, 205 + 7 * i, 206 + 7 * i, 207 + 7 * i, 0] ]

private noncomputable def brLoop3 (i : Nat) : List FraigStep :=
  [ fsS 9 [202 + 7 * i, 203 + 7 * i, 204 + 7 * i, 199 + 7 * i,
           202 + 7 * i, 205 + 7 * i, 206 + 7 * i, 207 + 7 * i, 0]
  , fsE (920 + 9 * i) (155 + 8 * i)
      (r (75 + 4 * i) (77 + 4 * i) ++ [206 + 7 * i, 207 + 7 * i, 467 + i]) ]

private noncomputable def brSteps : List FraigStep :=
  [ fsS 130 (z 130), fsE 197 141 (r 68 70 ++ r 195 197), fsS 2 [195, 0]
  , fsE 199 392 (r 68 70 ++ [195, 196, 198]), fsS 3 (z 3), fsE 202 147 (r 71 73 ++ r 199 201) ]
  ++ (gRangeGo 0 30).flatMap brLoop1
  ++ [ fsS 9 (z 3 ++ [409, 412, 0, 195, 196, 0]), fsE 481 141 (r 68 70 ++ [195, 196, 416])
     , fsS 2 [195, 0], fsE 483 392 (r 68 70 ++ [195, 196, 417]), fsS 3 [199, 200, 0] ]
  ++ (gRangeGo 0 29).flatMap (brLoop2 486 418)
  ++ [ fsE 747 379 (r 187 189 ++ [402, 403, 447]), fsS 9 [405, 406, 407, 402, 405, 408, 410, 409, 0]
     , fsE 756 387 (r 191 193 ++ [409, 410, 448])
     , fsS 150 ([412, 413, 414, 410, 412] ++ z 15 ++ r 68 73
         ++ (gRangeGo 0 30).flatMap (fun i => r (75 + 4 * i) (77 + 4 * i))
         ++ (gRangeGo 0 31).map (fun i => 74 + 4 * i) ++ [195, 196, 0])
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
     , fsS 20 ([412, 413, 414, 409, 412, 415] ++ r 450 463), fsO [] ]

private theorem dec_elab_wf : fastCheckElabWf rv32iDecElab = true := by decide +kernel
private theorem dec_cec_ok :
    runCombCec (fastCompileQFnsToAigSeq (fun _ _ => rv32iDecodeFns))
      (fastLowerElabToAig rv32iDecElab) 256 decSteps = true := by decide +kernel

theorem dec_in_sz : rv32iDecElab.piIds.size = (QType.bits 32).size := by rfl
theorem dec_out_sz : rv32iDecElab.poSigs.size = rv32iDecOutTy.size := by rfl

/-- End-to-end `<= std3` combinational gate-level netlist equivalence (`QuartzCec`) for the
32-bit RV32I instruction decoder `rv32iDecodeFns` against `rv32iDecElab`. -/
theorem rv32iDec_eq_netlist (x : (QType.bits 32).interp) (st : Bits rv32iDecElab.flops.size) :
    qtypeOfBits rv32iDecOutTy (Bits.cast dec_out_sz
      (evalNetlistOut rv32iDecElab
        (Bits.cast dec_in_sz.symm (qtypeToBits (.bits 32) x)) st)) =
      (@rv32iDecodeFns QType.interp QType.interpFn).interp x :=
  quartzComb_eq_of_runCombCec (fun _ _ => rv32iDecodeFns) rv32iDecodeFns_wf rv32iDecElab
    (by decide) dec_elab_wf dec_in_sz rfl dec_out_sz 256 decSteps dec_cec_ok x st

private theorem br_elab_wf : fastCheckElabWf rv32iBrElab = true := by decide +kernel
private theorem br_cec_ok :
    runCombCec (fastCompileQFnsToAigSeq (fun _ _ => rv32iBranchFns))
      (fastLowerElabToAig rv32iBrElab) 256 brSteps = true := by decide +kernel

theorem br_in_sz : rv32iBrElab.piIds.size = rv32iBranchInTy.size := by rfl
theorem br_out_sz : rv32iBrElab.poSigs.size = QType.bool.size := by rfl

/-- End-to-end `<= std3` combinational gate-level netlist equivalence (`QuartzCec`) for the
32-bit RV32I branch comparator `rv32iBranchFns` against `rv32iBrElab`. -/
theorem rv32iBr_eq_netlist (x : rv32iBranchInTy.interp) (st : Bits rv32iBrElab.flops.size) :
    qtypeOfBits .bool (Bits.cast br_out_sz
      (evalNetlistOut rv32iBrElab
        (Bits.cast br_in_sz.symm (qtypeToBits rv32iBranchInTy x)) st)) =
      (@rv32iBranchFns QType.interp QType.interpFn).interp x :=
  quartzComb_eq_of_runCombCec (fun _ _ => rv32iBranchFns) rv32iBranchFns_wf rv32iBrElab
    (by decide) br_elab_wf br_in_sz rfl br_out_sz 256 brSteps br_cec_ok x st

theorem aluOpt_ok : aluOpt.isSome = true := by decide +kernel

/-- Compiled gold 32-bit RV32I ALU `AigerSeq` (`I=68, L=0, O=32`) for `Arisca` miter bridging. -/
def rv32iAluGoldAig : AigerSeq := optGet aluOpt aluOpt_ok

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
