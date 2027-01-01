/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Structural Core Datapath Primitives for `TV0Bio-Harvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
synthesizable structural Quartz datapath primitives ported from the Track C SG13G2 hard-block
study (flat structural RTL without placement constraints):
1. **`qHcAdder36Cin`**: 36-bit Han-Carlson parallel-prefix adder with 1-bit carry-in
   (`qHcAdder36Cin_eq_spec`: exact equality to `a + b + zeroExtend 36 cin`). Exported for shared
   use by `CoreHarvard` (lower 33 bits) and Pass 2A `M8Slim` (full 36 bits).
2. **`qFunnelShr5Mux4`**: 3-level balanced `2:1 → 4:1 → 4:1` `63 → 32` funnel right-shifter
   (`47` MUX2 + `67` MUX4, `qFunnelShr5Mux4_eq_spec`: exact equality to
   `((hi ++ lo) >>> sh5.toNat).extractLsb' 0 32`).
3. **`qClz32Fast`**: balanced hierarchical nibble→byte→halfword→word prefix `CLZ`
   (`qClz32Fast_eq_spec`: exact equality to `SpecV3.clz32`).
4. **`qCpop32Wallace`**: optimal 8-level `3:2` CSA Wallace-tree population counter (`26` FAs +
   `5` HAs, `qCpop32Wallace_eq_spec`: exact equality to `SpecHarvard.cpop32`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

@[expose] public section

/-! ## 1. `qHcAdder36Cin`: 36-Bit Han-Carlson Parallel-Prefix Adder with 1-Bit Carry-In -/

/-- Zero-gate extraction of the 18 even-indexed bits (`0, 2, ..., 34`) of a 36-bit wire. -/
def qExtractEven36 {var fn} (x : QExpr var fn (.bits 36)) :
    QExpr var fn (.bits 18) :=
  (quartz|
    ($x[34] ++ $x[32]) ++
    (((($x[30] ++ $x[28]) ++ ($x[26] ++ $x[24])) ++ (($x[22] ++ $x[20]) ++ ($x[18] ++ $x[16]))) ++
     ((($x[14] ++ $x[12]) ++ ($x[10] ++ $x[8]))  ++ (($x[6]  ++ $x[4])  ++ ($x[2]  ++ $x[0])))))

/-- Zero-gate extraction of the 18 odd-indexed bits (`1, 3, ..., 35`) of a 36-bit wire. -/
def qExtractOdd36 {var fn} (x : QExpr var fn (.bits 36)) :
    QExpr var fn (.bits 18) :=
  (quartz|
    ($x[35] ++ $x[33]) ++
    (((($x[31] ++ $x[29]) ++ ($x[27] ++ $x[25])) ++ (($x[23] ++ $x[21]) ++ ($x[19] ++ $x[17]))) ++
     ((($x[15] ++ $x[13]) ++ ($x[11] ++ $x[9]))  ++ (($x[7]  ++ $x[5])  ++ ($x[3]  ++ $x[1])))))

/-- Zero-gate interleaving of 18-bit odd (`cOdd[j] → bit 2j+1`) and even (`cEven[j] → bit 2j`)
vectors into a 36-bit vector. -/
def qInterleave18 {var fn}
    (cOdd cEven : QExpr var fn (.bits 18)) : QExpr var fn (.bits 36) :=
  (quartz|
    (($cOdd[17] ++ $cEven[17]) ++ ($cOdd[16] ++ $cEven[16])) ++
    (((($cOdd[15] ++ $cEven[15]) ++ ($cOdd[14] ++ $cEven[14])) ++
      (($cOdd[13] ++ $cEven[13]) ++ ($cOdd[12] ++ $cEven[12]))) ++
     ((($cOdd[11] ++ $cEven[11]) ++ ($cOdd[10] ++ $cEven[10])) ++
      (($cOdd[9]  ++ $cEven[9])  ++ ($cOdd[8]  ++ $cEven[8])))) ++
    (((($cOdd[7]  ++ $cEven[7])  ++ ($cOdd[6]  ++ $cEven[6]))  ++
      (($cOdd[5]  ++ $cEven[5])  ++ ($cOdd[4]  ++ $cEven[4]))) ++
     ((($cOdd[3]  ++ $cEven[3])  ++ ($cOdd[2]  ++ $cEven[2]))  ++
      (($cOdd[1]  ++ $cEven[1])  ++ ($cOdd[0]  ++ $cEven[0])))))

/-- Zero-gate 16→8 even/odd extractors & 8+8→16 interleaver for Brent-Kung prefix core. -/
def qEven16 {var fn} (x : QExpr var fn (.bits 16)) : QExpr var fn (.bits 8) :=
  (quartz| (($x[14] ++ $x[12]) ++ ($x[10] ++ $x[8])) ++ (($x[6] ++ $x[4]) ++ ($x[2] ++ $x[0])))

def qOdd16 {var fn} (x : QExpr var fn (.bits 16)) : QExpr var fn (.bits 8) :=
  (quartz| (($x[15] ++ $x[13]) ++ ($x[11] ++ $x[9])) ++ (($x[7] ++ $x[5]) ++ ($x[3] ++ $x[1])))

def qInterleave8 {var fn} (o e : QExpr var fn (.bits 8)) : QExpr var fn (.bits 16) :=
  (quartz|
    ((($o[7] ++ $e[7]) ++ ($o[6] ++ $e[6])) ++ (($o[5] ++ $e[5]) ++ ($o[4] ++ $e[4]))) ++
    ((($o[3] ++ $e[3]) ++ ($o[2] ++ $e[2])) ++ (($o[1] ++ $e[1]) ++ ($o[0] ++ $e[0]))))

def qEven8 {var fn} (x : QExpr var fn (.bits 8)) : QExpr var fn (.bits 4) :=
  (quartz| ($x[6] ++ $x[4]) ++ ($x[2] ++ $x[0]))

def qOdd8 {var fn} (x : QExpr var fn (.bits 8)) : QExpr var fn (.bits 4) :=
  (quartz| ($x[7] ++ $x[5]) ++ ($x[3] ++ $x[1]))

def qInterleave4 {var fn} (o e : QExpr var fn (.bits 4)) : QExpr var fn (.bits 8) :=
  (quartz| (($o[3] ++ $e[3]) ++ ($o[2] ++ $e[2])) ++ (($o[1] ++ $e[1]) ++ ($o[0] ++ $e[0])))

def qEven4 {var fn} (x : QExpr var fn (.bits 4)) : QExpr var fn (.bits 2) :=
  (quartz| $x[2] ++ $x[0])

def qOdd4 {var fn} (x : QExpr var fn (.bits 4)) : QExpr var fn (.bits 2) :=
  (quartz| $x[3] ++ $x[1])

def qInterleave2 {var fn} (o e : QExpr var fn (.bits 2)) : QExpr var fn (.bits 4) :=
  (quartz| ($o[1] ++ $e[1]) ++ ($o[0] ++ $e[0]))

/-- 16→8 Brent-Kung reduction step (8 G + 8 P ops, zero-gate even/odd split). -/
def qBkPair8 {var fn} (g p : QExpr var fn (.bits 16)) :
    QEExpr var fn (.pair (.bits 8) (.bits 8)) :=
  (quartz|
    let gv := $g; let pv := $p
    let gE := $(qEven16 (quartz| gv)); let pE := $(qEven16 (quartz| pv))
    let gO := $(qOdd16  (quartz| gv)); let pO := $(qOdd16  (quartz| pv))
    (gO ||| (pO &&& gE), pO &&& pE))

/-- 8→4 Brent-Kung reduction step (4 G + 4 P ops). -/
def qBkPair4 {var fn} (g p : QExpr var fn (.bits 8)) :
    QEExpr var fn (.pair (.bits 4) (.bits 4)) :=
  (quartz|
    let gv := $g; let pv := $p
    let gE := $(qEven8 (quartz| gv)); let pE := $(qEven8 (quartz| pv))
    let gO := $(qOdd8  (quartz| gv)); let pO := $(qOdd8  (quartz| pv))
    (gO ||| (pO &&& gE), pO &&& pE))

/-- 4→2 Brent-Kung reduction step (2 G + 2 P ops). -/
def qBkPair2 {var fn} (g p : QExpr var fn (.bits 4)) :
    QEExpr var fn (.pair (.bits 2) (.bits 2)) :=
  (quartz|
    let gv := $g; let pv := $p
    let gE := $(qEven4 (quartz| gv)); let pE := $(qEven4 (quartz| pv))
    let gO := $(qOdd4  (quartz| gv)); let pO := $(qOdd4  (quartz| pv))
    (gO ||| (pO &&& gE), pO &&& pE))

/-- 2→4 Brent-Kung expansion step (`c4` carries into even lanes of `g3, p3`). -/
def qBkExp4 {var fn} (g p : QExpr var fn (.bits 4)) (cHi : QExpr var fn (.bits 2)) :
    QEExpr var fn (.bits 4) :=
  (quartz|
    let cH := $cHi
    let gE := $(qEven4 g); let pE := $(qEven4 p)
    let cE := gE ||| (pE &&& (cH[0] ++ 0#1))
    $(qInterleave2 (quartz| cH) (quartz| cE)))

/-- 4→8 Brent-Kung expansion step (`c3` carries into even lanes of `g2, p2`). -/
def qBkExp8 {var fn} (g p : QExpr var fn (.bits 8)) (cHi : QExpr var fn (.bits 4)) :
    QEExpr var fn (.bits 8) :=
  (quartz|
    let cH := $cHi
    let gE := $(qEven8 g); let pE := $(qEven8 p)
    let cE := gE ||| (pE &&& (cH[2:0] ++ 0#1))
    $(qInterleave4 (quartz| cH) (quartz| cE)))

/-- 8→16 Brent-Kung expansion step (`c2` carries into even lanes of `g1, p1`). -/
def qBkExp16 {var fn} (g p : QExpr var fn (.bits 16)) (cHi : QExpr var fn (.bits 8)) :
    QEExpr var fn (.bits 16) :=
  (quartz|
    let cH := $cHi
    let gE := $(qEven16 g); let pE := $(qEven16 p)
    let cE := gE ||| (pE &&& (cH[6:0] ++ 0#1))
    $(qInterleave8 (quartz| cH) (quartz| cE)))

/-- 16-lane Brent-Kung parallel-prefix core (`40` ops = `26` G + `14` P vs `90` in 16-lane
Kogge-Stone; `-56%` prefix cells, depth `7`): maps `(g1, p1)` to exact odd-lane prefix carries. -/
def qBkCore16 {var fn} (g1 p1 : QExpr var fn (.bits 16)) : QEExpr var fn (.bits 16) :=
  (quartz|
    let g1v := $g1; let p1v := $p1
    let r2  := $(qBkPair8 (quartz| g1v) (quartz| p1v))
    let g2  := r2.1; let p2 := r2.2
    let r3  := $(qBkPair4 (quartz| g2) (quartz| p2))
    let g3  := r3.1; let p3 := r3.2
    let r4  := $(qBkPair2 (quartz| g3) (quartz| p3))
    let g4  := r4.1; let p4 := r4.2
    let c4  := (g4[1] ||| (p4[1] &&& g4[0])) ++ g4[0]
    let c3  := $(qBkExp4 (quartz| g3) (quartz| p3) (quartz| c4))
    let c2  := $(qBkExp8 (quartz| g2) (quartz| p2) (quartz| c3))
    $(qBkExp16 (quartz| g1v) (quartz| p1v) (quartz| c2)))

/-- 4-stage 16-lane Kogge-Stone parallel-prefix core (`M10B_HCKS16_BOTH`, depth `4` vs `7` in
`qBkCore16` = `-3` prefix stages = `-6` AIG levels on BOTH `qHcAdder32` & `qHcAdder36Cin`!). -/
def qKsCore16 {var fn} (g1 p1 : QExpr var fn (.bits 16)) : QEExpr var fn (.bits 16) :=
  (quartz|
    let g0 := $g1; let p0 := $p1
    let g1 := g0 ||| (p0 &&& (g0[14:0] ++ 0#1))
    let p1 := p0 &&& (p0[14:0] ++ 0#1)
    let g2 := g1 ||| (p1 &&& (g1[13:0] ++ 0#2))
    let p2 := p1 &&& (p1[13:0] ++ 0#2)
    let g3 := g2 ||| (p2 &&& (g2[11:0] ++ 0#4))
    let p3 := p2 &&& (p2[11:0] ++ 0#4)
    g3 ||| (p3 &&& (g3[7:0] ++ 0#8)))

/-- 36-bit Han-Carlson 16-lane Kogge-Stone parallel-prefix adder with 1-bit carry-in
(`a + b + zeroExtend 36 cin`, `M10B_HCKS16_BOTH`): uses 4-stage `qKsCore16` on low 16 odd lanes
+ 2 top odd-lane cells (`-3` prefix stages = `-6` AIG levels vs Brent-Kung `qBkCore16`!). -/
def qHcAdder36Cin {var fn}
    (a b : QExpr var fn (.bits 36)) (cin : QExpr var fn .bool) :
    QEExpr var fn (.bits 36) :=
  (quartz|
    let av := $a
    let bv := $b
    let cv := $cin
    let p0 := av ||| bv
    let g0 := av &&& bv
    let px := p0 &&& (~~~g0)
    let gpG := g0[34:0] ++ cv
    let gpP := p0[34:0] ++ 0#1
    let gEven := $(qExtractEven36 (quartz| gpG))
    let pEven := $(qExtractEven36 (quartz| gpP))
    let gOdd  := $(qExtractOdd36  (quartz| gpG))
    let pOdd  := $(qExtractOdd36  (quartz| gpP))
    let g1 := gOdd ||| (pOdd &&& gEven)
    let p1 := pOdd &&& pEven
    let cLo := $(qKsCore16 (quartz| g1[15:0]) (quartz| p1[15:0]))
    let c16 := g1[16] ||| (p1[16] &&& cLo[15])
    let c17 := g1[17] ||| (p1[17] &&& c16)
    let cOdd := (c17 ++ c16) ++ cLo
    let cEven := gEven ||| (pEven &&& (cOdd[16:0] ++ 0#1))
    let c36 := $(qInterleave18 (quartz| cOdd) (quartz| cEven))
    px ^^^ c36)

/-! ## 2. `qFunnelShr5Mux4`: Balanced 3-Level `2:1 → 4:1 → 4:1` Funnel Shifter -/

/-- 3-level balanced `2:1 → 4:1 → 4:1` `63 → 32` funnel right-shifter (`47` MUX2 + `67` MUX4),
computing `((hi ++ lo) >>> sh5.toNat).extractLsb' 0 32` bit-for-bit identically to
`qFunnelShr5Body`. Explicit 4-way nested muxes per stage allow Yosys/ABC to map cleanly to
`sg13g2_mux4_1`. -/
def qFunnelShr5Mux4 {var fn}
    (hi lo : QExpr var fn (.bits 32)) (sh5 : QExpr var fn (.bits 5)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let s0 := $hi[30:0] ++ $lo
    let sh := $sh5
    -- Stage 1 (`sh[4]`, 2:1, 47 bits): shift by 0 or 16
    let st1 := if sh[4] then s0[62:16] else s0[46:0]
    -- Stage 2 (`sh[3:2]`, 4:1, 35 bits): shift by 0, 4, 8, or 12
    let st2Lo := if sh[2] then st1[38:4]  else st1[34:0]
    let st2Hi := if sh[2] then st1[46:12] else st1[42:8]
    let st2   := if sh[3] then st2Hi else st2Lo
    -- Stage 3 (`sh[1:0]`, 4:1, 32 bits): shift by 0, 1, 2, or 3
    let st3Lo := if sh[0] then st2[32:1] else st2[31:0]
    let st3Hi := if sh[0] then st2[34:3] else st2[33:2]
    if sh[1] then st3Hi else st3Lo)

/-! ## 3. `qClz32Fast`: Balanced Hierarchical Nibble/Byte/Halfword Prefix `CLZ` -/

/-- Low-depth balanced hierarchical prefix `CLZ` (`32#32` when `x = 0#32`):
computes all 8 4-bit nibbles in parallel (`nz`, `nc1`, `nc0`), then reduces 8→4→2→1 via a
3-level `AND`/mux tree matching Track C's `unit3_clz_fast`. -/
def qClz32Fast {var fn} (x : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let xv := $x
    let b0 := ((xv[28] ++ xv[24]) ++ (xv[20] ++ xv[16])) ++
              ((xv[12] ++ xv[8])  ++ (xv[4]  ++ xv[0]))
    let b1 := ((xv[29] ++ xv[25]) ++ (xv[21] ++ xv[17])) ++
              ((xv[13] ++ xv[9])  ++ (xv[5]  ++ xv[1]))
    let b2 := ((xv[30] ++ xv[26]) ++ (xv[22] ++ xv[18])) ++
              ((xv[14] ++ xv[10]) ++ (xv[6]  ++ xv[2]))
    let b3 := ((xv[31] ++ xv[27]) ++ (xv[23] ++ xv[19])) ++
              ((xv[15] ++ xv[11]) ++ (xv[7]  ++ xv[3]))
    let nc1 := ~~~(b3 ||| b2)
    let loZ := ~~~(b1 ||| b0)
    let nz  := nc1 &&& loZ
    let nc0 := ~~~(b3 ||| ((~~~b2) &&& b1))
    let pz0 := nz[1] && nz[0]
    let pc0 := nz[1] ++ (if nz[1] then (nc1[0] ++ nc0[0]) else (nc1[1] ++ nc0[1]))
    let pz1 := nz[3] && nz[2]
    let pc1 := nz[3] ++ (if nz[3] then (nc1[2] ++ nc0[2]) else (nc1[3] ++ nc0[3]))
    let pz2 := nz[5] && nz[4]
    let pc2 := nz[5] ++ (if nz[5] then (nc1[4] ++ nc0[4]) else (nc1[5] ++ nc0[5]))
    let pz3 := nz[7] && nz[6]
    let pc3 := nz[7] ++ (if nz[7] then (nc1[6] ++ nc0[6]) else (nc1[7] ++ nc0[7]))
    let hz0 := pz1 && pz0
    let hc0 := pz1 ++ (if pz1 then pc0 else pc1)
    let hz1 := pz3 && pz2
    let hc1 := pz3 ++ (if pz3 then pc2 else pc3)
    let allz := hz1 && hz0
    let r4   := hz1 && (!hz0)
    let r30  := if hz1 then hc0 else hc1
    let cnt4 := if allz then 0#4 else r30
    0#26 ++ (allz ++ (r4 ++ cnt4)))

/-! ## 4. `qCpop32Wallace`: Optimal 8-Level `3:2` CSA Wallace-Tree `CPOP` (`26` FAs + `5` HAs) -/

/-- Vectorized `n`-bit `3:2` full-adder compressor (`let`-shared XOR/carry), CPS style. -/
def qFaVec {var fn} {n : Nat} {t : QType}
    (a b c : QExpr var fn (.bits n))
    (k : QExpr var fn (.bits n) → QExpr var fn (.bits n) → QEExpr var fn t) :
    QEExpr var fn t :=
  .letE "fa_a" a fun va =>
  .letE "fa_b" b fun vb =>
  .letE "fa_c" c fun vc =>
  .letE "fa_p" (.binop .xor (.var va) (.var vb)) fun p =>
  .letE "fa_s" (.binop .xor (.var p) (.var vc)) fun s =>
  .letE "fa_k" (.binop .or (.binop .and (.var va) (.var vb))
                           (.binop .and (.var p) (.var vc))) fun co =>
  k (.var s) (.var co)

/-- Vectorized `n`-bit `2:2` half-adder compressor (`let`-shared) in continuation style. -/
def qHaVec {var fn} {n : Nat} {t : QType}
    (a b : QExpr var fn (.bits n))
    (k : QExpr var fn (.bits n) → QExpr var fn (.bits n) → QEExpr var fn t) :
    QEExpr var fn t :=
  .letE "ha_a" a fun va =>
  .letE "ha_b" b fun vb =>
  .letE "ha_s" (.binop .xor (.var va) (.var vb)) fun s =>
  .letE "ha_k" (.binop .and (.var va) (.var vb)) fun co =>
  k (.var s) (.var co)

/-- Optimal 8-level `3:2` CSA Wallace-tree population counter (`26` full adders + `5` half adders),
matching Track C's `unit3_cpop_wallace` compression schedule (`32 → 22 → 15 → 11 → 6b`). -/
def qCpop32Wallace {var fn} (x : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  .letE "cp_x" x fun xvRaw =>
  let xv : QExpr var fn (.bits 32) := .var xvRaw
  -- Level 1: w0(32) -> 10 FA + 2 pass => w0:12, w1:10
  qFaVec (quartz| $xv[9:0]) (quartz| $xv[19:10]) (quartz| $xv[29:20]) fun s1_0 k1_1 =>
  -- Level 2: w0(12)->4 FA; w1(10)->3 FA + 1 pass => w0:4, w1:8, w2:3
  qFaVec (quartz| $xv[31:30] ++ $s1_0[1:0]) (quartz| $s1_0[5:2]) (quartz| $s1_0[9:6])
    fun s2_0 k2_1 =>
  qFaVec (quartz| $k1_1[2:0]) (quartz| $k1_1[5:3]) (quartz| $k1_1[8:6]) fun s2_1 k2_2 =>
  -- Level 3: w0(4)->1 FA+1; w1(8)->2 FA+2; w2(3)->1 FA => w0:2, w1:5, w2:3, w3:1
  qFaVec (quartz| $s2_0[0]) (quartz| $s2_0[1]) (quartz| $s2_0[2]) fun s3_0 k3_1 =>
  qFaVec (quartz| $k1_1[9] ++ $k2_1[0]) (quartz| $k2_1[2:1]) (quartz| $k2_1[3] ++ $s2_1[0])
    fun s3_1 k3_2 =>
  qFaVec (quartz| $k2_2[0]) (quartz| $k2_2[1]) (quartz| $k2_2[2]) fun s3_2 k3_3 =>
  -- Level 4: w0(2)->HA(bit0); w1(5)->1 FA + 1 HA; w2(3)->1 FA; w3(1)->pass
  qHaVec (quartz| $s2_0[3]) s3_0 fun bit0 k4_1 =>
  qFaVec (quartz| $s2_1[1]) (quartz| $s2_1[2]) (quartz| $s3_1[0]) fun s4_1a k4_2a =>
  qHaVec (quartz| $s3_1[1]) k3_1 fun s4_1b k4_2b =>
  qFaVec s3_2 (quartz| $k3_2[0]) (quartz| $k3_2[1]) fun s4_2 k4_3 =>
  -- Level 5: w1(3)->FA(bit1); w2(3)->FA; w3(2)->pass
  qFaVec k4_1 s4_1a s4_1b fun bit1 k5_2 =>
  qFaVec s4_2 k4_2a k4_2b fun s5_2 k5_3 =>
  -- Level 6: w2(2)->HA(bit2); w3(3)->FA
  qHaVec k5_2 s5_2 fun bit2 k6_3 =>
  qFaVec k3_3 k4_3 k5_3 fun s6_3 k6_4 =>
  -- Level 7: w3(2)->HA(bit3)
  qHaVec k6_3 s6_3 fun bit3 k7_4 =>
  -- Level 8: w4(2)->HA(bit4, bit5)
  qHaVec k6_4 k7_4 fun bit4 bit5 =>
  .ret (quartz| 0#26 ++ ((($bit5 ++ $bit4) ++ ($bit3 ++ $bit2)) ++ ($bit1 ++ $bit0)))

/-! ## 4b. Pass-5 Structural Primitives (`qHcAdder32`, `qReadRegBioOneHot`, `qMux8Bit`) -/

/-- Zero-gate extraction of the 16 even-indexed bits (`0, 2, ..., 30`) of a 32-bit wire. -/
def qExtractEven32 {var fn} (x : QExpr var fn (.bits 32)) : QExpr var fn (.bits 16) :=
  (quartz|
    ((($x[30] ++ $x[28]) ++ ($x[26] ++ $x[24])) ++ (($x[22] ++ $x[20]) ++ ($x[18] ++ $x[16]))) ++
    ((($x[14] ++ $x[12]) ++ ($x[10] ++ $x[8]))  ++ (($x[6]  ++ $x[4])  ++ ($x[2]  ++ $x[0]))))

/-- Zero-gate extraction of the 16 odd-indexed bits (`1, 3, ..., 31`) of a 32-bit wire. -/
def qExtractOdd32 {var fn} (x : QExpr var fn (.bits 32)) : QExpr var fn (.bits 16) :=
  (quartz|
    ((($x[31] ++ $x[29]) ++ ($x[27] ++ $x[25])) ++ (($x[23] ++ $x[21]) ++ ($x[19] ++ $x[17]))) ++
    ((($x[15] ++ $x[13]) ++ ($x[11] ++ $x[9]))  ++ (($x[7]  ++ $x[5])  ++ ($x[3]  ++ $x[1]))))

/-- Zero-gate interleaving of 16-bit odd (`cOdd[j] → bit 2j+1`) and even (`cEven[j] → bit 2j`)
vectors into a 32-bit vector. -/
def qInterleave16 {var fn}
    (cOdd cEven : QExpr var fn (.bits 16)) : QExpr var fn (.bits 32) :=
  (quartz|
    (((($cOdd[15] ++ $cEven[15]) ++ ($cOdd[14] ++ $cEven[14])) ++
      (($cOdd[13] ++ $cEven[13]) ++ ($cOdd[12] ++ $cEven[12]))) ++
     ((($cOdd[11] ++ $cEven[11]) ++ ($cOdd[10] ++ $cEven[10])) ++
      (($cOdd[9]  ++ $cEven[9])  ++ ($cOdd[8]  ++ $cEven[8])))) ++
    (((($cOdd[7]  ++ $cEven[7])  ++ ($cOdd[6]  ++ $cEven[6]))  ++
      (($cOdd[5]  ++ $cEven[5])  ++ ($cOdd[4]  ++ $cEven[4]))) ++
     ((($cOdd[3]  ++ $cEven[3])  ++ ($cOdd[2]  ++ $cEven[2]))  ++
      (($cOdd[1]  ++ $cEven[1])  ++ ($cOdd[0]  ++ $cEven[0])))))

/-- 32-bit Han-Carlson 16-lane Kogge-Stone parallel-prefix adder (`a + b`, `cin = 0`,
4-stage `qKsCore16`, `M10B_HCKS16_BOTH`), driving `CoreHarvard`'s `effAddr` path at `-3` prefix
stages (`-6` AIG levels) vs Brent-Kung! -/
def qHcAdder32 {var fn} (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let av := $a; let bv := $b
    let p0 := av ||| bv; let g0 := av &&& bv; let px := p0 &&& (~~~g0)
    let gpG := g0[30:0] ++ 0#1; let gpP := p0[30:0] ++ 0#1
    let gEven := $(qExtractEven32 (quartz| gpG)); let pEven := $(qExtractEven32 (quartz| gpP))
    let gOdd  := $(qExtractOdd32  (quartz| gpG)); let pOdd  := $(qExtractOdd32  (quartz| gpP))
    let g1 := gOdd ||| (pOdd &&& gEven); let p1 := pOdd &&& pEven
    let cOdd := $(qKsCore16 (quartz| g1) (quartz| p1))
    let cEven := gEven ||| (pEven &&& (cOdd[14:0] ++ 0#1))
    let c32 := $(qInterleave16 (quartz| cOdd) (quartz| cEven))
    px ^^^ c32)

/-- 5-stage binary-tree parallel-prefix 32-bit unsigned comparator (`M12_PAR_LTU`):
simultaneously computes `(BitVec.ofBool (a < b), BitVec.ofBool (a == b))` in 5 tree stages
(`-27` stages vs Yosys ripple-carry `<`)! -/
def qParCmp32 {var fn} (a b : QExpr var fn (.bits 32)) :
    QEExpr var fn (.pair .bool .bool) :=
  (quartz|
    let av := $a; let bv := $b
    let lt0 := (~~~av) &&& bv
    let eq0 := ~~~(av ^^^ bv)
    let lt1 := $(qExtractOdd32 (quartz| lt0)) |||
               ($(qExtractOdd32 (quartz| eq0)) &&& $(qExtractEven32 (quartz| lt0)))
    let eq1 := $(qExtractOdd32 (quartz| eq0)) &&& $(qExtractEven32 (quartz| eq0))
    let lt2 := $(qOdd16 (quartz| lt1)) |||
               ($(qOdd16 (quartz| eq1)) &&& $(qEven16 (quartz| lt1)))
    let eq2 := $(qOdd16 (quartz| eq1)) &&& $(qEven16 (quartz| eq1))
    let lt3 := $(qOdd8 (quartz| lt2)) |||
               ($(qOdd8 (quartz| eq2)) &&& $(qEven8 (quartz| lt2)))
    let eq3 := $(qOdd8 (quartz| eq2)) &&& $(qEven8 (quartz| eq2))
    let lt4 := $(qOdd4 (quartz| lt3)) |||
               ($(qOdd4 (quartz| eq3)) &&& $(qEven4 (quartz| lt3)))
    let eq4 := $(qOdd4 (quartz| eq3)) &&& $(qEven4 (quartz| eq3))
    let lt5 := lt4[1] ||| (eq4[1] &&& lt4[0])
    let eq5 := eq4[1] &&& eq4[0]
    (lt5, eq5))

/-- 5-stage Kogge-Stone parallel-prefix 32-bit incrementer (`M14_PAR_NEGB`: `a + 1#32`, `-27` stages
vs ripple-carry `+ 1`!). -/
def qParInc32 {var fn} (a : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let p0 := $a
    let p1 := p0 &&& (p0[30:0] ++ 1#1)
    let p2 := p1 &&& (p1[29:0] ++ 3#2)
    let p3 := p2 &&& (p2[27:0] ++ 15#4)
    let p4 := p3 &&& (p3[23:0] ++ 255#8)
    let p5 := p4 &&& (p4[15:0] ++ 65535#16)
    p0 ^^^ (p5[30:0] ++ 1#1))

/-- 5-stage Kogge-Stone parallel-prefix 20-bit adder (`M17_PAR_PC_ADD`: `pcNextSeq` in
  `CoreHarvard`). -/
def qParAdd20 {var fn} (a b : QExpr var fn (.bits 20)) : QEExpr var fn (.bits 20) :=
  (quartz|
    let av := $a; let bv := $b
    let p0 := av ^^^ bv; let g0 := av &&& bv
    let g1 := g0 ||| (p0 &&& (g0[18:0] ++ 0#1))
    let p1 := p0 &&& (p0[18:0] ++ 0#1)
    let g2 := g1 ||| (p1 &&& (g1[17:0] ++ 0#2))
    let p2 := p1 &&& (p1[17:0] ++ 0#2)
    let g3 := g2 ||| (p2 &&& (g2[15:0] ++ 0#4))
    let p3 := p2 &&& (p2[15:0] ++ 0#4)
    let g4 := g3 ||| (p3 &&& (g3[11:0] ++ 0#8))
    let p4 := p3 &&& (p3[11:0] ++ 0#8)
    let g5 := g4 ||| (p4 &&& (g4[3:0]  ++ 0#16))
    p0 ^^^ (g5[18:0] ++ 0#1))

/-- 5-stage Kogge-Stone parallel-prefix 19-bit adder (`M17_PAR_PC_ADD`: `seqPcWord` in
  `SocHarvard`). -/
def qParAdd19 {var fn} (a b : QExpr var fn (.bits 19)) : QEExpr var fn (.bits 19) :=
  (quartz|
    let av := $a; let bv := $b
    let p0 := av ^^^ bv; let g0 := av &&& bv
    let g1 := g0 ||| (p0 &&& (g0[17:0] ++ 0#1))
    let p1 := p0 &&& (p0[17:0] ++ 0#1)
    let g2 := g1 ||| (p1 &&& (g1[16:0] ++ 0#2))
    let p2 := p1 &&& (p1[16:0] ++ 0#2)
    let g3 := g2 ||| (p2 &&& (g2[14:0] ++ 0#4))
    let p3 := p2 &&& (p2[14:0] ++ 0#4)
    let g4 := g3 ||| (p3 &&& (g3[10:0] ++ 0#8))
    let p4 := p3 &&& (p3[10:0] ++ 0#8)
    let g5 := g4 ||| (p4 &&& (g4[2:0]  ++ 0#16))
    p0 ^^^ (g5[17:0] ++ 0#1))

/-- One-hot AND-OR `15×32` GPR + slim `BIO-Light` register read port (`-1,659 µm²` and `-0.45 ns`
per port vs `qReadRegBio`, max select fanout 32, zero 4-bit subtractor). -/
def qReadRegBioOneHot {var fn}
    (regs : QExpr var fn (.array (.bits 32) 15))
    (bioOut bioDir bioMask bioIn : QExpr var fn (.bits 8))
    (cycleCnt : QExpr var fn (.bits 32))
    (r : QExpr var fn (.bits 5)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let rv := $r
    let isGpr := rv[4] == 0#1
    let rlo := rv[3:0]
    let g0 := (if rlo == 1#4 then $regs[0#4] else 0#32) |||
              (if rlo == 2#4 then $regs[1#4] else 0#32) |||
              (if rlo == 3#4 then $regs[2#4] else 0#32)
    let g1 := (if rlo == 4#4 then $regs[3#4] else 0#32) |||
              (if rlo == 5#4 then $regs[4#4] else 0#32) |||
              (if rlo == 6#4 then $regs[5#4] else 0#32) |||
              (if rlo == 7#4 then $regs[6#4] else 0#32)
    let g2 := (if rlo == 8#4 then $regs[7#4] else 0#32) |||
              (if rlo == 9#4 then $regs[8#4] else 0#32) |||
              (if rlo == 10#4 then $regs[9#4] else 0#32) |||
              (if rlo == 11#4 then $regs[10#4] else 0#32)
    let g3 := (if rlo == 12#4 then $regs[11#4] else 0#32) |||
              (if rlo == 13#4 then $regs[12#4] else 0#32) |||
              (if rlo == 14#4 then $regs[13#4] else 0#32) |||
              (if rlo == 15#4 then $regs[14#4] else 0#32)
    let gprVal := (g0 ||| g1) ||| (g2 ||| g3)
    let isCyc := rlo == 4#4
    let bioLo8 :=
      (if isCyc then $cycleCnt[7:0] else 0#8) |||
      (if rlo == 5#4 then $bioIn else 0#8) |||
      (if (rlo == 6#4) || (rlo == 7#4) then $bioOut else 0#8) |||
      (if rlo == 8#4 then $bioDir else 0#8) |||
      (if rlo == 9#4 then $bioMask else 0#8)
    let bioVal := (if isCyc then $cycleCnt[31:8] else 0#24) ++ bioLo8
    if isGpr then gprVal else bioVal)

/-- Mux-free 5-bit one-hot AND-OR `15×32` GPR + `cycleCnt` + Pass-5D `BIO-9..11` (`bioOut[10:0]`)
& atomic `24`-bit `bioIn` read port: folds `x20` (`cycleCnt`) into `g0`'s 4th slot and ORs 24-bit
`bio24` directly, eliminating the 32-bit `isGpr` 2:1 output mux on BOTH read ports (`v1`/`v2`). -/
def qReadRegBioOneHot24 {var fn}
    (regs : QExpr var fn (.array (.bits 32) 15))
    (bioOut : QExpr var fn (.bits 11))
    (bioDir bioMask : QExpr var fn (.bits 8))
    (bioIn : QExpr var fn (.bits 24))
    (cycleCnt : QExpr var fn (.bits 32))
    (r : QExpr var fn (.bits 5)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let rv := $r
    let g0 := (if rv == 1#5 then $regs[0#4] else 0#32) |||
              (if rv == 2#5 then $regs[1#4] else 0#32) |||
              (if rv == 3#5 then $regs[2#4] else 0#32) |||
              (if rv == 20#5 then $cycleCnt else 0#32)
    let g1 := (if rv == 4#5 then $regs[3#4] else 0#32) |||
              (if rv == 5#5 then $regs[4#4] else 0#32) |||
              (if rv == 6#5 then $regs[5#4] else 0#32) |||
              (if rv == 7#5 then $regs[6#4] else 0#32)
    let g2 := (if rv == 8#5 then $regs[7#4] else 0#32) |||
              (if rv == 9#5 then $regs[8#4] else 0#32) |||
              (if rv == 10#5 then $regs[9#4] else 0#32) |||
              (if rv == 11#5 then $regs[10#4] else 0#32)
    let g3 := (if rv == 12#5 then $regs[11#4] else 0#32) |||
              (if rv == 13#5 then $regs[12#4] else 0#32) |||
              (if rv == 14#5 then $regs[13#4] else 0#32) |||
              (if rv == 15#5 then $regs[14#4] else 0#32)
    let gprVal := (g0 ||| g1) ||| (g2 ||| g3)
    let isIn  := rv == 21#5
    let isOut := (rv == 22#5) || (rv == 23#5)
    let bioLo8 :=
      (if isIn then $bioIn[7:0] else 0#8) |||
      (if isOut then $bioOut[7:0] else 0#8) |||
      (if rv == 24#5 then $bioDir else 0#8) |||
      (if rv == 25#5 then $bioMask else 0#8)
    let bioHi16 :=
      (if isIn then $bioIn[23:8] else 0#16) |||
      (if isOut then (0#13 ++ $bioOut[10:8]) else 0#16)
    gprVal ||| ((0#8 ++ bioHi16) ++ bioLo8))

/-- 3-gate legal register predicate (`r < 16 ∨ 20 ≤ r ≤ 25`) replacing two 5-bit magnitude
comparators in `qIsLegalReg`. -/
def qIsLegalRegFast {var fn} (r : QExpr var fn (.bits 5)) : QExpr var fn .bool :=
  (quartz| ($r[4] == 0#1) || ($r[3:2] == 1#2) || ($r[3:1] == 4#3))

/-- Balanced 3-level 8:1 bit-select mux replacing 8-bit variable right-shifters for pin inputs. -/
def qMux8Bit {var fn} (v : QExpr var fn (.bits 8)) (s : QExpr var fn (.bits 3)) :
    QEExpr var fn .bool :=
  (quartz|
    let m01 := if $s[0] then $v[1] else $v[0]
    let m23 := if $s[0] then $v[3] else $v[2]
    let m45 := if $s[0] then $v[5] else $v[4]
    let m67 := if $s[0] then $v[7] else $v[6]
    let mLo := if $s[1] then m23 else m01
    let mHi := if $s[1] then m67 else m45
    if $s[2] then mHi else mLo)

/-! ## 5. Formal Equivalence Proofs (`<= std3`, Zero Zeta-Expansion, Compact `.olean.private`) -/

theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

theorem bv1_extract0_eq_ofBool {n : Nat} (x : BitVec n) (k : Nat) :
    ((x.extractLsb' k 1 != 0#1) = true) ↔ x.getLsbD k = true := by
  cases h : x.getLsbD k
  · have : x.extractLsb' k 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    simp [this]
  · have : x.extractLsb' k 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    simp [this]

/-! ### 5.1 Proof of `qHcAdder36Cin_eq_spec` -/

/-- Mathematical ripple carry chain for `a + b + cin` at bit position `k`. -/
def carryChain (a b : BitVec 36) (cin : Bool) : Nat → Bool
  | 0 => cin
  | k + 1 =>
    (a.getLsbD k && b.getLsbD k) || ((a.getLsbD k ^^ b.getLsbD k) && carryChain a b cin k)

theorem nat_testBit_iff_div_mod (n k : Nat) :
    (if n.testBit k then 1 else 0) = (n / 2 ^ k) % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hq : (n / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

theorem nat_mod_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 2 ^ k else 0) := by
  have hdiv : n % 2 ^ (k + 1) / 2 ^ k = (n / 2 ^ k) % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  have hmod : (n % 2 ^ (k + 1)) % 2 ^ k = n % 2 ^ k := by
    rw [Nat.pow_succ, Nat.mod_mul_right_mod]
  have hsplit := Nat.div_add_mod (n % 2 ^ (k + 1)) (2 ^ k)
  rw [hdiv, hmod] at hsplit
  have htb := nat_testBit_iff_div_mod n k
  cases h : n.testBit k
  · rw [h] at htb
    simp only [Bool.false_eq_true, ↓reduceIte] at htb
    rw [← htb, Nat.mul_zero, Nat.zero_add] at hsplit
    simpa using hsplit.symm
  · rw [h] at htb
    simp only [↓reduceIte] at htb
    rw [← htb, Nat.mul_one] at hsplit
    simp only [↓reduceIte]
    omega

theorem carryChain_div_pow (a b : BitVec 36) (cin : Bool) :
    ∀ k ≤ 36,
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k =
        if carryChain a b cin k then 1 else 0
  | 0, _ => by
    cases cin <;> simp [carryChain, Nat.mod_one]
  | k + 1, hk => by
    have ih := carryChain_div_pow a b cin k (by omega)
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hrem : (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) % 2 ^ k < 2 ^ k :=
      Nat.mod_lt _ hpow
    have hdecomp := Nat.div_add_mod
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) (2 ^ k)
    rw [ih] at hdecomp
    rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ b.toNat k]
    have ha : a.toNat.testBit k = a.getLsbD k := rfl
    have hb : b.toNat.testBit k = b.getLsbD k := rfl
    rw [ha, hb]
    unfold carryChain
    generalize a.getLsbD k = ak
    generalize b.getLsbD k = bk
    generalize carryChain a b cin k = ck at hdecomp ⊢
    have hsum :
        a.toNat % 2 ^ k + (if ak then 2 ^ k else 0) +
          (b.toNat % 2 ^ k + (if bk then 2 ^ k else 0)) + (if cin then 1 else 0) =
        2 ^ k * ((if ak then 1 else 0) + (if bk then 1 else 0) + (if ck then 1 else 0)) +
          (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) % 2 ^ k := by
      cases ak <;> cases bk <;> cases ck <;>
        simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.mul_one,
          Nat.mul_add] at hdecomp ⊢ <;>
        omega
    rw [hsum, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem, Nat.add_zero]
    cases ak <;> cases bk <;> cases ck <;> rfl

theorem bv36_add_cin_getLsbD (a b : BitVec 36) (cin : BitVec 1) (k : Nat) (hk : k < 36) :
    (a + b + cin.zeroExtend 36).getLsbD k =
      ((a.getLsbD k ^^ b.getLsbD k) ^^ carryChain a b (cin.getLsbD 0) k) := by
  have hcinNat : (cin.zeroExtend 36).toNat = if cin.getLsbD 0 then 1 else 0 := by
    revert cin; decide
  have htot : (a + b + cin.zeroExtend 36).toNat =
      (a.toNat + b.toNat + (if cin.getLsbD 0 then 1 else 0)) % 2 ^ 36 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hcinNat, Nat.mod_add_mod]
  rw [BitVec.getLsbD, htot]
  have hdiv : ((a.toNat + b.toNat + (if cin.getLsbD 0 then 1 else 0)) % 2 ^ 36).testBit k =
      (a.toNat + b.toNat + (if cin.getLsbD 0 then 1 else 0)).testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [hdiv, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod1 : (a.toNat + b.toNat + (if cin.getLsbD 0 then 1 else 0)) / 2 ^ k =
      a.toNat / 2 ^ k + b.toNat / 2 ^ k +
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin.getLsbD 0 then 1 else 0)) / 2 ^ k := by
    have ha := Nat.div_add_mod a.toNat (2 ^ k)
    have hb := Nat.div_add_mod b.toNat (2 ^ k)
    have hrew : a.toNat + b.toNat + (if cin.getLsbD 0 then 1 else 0) =
        2 ^ k * (a.toNat / 2 ^ k + b.toNat / 2 ^ k) +
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin.getLsbD 0 then 1 else 0)) := by
      rw [Nat.mul_add]; omega
    rw [hrew, Nat.mul_add_div hpow]
  rw [hmod1, carryChain_div_pow a b (cin.getLsbD 0) k (by omega)]
  have haBit : (a.toNat / 2 ^ k) % 2 = if a.getLsbD k then 1 else 0 :=
    (nat_testBit_iff_div_mod a.toNat k).symm
  have hbBit : (b.toNat / 2 ^ k) % 2 = if b.getLsbD k then 1 else 0 :=
    (nat_testBit_iff_div_mod b.toNat k).symm
  have hmod2 :
      (a.toNat / 2 ^ k + b.toNat / 2 ^ k +
        (if carryChain a b (cin.getLsbD 0) k then 1 else 0)) % 2 =
      ((a.toNat / 2 ^ k) % 2 + (b.toNat / 2 ^ k) % 2 +
        (if carryChain a b (cin.getLsbD 0) k then 1 else 0)) % 2 := by
    omega
  rw [hmod2, haBit, hbBit]
  cases a.getLsbD k <;> cases b.getLsbD k <;> cases carryChain a b (cin.getLsbD 0) k <;> rfl

/-- Associative prefix-scan span combining `s` consecutive `(g, p)` cells ending at index `j`. -/
def gpSpan (g p : Nat → Bool) (j : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | s + 1 =>
    if j = 0 then (g 0, p 0)
    else
      let (gL, pL) := gpSpan g p (j - 1) s
      (g j || (p j && gL), p j && pL)

theorem gpSpan_one (g p : Nat → Bool) (j : Nat) :
    gpSpan g p j 1 = (g j, p j) := by
  unfold gpSpan
  by_cases hj : j = 0
  · subst hj; rfl
  · simp [hj, gpSpan]

theorem gpSpan_snd_false_of_lt (g p : Nat → Bool) (hp0 : p 0 = false) :
    ∀ (s j : Nat), j < s → (gpSpan g p j s).2 = false
  | 0, _, h => by omega
  | s + 1, 0, _ => by simp [gpSpan, hp0]
  | s + 1, j + 1, h => by
    simp only [gpSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [gpSpan_snd_false_of_lt g p hp0 s j (by omega), Bool.and_false]

theorem gpSpan_eq_of_lt (g p : Nat → Bool) :
    ∀ (s1 s2 j : Nat), j < s1 → gpSpan g p j (s1 + s2) = gpSpan g p j s1
  | 0, _, _, h => by omega
  | s1 + 1, s2, 0, _ => by
    have : s1 + 1 + s2 = (s1 + s2) + 1 := by omega
    rw [this]; simp [gpSpan]
  | s1 + 1, s2, j + 1, h => by
    have : s1 + 1 + s2 = (s1 + s2) + 1 := by omega
    rw [this]
    simp only [gpSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [gpSpan_eq_of_lt g p s1 s2 j (by omega)]

theorem gpSpan_combine (g p : Nat → Bool) (hp0 : p 0 = false) :
    ∀ (s1 s2 j : Nat),
      let (gH, pH) := gpSpan g p j s1
      let (gL, pL) := if j < s1 then (false, false) else gpSpan g p (j - s1) s2
      (gH || (pH && gL), pH && pL) = gpSpan g p j (s1 + s2)
  | 0, s2, j => by simp [gpSpan]
  | s1 + 1, s2, j => by
    by_cases hj : j < s1 + 1
    · have hpH := gpSpan_snd_false_of_lt g p hp0 (s1 + 1) j hj
      have heq := gpSpan_eq_of_lt g p (s1 + 1) s2 j hj
      dsimp only
      simp only [hj, ↓reduceIte, heq]
      cases hsp : gpSpan g p j (s1 + 1) with
      | mk gh ph =>
        rw [hsp] at hpH
        dsimp only at hpH
        subst hpH
        simp
    · have hjPos : j ≠ 0 := by omega
      have hge : ¬(j - 1 < s1) := by omega
      have hsub : j - 1 - s1 = j - (s1 + 1) := by omega
      have hadd : s1 + 1 + s2 = (s1 + s2) + 1 := by omega
      have ih := gpSpan_combine g p hp0 s1 s2 (j - 1)
      dsimp only at ih ⊢
      simp only [hj, hge, hsub, ↓reduceIte] at ih ⊢
      rw [hadd]
      simp only [gpSpan, hjPos, ↓reduceIte]
      rw [← ih]
      cases gpSpan g p (j - 1) s1 with
      | mk gm pm =>
        cases gpSpan g p (j - (s1 + 1)) s2 with
        | mk gl pl =>
          cases g j <;> cases p j <;> cases gm <;> cases pm <;> cases gl <;> cases pl <;> rfl

theorem qEven16_getLsbD (v : BitVec 16) (k : Nat) (hk : k < 8) :
    ((qEven16 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

theorem qOdd16_getLsbD (v : BitVec 16) (k : Nat) (hk : k < 8) :
    ((qOdd16 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

theorem qInterleave8_getLsbD (o e : BitVec 8) (j : Nat) (hj : j < 16) :
    ((qInterleave8 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

theorem qEven8_getLsbD (v : BitVec 8) (k : Nat) (hk : k < 4) :
    ((qEven8 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

theorem qOdd8_getLsbD (v : BitVec 8) (k : Nat) (hk : k < 4) :
    ((qOdd8 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

theorem qInterleave4_getLsbD (o e : BitVec 4) (j : Nat) (hj : j < 8) :
    ((qInterleave4 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hj => omega

theorem qEven4_getLsbD (v : BitVec 4) (k : Nat) (hk : k < 2) :
    ((qEven4 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ => simp | _ + 2, hk => omega

theorem qOdd4_getLsbD (v : BitVec 4) (k : Nat) (hk : k < 2) :
    ((qOdd4 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ => simp | _ + 2, hk => omega

theorem qInterleave2_getLsbD (o e : BitVec 2) (j : Nat) (hj : j < 4) :
    ((qInterleave2 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave2, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

theorem qBkPair8_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 16))
    (hInv : ∀ j < 16, (eg.interp.getLsbD j, ep.interp.getLsbD j) = gpSpan g p j 1) :
    let r := (qBkPair8 eg ep).interp
    ∀ k < 8, (r.1.getLsbD k, r.2.getLsbD k) = gpSpan g p (2 * k + 1) 2 := by
  intro r k hk
  have hcomb := gpSpan_combine g p hp0 1 1 (2 * k + 1)
  have hge : ¬(2 * k + 1 < 1) := by omega
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  dsimp only at hcomb; simp only [hge, ↓reduceIte, hsub] at hcomb
  rw [← hcomb]
  have hO := hInv (2 * k + 1) (by omega); have hE := hInv (2 * k) (by omega)
  have hGO : eg.interp.getLsbD (2 * k + 1) = (gpSpan g p (2 * k + 1) 1).1 := congrArg Prod.fst hO
  have hPO : ep.interp.getLsbD (2 * k + 1) = (gpSpan g p (2 * k + 1) 1).2 := congrArg Prod.snd hO
  have hGE : eg.interp.getLsbD (2 * k) = (gpSpan g p (2 * k) 1).1 := congrArg Prod.fst hE
  have hPE : ep.interp.getLsbD (2 * k) = (gpSpan g p (2 * k) 1).2 := congrArg Prod.snd hE
  dsimp only [r, qBkPair8, QEExpr.interp, QExpr.interp, QBinop.interp]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    qEven16_getLsbD _ k hk, qOdd16_getLsbD _ k hk, hGO, hPO, hGE, hPE]

theorem qBkPair4_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 8))
    (hInv : ∀ k < 8, (eg.interp.getLsbD k, ep.interp.getLsbD k) = gpSpan g p (2 * k + 1) 2) :
    let r := (qBkPair4 eg ep).interp
    ∀ k < 4, (r.1.getLsbD k, r.2.getLsbD k) = gpSpan g p (4 * k + 3) 4 := by
  intro r k hk
  have hcomb := gpSpan_combine g p hp0 2 2 (4 * k + 3)
  have hge : ¬(4 * k + 3 < 2) := by omega
  have hsub : 4 * k + 3 - 2 = 2 * (2 * k) + 1 := by omega
  have hhi : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
  dsimp only at hcomb; simp only [hge, ↓reduceIte, hsub] at hcomb
  rw [← hcomb]
  have hO := hInv (2 * k + 1) (by omega); rw [hhi] at hO
  have hE := hInv (2 * k) (by omega)
  have hGO : eg.interp.getLsbD (2 * k + 1) = (gpSpan g p (4 * k + 3) 2).1 := congrArg Prod.fst hO
  have hPO : ep.interp.getLsbD (2 * k + 1) = (gpSpan g p (4 * k + 3) 2).2 := congrArg Prod.snd hO
  have hGE : eg.interp.getLsbD (2 * k) = (gpSpan g p (2 * (2 * k) + 1) 2).1 := congrArg Prod.fst hE
  have hPE : ep.interp.getLsbD (2 * k) = (gpSpan g p (2 * (2 * k) + 1) 2).2 := congrArg Prod.snd hE
  dsimp only [r, qBkPair4, QEExpr.interp, QExpr.interp, QBinop.interp]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    qEven8_getLsbD _ k hk, qOdd8_getLsbD _ k hk, hGO, hPO, hGE, hPE]

theorem qBkPair2_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 4))
    (hInv : ∀ k < 4, (eg.interp.getLsbD k, ep.interp.getLsbD k) = gpSpan g p (4 * k + 3) 4) :
    let r := (qBkPair2 eg ep).interp
    ∀ k < 2, (r.1.getLsbD k, r.2.getLsbD k) = gpSpan g p (8 * k + 7) 8 := by
  intro r k hk
  have hcomb := gpSpan_combine g p hp0 4 4 (8 * k + 7)
  have hge : ¬(8 * k + 7 < 4) := by omega
  have hsub : 8 * k + 7 - 4 = 4 * (2 * k) + 3 := by omega
  have hhi : 4 * (2 * k + 1) + 3 = 8 * k + 7 := by omega
  dsimp only at hcomb; simp only [hge, ↓reduceIte, hsub] at hcomb
  rw [← hcomb]
  have hO := hInv (2 * k + 1) (by omega); rw [hhi] at hO
  have hE := hInv (2 * k) (by omega)
  have hGO : eg.interp.getLsbD (2 * k + 1) = (gpSpan g p (8 * k + 7) 4).1 := congrArg Prod.fst hO
  have hPO : ep.interp.getLsbD (2 * k + 1) = (gpSpan g p (8 * k + 7) 4).2 := congrArg Prod.snd hO
  have hGE : eg.interp.getLsbD (2 * k) = (gpSpan g p (4 * (2 * k) + 3) 4).1 := congrArg Prod.fst hE
  have hPE : ep.interp.getLsbD (2 * k) = (gpSpan g p (4 * (2 * k) + 3) 4).2 := congrArg Prod.snd hE
  dsimp only [r, qBkPair2, QEExpr.interp, QExpr.interp, QBinop.interp]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    qEven4_getLsbD _ k hk, qOdd4_getLsbD _ k hk, hGO, hPO, hGE, hPE]

theorem qBkExp4_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 4))
    (ec : QExpr QType.interp QType.interpFn (.bits 2))
    (hInv : ∀ k < 4, (eg.interp.getLsbD k, ep.interp.getLsbD k) = gpSpan g p (4 * k + 3) 4)
    (hC : ∀ k < 2, ec.interp.getLsbD k = (gpSpan g p (8 * k + 7) 16).1) :
    ∀ k < 4, (qBkExp4 eg ep ec).interp.getLsbD k = (gpSpan g p (4 * k + 3) 16).1 := by
  intro k hk
  dsimp only [qBkExp4, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  rw [qInterleave2_getLsbD _ _ k hk]
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    have hE := qEven4_getLsbD eg.interp (k / 2) (by omega)
    have hP := qEven4_getLsbD ep.interp (k / 2) (by omega)
    change ((qEven4 (var := QType.interp) (fn := QType.interpFn) (.var eg.interp)).interp.getLsbD
      (k / 2) ||
      ((qEven4 (var := QType.interp) (fn := QType.interpFn) (.var ep.interp)).interp.getLsbD
        (k / 2) && _)) = _
    rw [hE, hP]
    have h2k : 2 * (k / 2) = k := by omega
    rw [h2k]
    have hI := hInv k hk
    have hIg : eg.interp.getLsbD k = (gpSpan g p (4 * k + 3) 4).1 := congrArg Prod.fst hI
    have hIp : ep.interp.getLsbD k = (gpSpan g p (4 * k + 3) 4).2 := congrArg Prod.snd hI
    rw [hIg, hIp]
    by_cases hk0 : k = 0
    · subst hk0
      have hlt : (gpSpan g p 3 16).1 = (gpSpan g p 3 4).1 :=
        congrArg Prod.fst (gpSpan_eq_of_lt g p 4 12 3 (by omega))
      simp [hlt]
    · have hk2 : k = 2 := by omega
      subst hk2
      have hcomb := gpSpan_combine g p hp0 4 16 11
      have hlt : gpSpan g p 11 (4 + 16) = gpSpan g p 11 16 := by
        have h1 := gpSpan_eq_of_lt g p 16 4 11 (by omega)
        simpa [Nat.add_comm] using h1
      dsimp only at hcomb; rw [hlt] at hcomb
      have h0 := hC 0 (by omega)
      simp only [show ¬(2 / 2 < 1) by omega, ↓reduceIte, show 2 / 2 - 1 = 0 by omega,
        show 0 < 1 by omega, decide_true, Bool.true_and, Nat.zero_add, h0]
      exact congrArg Prod.fst hcomb
  · simp only [he, ↓reduceIte]
    have hidx : 8 * (k / 2) + 7 = 4 * k + 3 := by omega
    rw [hC (k / 2) (by omega), hidx]

theorem qBkExp8_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 8))
    (ec : QExpr QType.interp QType.interpFn (.bits 4))
    (hInv : ∀ k < 8, (eg.interp.getLsbD k, ep.interp.getLsbD k) = gpSpan g p (2 * k + 1) 2)
    (hC : ∀ k < 4, ec.interp.getLsbD k = (gpSpan g p (4 * k + 3) 16).1) :
    ∀ k < 8, (qBkExp8 eg ep ec).interp.getLsbD k = (gpSpan g p (2 * k + 1) 16).1 := by
  intro k hk
  dsimp only [qBkExp8, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  rw [qInterleave4_getLsbD _ _ k hk]
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    have hE := qEven8_getLsbD eg.interp (k / 2) (by omega)
    have hP := qEven8_getLsbD ep.interp (k / 2) (by omega)
    change ((qEven8 (var := QType.interp) (fn := QType.interpFn) (.var eg.interp)).interp.getLsbD
      (k / 2) ||
      ((qEven8 (var := QType.interp) (fn := QType.interpFn) (.var ep.interp)).interp.getLsbD
        (k / 2) && _)) = _
    rw [hE, hP]
    have h2k : 2 * (k / 2) = k := by omega
    rw [h2k]
    have hI := hInv k hk
    have hIg : eg.interp.getLsbD k = (gpSpan g p (2 * k + 1) 2).1 := congrArg Prod.fst hI
    have hIp : ep.interp.getLsbD k = (gpSpan g p (2 * k + 1) 2).2 := congrArg Prod.snd hI
    rw [hIg, hIp]
    by_cases hk0 : k = 0
    · subst hk0
      have hlt : (gpSpan g p 1 16).1 = (gpSpan g p 1 2).1 :=
        congrArg Prod.fst (gpSpan_eq_of_lt g p 2 14 1 (by omega))
      simp [hlt]
    · have hcomb := gpSpan_combine g p hp0 2 16 (2 * k + 1)
      have hlt : gpSpan g p (2 * k + 1) (2 + 16) = gpSpan g p (2 * k + 1) 16 := by
        have h1 := gpSpan_eq_of_lt g p 16 2 (2 * k + 1) (by omega)
        simpa [Nat.add_comm] using h1
      dsimp only at hcomb; rw [hlt] at hcomb
      have hge : ¬(2 * k + 1 < 2) := by omega
      have hprev : 4 * (k / 2 - 1) + 3 = 2 * k + 1 - 2 := by omega
      simp only [hge, ↓reduceIte, ← hprev] at hcomb
      have hc := hC (k / 2 - 1) (by omega)
      simp only [show ¬(k / 2 < 1) by omega, ↓reduceIte, show k / 2 - 1 < 3 by omega,
        decide_true, Bool.true_and, Nat.zero_add, hc]
      exact congrArg Prod.fst hcomb
  · simp only [he, ↓reduceIte]
    have hidx : 4 * (k / 2) + 3 = 2 * k + 1 := by omega
    rw [hC (k / 2) (by omega), hidx]

theorem qBkExp16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 16))
    (ec : QExpr QType.interp QType.interpFn (.bits 8))
    (hInv : ∀ j < 16, (eg.interp.getLsbD j, ep.interp.getLsbD j) = gpSpan g p j 1)
    (hC : ∀ k < 8, ec.interp.getLsbD k = (gpSpan g p (2 * k + 1) 16).1) :
    ∀ j < 16, (qBkExp16 eg ep ec).interp.getLsbD j = (gpSpan g p j 16).1 := by
  intro j hj
  dsimp only [qBkExp16, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  rw [qInterleave8_getLsbD _ _ j hj]
  by_cases he : j % 2 = 0
  · simp only [he, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    have hE := qEven16_getLsbD eg.interp (j / 2) (by omega)
    have hP := qEven16_getLsbD ep.interp (j / 2) (by omega)
    change ((qEven16 (var := QType.interp) (fn := QType.interpFn) (.var eg.interp)).interp.getLsbD
      (j / 2) ||
      ((qEven16 (var := QType.interp) (fn := QType.interpFn) (.var ep.interp)).interp.getLsbD
        (j / 2) && _)) = _
    rw [hE, hP]
    have h2j : 2 * (j / 2) = j := by omega
    rw [h2j]
    have hI := hInv j hj
    have hIg : eg.interp.getLsbD j = (gpSpan g p j 1).1 := congrArg Prod.fst hI
    have hIp : ep.interp.getLsbD j = (gpSpan g p j 1).2 := congrArg Prod.snd hI
    rw [hIg, hIp]
    by_cases hj0 : j = 0
    · subst hj0
      have hlt : (gpSpan g p 0 16).1 = (gpSpan g p 0 1).1 :=
        congrArg Prod.fst (gpSpan_eq_of_lt g p 1 15 0 (by omega))
      simp [hlt]
    · have hcomb := gpSpan_combine g p hp0 1 16 j
      have hlt : gpSpan g p j (1 + 16) = gpSpan g p j 16 := by
        have h1 := gpSpan_eq_of_lt g p 16 1 j (by omega)
        simpa [Nat.add_comm] using h1
      dsimp only at hcomb; rw [hlt] at hcomb
      have hge : ¬(j < 1) := by omega
      have hprev : 2 * (j / 2 - 1) + 1 = j - 1 := by omega
      simp only [hge, ↓reduceIte, ← hprev] at hcomb
      have hc := hC (j / 2 - 1) (by omega)
      simp only [show ¬(j / 2 < 1) by omega, ↓reduceIte, show j / 2 - 1 < 7 by omega,
        decide_true, Bool.true_and, Nat.zero_add, hc]
      exact congrArg Prod.fst hcomb
  · simp only [he, ↓reduceIte]
    have hidx : 2 * (j / 2) + 1 = j := by omega
    rw [hC (j / 2) (by omega), hidx]

theorem qBkCore16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 16))
    (hInv : ∀ j < 16, (eg.interp.getLsbD j, ep.interp.getLsbD j) = gpSpan g p j 1) :
    ∀ j < 16, (qBkCore16 eg ep).interp.getLsbD j = (gpSpan g p j 16).1 := by
  dsimp only [qBkCore16, QEExpr.interp, QExpr.interp, QPath.get, QUnop.interp, QBinop.interp]
  have h2 := qBkPair8_spec g p hp0 (.var eg.interp) (.var ep.interp) hInv
  generalize (qBkPair8 (var := QType.interp) (fn := QType.interpFn)
    (.var eg.interp) (.var ep.interp)).interp = r2 at h2 ⊢
  have h3 := qBkPair4_spec g p hp0 (.var r2.1) (.var r2.2) h2
  generalize (qBkPair4 (var := QType.interp) (fn := QType.interpFn)
    (.var r2.1) (.var r2.2)).interp = r3 at h3 ⊢
  have h4 := qBkPair2_spec g p hp0 (.var r3.1) (.var r3.2) h3
  generalize (qBkPair2 (var := QType.interp) (fn := QType.interpFn)
    (.var r3.1) (.var r3.2)).interp = r4 at h4 ⊢
  have hc4 : ∀ k < 2,
      ((((r4.1.extractLsb' 1 1 ||| (r4.2.extractLsb' 1 1 &&& r4.1.extractLsb' 0 1)) ++
          r4.1.extractLsb' 0 1).cast (Nat.add_comm 1 1) : BitVec 2)).getLsbD k =
        (gpSpan g p (8 * k + 7) 16).1 := by
    intro k hk
    have h40 := h4 0 (by omega); have h41 := h4 1 (by omega)
    have hg0 : r4.1.getLsbD 0 = (gpSpan g p 7 8).1 := congrArg Prod.fst h40
    have hg1 : r4.1.getLsbD 1 = (gpSpan g p 15 8).1 := congrArg Prod.fst h41
    have hp1 : r4.2.getLsbD 1 = (gpSpan g p 15 8).2 := congrArg Prod.snd h41
    by_cases hk0 : k = 0
    · subst hk0
      have hlt : (gpSpan g p 7 16).1 = (gpSpan g p 7 8).1 :=
        congrArg Prod.fst (gpSpan_eq_of_lt g p 8 8 7 (by omega))
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        show 0 < 1 by omega, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add, hg0, hlt]
    · have hk1 : k = 1 := by omega
      subst hk1
      have hcomb := gpSpan_combine g p hp0 8 8 15
      dsimp only at hcomb; simp only [show ¬(15 < 8) by omega, ↓reduceIte] at hcomb
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_and, show ¬(1 < 1) by omega, ↓reduceIte,
        show 1 - 1 < 1 by omega, decide_true, Bool.true_and, hg0, hg1, hp1]
      exact congrArg Prod.fst hcomb
  generalize ((((r4.1.extractLsb' 1 1 ||| (r4.2.extractLsb' 1 1 &&& r4.1.extractLsb' 0 1)) ++
      r4.1.extractLsb' 0 1).cast (Nat.add_comm 1 1) : BitVec 2)) = c4 at hc4 ⊢
  have hc3 := qBkExp4_spec g p hp0 (.var r3.1) (.var r3.2) (.var c4) h3 hc4
  generalize (qBkExp4 (var := QType.interp) (fn := QType.interpFn)
    (.var r3.1) (.var r3.2) (.var c4)).interp = c3 at hc3 ⊢
  have hc2 := qBkExp8_spec g p hp0 (.var r2.1) (.var r2.2) (.var c3) h2 hc3
  generalize (qBkExp8 (var := QType.interp) (fn := QType.interpFn)
    (.var r2.1) (.var r2.2) (.var c3)).interp = c2 at hc2 ⊢
  exact qBkExp16_spec g p hp0 (.var eg.interp) (.var ep.interp) (.var c2) hInv hc2

theorem ksStep16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (d : Nat) (hd : 1 ≤ d ∧ d ≤ 8) (gv pv : BitVec 16)
    (hInv : ∀ j < 16, (gv.getLsbD j, pv.getLsbD j) = gpSpan g p j d) :
    let gSh : BitVec 16 := (gv.extractLsb' 0 (16 - d) ++ 0#d).cast (by omega)
    let pSh : BitVec 16 := (pv.extractLsb' 0 (16 - d) ++ 0#d).cast (by omega)
    ∀ j < 16, ((gv ||| (pv &&& gSh)).getLsbD j, (pv &&& pSh).getLsbD j) = gpSpan g p j (d + d) := by
  intro gSh pSh j hj
  have hcur := hInv j hj
  have hcg : gv.getLsbD j = (gpSpan g p j d).1 := congrArg Prod.fst hcur
  have hcp : pv.getLsbD j = (gpSpan g p j d).2 := congrArg Prod.snd hcur
  have hcomb := gpSpan_combine g p hp0 d d j
  dsimp only at hcomb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, gSh, pSh, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hcg, hcp]
  by_cases hlt : j < d
  · simp only [hlt, ↓reduceIte, Bool.and_false, Bool.or_false] at hcomb ⊢
    exact hcomb
  · have hsub : j - d < 16 - d := by omega
    have hprev := hInv (j - d) (by omega)
    have hpg : gv.getLsbD (j - d) = (gpSpan g p (j - d) d).1 := congrArg Prod.fst hprev
    have hpp : pv.getLsbD (j - d) = (gpSpan g p (j - d) d).2 := congrArg Prod.snd hprev
    simp only [hlt, ↓reduceIte, hsub, decide_true, Bool.true_and, Nat.zero_add, hpg, hpp] at hcomb ⊢
    exact hcomb

/-- Exact bit-for-bit prefix-scan proof for 4-stage 16-lane Kogge-Stone `qKsCore16` (`<= std3`):
matches `qBkCore16_spec` identically (`(gpSpan g p j 16).1` for all `j < 16`)! -/
theorem qKsCore16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 16))
    (hInv : ∀ j < 16, (eg.interp.getLsbD j, ep.interp.getLsbD j) = gpSpan g p j 1) :
    ∀ j < 16, (qKsCore16 eg ep).interp.getLsbD j = (gpSpan g p j 16).1 := by
  dsimp only [qKsCore16, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
  have h2 := ksStep16_spec g p hp0 1 (by omega) eg.interp ep.interp hInv
  have h4 := ksStep16_spec g p hp0 2 (by omega) _ _ h2
  have h8 := ksStep16_spec g p hp0 4 (by omega) _ _ h4
  have h16 := ksStep16_spec g p hp0 8 (by omega) _ _ h8
  intro j hj
  exact congrArg Prod.fst (h16 j hj)

theorem qExtractEven36_getLsbD (v : BitVec 36) (j : Nat) (hj : j < 18) :
    ((qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j) := by
  dsimp only [qExtractEven36, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp
  | _ + 18, hj => omega

theorem qExtractOdd36_getLsbD (v : BitVec 36) (j : Nat) (hj : j < 18) :
    ((qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j + 1) := by
  dsimp only [qExtractOdd36, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp
  | _ + 18, hj => omega

theorem qInterleave18_getLsbD (cOdd cEven : BitVec 18) (k : Nat) (hk : k < 36) :
    ((qInterleave18 (var := QType.interp) (fn := QType.interpFn)
        (.const cOdd) (.const cEven)).interp).getLsbD k =
      if k % 2 = 0 then cEven.getLsbD (k / 2) else cOdd.getLsbD (k / 2) := by
  dsimp only [qInterleave18, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _
  | 32, _ | 33, _ | 34, _ | 35, _ => simp
  | _ + 36, hk => omega

theorem gpSpan_eq_carryChain_odd (a b : BitVec 36) (cin : Bool) :
    let gpG (k : Nat) := if k = 0 then cin else a.getLsbD (k - 1) && b.getLsbD (k - 1)
    let gpP (k : Nat) := if k = 0 then false else a.getLsbD (k - 1) || b.getLsbD (k - 1)
    let g1 (j : Nat) := gpG (2 * j + 1) || (gpP (2 * j + 1) && gpG (2 * j))
    let p1 (j : Nat) := gpP (2 * j + 1) && gpP (2 * j)
    ∀ j s, j < s → (gpSpan g1 p1 j s).1 = carryChain a b cin (2 * j + 1) := by
  intro gpG gpP g1 p1 j
  induction j with
  | zero =>
    intro s hs
    cases s with
    | zero => omega
    | succ s' =>
      simp only [gpSpan, ↓reduceIte, g1, gpG, gpP, carryChain]
      cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases cin <;> rfl
  | succ j ih =>
    intro s hs
    cases s with
    | zero => omega
    | succ s' =>
      simp only [gpSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih s' (by omega)]
      have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have h1 : ((2 * j + 1) + 1) + 1 = (2 * j + 2) + 1 := by omega
      simp only [g1, p1, h2, gpG, gpP, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1]
      have hcc : carryChain a b cin ((2 * j + 2) + 1) =
          ((a.getLsbD (2 * j + 2) && b.getLsbD (2 * j + 2)) ||
           ((a.getLsbD (2 * j + 2) ^^ b.getLsbD (2 * j + 2)) &&
             ((a.getLsbD (2 * j + 1) && b.getLsbD (2 * j + 1)) ||
              ((a.getLsbD (2 * j + 1) ^^ b.getLsbD (2 * j + 1)) &&
               carryChain a b cin (2 * j + 1))))) := rfl
      rw [hcc]
      cases a.getLsbD (2 * j + 2) <;> cases b.getLsbD (2 * j + 2) <;>
        cases a.getLsbD (2 * j + 1) <;> cases b.getLsbD (2 * j + 1) <;>
        cases carryChain a b cin (2 * j + 1) <;> rfl

theorem qExtractEven36_var_eq (v : BitVec 36) :
    (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

theorem qExtractOdd36_var_eq (v : BitVec 36) :
    (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

theorem qInterleave18_var_eq (o e : BitVec 18) :
    (qInterleave18 (var := QType.interp) (fn := QType.interpFn) (.var o) (.var e)).interp =
      (qInterleave18 (var := QType.interp) (fn := QType.interpFn) (.const o) (.const e)).interp :=
  rfl

/-- Exact bit-for-bit denotational equivalence of the 36-bit Han-Carlson parallel-prefix adder
`qHcAdder36Cin` against `a + b + zeroExtend 36 cin` (`<= std3`). -/
theorem qHcAdder36Cin_eq_spec
    (eA eB : QExpr QType.interp QType.interpFn (.bits 36))
    (eCin : QExpr QType.interp QType.interpFn .bool) :
    (qHcAdder36Cin eA eB eCin).interp =
      eA.interp + eB.interp + eCin.interp.zeroExtend 36 := by
  dsimp only [qHcAdder36Cin, QEExpr.interp]
  generalize eA.interp = a
  generalize eB.interp = b
  generalize eCin.interp = cin
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [qExtractEven36_var_eq, qExtractOdd36_var_eq, qInterleave18_var_eq]
  let p0 : BitVec 36 := a ||| b
  let g0 : BitVec 36 := a &&& b
  let px : BitVec 36 := p0 &&& ~~~g0
  let gpG : BitVec 36 := (g0.extractLsb' 0 35 ++ cin).cast (by decide)
  let gpP : BitVec 36 := (p0.extractLsb' 0 35 ++ 0#1).cast (by decide)
  let gEven : BitVec 18 :=
    (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pEven : BitVec 18 :=
    (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let gOdd : BitVec 18 :=
    (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pOdd : BitVec 18 :=
    (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let g1 : BitVec 18 := gOdd ||| (pOdd &&& gEven)
  let p1 : BitVec 18 := pOdd &&& pEven
  let cLo : BitVec 16 :=
    (qKsCore16 (var := QType.interp) (fn := QType.interpFn)
      (.var (g1.extractLsb' 0 16)) (.var (p1.extractLsb' 0 16))).interp
  let c16 : BitVec 1 := g1.extractLsb' 16 1 ||| (p1.extractLsb' 16 1 &&& cLo.extractLsb' 15 1)
  let c17 : BitVec 1 := g1.extractLsb' 17 1 ||| (p1.extractLsb' 17 1 &&& c16)
  let cOdd : BitVec 18 := (((c17 ++ c16).cast (Nat.add_comm 1 1)) ++ cLo).cast (by decide)
  let cEven : BitVec 18 := gEven ||| (pEven &&& (cOdd.extractLsb' 0 17 ++ 0#1).cast (by decide))
  let c36 : BitVec 36 :=
    (qInterleave18 (var := QType.interp) (fn := QType.interpFn) (.const cOdd) (.const cEven)).interp
  change px ^^^ c36 = a + b + cin.zeroExtend 36
  let gpGf (k : Nat) := if k = 0 then cin.getLsbD 0 else a.getLsbD (k - 1) && b.getLsbD (k - 1)
  let gpPf (k : Nat) := if k = 0 then false else a.getLsbD (k - 1) || b.getLsbD (k - 1)
  let g1f (j : Nat) := gpGf (2 * j + 1) || (gpPf (2 * j + 1) && gpGf (2 * j))
  let p1f (j : Nat) := gpPf (2 * j + 1) && gpPf (2 * j)
  have hgpG : ∀ k < 36, gpG.getLsbD k = gpGf k := by
    intro k hk
    simp only [gpG, g0, gpGf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : ¬(k < 1) := by omega
      have hk35 : k - 1 < 35 := by omega
      simp [hk0, hk1, hk35]
  have hgpP : ∀ k < 36, gpP.getLsbD k = gpPf k := by
    intro k hk
    simp only [gpP, p0, gpPf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : ¬(k < 1) := by omega
      have hk35 : k - 1 < 35 := by omega
      simp [hk0, hk1, hk35]
  have hp1f0 : p1f 0 = false := by simp [p1f, gpPf]
  have hS1 : ∀ j < 18, (g1.getLsbD j, p1.getLsbD j) = gpSpan g1f p1f j 1 := by
    intro j hj
    rw [gpSpan_one]
    simp only [g1, p1, gEven, pEven, gOdd, pOdd, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qExtractEven36_getLsbD _ j hj, qExtractOdd36_getLsbD _ j hj,
      hgpG (2 * j) (by omega), hgpG (2 * j + 1) (by omega),
      hgpP (2 * j) (by omega), hgpP (2 * j + 1) (by omega), g1f, p1f]
  have hS1Lo : ∀ j < 16,
      ((g1.extractLsb' 0 16).getLsbD j, (p1.extractLsb' 0 16).getLsbD j) = gpSpan g1f p1f j 1 := by
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]
    exact hS1 j (by omega)
  have hLo : ∀ j < 16, cLo.getLsbD j = (gpSpan g1f p1f j 16).1 :=
    qKsCore16_spec g1f p1f hp1f0 (.var (g1.extractLsb' 0 16)) (.var (p1.extractLsb' 0 16)) hS1Lo
  have hc16 : c16.getLsbD 0 = (gpSpan g1f p1f 16 17).1 := by
    have hcomb := gpSpan_combine g1f p1f hp1f0 1 16 16
    dsimp only at hcomb; simp only [show ¬(16 < 1) by omega, ↓reduceIte] at hcomb
    have h16 := hS1 16 (by omega); have h15 := hLo 15 (by omega)
    have hg16 : g1.getLsbD 16 = (gpSpan g1f p1f 16 1).1 := congrArg Prod.fst h16
    have hp16 : p1.getLsbD 16 = (gpSpan g1f p1f 16 1).2 := congrArg Prod.snd h16
    simp only [c16, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      show 0 < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, hg16, hp16, h15]
    exact congrArg Prod.fst hcomb
  have hc17 : c17.getLsbD 0 = (gpSpan g1f p1f 17 18).1 := by
    have hcomb := gpSpan_combine g1f p1f hp1f0 1 17 17
    dsimp only at hcomb; simp only [show ¬(17 < 1) by omega, ↓reduceIte] at hcomb
    have h17 := hS1 17 (by omega)
    have hg17 : g1.getLsbD 17 = (gpSpan g1f p1f 17 1).1 := congrArg Prod.fst h17
    have hp17 : p1.getLsbD 17 = (gpSpan g1f p1f 17 1).2 := congrArg Prod.snd h17
    simp only [c17, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      show 0 < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, hg17, hp17, hc16]
    exact congrArg Prod.fst hcomb
  have hOdd : ∀ j < 18, cOdd.getLsbD j = carryChain a b (cin.getLsbD 0) (2 * j + 1) := by
    intro j hj
    by_cases hj16 : j < 16
    · simp only [cOdd, BitVec.getLsbD_cast, BitVec.getLsbD_append, hj16, ↓reduceIte]
      exact (hLo j hj16).trans (gpSpan_eq_carryChain_odd a b (cin.getLsbD 0) j 16 hj16)
    · by_cases hj17 : j = 16
      · subst hj17
        simp only [cOdd, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          show ¬(16 < 16) by omega, show 16 - 16 < 1 by omega, ↓reduceIte]
        exact hc16.trans (gpSpan_eq_carryChain_odd a b (cin.getLsbD 0) 16 17 (by omega))
      · have hj18 : j = 17 := by omega
        subst hj18
        simp only [cOdd, BitVec.getLsbD_cast, BitVec.getLsbD_append,
          show ¬(17 < 16) by omega, show ¬(17 - 16 < 1) by omega, ↓reduceIte]
        exact hc17.trans (gpSpan_eq_carryChain_odd a b (cin.getLsbD 0) 17 18 (by omega))
  have hEven : ∀ j < 18, cEven.getLsbD j = carryChain a b (cin.getLsbD 0) (2 * j) := by
    intro j hj
    simp only [cEven, gEven, pEven, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      qExtractEven36_getLsbD _ j hj, hgpG (2 * j) (by omega), hgpP (2 * j) (by omega)]
    cases j with
    | zero => simp [gpGf, gpPf, carryChain]
    | succ j' =>
      have hne : ¬(j' + 1 < 1) := by omega
      have hlt17 : j' < 17 := by omega
      have hsub : j' + 1 - 1 = j' := by omega
      simp only [hne, hsub, hlt17, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add,
        hOdd j' (by omega)]
      have h2 : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
      rw [h2]
      simp only [gpGf, gpPf, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcc : carryChain a b (cin.getLsbD 0) ((2 * j' + 1) + 1) =
          ((a.getLsbD (2 * j' + 1) && b.getLsbD (2 * j' + 1)) ||
           ((a.getLsbD (2 * j' + 1) ^^ b.getLsbD (2 * j' + 1)) &&
            carryChain a b (cin.getLsbD 0) (2 * j' + 1))) := rfl
      rw [hcc]
      cases a.getLsbD (2 * j' + 1) <;> cases b.getLsbD (2 * j' + 1) <;>
        cases carryChain a b (cin.getLsbD 0) (2 * j' + 1) <;> rfl
  have hpx : ∀ k < 36, px.getLsbD k = (a.getLsbD k ^^ b.getLsbD k) := by
    intro k hk
    simp only [px, p0, g0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk,
      decide_true, Bool.true_and]
    cases a.getLsbD k <;> cases b.getLsbD k <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [bv36_add_cin_getLsbD a b cin k hk]
  simp only [BitVec.getLsbD_xor, hpx k hk, c36, qInterleave18_getLsbD _ _ k hk]
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte, hEven (k / 2) (by omega), show 2 * (k / 2) = k by omega]
  · simp only [hev, ↓reduceIte, hOdd (k / 2) (by omega), show 2 * (k / 2) + 1 = k by omega]

/-! ### 5.2 Proof of `qFunnelShr5Mux4_eq_spec` -/

theorem bv5_toNat_decomp (sh : BitVec 5) :
    sh.toNat =
      (if sh.getLsbD 4 then 16 else 0) + (if sh.getLsbD 3 then 8 else 0) +
      (if sh.getLsbD 2 then 4 else 0) + (if sh.getLsbD 1 then 2 else 0) +
      (if sh.getLsbD 0 then 1 else 0) := by
  revert sh; decide

theorem mux2Stage_getLsbD {m w : Nat} (k : Nat) (c : Bool) (v : BitVec m)
    {j : Nat} (hj : j < w) :
    (if c = true then v.extractLsb' k w else v.extractLsb' 0 w).getLsbD j =
      v.getLsbD ((if c = true then k else 0) + j) := by
  cases c <;> simp [hj]

theorem mux4Stage_getLsbD {m w : Nat} (s1 s2 s3 : Nat)
    (hs2 : s2 = 2 * s1) (hs3 : s3 = 3 * s1) (cHi cLo : Bool) (v : BitVec m)
    {j : Nat} (hj : j < w) :
    (if cHi = true then
       (if cLo = true then v.extractLsb' s3 w else v.extractLsb' s2 w)
     else
       (if cLo = true then v.extractLsb' s1 w else v.extractLsb' 0 w)).getLsbD j =
      v.getLsbD ((if cHi = true then s2 else 0) + (if cLo = true then s1 else 0) + j) := by
  subst hs2; subst hs3
  cases cHi <;> cases cLo <;> simp [hj] <;> congr 1 <;> omega

theorem funnelShr5Mux4_spec (hi lo : BitVec 32) (sh : BitVec 5) :
    let s0 : BitVec 63 := BitVec.cast (by decide) (hi.extractLsb' 0 31 ++ lo)
    let st1 :=
      if (sh.extractLsb' 4 1 != 0#1) = true then s0.extractLsb' 16 47 else s0.extractLsb' 0 47
    let st2Lo :=
      if (sh.extractLsb' 2 1 != 0#1) = true then st1.extractLsb' 4 35 else st1.extractLsb' 0 35
    let st2Hi :=
      if (sh.extractLsb' 2 1 != 0#1) = true then st1.extractLsb' 12 35 else st1.extractLsb' 8 35
    let st2 := if (sh.extractLsb' 3 1 != 0#1) = true then st2Hi else st2Lo
    let st3Lo :=
      if (sh.extractLsb' 0 1 != 0#1) = true then st2.extractLsb' 1 32 else st2.extractLsb' 0 32
    let st3Hi :=
      if (sh.extractLsb' 0 1 != 0#1) = true then st2.extractLsb' 3 32 else st2.extractLsb' 2 32
    (if (sh.extractLsb' 1 1 != 0#1) = true then st3Hi else st3Lo) =
      ((hi ++ lo) >>> sh.toNat).extractLsb' 0 32 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  have hsh := bv5_toNat_decomp sh
  rw [mux4Stage_getLsbD 1 2 3 rfl rfl _ _ _ hi32]
  rw [mux4Stage_getLsbD 4 8 12 rfl rfl _ _ _ (by repeat (first | split | omega))]
  rw [mux2Stage_getLsbD 16 _ _ (by repeat (first | split | omega))]
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi32, decide_true, Bool.true_and,
    Nat.zero_add, bv1_extract0_eq_ofBool]
  have hIdx :
      (if sh.getLsbD 4 = true then 16 else 0) +
      ((if sh.getLsbD 3 = true then 8 else 0) +
       (if sh.getLsbD 2 = true then 4 else 0) +
       ((if sh.getLsbD 1 = true then 2 else 0) +
        (if sh.getLsbD 0 = true then 1 else 0) + i)) = sh.toNat + i := by
    omega
  rw [hIdx]
  by_cases hlt : sh.toNat + i < 32
  · simp [hlt]
  · have hlt31 : sh.toNat + i - 32 < 31 := by have := sh.isLt; omega
    simp [hlt, hlt31]

/-- Exact bit-for-bit denotational equivalence of the balanced 3-level `mux4_1` funnel shifter
`qFunnelShr5Mux4` against `((hi ++ lo) >>> sh5.toNat).extractLsb' 0 32` (`<= std3`). -/
theorem qFunnelShr5Mux4_eq_spec
    (eHi eLo : QExpr QType.interp QType.interpFn (.bits 32))
    (eSh : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qFunnelShr5Mux4 eHi eLo eSh).interp =
      ((eHi.interp ++ eLo.interp) >>> eSh.interp.toNat).extractLsb' 0 32 :=
  funnelShr5Mux4_spec eHi.interp eLo.interp eSh.interp

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
