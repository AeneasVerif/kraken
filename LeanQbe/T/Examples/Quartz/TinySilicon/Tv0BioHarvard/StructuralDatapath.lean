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

/-- 36-bit Brent-Kung parallel-prefix adder with 1-bit carry-in (`a + b + zeroExtend 36 cin`):
uses `qBkCore16` (`40` ops) on low 16 odd lanes + 2 top odd-lane cells (`42` vs `114` KS ops,
`-63%` prefix cells while keeping `O(log N)` depth!). -/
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
    let cLo := $(qBkCore16 (quartz| g1[15:0]) (quartz| p1[15:0]))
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

/-- 32-bit Brent-Kung parallel-prefix adder (`a + b`, `cin = 0`, `qBkCore16` 40-op core), driving
`CoreHarvard`'s `effAddr` path at half the prefix-cell area with `O(log N)` delay. -/
def qHcAdder32 {var fn} (a b : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let av := $a; let bv := $b
    let p0 := av ||| bv; let g0 := av &&& bv; let px := p0 &&& (~~~g0)
    let gpG := g0[30:0] ++ 0#1; let gpP := p0[30:0] ++ 0#1
    let gEven := $(qExtractEven32 (quartz| gpG)); let pEven := $(qExtractEven32 (quartz| gpP))
    let gOdd  := $(qExtractOdd32  (quartz| gpG)); let pOdd  := $(qExtractOdd32  (quartz| gpP))
    let g1 := gOdd ||| (pOdd &&& gEven); let p1 := pOdd &&& pEven
    let cOdd := $(qBkCore16 (quartz| g1) (quartz| p1))
    let cEven := gEven ||| (pEven &&& (cOdd[14:0] ++ 0#1))
    let c32 := $(qInterleave16 (quartz| cOdd) (quartz| cEven))
    px ^^^ c32)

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

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv1_extract0_eq_ofBool {n : Nat} (x : BitVec n) (k : Nat) :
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
private def carryChain (a b : BitVec 36) (cin : Bool) : Nat → Bool
  | 0 => cin
  | k + 1 =>
    (a.getLsbD k && b.getLsbD k) || ((a.getLsbD k ^^ b.getLsbD k) && carryChain a b cin k)

private theorem nat_testBit_iff_div_mod (n k : Nat) :
    (if n.testBit k then 1 else 0) = (n / 2 ^ k) % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hq : (n / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem nat_mod_pow_succ (n k : Nat) :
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

private theorem carryChain_div_pow (a b : BitVec 36) (cin : Bool) :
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

private theorem bv36_add_cin_getLsbD (a b : BitVec 36) (cin : BitVec 1) (k : Nat) (hk : k < 36) :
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
private def gpSpan (g p : Nat → Bool) (j : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | s + 1 =>
    if j = 0 then (g 0, p 0)
    else
      let (gL, pL) := gpSpan g p (j - 1) s
      (g j || (p j && gL), p j && pL)

private theorem gpSpan_one (g p : Nat → Bool) (j : Nat) :
    gpSpan g p j 1 = (g j, p j) := by
  unfold gpSpan
  by_cases hj : j = 0
  · subst hj; rfl
  · simp [hj, gpSpan]

private theorem gpSpan_snd_false_of_lt (g p : Nat → Bool) (hp0 : p 0 = false) :
    ∀ (s j : Nat), j < s → (gpSpan g p j s).2 = false
  | 0, _, h => by omega
  | s + 1, 0, _ => by simp [gpSpan, hp0]
  | s + 1, j + 1, h => by
    simp only [gpSpan, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [gpSpan_snd_false_of_lt g p hp0 s j (by omega), Bool.and_false]

private theorem gpSpan_eq_of_lt (g p : Nat → Bool) :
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

private theorem gpSpan_combine (g p : Nat → Bool) (hp0 : p 0 = false) :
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

private theorem qEven16_getLsbD (v : BitVec 16) (k : Nat) (hk : k < 8) :
    ((qEven16 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

private theorem qOdd16_getLsbD (v : BitVec 16) (k : Nat) (hk : k < 8) :
    ((qOdd16 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

private theorem qInterleave8_getLsbD (o e : BitVec 8) (j : Nat) (hj : j < 16) :
    ((qInterleave8 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

private theorem qEven8_getLsbD (v : BitVec 8) (k : Nat) (hk : k < 4) :
    ((qEven8 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

private theorem qOdd8_getLsbD (v : BitVec 8) (k : Nat) (hk : k < 4) :
    ((qOdd8 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd8, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

private theorem qInterleave4_getLsbD (o e : BitVec 4) (j : Nat) (hj : j < 8) :
    ((qInterleave4 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hj => omega

private theorem qEven4_getLsbD (v : BitVec 4) (k : Nat) (hk : k < 2) :
    ((qEven4 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k) := by
  dsimp only [qEven4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ => simp | _ + 2, hk => omega

private theorem qOdd4_getLsbD (v : BitVec 4) (k : Nat) (hk : k < 2) :
    ((qOdd4 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp).getLsbD k =
      v.getLsbD (2 * k + 1) := by
  dsimp only [qOdd4, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with | 0, _ | 1, _ => simp | _ + 2, hk => omega

private theorem qInterleave2_getLsbD (o e : BitVec 2) (j : Nat) (hj : j < 4) :
    ((qInterleave2 (var := QType.interp) (fn := QType.interpFn)
        (.var o) (.var e)).interp).getLsbD j =
      if j % 2 = 0 then e.getLsbD (j / 2) else o.getLsbD (j / 2) := by
  dsimp only [qInterleave2, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => simp | _ + 4, hk => omega

private theorem qBkPair8_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkPair4_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkPair2_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkExp4_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkExp8_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkExp16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qBkCore16_spec (g p : Nat → Bool) (hp0 : p 0 = false)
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

private theorem qExtractEven36_getLsbD (v : BitVec 36) (j : Nat) (hj : j < 18) :
    ((qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j) := by
  dsimp only [qExtractEven36, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp
  | _ + 18, hj => omega

private theorem qExtractOdd36_getLsbD (v : BitVec 36) (j : Nat) (hj : j < 18) :
    ((qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j + 1) := by
  dsimp only [qExtractOdd36, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp
  | _ + 18, hj => omega

private theorem qInterleave18_getLsbD (cOdd cEven : BitVec 18) (k : Nat) (hk : k < 36) :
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

private theorem gpSpan_eq_carryChain_odd (a b : BitVec 36) (cin : Bool) :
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

private theorem qExtractEven36_var_eq (v : BitVec 36) :
    (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractEven36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qExtractOdd36_var_eq (v : BitVec 36) :
    (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractOdd36 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qInterleave18_var_eq (o e : BitVec 18) :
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
    (qBkCore16 (var := QType.interp) (fn := QType.interpFn)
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
    qBkCore16_spec g1f p1f hp1f0 (.var (g1.extractLsb' 0 16)) (.var (p1.extractLsb' 0 16)) hS1Lo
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

private theorem bv5_toNat_decomp (sh : BitVec 5) :
    sh.toNat =
      (if sh.getLsbD 4 then 16 else 0) + (if sh.getLsbD 3 then 8 else 0) +
      (if sh.getLsbD 2 then 4 else 0) + (if sh.getLsbD 1 then 2 else 0) +
      (if sh.getLsbD 0 then 1 else 0) := by
  revert sh; decide

private theorem mux2Stage_getLsbD {m w : Nat} (k : Nat) (c : Bool) (v : BitVec m)
    {j : Nat} (hj : j < w) :
    (if c = true then v.extractLsb' k w else v.extractLsb' 0 w).getLsbD j =
      v.getLsbD ((if c = true then k else 0) + j) := by
  cases c <;> simp [hj]

private theorem mux4Stage_getLsbD {m w : Nat} (s1 s2 s3 : Nat)
    (hs2 : s2 = 2 * s1) (hs3 : s3 = 3 * s1) (cHi cLo : Bool) (v : BitVec m)
    {j : Nat} (hj : j < w) :
    (if cHi = true then
       (if cLo = true then v.extractLsb' s3 w else v.extractLsb' s2 w)
     else
       (if cLo = true then v.extractLsb' s1 w else v.extractLsb' 0 w)).getLsbD j =
      v.getLsbD ((if cHi = true then s2 else 0) + (if cLo = true then s1 else 0) + j) := by
  subst hs2; subst hs3
  cases cHi <;> cases cLo <;> simp [hj] <;> congr 1 <;> omega

private theorem funnelShr5Mux4_spec (hi lo : BitVec 32) (sh : BitVec 5) :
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

/-! ### 5.3 Proof of `qClz32Fast_eq_spec` -/

private def clzBits (x : BitVec 32) (hi : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => if x.getLsbD (hi - 1) then 0 else 1 + clzBits x (hi - 1) w

private theorem clzBits_eq_go (x : BitVec 32) :
    ∀ k ≤ 32, clz32Nat.go x k = (32 - k) + clzBits x k k
  | 0, _ => by simp [clz32Nat.go, clzBits]
  | k + 1, hk => by
    unfold clz32Nat.go clzBits
    simp only [Nat.add_sub_cancel]
    cases x.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clzBits_eq_go x k (by omega)]
      omega
    · simp

private theorem clzBits_le (x : BitVec 32) : ∀ hi w, clzBits x hi w ≤ w
  | _, 0 => by simp [clzBits]
  | hi, w + 1 => by
    unfold clzBits
    cases x.getLsbD (hi - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := clzBits_le x (hi - 1) w; omega
    · simp

private theorem clzBits_split (x : BitVec 32) (lo w : Nat) :
    clzBits x (lo + 2 * w) (2 * w) =
      if clzBits x (lo + 2 * w) w = w then w + clzBits x (lo + w) w
      else clzBits x (lo + 2 * w) w := by
  suffices h : ∀ m hi, m ≤ w →
      clzBits x hi (m + w) =
        if clzBits x hi m = m then m + clzBits x (hi - m) w else clzBits x hi m by
    have h2w : clzBits x (lo + 2 * w) (2 * w) = clzBits x (lo + 2 * w) (w + w) := by
      congr 1; omega
    have h1 := h w (lo + 2 * w) (Nat.le_refl w)
    have h2 : lo + 2 * w - w = lo + w := by omega
    rw [h2w, h1, h2]
  intro m
  induction m with
  | zero => intro hi _; simp [clzBits]
  | succ m ih =>
    intro hi hm
    have hrew : m + 1 + w = (m + w) + 1 := by omega
    rw [hrew, clzBits, clzBits]
    cases x.getLsbD (hi - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (hi - 1) (by omega)]
      have hsub : hi - 1 - m = hi - (m + 1) := by omega
      rw [hsub]
      by_cases hfull : clzBits x (hi - 1) m = m
      · have hm1 : 1 + m = m + 1 := by omega
        simp only [hfull, hm1, ↓reduceIte]; omega
      · have hfull' : ¬(1 + clzBits x (hi - 1) m = m + 1) := by omega
        simp [hfull, hfull']
    · simp

private theorem clzNibble_spec (b3 b2 b1 b0 : Bool) :
    let z  := (!(b3 || b2)) && (!(b1 || b0))
    let c1 := !(b3 || b2)
    let c0 := !(b3 || ((!b2) && b1))
    let ref := if b3 then 0 else if b2 then 1 else if b1 then 2 else if b0 then 3 else 4
    z = decide (ref = 4) ∧
    (z = false → (if c1 then 2 else 0) + (if c0 then 1 else 0) = ref) := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

private theorem clzByte_spec (x : BitVec 32) (lo : Nat)
    (zH zL : BitVec 1) (cH cL : BitVec 2)
    (hZH : zH = BitVec.ofBool (decide (clzBits x (lo + 8) 4 = 4)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x (lo + 4) 4 = 4)))
    (hCH : clzBits x (lo + 8) 4 ≠ 4 → cH.toNat = clzBits x (lo + 8) 4)
    (hCL : clzBits x (lo + 4) 4 ≠ 4 → cL.toNat = clzBits x (lo + 4) 4) :
    let pz : BitVec 1 := zH &&& zL
    let pc : BitVec 3 := zH ++ (if (zH != 0#1) = true then cL else cH)
    pz = BitVec.ofBool (decide (clzBits x (lo + 8) 8 = 8)) ∧
    (clzBits x (lo + 8) 8 ≠ 8 → pc.toNat = clzBits x (lo + 8) 8) := by
  have hsp : clzBits x (lo + 8) 8 =
      if clzBits x (lo + 8) 4 = 4 then 4 + clzBits x (lo + 4) 4 else clzBits x (lo + 8) 4 :=
    clzBits_split x lo 4
  have hbH := clzBits_le x (lo + 8) 4
  have hbL := clzBits_le x (lo + 4) 4
  subst hZH; subst hZL
  by_cases hH : clzBits x (lo + 8) 4 = 4
  · by_cases hL : clzBits x (lo + 4) 4 = 4
    · have hall : clzBits x (lo + 8) 8 = 8 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x (lo + 8) 8 = 4 + clzBits x (lo + 4) 4 := by rw [hsp, ite_eq_left hH]
      have hne : clzBits x (lo + 8) 8 ≠ 8 := by omega
      constructor
      · simp [hH, hL, hne]
      · intro _
        simp only [hH, decide_true, BitVec.ofBool_true]
        change (1#1 ++ cL : BitVec 3).toNat = clzBits x (lo + 8) 8
        rw [BitVec.toNat_append, hCL hL, hall]
        have : clzBits x (lo + 4) 4 = 0 ∨ clzBits x (lo + 4) 4 = 1 ∨
               clzBits x (lo + 4) 4 = 2 ∨ clzBits x (lo + 4) 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
  · have hall : clzBits x (lo + 8) 8 = clzBits x (lo + 8) 4 := by rw [hsp, ite_eq_right hH]
    have hne : clzBits x (lo + 8) 8 ≠ 8 := by omega
    constructor
    · simp only [hH, hne, decide_false, BitVec.ofBool_false]
      cases decide (clzBits x (lo + 4) 4 = 4) <;> rfl
    · intro _
      simp only [hH, decide_false, BitVec.ofBool_false]
      change (0#1 ++ cH : BitVec 3).toNat = clzBits x (lo + 8) 8
      rw [BitVec.toNat_append, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall]

private theorem clzHalf_spec (x : BitVec 32) (lo : Nat)
    (zH zL : BitVec 1) (cH cL : BitVec 3)
    (hZH : zH = BitVec.ofBool (decide (clzBits x (lo + 16) 8 = 8)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x (lo + 8) 8 = 8)))
    (hCH : clzBits x (lo + 16) 8 ≠ 8 → cH.toNat = clzBits x (lo + 16) 8)
    (hCL : clzBits x (lo + 8) 8 ≠ 8 → cL.toNat = clzBits x (lo + 8) 8) :
    let hz : BitVec 1 := zH &&& zL
    let hc : BitVec 4 := zH ++ (if (zH != 0#1) = true then cL else cH)
    hz = BitVec.ofBool (decide (clzBits x (lo + 16) 16 = 16)) ∧
    (clzBits x (lo + 16) 16 ≠ 16 → hc.toNat = clzBits x (lo + 16) 16) := by
  have hsp : clzBits x (lo + 16) 16 =
      if clzBits x (lo + 16) 8 = 8 then 8 + clzBits x (lo + 8) 8 else clzBits x (lo + 16) 8 :=
    clzBits_split x lo 8
  have hbH := clzBits_le x (lo + 16) 8
  have hbL := clzBits_le x (lo + 8) 8
  subst hZH; subst hZL
  by_cases hH : clzBits x (lo + 16) 8 = 8
  · by_cases hL : clzBits x (lo + 8) 8 = 8
    · have hall : clzBits x (lo + 16) 16 = 16 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x (lo + 16) 16 = 8 + clzBits x (lo + 8) 8 := by rw [hsp, ite_eq_left hH]
      have hne : clzBits x (lo + 16) 16 ≠ 16 := by omega
      constructor
      · simp [hH, hL, hne]
      · intro _
        simp only [hH, decide_true, BitVec.ofBool_true]
        change (1#1 ++ cL : BitVec 4).toNat = clzBits x (lo + 16) 16
        rw [BitVec.toNat_append, hCL hL, hall]
        have : clzBits x (lo + 8) 8 = 0 ∨ clzBits x (lo + 8) 8 = 1 ∨
               clzBits x (lo + 8) 8 = 2 ∨ clzBits x (lo + 8) 8 = 3 ∨
               clzBits x (lo + 8) 8 = 4 ∨ clzBits x (lo + 8) 8 = 5 ∨
               clzBits x (lo + 8) 8 = 6 ∨ clzBits x (lo + 8) 8 = 7 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  · have hall : clzBits x (lo + 16) 16 = clzBits x (lo + 16) 8 := by rw [hsp, ite_eq_right hH]
    have hne : clzBits x (lo + 16) 16 ≠ 16 := by omega
    constructor
    · simp only [hH, hne, decide_false, BitVec.ofBool_false]
      cases decide (clzBits x (lo + 8) 8 = 8) <;> rfl
    · intro _
      simp only [hH, decide_false, BitVec.ofBool_false]
      change (0#1 ++ cH : BitVec 4).toNat = clzBits x (lo + 16) 16
      rw [BitVec.toNat_append, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall]

private theorem nat_16_or_lt16 (v : Nat) (hv : v < 16) : 16 ||| v = 16 + v := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
         v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem clzWord_spec (x : BitVec 32)
    (zH zL : BitVec 1) (cH cL : BitVec 4)
    (hZH : zH = BitVec.ofBool (decide (clzBits x 32 16 = 16)))
    (hZL : zL = BitVec.ofBool (decide (clzBits x 16 16 = 16)))
    (hCH : clzBits x 32 16 ≠ 16 → cH.toNat = clzBits x 32 16)
    (hCL : clzBits x 16 16 ≠ 16 → cL.toNat = clzBits x 16 16) :
    let allz : BitVec 1 := zH &&& zL
    let r4   : BitVec 1 := zH &&& BitVec.ofBool (zL == 0#1)
    let r30  : BitVec 4 := if (zH != 0#1) = true then cL else cH
    let cnt4 : BitVec 4 := if (allz != 0#1) = true then 0#4 else r30
    (0#26 ++ (allz ++ (r4 ++ cnt4)) : BitVec 32) = clz32 x := by
  have hsp : clzBits x 32 32 =
      if clzBits x 32 16 = 16 then 16 + clzBits x 16 16 else clzBits x 32 16 := by
    simpa only [Nat.zero_add] using clzBits_split x 0 16
  have hclz : clz32 x = BitVec.ofNat 32 (clzBits x 32 32) := by
    unfold clz32 clz32Nat
    rw [clzBits_eq_go x 32 (Nat.le_refl 32)]
    simp
  rw [hclz]
  have hbH := clzBits_le x 32 16
  have hbL := clzBits_le x 16 16
  subst hZH; subst hZL
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  by_cases hH : clzBits x 32 16 = 16
  · by_cases hL : clzBits x 16 16 = 16
    · have hall : clzBits x 32 32 = 32 := by rw [hsp, ite_eq_left hH, hL]
      simp [hH, hL, hall]
    · have hall : clzBits x 32 32 = 16 + clzBits x 16 16 := by rw [hsp, ite_eq_left hH]
      have hlt : clzBits x 16 16 < 16 := by omega
      simp only [hH, hL, decide_true, decide_false, BitVec.ofBool_true, BitVec.ofBool_false]
      change (0#26 ++ (0#1 ++ (1#1 ++ cL)) : BitVec 32).toNat = clzBits x 32 32 % 2 ^ 32
      rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
        show (0#26 : BitVec 26).toNat = 0 from rfl, show (0#1 : BitVec 1).toNat = 0 from rfl,
        show (1#1 : BitVec 1).toNat = 1 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
        Nat.zero_shiftLeft, Nat.zero_or, hCL hL, hall, Nat.mod_eq_of_lt (by omega),
        show 1 <<< 4 = 16 from rfl]
      exact nat_16_or_lt16 _ hlt
  · have hall : clzBits x 32 32 = clzBits x 32 16 := by rw [hsp, ite_eq_right hH]
    simp only [hH, decide_false]
    cases decide (clzBits x 16 16 = 16)
    all_goals
      change (0#26 ++ (0#1 ++ (0#1 ++ cH)) : BitVec 32).toNat = clzBits x 32 32 % 2 ^ 32
      rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
        show (0#26 : BitVec 26).toNat = 0 from rfl, show (0#1 : BitVec 1).toNat = 0 from rfl,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
        Nat.zero_shiftLeft, Nat.zero_or, hCH hH, hall, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_gather_bit (x : BitVec 32) (off k : Nat) (hk : k < 8) :
    ((((x.extractLsb' (28 + off) 1 ++ x.extractLsb' (24 + off) 1) ++
       (x.extractLsb' (20 + off) 1 ++ x.extractLsb' (16 + off) 1)) ++
      ((x.extractLsb' (12 + off) 1 ++ x.extractLsb' (8 + off) 1) ++
       (x.extractLsb' (4 + off) 1 ++ x.extractLsb' off 1)) : BitVec 8)).getLsbD k =
      x.getLsbD (4 * k + off) := by
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hk => omega

private theorem clzNibble_extract_spec (x : BitVec 32) (k : Nat) (hk : k < 8)
    (b0 b1 b2 b3 : BitVec 8)
    (hb0 : b0.getLsbD k = x.getLsbD (4 * k))
    (hb1 : b1.getLsbD k = x.getLsbD (4 * k + 1))
    (hb2 : b2.getLsbD k = x.getLsbD (4 * k + 2))
    (hb3 : b3.getLsbD k = x.getLsbD (4 * k + 3)) :
    let nc1 := ~~~(b3 ||| b2)
    let loZ := ~~~(b1 ||| b0)
    let nz  := nc1 &&& loZ
    let nc0 := ~~~(b3 ||| ((~~~b2) &&& b1))
    nz.extractLsb' k 1 = BitVec.ofBool (decide (clzBits x (4 * k + 4) 4 = 4)) ∧
    (clzBits x (4 * k + 4) 4 ≠ 4 →
      (nc1.extractLsb' k 1 ++ nc0.extractLsb' k 1 : BitVec 2).toNat = clzBits x (4 * k + 4) 4) := by
  have href : clzBits x (4 * k + 4) 4 =
      if x.getLsbD (4 * k + 3) then 0
      else if x.getLsbD (4 * k + 2) then 1
      else if x.getLsbD (4 * k + 1) then 2
      else if x.getLsbD (4 * k) then 3
      else 4 := by
    unfold clzBits; simp only [show 4 * k + 4 - 1 = 4 * k + 3 by omega]
    cases x.getLsbD (4 * k + 3)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold clzBits; simp only [show 4 * k + 3 - 1 = 4 * k + 2 by omega]
      cases x.getLsbD (4 * k + 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold clzBits; simp only [show 4 * k + 2 - 1 = 4 * k + 1 by omega]
        cases x.getLsbD (4 * k + 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold clzBits; simp only [show 4 * k + 1 - 1 = 4 * k by omega]
          cases x.getLsbD (4 * k) <;> simp [clzBits]
        · simp
      · simp
    · simp
  have hns := clzNibble_spec (x.getLsbD (4 * k + 3)) (x.getLsbD (4 * k + 2))
    (x.getLsbD (4 * k + 1)) (x.getLsbD (4 * k))
  dsimp only at hns ⊢
  rw [href]
  have hnzBit : ((~~~(b3 ||| b2)) &&& (~~~(b1 ||| b0))).getLsbD k =
      ((!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) &&
       (!(x.getLsbD (4 * k + 1) || x.getLsbD (4 * k)))) := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, hk,
      decide_true, Bool.true_and, hb0, hb1, hb2, hb3]
  have hnc1Bit : (~~~(b3 ||| b2)).getLsbD k =
      (!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) := by
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, hk, decide_true, Bool.true_and, hb2, hb3]
  have hnc0Bit : (~~~(b3 ||| ((~~~b2) &&& b1))).getLsbD k =
      (!(x.getLsbD (4 * k + 3) || ((!x.getLsbD (4 * k + 2)) && x.getLsbD (4 * k + 1)))) := by
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, hk,
      decide_true, Bool.true_and, hb1, hb2, hb3]
  have hext1 : ∀ (v : BitVec 8), v.extractLsb' k 1 = BitVec.ofBool (v.getLsbD k) := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  rw [hext1, hext1, hext1, hnzBit, hnc1Bit, hnc0Bit]
  refine ⟨by rw [hns.1], fun hne => ?_⟩
  have hzf : ((!(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2))) &&
      (!(x.getLsbD (4 * k + 1) || x.getLsbD (4 * k)))) = false := by
    rw [hns.1]; exact decide_eq_false hne
  have h2 := hns.2 hzf
  rw [← h2]
  cases !(x.getLsbD (4 * k + 3) || x.getLsbD (4 * k + 2)) <;>
    cases !(x.getLsbD (4 * k + 3) || ((!x.getLsbD (4 * k + 2)) && x.getLsbD (4 * k + 1))) <;>
    decide

/-- Exact bit-for-bit denotational equivalence of the balanced prefix `qClz32Fast` against
`SpecV3.clz32` (`<= std3`). -/
theorem qClz32Fast_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qClz32Fast ex).interp = clz32 ex.interp := by
  dsimp only [qClz32Fast, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq]
  generalize ex.interp = x
  let b0 : BitVec 8 :=
    ((x.extractLsb' 28 1 ++ x.extractLsb' 24 1) ++ (x.extractLsb' 20 1 ++ x.extractLsb' 16 1)) ++
    ((x.extractLsb' 12 1 ++ x.extractLsb' 8 1) ++ (x.extractLsb' 4 1 ++ x.extractLsb' 0 1))
  let b1 : BitVec 8 :=
    ((x.extractLsb' 29 1 ++ x.extractLsb' 25 1) ++ (x.extractLsb' 21 1 ++ x.extractLsb' 17 1)) ++
    ((x.extractLsb' 13 1 ++ x.extractLsb' 9 1) ++ (x.extractLsb' 5 1 ++ x.extractLsb' 1 1))
  let b2 : BitVec 8 :=
    ((x.extractLsb' 30 1 ++ x.extractLsb' 26 1) ++ (x.extractLsb' 22 1 ++ x.extractLsb' 18 1)) ++
    ((x.extractLsb' 14 1 ++ x.extractLsb' 10 1) ++ (x.extractLsb' 6 1 ++ x.extractLsb' 2 1))
  let b3 : BitVec 8 :=
    ((x.extractLsb' 31 1 ++ x.extractLsb' 27 1) ++ (x.extractLsb' 23 1 ++ x.extractLsb' 19 1)) ++
    ((x.extractLsb' 15 1 ++ x.extractLsb' 11 1) ++ (x.extractLsb' 7 1 ++ x.extractLsb' 3 1))
  have hn : ∀ k < 8,
      let nc1 := ~~~(b3 ||| b2)
      let loZ := ~~~(b1 ||| b0)
      let nz  := nc1 &&& loZ
      let nc0 := ~~~(b3 ||| ((~~~b2) &&& b1))
      nz.extractLsb' k 1 = BitVec.ofBool (decide (clzBits x (4 * k + 4) 4 = 4)) ∧
      (clzBits x (4 * k + 4) 4 ≠ 4 →
        (nc1.extractLsb' k 1 ++ nc0.extractLsb' k 1 : BitVec 2).toNat = clzBits x (4 * k + 4) 4) :=
    fun k hk => clzNibble_extract_spec x k hk b0 b1 b2 b3
      (bv8_gather_bit x 0 k hk) (bv8_gather_bit x 1 k hk)
      (bv8_gather_bit x 2 k hk) (bv8_gather_bit x 3 k hk)
  obtain ⟨hz0, hc0⟩ := hn 0 (by decide)
  obtain ⟨hz1, hc1⟩ := hn 1 (by decide)
  obtain ⟨hz2, hc2⟩ := hn 2 (by decide)
  obtain ⟨hz3, hc3⟩ := hn 3 (by decide)
  obtain ⟨hz4, hc4⟩ := hn 4 (by decide)
  obtain ⟨hz5, hc5⟩ := hn 5 (by decide)
  obtain ⟨hz6, hc6⟩ := hn 6 (by decide)
  obtain ⟨hz7, hc7⟩ := hn 7 (by decide)
  obtain ⟨hpz0, hpc0⟩ := clzByte_spec x 0 _ _ _ _ hz1 hz0 hc1 hc0
  obtain ⟨hpz1, hpc1⟩ := clzByte_spec x 8 _ _ _ _ hz3 hz2 hc3 hc2
  obtain ⟨hpz2, hpc2⟩ := clzByte_spec x 16 _ _ _ _ hz5 hz4 hc5 hc4
  obtain ⟨hpz3, hpc3⟩ := clzByte_spec x 24 _ _ _ _ hz7 hz6 hc7 hc6
  obtain ⟨hhz0, hhc0⟩ := clzHalf_spec x 0 _ _ _ _ hpz1 hpz0 hpc1 hpc0
  obtain ⟨hhz1, hhc1⟩ := clzHalf_spec x 16 _ _ _ _ hpz3 hpz2 hpc3 hpc2
  exact clzWord_spec x _ _ _ _ hhz1 hhz0 hhc1 hhc0

/-! ### 5.4 Proof of `qCpop32Wallace_eq_spec` -/

/-- Exact Hamming weight (bit popcount) of a `BitVec n`. -/
private def popNat {n : Nat} (v : BitVec n) : Nat :=
  go n
where
  go : Nat → Nat
  | 0 => 0
  | k + 1 => (if v.getLsbD k then 1 else 0) + go k

/-- Opaque pure Lean `3:2` FA twin of `qFaVec` (keeps proof terms O(1)!). -/
private def faVec {n : Nat} (a b c : BitVec n) : BitVec n × BitVec n :=
  let p := a ^^^ b
  (p ^^^ c, (a &&& b) ||| (p &&& c))

/-- Opaque pure Lean `2:2` HA twin of `qHaVec`. -/
private def haVec {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  (a ^^^ b, a &&& b)

private theorem qFaVec_interp {n : Nat} {t : QType}
    (ea eb ec : QExpr QType.interp QType.interpFn (.bits n))
    (k : QExpr QType.interp QType.interpFn (.bits n) →
         QExpr QType.interp QType.interpFn (.bits n) →
         QEExpr QType.interp QType.interpFn t) :
    (qFaVec ea eb ec k).interp =
      (k (.var (faVec ea.interp eb.interp ec.interp).1)
         (.var (faVec ea.interp eb.interp ec.interp).2)).interp := rfl

private theorem qHaVec_interp {n : Nat} {t : QType}
    (ea eb : QExpr QType.interp QType.interpFn (.bits n))
    (k : QExpr QType.interp QType.interpFn (.bits n) →
         QExpr QType.interp QType.interpFn (.bits n) →
         QEExpr QType.interp QType.interpFn t) :
    (qHaVec ea eb k).interp =
      (k (.var (haVec ea.interp eb.interp).1)
         (.var (haVec ea.interp eb.interp).2)).interp := rfl

private theorem popNat_go_ext {n m : Nat} (u : BitVec n) (v : BitVec m) :
    ∀ k, (∀ i < k, u.getLsbD i = v.getLsbD i) → popNat.go u k = popNat.go v k
  | 0, _ => rfl
  | k + 1, h => by
    unfold popNat.go
    rw [h k (by omega), popNat_go_ext u v k (fun i hi => h i (by omega))]

private theorem popNat_cast {n m : Nat} (h : n = m) (v : BitVec n) :
    popNat (v.cast h) = popNat v := by
  subst h; rfl

private theorem popNat_one (b : BitVec 1) : popNat b = b.toNat := by
  revert b; decide

private theorem popNat_append {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    popNat (hi ++ lo) = popNat hi + popNat lo := by
  unfold popNat
  suffices h : ∀ k ≤ m, popNat.go (hi ++ lo) (k + n) = popNat.go hi k + popNat.go lo n from
    h m (Nat.le_refl m)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.zero_add, popNat.go]
    exact popNat_go_ext (hi ++ lo) lo n (fun i hlt => by simp [BitVec.getLsbD_append, hlt])
  | succ k ih =>
    intro hk
    have hrew : k + 1 + n = (k + n) + 1 := by omega
    rw [hrew, popNat.go, popNat.go]
    have hge : ¬(k + n < n) := by omega
    have hsub : k + n - n = k := by omega
    simp only [BitVec.getLsbD_append, hge, ↓reduceIte, hsub]
    rw [ih (by omega)]
    omega

private theorem popNat_split {n : Nat} (v : BitVec n) (k len : Nat) (hEq : len + k = n) :
    popNat v = popNat (v.extractLsb' k len) + popNat (v.extractLsb' 0 k) := by
  have heq : v = (v.extractLsb' k len ++ v.extractLsb' 0 k).cast hEq := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hik : i < k
    · simp [hik]
    · have hlt : i - k < len := by omega
      have hadd : k + (i - k) = i := by omega
      simp [hik, hlt, hadd]
  have h1 := congrArg popNat heq
  rw [popNat_cast, popNat_append] at h1
  exact h1

private theorem popNat_faVec {n : Nat} (a b c : BitVec n) :
    popNat (faVec a b c).1 + 2 * popNat (faVec a b c).2 = popNat a + popNat b + popNat c := by
  dsimp only [faVec, popNat]
  suffices h : ∀ k ≤ n,
      popNat.go ((a ^^^ b) ^^^ c) k + 2 * popNat.go ((a &&& b) ||| ((a ^^^ b) &&& c)) k =
      popNat.go a k + popNat.go b k + popNat.go c k from h n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold popNat.go
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    have := ih (by omega)
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases c.getLsbD k <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem popNat_haVec {n : Nat} (a b : BitVec n) :
    popNat (haVec a b).1 + 2 * popNat (haVec a b).2 = popNat a + popNat b := by
  dsimp only [haVec, popNat]
  suffices h : ∀ k ≤ n,
      popNat.go (a ^^^ b) k + 2 * popNat.go (a &&& b) k = popNat.go a k + popNat.go b k
    from h n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold popNat.go
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have := ih (by omega)
    cases a.getLsbD k <;> cases b.getLsbD k <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.false_and, Bool.true_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem popNat_eq_rvCpopAux (x : BitVec 32) :
    popNat x = rvCpopAux x 32 := by
  dsimp only [popNat]
  suffices h : ∀ k, popNat.go x k = rvCpopAux x k from h 32
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popNat.go rvCpopAux
    rw [ih]

private theorem bv32_of_bits6 (b5 b4 b3 b2 b1 b0 : BitVec 1) :
    (0#26 ++ (((b5 ++ b4) ++ (b3 ++ b2)) ++ (b1 ++ b0)) : BitVec 32).toNat =
      b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat := by
  revert b5 b4 b3 b2 b1 b0; decide

private theorem popNat_split32_10 (x : BitVec 32) :
    popNat x = popNat (x.extractLsb' 30 2) + popNat (x.extractLsb' 20 10) +
      popNat (x.extractLsb' 10 10) + popNat (x.extractLsb' 0 10) := by
  have h1 := popNat_split x 30 2 rfl
  have h2 := popNat_split (x.extractLsb' 0 30) 20 10 rfl
  have h3 := popNat_split ((x.extractLsb' 0 30).extractLsb' 0 20) 10 10 rfl
  have he1 : (x.extractLsb' 0 30).extractLsb' 20 10 = x.extractLsb' 20 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : ((x.extractLsb' 0 30).extractLsb' 0 20).extractLsb' 10 10 = x.extractLsb' 10 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he3 : ((x.extractLsb' 0 30).extractLsb' 0 20).extractLsb' 0 10 = x.extractLsb' 0 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1] at h2; rw [he2, he3] at h3; omega

private theorem popNat_split10_442 (v : BitVec 10) :
    popNat v = popNat (v.extractLsb' 6 4) + popNat (v.extractLsb' 2 4) +
      popNat (v.extractLsb' 0 2) := by
  have h1 := popNat_split v 6 4 rfl
  have h2 := popNat_split (v.extractLsb' 0 6) 2 4 rfl
  have he1 : (v.extractLsb' 0 6).extractLsb' 2 4 = v.extractLsb' 2 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : (v.extractLsb' 0 6).extractLsb' 0 2 = v.extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1, he2] at h2; omega

private theorem popNat_split10_1333 (v : BitVec 10) :
    popNat v = popNat (v.extractLsb' 9 1) + popNat (v.extractLsb' 6 3) +
      popNat (v.extractLsb' 3 3) + popNat (v.extractLsb' 0 3) := by
  have h1 := popNat_split v 9 1 rfl
  have h2 := popNat_split (v.extractLsb' 0 9) 6 3 rfl
  have h3 := popNat_split ((v.extractLsb' 0 9).extractLsb' 0 6) 3 3 rfl
  have he1 : (v.extractLsb' 0 9).extractLsb' 6 3 = v.extractLsb' 6 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he2 : ((v.extractLsb' 0 9).extractLsb' 0 6).extractLsb' 3 3 = v.extractLsb' 3 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have he3 : ((v.extractLsb' 0 9).extractLsb' 0 6).extractLsb' 0 3 = v.extractLsb' 0 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [he1] at h2; rw [he2, he3] at h3; omega

private theorem popNat_split4_1111 (v : BitVec 4) :
    popNat v = popNat (v.extractLsb' 3 1) + popNat (v.extractLsb' 2 1) +
      popNat (v.extractLsb' 1 1) + popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split4_121 (v : BitVec 4) :
    popNat v = popNat (v.extractLsb' 3 1) + popNat (v.extractLsb' 1 2) +
      popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split3_111 (v : BitVec 3) :
    popNat v = popNat (v.extractLsb' 2 1) + popNat (v.extractLsb' 1 1) +
      popNat (v.extractLsb' 0 1) := by
  revert v; decide

private theorem popNat_split2_11 (v : BitVec 2) :
    popNat v = popNat (v.extractLsb' 1 1) + popNat (v.extractLsb' 0 1) := by
  revert v; decide

/-- Exact bit-for-bit denotational equivalence of the 8-level `3:2` CSA Wallace-tree popcount
`qCpop32Wallace` against `SpecHarvard.cpop32` (`<= std3`). -/
theorem qCpop32Wallace_eq_spec (ex : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qCpop32Wallace ex).interp = cpop32 ex.interp := by
  dsimp only [qCpop32Wallace, QEExpr.interp]
  generalize ex.interp = x
  repeat first | rw [qFaVec_interp] | rw [qHaVec_interp]
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq]
  let f1_0 := faVec (x.extractLsb' 0 10) (x.extractLsb' 10 10) (x.extractLsb' 20 10)
  let a2_0 : BitVec 4 := (x.extractLsb' 30 2 ++ f1_0.1.extractLsb' 0 2).cast (by decide)
  let f2_0 := faVec a2_0 (f1_0.1.extractLsb' 2 4) (f1_0.1.extractLsb' 6 4)
  let f2_1 := faVec (f1_0.2.extractLsb' 0 3) (f1_0.2.extractLsb' 3 3) (f1_0.2.extractLsb' 6 3)
  let f3_0 := faVec (f2_0.1.extractLsb' 0 1) (f2_0.1.extractLsb' 1 1) (f2_0.1.extractLsb' 2 1)
  let a3_1 : BitVec 2 := (f1_0.2.extractLsb' 9 1 ++ f2_0.2.extractLsb' 0 1).cast (by decide)
  let c3_1 : BitVec 2 := (f2_0.2.extractLsb' 3 1 ++ f2_1.1.extractLsb' 0 1).cast (by decide)
  let f3_1 := faVec a3_1 (f2_0.2.extractLsb' 1 2) c3_1
  let f3_2 := faVec (f2_1.2.extractLsb' 0 1) (f2_1.2.extractLsb' 1 1) (f2_1.2.extractLsb' 2 1)
  let h4_0 := haVec (f2_0.1.extractLsb' 3 1) f3_0.1
  let f4_1a := faVec (f2_1.1.extractLsb' 1 1) (f2_1.1.extractLsb' 2 1) (f3_1.1.extractLsb' 0 1)
  let h4_1b := haVec (f3_1.1.extractLsb' 1 1) f3_0.2
  let f4_2 := faVec f3_2.1 (f3_1.2.extractLsb' 0 1) (f3_1.2.extractLsb' 1 1)
  let f5_1 := faVec h4_0.2 f4_1a.1 h4_1b.1
  let f5_2 := faVec f4_2.1 f4_1a.2 h4_1b.2
  let h6_2 := haVec f5_1.2 f5_2.1
  let f6_3 := faVec f3_2.2 f4_2.2 f5_2.2
  let h7_3 := haVec h6_2.2 f6_3.1
  let h8_4 := haVec f6_3.2 h7_3.2
  have hxSplit := popNat_split32_10 x
  have hs1Split := popNat_split10_442 f1_0.1
  have hk1Split := popNat_split10_1333 f1_0.2
  have hs20Split := popNat_split4_1111 f2_0.1
  have hk21Split := popNat_split4_121 f2_0.2
  have hs21Split := popNat_split3_111 f2_1.1
  have hk22Split := popNat_split3_111 f2_1.2
  have hs31Split := popNat_split2_11 f3_1.1
  have hk32Split := popNat_split2_11 f3_1.2
  have ha20 : popNat a2_0 = popNat (x.extractLsb' 30 2) + popNat (f1_0.1.extractLsb' 0 2) := by
    simp only [a2_0, popNat_cast, popNat_append]
  have ha31 : popNat a3_1 = popNat (f1_0.2.extractLsb' 9 1) + popNat (f2_0.2.extractLsb' 0 1) := by
    simp only [a3_1, popNat_cast, popNat_append]
  have hc31 : popNat c3_1 = popNat (f2_0.2.extractLsb' 3 1) + popNat (f2_1.1.extractLsb' 0 1) := by
    simp only [c3_1, popNat_cast, popNat_append]
  have hf1_0 : popNat f1_0.1 + 2 * popNat f1_0.2 =
      popNat (x.extractLsb' 0 10) + popNat (x.extractLsb' 10 10) + popNat (x.extractLsb' 20 10) :=
    popNat_faVec _ _ _
  have hf2_0 : popNat f2_0.1 + 2 * popNat f2_0.2 =
      popNat a2_0 + popNat (f1_0.1.extractLsb' 2 4) + popNat (f1_0.1.extractLsb' 6 4) :=
    popNat_faVec _ _ _
  have hf2_1 : popNat f2_1.1 + 2 * popNat f2_1.2 =
      popNat (f1_0.2.extractLsb' 0 3) + popNat (f1_0.2.extractLsb' 3 3) +
      popNat (f1_0.2.extractLsb' 6 3) :=
    popNat_faVec _ _ _
  have hf3_0 : popNat f3_0.1 + 2 * popNat f3_0.2 =
      popNat (f2_0.1.extractLsb' 0 1) + popNat (f2_0.1.extractLsb' 1 1) +
      popNat (f2_0.1.extractLsb' 2 1) :=
    popNat_faVec _ _ _
  have hf3_1 : popNat f3_1.1 + 2 * popNat f3_1.2 =
      popNat a3_1 + popNat (f2_0.2.extractLsb' 1 2) + popNat c3_1 :=
    popNat_faVec _ _ _
  have hf3_2 : popNat f3_2.1 + 2 * popNat f3_2.2 =
      popNat (f2_1.2.extractLsb' 0 1) + popNat (f2_1.2.extractLsb' 1 1) +
      popNat (f2_1.2.extractLsb' 2 1) :=
    popNat_faVec _ _ _
  have hh4_0 : popNat h4_0.1 + 2 * popNat h4_0.2 =
      popNat (f2_0.1.extractLsb' 3 1) + popNat f3_0.1 :=
    popNat_haVec _ _
  have hf4_1a : popNat f4_1a.1 + 2 * popNat f4_1a.2 =
      popNat (f2_1.1.extractLsb' 1 1) + popNat (f2_1.1.extractLsb' 2 1) +
      popNat (f3_1.1.extractLsb' 0 1) :=
    popNat_faVec _ _ _
  have hh4_1b : popNat h4_1b.1 + 2 * popNat h4_1b.2 =
      popNat (f3_1.1.extractLsb' 1 1) + popNat f3_0.2 :=
    popNat_haVec _ _
  have hf4_2 : popNat f4_2.1 + 2 * popNat f4_2.2 =
      popNat f3_2.1 + popNat (f3_1.2.extractLsb' 0 1) + popNat (f3_1.2.extractLsb' 1 1) :=
    popNat_faVec _ _ _
  have hf5_1 : popNat f5_1.1 + 2 * popNat f5_1.2 =
      popNat h4_0.2 + popNat f4_1a.1 + popNat h4_1b.1 :=
    popNat_faVec _ _ _
  have hf5_2 : popNat f5_2.1 + 2 * popNat f5_2.2 =
      popNat f4_2.1 + popNat f4_1a.2 + popNat h4_1b.2 :=
    popNat_faVec _ _ _
  have hh6_2 : popNat h6_2.1 + 2 * popNat h6_2.2 = popNat f5_1.2 + popNat f5_2.1 :=
    popNat_haVec _ _
  have hf6_3 : popNat f6_3.1 + 2 * popNat f6_3.2 =
      popNat f3_2.2 + popNat f4_2.2 + popNat f5_2.2 :=
    popNat_faVec _ _ _
  have hh7_3 : popNat h7_3.1 + 2 * popNat h7_3.2 = popNat h6_2.2 + popNat f6_3.1 :=
    popNat_haVec _ _
  have hh8_4 : popNat h8_4.1 + 2 * popNat h8_4.2 = popNat f6_3.2 + popNat h7_3.2 :=
    popNat_haVec _ _
  have hFinal :
      popNat h4_0.1 + 2 * popNat f5_1.1 + 4 * popNat h6_2.1 +
      8 * popNat h7_3.1 + 16 * popNat h8_4.1 + 32 * popNat h8_4.2 = popNat x := by
    omega
  change (0#26 ++ (((h8_4.2 ++ h8_4.1) ++ (h7_3.1 ++ h6_2.1)) ++ (f5_1.1 ++ h4_0.1)) : BitVec 32) =
    cpop32 x
  unfold cpop32 Kraken.RISCV.rvCpop
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, bv32_of_bits6, ← popNat_eq_rvCpopAux, ← hFinal,
    popNat_one h4_0.1, popNat_one f5_1.1, popNat_one h6_2.1,
    popNat_one h7_3.1, popNat_one h8_4.1, popNat_one h8_4.2]
  have hlt : h4_0.1.toNat + 2 * f5_1.1.toNat + 4 * h6_2.1.toNat +
      8 * h7_3.1.toNat + 16 * h8_4.1.toNat + 32 * h8_4.2.toNat < 2 ^ 32 := by
    have := h4_0.1.isLt; have := f5_1.1.isLt; have := h6_2.1.isLt
    have := h7_3.1.isLt; have := h8_4.1.isLt; have := h8_4.2.isLt; omega
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ### 5.5 Proofs of Pass-5 Primitives (`qHcAdder32`, `qReadRegBioOneHot`, `qMux8Bit`) -/

private theorem qExtractEven32_getLsbD (v : BitVec 32) (j : Nat) (hj : j < 16) :
    ((qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j) := by
  dsimp only [qExtractEven32, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

private theorem qExtractOdd32_getLsbD (v : BitVec 32) (j : Nat) (hj : j < 16) :
    ((qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp).getLsbD j =
      v.getLsbD (2 * j + 1) := by
  dsimp only [qExtractOdd32, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | _ + 16, hj => omega

private theorem qInterleave16_getLsbD (cOdd cEven : BitVec 16) (k : Nat) (hk : k < 32) :
    ((qInterleave16 (var := QType.interp) (fn := QType.interpFn)
        (.const cOdd) (.const cEven)).interp).getLsbD k =
      if k % 2 = 0 then cEven.getLsbD (k / 2) else cOdd.getLsbD (k / 2) := by
  dsimp only [qInterleave16, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [bv_cast_eq, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _  | 6, _  | 7, _
  | 8, _  | 9, _  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, hk => omega

private theorem qExtractEven32_var_eq (v : BitVec 32) :
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qExtractOdd32_var_eq (v : BitVec 32) :
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.var v)).interp =
      (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const v)).interp := rfl

private theorem qInterleave16_var_eq (o e : BitVec 16) :
    (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.var o) (.var e)).interp =
      (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.const o) (.const e)).interp :=
  rfl

/-- Exact bit-for-bit denotational equivalence of the 32-bit Han-Carlson parallel-prefix adder
`qHcAdder32` against `a + b` (`<= std3`). -/
theorem qHcAdder32_eq_spec (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (qHcAdder32 eA eB).interp = eA.interp + eB.interp := by
  dsimp only [qHcAdder32, QEExpr.interp]
  generalize eA.interp = a; generalize eB.interp = b
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [qExtractEven32_var_eq, qExtractOdd32_var_eq, qInterleave16_var_eq]
  let a36 : BitVec 36 := (0#4 ++ a).cast (by decide)
  let b36 : BitVec 36 := (0#4 ++ b).cast (by decide)
  have ha36 : ∀ k < 32, a36.getLsbD k = a.getLsbD k := by
    intro k hk; simp only [a36, BitVec.getLsbD_cast, BitVec.getLsbD_append, hk, ↓reduceIte]
  have hb36 : ∀ k < 32, b36.getLsbD k = b.getLsbD k := by
    intro k hk; simp only [b36, BitVec.getLsbD_cast, BitVec.getLsbD_append, hk, ↓reduceIte]
  let p0 : BitVec 32 := a ||| b
  let g0 : BitVec 32 := a &&& b
  let px : BitVec 32 := p0 &&& ~~~g0
  let gpG : BitVec 32 := (g0.extractLsb' 0 31 ++ 0#1).cast (by decide)
  let gpP : BitVec 32 := (p0.extractLsb' 0 31 ++ 0#1).cast (by decide)
  let gEven : BitVec 16 :=
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pEven : BitVec 16 :=
    (qExtractEven32 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let gOdd : BitVec 16 :=
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const gpG)).interp
  let pOdd : BitVec 16 :=
    (qExtractOdd32 (var := QType.interp) (fn := QType.interpFn) (.const gpP)).interp
  let g1 : BitVec 16 := gOdd ||| (pOdd &&& gEven)
  let p1 : BitVec 16 := pOdd &&& pEven
  let cOdd : BitVec 16 :=
    (qBkCore16 (var := QType.interp) (fn := QType.interpFn) (.var g1) (.var p1)).interp
  let cEven : BitVec 16 := gEven ||| (pEven &&& (cOdd.extractLsb' 0 15 ++ 0#1).cast (by decide))
  let c32 : BitVec 32 :=
    (qInterleave16 (var := QType.interp) (fn := QType.interpFn) (.const cOdd) (.const cEven)).interp
  change px ^^^ c32 = a + b
  let gpGf (k : Nat) := if k = 0 then false else a36.getLsbD (k - 1) && b36.getLsbD (k - 1)
  let gpPf (k : Nat) := if k = 0 then false else a36.getLsbD (k - 1) || b36.getLsbD (k - 1)
  let g1f (j : Nat) := gpGf (2 * j + 1) || (gpPf (2 * j + 1) && gpGf (2 * j))
  let p1f (j : Nat) := gpPf (2 * j + 1) && gpPf (2 * j)
  have hgpG : ∀ k < 32, gpG.getLsbD k = gpGf k := by
    intro k hk
    simp only [gpG, g0, gpGf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0, show ¬(k < 1) by omega, show k - 1 < 31 by omega,
        ha36 (k - 1) (by omega), hb36 (k - 1) (by omega)]
  have hgpP : ∀ k < 32, gpP.getLsbD k = gpPf k := by
    intro k hk
    simp only [gpP, p0, gpPf, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0, show ¬(k < 1) by omega, show k - 1 < 31 by omega,
        ha36 (k - 1) (by omega), hb36 (k - 1) (by omega)]
  have hp1f0 : p1f 0 = false := by simp [p1f, gpPf]
  have hS1 : ∀ j < 16, (g1.getLsbD j, p1.getLsbD j) = gpSpan g1f p1f j 1 := by
    intro j hj; rw [gpSpan_one]
    simp only [g1, p1, gEven, pEven, gOdd, pOdd, BitVec.getLsbD_or, BitVec.getLsbD_and,
      qExtractEven32_getLsbD _ j hj, qExtractOdd32_getLsbD _ j hj,
      hgpG (2 * j) (by omega), hgpG (2 * j + 1) (by omega),
      hgpP (2 * j) (by omega), hgpP (2 * j + 1) (by omega), g1f, p1f]
  have hBk := qBkCore16_spec g1f p1f hp1f0 (.var g1) (.var p1) hS1
  have hOdd : ∀ j < 16, cOdd.getLsbD j = carryChain a36 b36 false (2 * j + 1) := by
    intro j hj
    exact (hBk j hj).trans (gpSpan_eq_carryChain_odd a36 b36 false j 16 hj)
  have hEven : ∀ j < 16, cEven.getLsbD j = carryChain a36 b36 false (2 * j) := by
    intro j hj
    simp only [cEven, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      gEven, pEven, qExtractEven32_getLsbD _ j hj, hgpG (2 * j) (by omega), hgpP (2 * j) (by omega)]
    cases j with
    | zero => simp [gpGf, gpPf, carryChain]
    | succ j' =>
      have hj1 : ¬(j' + 1 < 1) := by omega
      have hj15 : j' < 15 := by omega
      simp only [hj1, ↓reduceIte, Nat.add_sub_cancel, hj15, decide_true, Bool.true_and,
        Nat.zero_add, hOdd j' (by omega)]
      have h2j : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
      simp only [gpGf, gpPf, h2j, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, carryChain]
      cases a36.getLsbD (2 * j' + 1) <;> cases b36.getLsbD (2 * j' + 1) <;>
        cases carryChain a36 b36 false (2 * j' + 1) <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsum36 : (a + b).getLsbD k = (a36 + b36 + (0#1 : BitVec 1).zeroExtend 36).getLsbD k := by
    have haNat : a36.toNat = a.toNat := by simp [a36, BitVec.toNat_append]
    have hbNat : b36.toNat = b.toNat := by simp [b36, BitVec.toNat_append]
    have h0Nat : ((0#1 : BitVec 1).zeroExtend 36).toNat = 0 := rfl
    simp only [BitVec.getLsbD, BitVec.toNat_add, haNat, hbNat, h0Nat, Nat.add_zero]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hk, show k < 36 by omega]
  rw [hsum36, bv36_add_cin_getLsbD a36 b36 0#1 k (by omega)]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, c32, qInterleave16_getLsbD cOdd cEven k hk,
    px, p0, g0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk, decide_true,
    Bool.true_and, ha36 k hk, hb36 k hk]
  have hCar : (if k % 2 = 0 then cEven.getLsbD (k / 2) else cOdd.getLsbD (k / 2)) =
      carryChain a36 b36 false k := by
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte, hEven (k / 2) (by omega), show 2 * (k / 2) = k by omega]
    · simp only [he, ↓reduceIte, hOdd (k / 2) (by omega), show 2 * (k / 2) + 1 = k by omega]
  rw [hCar]
  cases a.getLsbD k <;> cases b.getLsbD k <;> cases carryChain a36 b36 false k <;> rfl

private theorem bv32_or_zero_l (x : BitVec 32) : (0#32 ||| x) = x := BitVec.zero_or
private theorem bv32_or_zero_r (x : BitVec 32) : (x ||| 0#32) = x := BitVec.or_zero
private theorem bv8_or_zero_l (x : BitVec 8) : (0#8 ||| x) = x := BitVec.zero_or
private theorem bv8_or_zero_r (x : BitVec 8) : (x ||| 0#8) = x := BitVec.or_zero
private theorem bv32_zext8_eq (x : BitVec 8) :
    ((0#24 ++ x).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge x i (by omega)]
private theorem bv32_split_hi24_lo8 (x : BitVec 32) :
    ((x.extractLsb' 8 24 ++ x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 24 by omega, show 8 + (i - 8) = i by omega]

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  revert x; decide

private theorem gpr_oh_eq (f : Nat → BitVec 32) (rlo : BitVec 4) :
    let g0 := (if (rlo == 1#4) then f 0 else 0#32) |||
              (if (rlo == 2#4) then f 1 else 0#32) |||
              (if (rlo == 3#4) then f 2 else 0#32)
    let g1 := (if (rlo == 4#4) then f 3 else 0#32) |||
              (if (rlo == 5#4) then f 4 else 0#32) |||
              (if (rlo == 6#4) then f 5 else 0#32) |||
              (if (rlo == 7#4) then f 6 else 0#32)
    let g2 := (if (rlo == 8#4) then f 7 else 0#32) |||
              (if (rlo == 9#4) then f 8 else 0#32) |||
              (if (rlo == 10#4) then f 9 else 0#32) |||
              (if (rlo == 11#4) then f 10 else 0#32)
    let g3 := (if (rlo == 12#4) then f 11 else 0#32) |||
              (if (rlo == 13#4) then f 12 else 0#32) |||
              (if (rlo == 14#4) then f 13 else 0#32) |||
              (if (rlo == 15#4) then f 14 else 0#32)
    ((g0 ||| g1) ||| (g2 ||| g3)) =
      if (rlo == 0#4) then 0#32 else f (rlo - 1#4).toNat := by
  rcases bv4_cases rlo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { ground := true }) only [↓reduceIte, bv32_or_zero_l, bv32_or_zero_r]

private theorem bio_oh_eq (bo bd bm bi : BitVec 8) (cyc : BitVec 32) (r : BitVec 5)
    (hHi : r.extractLsb' 4 1 = 1#1) :
    let rlo := r.extractLsb' 0 4
    let isCyc := rlo == 4#4
    let bioLo8 : BitVec 8 :=
      (if isCyc then cyc.extractLsb' 0 8 else 0#8) |||
      (if (rlo == 5#4) then bi else 0#8) |||
      (if ((rlo == 6#4) || (rlo == 7#4)) then bo else 0#8) |||
      (if (rlo == 8#4) then bd else 0#8) |||
      (if (rlo == 9#4) then bm else 0#8)
    (((if isCyc then cyc.extractLsb' 8 24 else 0#24) ++ bioLo8).cast (Nat.add_comm 24 8) :
      BitVec 32) =
      if (r == 20#5) then cyc
      else if (r == 21#5) then bi.setWidth 32
      else if ((r == 22#5) || (r == 23#5)) then bo.setWidth 32
      else if (r == 24#5) then bd.setWidth 32
      else if (r == 25#5) then bm.setWidth 32
      else 0#32 := by
  have hr : r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨
      r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨
      r = 30#5 ∨ r = 31#5 := by
    revert r hHi; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { ground := true }) only [↓reduceIte, bv8_or_zero_l, bv8_or_zero_r,
      bv32_zext8_eq, bv32_split_hi24_lo8]

private theorem bv1_ofBool_bne0_eq (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

private theorem bv1_ofBool_or_eq (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- Exact bit-for-bit equivalence of `qReadRegBioOneHot` against `Tv0Bio.Core.qReadRegBio` across
all 32 register indices (`x0..x31`, `<= std3`). -/
theorem qReadRegBioOneHot_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eOut eDir eMask eIn : QExpr QType.interp QType.interpFn (.bits 8))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qReadRegBioOneHot eRegs eOut eDir eMask eIn eCyc eR).interp =
      (qReadRegBio eRegs eOut eDir eMask eIn eCyc eR).interp := by
  dsimp only [qReadRegBioOneHot, qReadRegBio, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.plug, QType.default]
  let f : Nat → BitVec 32 := eRegs.interp.getD 0#32
  let bo : BitVec 8 := eOut.interp; let bd : BitVec 8 := eDir.interp
  let bm : BitVec 8 := eMask.interp; let bi : BitVec 8 := eIn.interp
  let cyc : BitVec 32 := eCyc.interp; let r : BitVec 5 := eR.interp
  change (if (BitVec.ofBool (r.extractLsb' 4 1 == 0#1) != 0#1) = true then _ else _) =
    (if (BitVec.ofBool (r.extractLsb' 4 1 == 0#1) != 0#1) = true then _ else _)
  simp only [bv1_ofBool_or_eq, bv1_ofBool_bne0_eq]
  cases hHi : (r.extractLsb' 4 1 == 0#1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : r.extractLsb' 4 1 = 1#1 := by
      generalize r.extractLsb' 4 1 = b at hHi; revert b hHi; decide
    exact bio_oh_eq bo bd bm bi cyc r h1
  · simp only [↓reduceIte]
    have hEq0 : (r == 0#5) = (r.extractLsb' 0 4 == 0#4) :=
      (show ∀ x : BitVec 5, (x.extractLsb' 4 1 == 0#1) = true →
        (x == 0#5) = (x.extractLsb' 0 4 == 0#4) by decide) r hHi
    rw [hEq0]
    exact gpr_oh_eq f (r.extractLsb' 0 4)

/-- Exact equivalence of 3-gate `qIsLegalRegFast` against `Tv0Bio.Core.qIsLegalReg` (`<= std3`). -/
theorem qIsLegalRegFast_eq_spec (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qIsLegalRegFast eR).interp = (qIsLegalReg eR).interp := by
  dsimp only [qIsLegalRegFast, qIsLegalReg, QExpr.interp, QUnop.interp, QBinop.interp]
  generalize eR.interp = r; revert r; decide

private theorem qMux8Bit_spec_aux (v : BitVec 8) (s : BitVec 3) :
    (qMux8Bit (var := QType.interp) (fn := QType.interpFn) (.const v) (.const s)).interp =
      (v >>> ((0#5 ++ s).cast (Nat.add_comm 5 3))).extractLsb' 0 1 := by
  dsimp only [qMux8Bit, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  have hs : s = 0#3 ∨ s = 1#3 ∨ s = 2#3 ∨ s = 3#3 ∨ s = 4#3 ∨ s = 5#3 ∨ s = 6#3 ∨ s = 7#3 := by
    revert s; decide
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { ground := true }) only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp

/-- Exact bit-for-bit equivalence of balanced 8:1 `qMux8Bit` against `(v >>> s)[0]` (`<= std3`). -/
theorem qMux8Bit_eq_spec
    (eV : QExpr QType.interp QType.interpFn (.bits 8))
    (eS : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qMux8Bit eV eS).interp =
      (eV.interp >>> ((0#5 ++ eS.interp).cast (Nat.add_comm 5 3))).extractLsb' 0 1 :=
  qMux8Bit_spec_aux eV.interp eS.interp

private theorem bv16_or_zero_l (x : BitVec 16) : (0#16 ||| x) = x := BitVec.zero_or
private theorem bv16_or_zero_r (x : BitVec 16) : (x ||| 0#16) = x := BitVec.or_zero

private theorem bv32_split_8_16_8 (x : BitVec 32) :
    (((x.extractLsb' 24 8 ++ x.extractLsb' 8 16).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h24 : i < 24
    · simp [h8, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, show ¬(i - 8 < 16) by omega, show i - 8 - 16 < 8 by omega,
        show 24 + (i - 8 - 16) = i by omega]

private theorem bv32_zext24_split (x : BitVec 24) :
    (((0#8 ++ x.extractLsb' 8 16).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h24 : i < 24
    · simp [h8, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, show ¬(i - 8 < 16) by omega, BitVec.getLsbD_of_ge x i (by omega)]

private theorem bv32_zext11_split (x : BitVec 11) :
    (((0#8 ++ (0#13 ++ x.extractLsb' 8 3).cast (Nat.add_comm 13 3)).cast (Nat.add_comm 8 16) ++
      x.extractLsb' 0 8).cast (Nat.add_comm 24 8) : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h11 : i < 11
    · simp [h8, show i - 8 < 16 by omega, show i - 8 < 3 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show i - 8 < 16 by omega, show ¬(i - 8 < 3) by omega,
          BitVec.getLsbD_of_ge x i (by omega)]
      · simp [h8, show ¬(i - 8 < 16) by omega, BitVec.getLsbD_of_ge x i (by omega)]

private theorem bv32_zext8_cat (x : BitVec 8) {h : 24 + 8 = 32} :
    ((0#24 ++ x).cast h : BitVec 32) = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge x i (by omega)]

private theorem readRegBio24_oh_eq (f : Nat → BitVec 32) (bo : BitVec 11) (bd bm : BitVec 8)
    (bi : BitVec 24) (cyc : BitVec 32) (r : BitVec 5) :
    let g0 : BitVec 32 :=
      (if (r == 1#5) then f 0 else 0#32) |||
      (if (r == 2#5) then f 1 else 0#32) |||
      (if (r == 3#5) then f 2 else 0#32) |||
      (if (r == 20#5) then cyc else 0#32)
    let g1 : BitVec 32 :=
      (if (r == 4#5) then f 3 else 0#32) |||
      (if (r == 5#5) then f 4 else 0#32) |||
      (if (r == 6#5) then f 5 else 0#32) |||
      (if (r == 7#5) then f 6 else 0#32)
    let g2 : BitVec 32 :=
      (if (r == 8#5) then f 7 else 0#32) |||
      (if (r == 9#5) then f 8 else 0#32) |||
      (if (r == 10#5) then f 9 else 0#32) |||
      (if (r == 11#5) then f 10 else 0#32)
    let g3 : BitVec 32 :=
      (if (r == 12#5) then f 11 else 0#32) |||
      (if (r == 13#5) then f 12 else 0#32) |||
      (if (r == 14#5) then f 13 else 0#32) |||
      (if (r == 15#5) then f 14 else 0#32)
    let isIn := r == 21#5; let isOut := (r == 22#5) || (r == 23#5)
    let bioLo8 : BitVec 8 :=
      (if isIn then bi.extractLsb' 0 8 else 0#8) |||
      (if isOut then bo.extractLsb' 0 8 else 0#8) |||
      (if (r == 24#5) then bd else 0#8) |||
      (if (r == 25#5) then bm else 0#8)
    let bioHi16 : BitVec 16 :=
      (if isIn then bi.extractLsb' 8 16 else 0#16) |||
      (if isOut then (0#13 ++ bo.extractLsb' 8 3).cast (Nat.add_comm 13 3) else 0#16)
    (((g0 ||| g1) ||| (g2 ||| g3)) |||
      (((0#8 ++ bioHi16).cast (Nat.add_comm 8 16) ++ bioLo8).cast (Nat.add_comm 24 8) :
        BitVec 32)) =
      if r.extractLsb' 4 1 == 0#1 then
        if r == 0#5 then 0#32 else f (r.extractLsb' 0 4 - 1#4).toNat
      else if r == 20#5 then cyc
      else if r == 21#5 then bi.setWidth 32
      else if (r == 22#5) || (r == 23#5) then bo.setWidth 32
      else if r == 24#5 then bd.setWidth 32
      else if r == 25#5 then bm.setWidth 32
      else 0#32 := by
  have hr : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
      r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨
      r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨
      r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
    revert r; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { ground := true }) only [↓reduceIte, BitVec.zero_or, BitVec.or_zero,
       bv32_zext24_split, bv32_zext11_split];
     try exact bv32_zext8_cat _)

/-- Exact bit-for-bit denotation of Pass-5D `qReadRegBioOneHot24` across all 32 registers:
1. For GPRs `x0..x15` (`r[4] = 0`), matches `qReadRegBio` unconditionally (ignoring `bioOut[10:8]`
   and `bioIn[23:8]`).
2. For `x20..x25` (`r[4] = 1`), exposes atomic 24-bit `bioIn` on `x21` (`extiPend ++ uiSync2 ++
   pinBioIn`) and 11-bit `bioOut` on `x22/x23` (`<= std3`). -/
theorem qReadRegBioOneHot24_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eOut : QExpr QType.interp QType.interpFn (.bits 11))
    (eDir eMask : QExpr QType.interp QType.interpFn (.bits 8))
    (eIn : QExpr QType.interp QType.interpFn (.bits 24))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qReadRegBioOneHot24 eRegs eOut eDir eMask eIn eCyc eR).interp =
      if eR.interp.extractLsb' 4 1 == 0#1 then
        if eR.interp == 0#5 then 0#32
        else eRegs.interp.getD 0#32 (eR.interp.extractLsb' 0 4 - 1#4).toNat
      else if eR.interp == 20#5 then eCyc.interp
      else if eR.interp == 21#5 then eIn.interp.setWidth 32
      else if (eR.interp == 22#5) || (eR.interp == 23#5) then eOut.interp.setWidth 32
      else if eR.interp == 24#5 then eDir.interp.setWidth 32
      else if eR.interp == 25#5 then eMask.interp.setWidth 32
      else 0#32 := by
  dsimp only [qReadRegBioOneHot24, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.plug, QType.default]
  simp only [bv1_ofBool_or_eq, bv1_ofBool_bne0_eq]
  exact readRegBio24_oh_eq (eRegs.interp.getD 0#32) eOut.interp eDir.interp eMask.interp
    eIn.interp eCyc.interp eR.interp

#assert_std3 qHcAdder36Cin_eq_spec
#assert_std3 qFunnelShr5Mux4_eq_spec
#assert_std3 qClz32Fast_eq_spec
#assert_std3 qCpop32Wallace_eq_spec
#assert_std3 qHcAdder32_eq_spec
#assert_std3 qReadRegBioOneHot_eq_spec
#assert_std3 qReadRegBioOneHot24_eq_spec
#assert_std3 qIsLegalRegFast_eq_spec
#assert_std3 qMux8Bit_eq_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
