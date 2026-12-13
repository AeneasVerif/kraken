/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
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

/-- One 18-bit Kogge-Stone prefix doubling stage (`d + m = 18`) with `let`-sharing. -/
def qKsStep18 {var fn} {t : QType} (d m : Nat) (hEq : d + m = 18)
    (g p : QExpr var fn (.bits 18))
    (k : QExpr var fn (.bits 18) → QExpr var fn (.bits 18) → QEExpr var fn t) :
    QEExpr var fn t :=
  let gSh : QExpr var fn (.bits 18) :=
    hEq ▸ QExpr.binop .app (.const 0#d) (.unop (.slice 0 m) g)
  let pSh : QExpr var fn (.bits 18) :=
    hEq ▸ QExpr.binop .app (.const 0#d) (.unop (.slice 0 m) p)
  .letE "hc_g" (.binop .or g (.binop .and p gSh)) fun g' =>
  .letE "hc_p" (.binop .and p pSh) fun p' =>
  k (.var g') (.var p')

/-- 36-bit Han-Carlson parallel-prefix adder with 1-bit carry-in (`a + b + zeroExtend 36 cin`):
- Stage 0: bitwise `p0 = a ^ b`, `g0 = a & b`, shifted carry-in bundle `(gpG, gpP)`.
- Stage 1: odd-lane pair combine `(2j+1, 2j)` (`18` lanes).
- Stages 2–5: 4-stage Kogge-Stone prefix doubling on odd lanes (`dist = 1, 2, 4, 8`; bits `0..31`
  are complete after Stage 5, so 33-bit callers dead-code-eliminate Stage 6 automatically!).
- Stage 6: 2-bit top odd-lane combine (`j = 16, 17` for bits `33, 35`).
- Stage 7: even-lane carry fill from adjacent odd carries + final `p0 ^ carry`. -/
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
    $(qKsStep18 1 17 rfl (quartz| g1) (quartz| p1) fun g2 p2 =>
      qKsStep18 2 16 rfl g2 p2 fun g3 p3 =>
      qKsStep18 4 14 rfl g3 p3 fun g4 p4 =>
      qKsStep18 8 10 rfl g4 p4 fun g5 p5 =>
        (quartz|
          let g6Hi := $g5[17:16] ||| ($p5[17:16] &&& $g5[1:0])
          let cOdd := g6Hi ++ $g5[15:0]
          let cEven := gEven ||| (pEven &&& (cOdd[16:0] ++ 0#1))
          let c36 := $(qInterleave18 (quartz| cOdd) (quartz| cEven))
          px ^^^ c36)))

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

/-- Opaque pure Lean twin of `qKsStep18` (prevents exponential zeta-expansion in proofs). -/
private def ksStep18 (d m : Nat) (hEq : d + m = 18) (g p : BitVec 18) :
    BitVec 18 × BitVec 18 :=
  let gSh : BitVec 18 := (g.extractLsb' 0 m ++ 0#d).cast (by omega)
  let pSh : BitVec 18 := (p.extractLsb' 0 m ++ 0#d).cast (by omega)
  (g ||| (p &&& gSh), p &&& pSh)

private theorem qExpr_cast_interp {n m : Nat} (h : n = m)
    (e : QExpr QType.interp QType.interpFn (.bits n)) :
    (h ▸ e : QExpr QType.interp QType.interpFn (.bits m)).interp = e.interp.cast h := by
  subst h; rfl

private theorem qKsStep18_interp {t : QType} (d m : Nat) (hEq : d + m = 18)
    (eg ep : QExpr QType.interp QType.interpFn (.bits 18))
    (k : QExpr QType.interp QType.interpFn (.bits 18) →
         QExpr QType.interp QType.interpFn (.bits 18) →
         QEExpr QType.interp QType.interpFn t) :
    (qKsStep18 d m hEq eg ep k).interp =
      (k (.var (ksStep18 d m hEq eg.interp ep.interp).1)
         (.var (ksStep18 d m hEq eg.interp ep.interp).2)).interp := by
  dsimp only [qKsStep18, QEExpr.interp]
  simp only [QExpr.interp, QBinop.interp, qExpr_cast_interp]
  rfl

private theorem ksStep18_spec (g p : Nat → Bool) (hp0 : p 0 = false)
    (G P : BitVec 18) (d m : Nat) (hEq : d + m = 18)
    (hInv : ∀ j < 18, (G.getLsbD j, P.getLsbD j) = gpSpan g p j d) :
    let r := ksStep18 d m hEq G P
    ∀ j < 18, (r.1.getLsbD j, r.2.getLsbD j) = gpSpan g p j (d + d) := by
  intro r j hj
  have hcomb := gpSpan_combine g p hp0 d d j
  dsimp only at hcomb
  rw [← hcomb]
  have hcur := hInv j hj
  have hG : G.getLsbD j = (gpSpan g p j d).1 := congrArg Prod.fst hcur
  have hP : P.getLsbD j = (gpSpan g p j d).2 := congrArg Prod.snd hcur
  by_cases hlt : j < d
  · simp only [r, ksStep18, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_zero, hlt, ↓reduceIte, hG, hP]
  · have hjm : j - d < 18 := by omega
    have hjmlt : j - d < m := by omega
    have hlow := hInv (j - d) hjm
    have hGL : G.getLsbD (j - d) = (gpSpan g p (j - d) d).1 := congrArg Prod.fst hlow
    have hPL : P.getLsbD (j - d) = (gpSpan g p (j - d) d).2 := congrArg Prod.snd hlow
    simp only [r, ksStep18, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hlt, hjmlt, ↓reduceIte,
      decide_true, Bool.true_and, Nat.zero_add, hG, hP, hGL, hPL]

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
  rw [qKsStep18_interp, qKsStep18_interp, qKsStep18_interp, qKsStep18_interp]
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
  let r2 := ksStep18 1 17 rfl g1 p1
  let r3 := ksStep18 2 16 rfl r2.1 r2.2
  let r4 := ksStep18 4 14 rfl r3.1 r3.2
  let r5 := ksStep18 8 10 rfl r4.1 r4.2
  let g6Hi : BitVec 2 :=
    r5.1.extractLsb' 16 2 ||| (r5.2.extractLsb' 16 2 &&& r5.1.extractLsb' 0 2)
  let cOdd : BitVec 18 := (g6Hi ++ r5.1.extractLsb' 0 16).cast (by decide)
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
  have hS2 : ∀ j < 18, (r2.1.getLsbD j, r2.2.getLsbD j) = gpSpan g1f p1f j 2 :=
    ksStep18_spec g1f p1f hp1f0 g1 p1 1 17 rfl hS1
  have hS3 : ∀ j < 18, (r3.1.getLsbD j, r3.2.getLsbD j) = gpSpan g1f p1f j 4 :=
    ksStep18_spec g1f p1f hp1f0 r2.1 r2.2 2 16 rfl hS2
  have hS4 : ∀ j < 18, (r4.1.getLsbD j, r4.2.getLsbD j) = gpSpan g1f p1f j 8 :=
    ksStep18_spec g1f p1f hp1f0 r3.1 r3.2 4 14 rfl hS3
  have hS5 : ∀ j < 18, (r5.1.getLsbD j, r5.2.getLsbD j) = gpSpan g1f p1f j 16 :=
    ksStep18_spec g1f p1f hp1f0 r4.1 r4.2 8 10 rfl hS4
  have hOdd : ∀ j < 18, cOdd.getLsbD j = carryChain a b (cin.getLsbD 0) (2 * j + 1) := by
    intro j hj
    by_cases hj16 : j < 16
    · have h5 : r5.1.getLsbD j = (gpSpan g1f p1f j 16).1 := congrArg Prod.fst (hS5 j hj)
      have hcc : (gpSpan g1f p1f j 16).1 = carryChain a b (cin.getLsbD 0) (2 * j + 1) :=
        gpSpan_eq_carryChain_odd a b (cin.getLsbD 0) j 16 hj16
      simp only [cOdd, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        hj16, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add, h5]
      exact hcc
    · have hcomb := gpSpan_combine g1f p1f hp1f0 16 16 j
      have h5j1 : r5.1.getLsbD j = (gpSpan g1f p1f j 16).1 := congrArg Prod.fst (hS5 j hj)
      have h5j2 : r5.2.getLsbD j = (gpSpan g1f p1f j 16).2 := congrArg Prod.snd (hS5 j hj)
      have h5lo1 : r5.1.getLsbD (j - 16) = (gpSpan g1f p1f (j - 16) 16).1 :=
        congrArg Prod.fst (hS5 (j - 16) (by omega))
      have hcc : (gpSpan g1f p1f j 32).1 = carryChain a b (cin.getLsbD 0) (2 * j + 1) :=
        gpSpan_eq_carryChain_odd a b (cin.getLsbD 0) j 32 (by omega)
      have h16j : 16 + (j - 16) = j := by omega
      have hj2 : j - 16 < 2 := by omega
      simp only [cOdd, g6Hi, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        hj16, hj2, h16j, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
      rw [h5j1, h5j2, h5lo1]
      dsimp only at hcomb
      simp only [hj16, ↓reduceIte] at hcomb
      have h1 : ((gpSpan g1f p1f j 16).1 ||
          ((gpSpan g1f p1f j 16).2 && (gpSpan g1f p1f (j - 16) 16).1)) =
          (gpSpan g1f p1f j 32).1 := congrArg Prod.fst hcomb
      rw [h1]
      exact hcc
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

#assert_std3 qHcAdder36Cin_eq_spec
#assert_std3 qFunnelShr5Mux4_eq_spec
#assert_std3 qClz32Fast_eq_spec
#assert_std3 qCpop32Wallace_eq_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
