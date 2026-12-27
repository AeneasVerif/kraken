/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core2Driver

/-!
# Unified 3-Core Dataflow Model & `2×6`-Comb Correctness (`Ed25519_3Bio.DataflowMath`)

Connects the three per-core drivers (`Core0Driver`, `Core1Driver`, `Core2Driver`) into a single
deterministic 3-core execution model `ed3Run rs` for any 8-word scalar `rs`:
1. `ed3CombRun` / `ed3SgRun` / `ed3Run` / `ed3CoreTrace`: computes the exact shared intermediate
   words across Cores 0, 1, and 2, proving structural length invariants and exact agreement with
   `c0LoopRun`, `c1LoopRun`, and `c2LoopRun`.
2. `ed3Comb_correct`: proves that for EVERY 8-word scalar `rs` (`0 ≤ limbs32Val rs < 2^256`), the
   22-round `2×6`-comb output `(xFin, yFin, zFin)` represents a valid twisted-Edwards point `P`
   projectively equivalent to `Ed25519.edScalarmultBase (limbs32Val rs)` (in particular
   `limbs32Val zFin % p25519 ≠ 0`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointAdd_valid edPointDouble_valid edPointNeg_valid
   extPointEquiv_refl extPointEquiv_symm extPointEquiv_trans extPointEquiv_iff_aff
   edPointAdd_congr edPointNeg_congr aff_edPointDouble edZMul edZMul_valid)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edZMul_add_pub edZMul_neg_pub edZMul_double_pub)

@[expose] public section

/-! ## 1. Unified Lockstep 3-Core Comb & SafeGCD Model -/

/-- One lockstep `madd` step across Cores 0, 1, 2 given `(cmd, x, y, d, t2)`:
returns `(xNext, yNext, zNext, m0, m1, eOut, hOut, fOut, gOut)`. -/
noncomputable def ed3MaddStep (cmd : BitVec 32) (x y d t2 : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) :=
  let u0 := c0AddSubCtOut cmd.msb x y
  let u1 := c1AddSubCtOut cmd.msb y x
  let m0 := feMulWords u0 (c0TblWords cmd)
  let m1 := feMulWords u1 (c1TblWords cmd)
  let eOut := c0AddSubCtOut cmd.msb m0 m1
  let hOut := c1AddSubCtOut cmd.msb m1 m0
  let (zNext, fOut, gOut) := c2MaddLoStep d t2 cmd
  (feMulWords fOut eOut, feMulWords gOut hOut, zNext, m0, m1, eOut, hOut, fOut, gOut)

/-- One lockstep `.Lc{0,1,2}_loop` iteration at index `j` (`j = 20..0`) across all 3 cores.
Returns `(c0Inp, c1Inp, c2Inp, (x3, y3, z3))`. -/
noncomputable def ed3CombIterStep (b j : Nat) (x0 y0 z0 : List (BitVec 32)) :
    C0IterInputs × C1IterInputs × C2IterInputs ×
    (List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) :=
  let aA := feMulWords x0 x0
  let bB := feMulWords y0 y0
  let s0 := pfAdd8Words x0 y0
  let sC2 := feMulWords s0 s0
  let h' := pfAdd8 aA bB
  let g' := pfSub8 aA bB
  let e' := pfSub8 h' sC2
  let t1 := feMulWords e' h'
  let z2 := feMulWords z0 z0
  let f' := pfDblAdd8Words z2 g'
  let x1 := feMulWords e' f'
  let y1 := feMulWords g' h'
  let z1 := feMulWords f' g'
  let cmdHi := combCmdWord ⟨1, by decide⟩ b j
  let cmdLo := combCmdWord ⟨0, by decide⟩ b j
  let dH := feDbl8Words z1
  let cH := feMulWords t1 (c2TblWords cmdHi)
  let fH := if cmdHi.msb then pfAdd8Words dH cH else pfSub8Words dH cH
  let gH := if cmdHi.msb then pfSub8Words dH cH else pfAdd8Words dH cH
  let u0H := c0AddSubCtOut cmdHi.msb x1 y1
  let u1H := c1AddSubCtOut cmdHi.msb y1 x1
  let m0H := feMulWords u0H (c0TblWords cmdHi)
  let m1H := feMulWords u1H (c1TblWords cmdHi)
  let eH := c0AddSubCtOut cmdHi.msb m0H m1H
  let hH := c1AddSubCtOut cmdHi.msb m1H m0H
  let x2 := feMulWords eH fH
  let y2 := feMulWords gH hH
  let z2h := feMulWords (pfSub8Words dH cH) (pfAdd8Words dH cH)
  let t2 := feMulWords eH hH
  let dL := feDbl8Words z2h
  let (x3, y3, z3, m0L, m1L, _, _, fL, gL) := ed3MaddStep cmdLo x2 y2 dL t2
  let c0Inp : C0IterInputs := ⟨bB, sC2, f', cmdHi, cmdLo, y1, m1H, fH, y2, m1L, fL⟩
  let c1Inp : C1IterInputs := ⟨aA, h', f', x1, m0H, gH, x2, m0L, gL⟩
  let c2Inp : C2IterInputs := ⟨x0, y0, g', cmdHi, cmdLo, t1, z1, hH, eH⟩
  (c0Inp, c1Inp, c2Inp, (x3, y3, z3))

/-- Run `n` descending comb iterations (`j = n-1 .. 0`), producing lockstep input lists for all
3 cores and final `(xFin, yFin, zFin)`. -/
noncomputable def ed3CombRun (b : Nat) : Nat → List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) →
    List C0IterInputs × List C1IterInputs × List C2IterInputs ×
    (List (BitVec 32) × List (BitVec 32) × List (BitVec 32))
  | 0, x, y, z => ([], [], [], (x, y, z))
  | n + 1, x, y, z =>
    let (i0, i1, i2, (x', y', z')) := ed3CombIterStep b n x y z
    let (r0, r1, r2, fin) := ed3CombRun b n x' y' z'
    (i0 :: r0, i1 :: r1, i2 :: r2, fin)

/-- Lockstep 20-round SafeGCD simulation across C0 `(d, e)`, C1 `(f, g)`, C2 `(m, f0, g0)`.
Returns `(mats, nextFgs, dFin, fSign)`. -/
noncomputable def ed3SgRun : Nat → BitVec 32 → List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) → List (BitVec 32) →
    List SgMat4 × List (BitVec 32 × BitVec 32) × List (BitVec 32) × BitVec 32
  | 0, _, d, _, _, _ => ([], [], d, 0#32)
  | 1, m, d, e, f, g =>
    let (_, u, v, q, r) := divstepsN_bv32 2 m (f.getD 0 0#32) (g.getD 0 0#32)
    let d' := sgUpdateDeBv u v d e
    let fSign := (sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32
    ([(u, v, q, r)], [], d', fSign)
  | k + 2, m, d, e, f, g =>
    let f0 := f.getD 0 0#32
    let f1 := f.getD 1 0#32
    let g0 := g.getD 0 0#32
    let g1 := g.getD 1 0#32
    let (m', u, v, q, r) := divstepsN_bv32 3 m f0 g0
    let f0' := sgLimb0 u v f0 f1 g0 g1
    let g0' := sgLimb0 q r f0 f1 g0 g1
    let f' := sgUpdateFg u v f g
    let g' := sgUpdateFg q r f g
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    let (ms, nxs, dFin, fSign) := ed3SgRun (k + 1) m' d' e' f' g'
    ((u, v, q, r) :: ms, (f0', g0') :: nxs, dFin, fSign)

/-- Complete unified 3-core run data for an 8-word input scalar `rs`. -/
structure Ed3RunData where
  b       : Nat
  cmdHi21 : BitVec 32
  cmdLo21 : BitVec 32
  ymx21   : List (BitVec 32)
  ypx21   : List (BitVec 32)
  eInit   : List (BitVec 32)
  hInit   : List (BitVec 32)
  x2Init  : List (BitVec 32)
  y2Init  : List (BitVec 32)
  m0Lo21  : List (BitVec 32)
  m1Lo21  : List (BitVec 32)
  fLo21   : List (BitVec 32)
  gLo21   : List (BitVec 32)
  c0Iters : List C0IterInputs
  c1Iters : List C1IterInputs
  c2Iters : List C2IterInputs
  xFin    : List (BitVec 32)
  yFin    : List (BitVec 32)
  zFin    : List (BitVec 32)
  zf      : List (BitVec 32)
  sgMats  : List SgMat4
  sgNexts : List (BitVec 32 × BitVec 32)
  d20     : List (BitVec 32)
  fSign   : BitVec 32
  zInv    : List (BitVec 32)
  yOut    : List (BitVec 32)
  outWs   : List (BitVec 32)

/-- Compute the complete unified 3-core execution data for 8-word scalar `rs`. -/
noncomputable def ed3Run (rs : List (BitVec 32)) : Ed3RunData :=
  let b := combBits 264 (oddAdjustL (limbs32Val rs))
  let cmdHi21 := combCmdWord ⟨1, by decide⟩ b 21
  let cmdLo21 := combCmdWord ⟨0, by decide⟩ b 21
  let ymx21 := c0TblWords cmdHi21
  let ypx21 := c1TblWords cmdHi21
  let eInit := pfSub8 ypx21 ymx21
  let hInit := pfAdd8 ypx21 ymx21
  let x2Init := feDbl8Words eInit
  let y2Init := feDbl8Words hInit
  let t2Init := feMulWords eInit hInit
  let (x21, y21, z21, m0Lo21, m1Lo21, _, _, fLo21, gLo21) :=
    ed3MaddStep cmdLo21 x2Init y2Init c2InitDWords t2Init
  let (c0Iters, c1Iters, c2Iters, (xFin, yFin, zFin)) := ed3CombRun b 21 x21 y21 z21
  let zf := c2FoldZWords zFin
  let (sgMats, sgNexts, d20, fSign) :=
    ed3SgRun 20 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words c1Phase4FInitWords (zf ++ [0#32])
  let zInv := c0CnegWords fSign (feFreeze8 d20)
  let yOut := feMulWords yFin zInv
  let outWs := c0Phase5OutWords xFin d20 fSign yOut
  ⟨b, cmdHi21, cmdLo21, ymx21, ypx21, eInit, hInit, x2Init, y2Init, m0Lo21, m1Lo21,
   fLo21, gLo21, c0Iters, c1Iters, c2Iters, xFin, yFin, zFin, zf, sgMats, sgNexts, d20,
   fSign, zInv, yOut, outWs⟩

/-- Unified per-core IO trace for `c : Fin 3` from `ed3Run rs`. -/
noncomputable def ed3CoreTrace (rs : List (BitVec 32)) (c : Fin 3) : List (BitVec 32 × BioIoOp) :=
  let d := ed3Run rs
  match c.val with
  | 0 => c0FullTrace rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21 d.fLo21
      d.c0Iters c2ConstInv2Words d.sgMats d.fSign d.yOut
  | 1 => c1FullTrace rs d.ymx21 d.y2Init d.x2Init d.m0Lo21 d.gLo21 d.c1Iters d.zf d.sgMats d.zInv
  | _ => c2FullTrace d.cmdLo21 d.eInit d.hInit d.c2Iters d.sgNexts

end

/-! ## 2. Length & Lockstep Agreement Lemmas -/

private theorem ite_len8 (p : Bool) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) : (if p then a else b).length = 8 := by
  cases p <;> simp [ha, hb]

public theorem ed3MaddStep_lengths (cmd : BitVec 32) (x y d t2 : List (BitVec 32))
    (hcmd : isC2TblCmd cmd) (hx : x.length = 8) (hy : y.length = 8)
    (hd : d.length = 8) (ht : t2.length = 8) :
    let r := ed3MaddStep cmd x y d t2
    r.1.length = 8 ∧ r.2.1.length = 8 ∧ r.2.2.1.length = 8 ∧
    r.2.2.2.1.length = 8 ∧ r.2.2.2.2.1.length = 8 ∧ r.2.2.2.2.2.1.length = 8 ∧
    r.2.2.2.2.2.2.1.length = 8 ∧ r.2.2.2.2.2.2.2.1.length = 8 ∧
    r.2.2.2.2.2.2.2.2.length = 8 := by
  dsimp only [ed3MaddStep, c2MaddLoStep]
  have hu0 := c0AddSubCtOut_length cmd.msb x y hx hy
  have hu1 := c1AddSubCtOut_length cmd.msb y x hy hx
  have hm0 := (feMulWords_spec _ _ hu0 (c0TblWords_length cmd hcmd)).1
  have hm1 := (feMulWords_spec _ _ hu1 (c1TblWords_length cmd hcmd)).1
  have he := c0AddSubCtOut_length cmd.msb _ _ hm0 hm1
  have hh := c1AddSubCtOut_length cmd.msb _ _ hm1 hm0
  have hc := (feMulWords_spec t2 _ ht (c2TblWords_length cmd hcmd)).1
  have hsub := (pfSub8Words_spec d _ hd hc).1
  have hadd := (pfAdd8Words_spec d _ hd hc).1
  have hz := (feMulWords_spec _ _ hsub hadd).1
  have hf := ite_len8 cmd.msb _ _ hadd hsub
  have hg := ite_len8 cmd.msb _ _ hsub hadd
  exact ⟨(feMulWords_spec _ _ hf he).1, (feMulWords_spec _ _ hg hh).1, hz,
    hm0, hm1, he, hh, hf, hg⟩

private theorem ed3CombIterStep_valid (b j : Nat) (x0 y0 z0 : List (BitVec 32))
    (hx : x0.length = 8) (hy : y0.length = 8) (hz : z0.length = 8) :
    let r := ed3CombIterStep b j x0 y0 z0
    r.1.Valid ∧ r.2.1.Valid ∧ r.2.2.1.Valid ∧
    r.2.2.2.1.length = 8 ∧ r.2.2.2.2.1.length = 8 ∧ r.2.2.2.2.2.length = 8 ∧
    c0IterNextX x0 r.1 = r.2.2.2.1 ∧
    c1IterNextY b j y0 r.2.1 = r.2.2.2.2.1 ∧
    (c2IterStep z0 r.2.2.1).zNext = r.2.2.2.2.2 := by
  dsimp only [ed3CombIterStep, c0IterNextX, c1IterNextY, c2IterStep, ed3MaddStep,
    c0MaddCoreOut, c1MaddCoreOut, c2MaddLoStep]
  have ha := (feMulWords_spec x0 x0 hx hx).1
  have hb := (feMulWords_spec y0 y0 hy hy).1
  have hs0 := (pfAdd8Words_spec x0 y0 hx hy).1
  generalize feMulWords x0 x0 = aA at ha ⊢
  generalize feMulWords y0 y0 = bB at hb ⊢
  generalize pfAdd8Words x0 y0 = s0 at hs0 ⊢
  have hs := (feMulWords_spec s0 s0 hs0 hs0).1
  have hh' := (pfAdd8_mod ha hb).1
  have hg' := (pfSub8_mod ha hb).1
  generalize feMulWords s0 s0 = sC2 at hs ⊢
  generalize pfAdd8 aA bB = h' at hh' ⊢
  generalize pfSub8 aA bB = g' at hg' ⊢
  have he' := (pfSub8_mod hh' hs).1
  generalize pfSub8 h' sC2 = e' at he' ⊢
  have ht1 := (feMulWords_spec e' h' he' hh').1
  have hz2 := (feMulWords_spec z0 z0 hz hz).1
  generalize feMulWords e' h' = t1 at ht1 ⊢
  generalize feMulWords z0 z0 = z2 at hz2 ⊢
  have hf' := (pfDblAdd8Words_spec z2 g' hz2 hg').1
  generalize pfDblAdd8Words z2 g' = f' at hf' ⊢
  have hx1 := (feMulWords_spec e' f' he' hf').1
  have hy1 := (feMulWords_spec g' h' hg' hh').1
  have hz1 := (feMulWords_spec f' g' hf' hg').1
  generalize feMulWords e' f' = x1 at hx1 ⊢
  generalize feMulWords g' h' = y1 at hy1 ⊢
  generalize feMulWords f' g' = z1 at hz1 ⊢
  have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b j
  have hcl := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b j
  generalize combCmdWord ⟨1, by decide⟩ b j = cmdHi at hch ⊢
  generalize combCmdWord ⟨0, by decide⟩ b j = cmdLo at hcl ⊢
  have hdh := (feDbl8Words_spec z1 hz1).1
  have hchW := (feMulWords_spec t1 (c2TblWords cmdHi) ht1 (c2TblWords_length cmdHi hch)).1
  generalize feDbl8Words z1 = dH at hdh ⊢
  generalize feMulWords t1 (c2TblWords cmdHi) = cH at hchW ⊢
  have hfh := ite_len8 cmdHi.msb _ _ (pfAdd8Words_spec dH cH hdh hchW).1
    (pfSub8Words_spec dH cH hdh hchW).1
  have hgh := ite_len8 cmdHi.msb _ _ (pfSub8Words_spec dH cH hdh hchW).1
    (pfAdd8Words_spec dH cH hdh hchW).1
  have hu0h := c0AddSubCtOut_length cmdHi.msb x1 y1 hx1 hy1
  have hu1h := c1AddSubCtOut_length cmdHi.msb y1 x1 hy1 hx1
  have hm0h := (feMulWords_spec _ _ hu0h (c0TblWords_length cmdHi hch)).1
  have hm1h := (feMulWords_spec _ _ hu1h (c1TblWords_length cmdHi hch)).1
  have heh := c0AddSubCtOut_length cmdHi.msb _ _ hm0h hm1h
  have hhh := c1AddSubCtOut_length cmdHi.msb _ _ hm1h hm0h
  generalize (if cmdHi.msb then pfAdd8Words dH cH else pfSub8Words dH cH) = fH at hfh ⊢
  generalize (if cmdHi.msb then pfSub8Words dH cH else pfAdd8Words dH cH) = gH at hgh ⊢
  generalize c0AddSubCtOut cmdHi.msb (feMulWords (c0AddSubCtOut cmdHi.msb x1 y1) (c0TblWords cmdHi))
    (feMulWords (c1AddSubCtOut cmdHi.msb y1 x1) (c1TblWords cmdHi)) = eH at heh ⊢
  generalize c1AddSubCtOut cmdHi.msb (feMulWords (c1AddSubCtOut cmdHi.msb y1 x1) (c1TblWords cmdHi))
    (feMulWords (c0AddSubCtOut cmdHi.msb x1 y1) (c0TblWords cmdHi)) = hH at hhh ⊢
  have hx2 := (feMulWords_spec eH fH heh hfh).1
  have hy2 := (feMulWords_spec gH hH hgh hhh).1
  have hz2h := (feMulWords_spec _ _ (pfSub8Words_spec dH cH hdh hchW).1
    (pfAdd8Words_spec dH cH hdh hchW).1).1
  have ht2 := (feMulWords_spec eH hH heh hhh).1
  generalize feMulWords eH fH = x2 at hx2 ⊢
  generalize feMulWords gH hH = y2 at hy2 ⊢
  generalize feMulWords eH hH = t2 at ht2 ⊢
  have hdl := (feDbl8Words_spec _ hz2h).1
  generalize feDbl8Words (feMulWords (pfSub8Words dH cH) (pfAdd8Words dH cH)) = dL at hdl ⊢
  have hu0l := c0AddSubCtOut_length cmdLo.msb x2 y2 hx2 hy2
  have hu1l := c1AddSubCtOut_length cmdLo.msb y2 x2 hy2 hx2
  have hm0l := (feMulWords_spec _ _ hu0l (c0TblWords_length cmdLo hcl)).1
  have hm1l := (feMulWords_spec _ _ hu1l (c1TblWords_length cmdLo hcl)).1
  have hel := c0AddSubCtOut_length cmdLo.msb _ _ hm0l hm1l
  have hhl := c1AddSubCtOut_length cmdLo.msb _ _ hm1l hm0l
  have hclW := (feMulWords_spec t2 (c2TblWords cmdLo) ht2 (c2TblWords_length cmdLo hcl)).1
  have hfl := ite_len8 cmdLo.msb _ _ (pfAdd8Words_spec dL _ hdl hclW).1
    (pfSub8Words_spec dL _ hdl hclW).1
  have hgl := ite_len8 cmdLo.msb _ _ (pfSub8Words_spec dL _ hdl hclW).1
    (pfAdd8Words_spec dL _ hdl hclW).1
  have hzl := (feMulWords_spec _ _ (pfSub8Words_spec dL _ hdl hclW).1
    (pfAdd8Words_spec dL _ hdl hclW).1).1
  exact ⟨⟨hb, hs, hf', hch, hcl, hy1, hm1h, hfh, hy2, hm1l, hfl⟩,
    ⟨ha, hh', hf', hx1, hm0h, hgh, hx2, hm0l, hgl⟩,
    ⟨hx, hy, hg', hch, hcl, ht1, hz1, hhh, heh⟩,
    (feMulWords_spec _ _ hfl hel).1, (feMulWords_spec _ _ hgl hhl).1, hzl, rfl, rfl, rfl⟩

public section

theorem ed3CombRun_valid (b n : Nat) (x0 y0 z0 : List (BitVec 32))
    (hx : x0.length = 8) (hy : y0.length = 8) (hz : z0.length = 8) :
    let r := ed3CombRun b n x0 y0 z0
    r.1.length = n ∧ r.2.1.length = n ∧ r.2.2.1.length = n ∧
    (∀ i ∈ r.1, i.Valid) ∧ (∀ i ∈ r.2.1, i.Valid) ∧ (∀ i ∈ r.2.2.1, i.Valid) ∧
    r.2.2.2.1.length = 8 ∧ r.2.2.2.2.1.length = 8 ∧ r.2.2.2.2.2.length = 8 ∧
    (c0LoopRun x0 r.1).2 = r.2.2.2.1 ∧
    (c1LoopRun b y0 r.2.1).2 = r.2.2.2.2.1 ∧
    (c2LoopRun z0 r.2.2.1).2 = r.2.2.2.2.2 := by
  induction n generalizing x0 y0 z0 with
  | zero =>
    exact ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), hx, hy, hz, rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only [ed3CombRun]
    have hStep := ed3CombIterStep_valid b k x0 y0 z0 hx hy hz
    rcases hs : ed3CombIterStep b k x0 y0 z0 with ⟨i0, i1, i2, x', y', z'⟩
    rw [hs] at hStep
    obtain ⟨hv0, hv1, hv2, hx', hy', hz', hnx0, hnx1, hnx2⟩ := hStep
    have hRec := ih x' y' z' hx' hy' hz'
    rcases hr : ed3CombRun b k x' y' z' with ⟨r0, r1, r2, xf, yf, zf⟩
    rw [hr] at hRec
    obtain ⟨hl0, hl1, hl2, ha0, ha1, ha2, hxf, hyf, hzf, hc0, hc1, hc2⟩ := hRec
    refine ⟨by simp [hl0], by simp [hl1], by simp [hl2], ?_, ?_, ?_,
      hxf, hyf, hzf, ?_, ?_, ?_⟩
    · intro a ha; cases List.mem_cons.mp ha with | inl h => exact h ▸ hv0 | inr h => exact ha0 a h
    · intro a ha; cases List.mem_cons.mp ha with | inl h => exact h ▸ hv1 | inr h => exact ha1 a h
    · intro a ha; cases List.mem_cons.mp ha with | inl h => exact h ▸ hv2 | inr h => exact ha2 a h
    · simp only [c0LoopRun, hnx0, hc0]
    · simp only [c1LoopRun, hl1, hnx1, hc1]
    · simp only [c2LoopRun, hnx2, hc2]

theorem ed3SgRun_lengths (n : Nat) (hn : 1 ≤ n) (m : BitVec 32)
    (d e f g : List (BitVec 32)) :
    let r := ed3SgRun n m d e f g
    r.1.length = n ∧ r.2.1.length = n - 1 ∧
    (c0SgLoopRun d e r.1).2 = r.2.2.1 ∧
    (c1SgLoopRun f g r.1).2.1 = r.2.2.2 ∧
    (c1SgLoopRun f g r.1).2.2 = r.2.1 := by
  induction n generalizing m d e f g with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [ed3SgRun]
      rcases hDv : divstepsN_bv32 2 m (f.getD 0 0#32) (g.getD 0 0#32) with ⟨m', u, v, q, r⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k' =>
      dsimp only [ed3SgRun]
      rcases hDv : divstepsN_bv32 3 m (f.getD 0 0#32) (g.getD 0 0#32) with ⟨m', u, v, q, r⟩
      have hRec := ih (by omega) m' (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
        (sgUpdateFg u v f g) (sgUpdateFg q r f g)
      rcases hr : ed3SgRun (k' + 1) m' (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
          (sgUpdateFg u v f g) (sgUpdateFg q r f g) with ⟨ms, nxs, dFin, fSign⟩
      rw [hr] at hRec
      obtain ⟨hml, hnl, hc0, hc1s, hc1n⟩ := hRec
      have hmsNe : ms ≠ [] := fun h => by rw [h] at hml; simp at hml
      cases ms with
      | nil => exact absurd rfl hmsNe
      | cons mHead mTail =>
        exact ⟨by simp [hml], by simp [hnl],
          by simpa only [c0SgLoopRun] using hc0,
          by simpa only [c1SgLoopRun] using hc1s,
          by simpa only [c1SgLoopRun] using congrArg (List.cons _) hc1n⟩

end

/-! ## 3. Modular Field & Projective Scaling Helpers -/

private abbrev ModP (a b : Int) : Prop := a % (p25519 : Int) = b % (p25519 : Int)

private theorem modP_of_natMod {a b : Nat} (h : a % p25519 = b % p25519) :
    ModP (a : Int) (b : Int) := by
  unfold ModP
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private theorem natMod_of_modP {a b : Nat} (h : ModP (a : Int) (b : Int)) :
    a % p25519 = b % p25519 := by
  unfold ModP at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem modP_add {a₁ b₁ a₂ b₂ : Int} (h1 : ModP a₁ b₁) (h2 : ModP a₂ b₂) :
    ModP (a₁ + a₂) (b₁ + b₂) := by
  unfold ModP at h1 h2 ⊢; rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modP_sub {a₁ b₁ a₂ b₂ : Int} (h1 : ModP a₁ b₁) (h2 : ModP a₂ b₂) :
    ModP (a₁ - a₂) (b₁ - b₂) := by
  unfold ModP at h1 h2 ⊢; rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modP_mul {a₁ b₁ a₂ b₂ : Int} (h1 : ModP a₁ b₁) (h2 : ModP a₂ b₂) :
    ModP (a₁ * a₂) (b₁ * b₂) := by
  unfold ModP at h1 h2 ⊢; rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem modP_feAdd (a b : Nat) : ModP (feAdd a b : Int) ((a : Int) + (b : Int)) := by
  unfold feAdd ModP; rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod, Int.natCast_add]

private theorem modP_feSub (a b : Nat) : ModP (feSub a b : Int) ((a : Int) - (b : Int)) := by
  unfold feSub ModP
  have hb : b % p25519 < p25519 := Nat.mod_lt _ (by decide)
  have hN : ((a + p25519 - b % p25519 : Nat) : Int) =
      ((a : Int) - (b % p25519 : Int)) + (p25519 : Int) := by omega
  rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod, hN, Int.add_emod_right,
    Int.sub_emod (a : Int), Int.emod_emod, ← Int.sub_emod]

private theorem bv32_msb_eq_slt_zero (x : BitVec 32) : x.msb = x.slt 0#32 := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.msb_eq_decide]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have hlt := x.isLt
    have h2 : ¬ (2 * x.toNat < 2 ^ 32) := by omega
    simp [h, h2]; omega
  · have h2 : 2 * x.toNat < 2 ^ 32 := by omega
    simp [h, h2]

private theorem tblWords_eq_rodata (h : Fin 2) (b j : Nat) :
    let (neg, idx) := combDecodeCmd 6 (combExtractBits 6 22 b h.val j)
    let cmd := combCmdWord h b j
    ∃ hidx : idx < 32,
      cmd.msb = neg ∧
      limbs32Val (c0TblWords cmd) = rodataYmx h ⟨idx, hidx⟩ ∧
      limbs32Val (c1TblWords cmd) = rodataYpx h ⟨idx, hidx⟩ ∧
      limbs32Val (c2TblWords cmd) = rodata2Dxy h ⟨idx, hidx⟩ := by
  have hoff := combCmdWord_off h b j
  have hneg := combCmdWord_neg h b j
  dsimp only at hoff hneg ⊢
  rcases hdec : combDecodeCmd 6 (combExtractBits 6 22 b h.val j) with ⟨neg, idx⟩
  rw [hdec] at hoff hneg
  dsimp only at hoff hneg
  refine ⟨hoff.2, (bv32_msb_eq_slt_zero _).trans hneg, ?_, ?_, ?_⟩
  · unfold c0TblWords rodataYmx
    rw [show (combCmdWord h b j &&& 0x7ff#32).toNat / 4 = 8 * (32 * h.val + idx) by omega]
  · unfold c1TblWords rodataYpx
    rw [show (combCmdWord h b j &&& 0x7ff#32).toNat / 4 = 8 * (32 * h.val + idx) by omega]
  · unfold c2TblWords rodata2Dxy
    rw [show (combCmdWord h b j &&& 0x7ff#32).toNat / 4 = 8 * (32 * h.val + idx) by omega]

private theorem natMod_feSub_of_intMod {a b c : Nat}
    (h : ModP (c : Int) ((a : Int) - (b : Int))) :
    c % p25519 = feSub a b := by
  have h1 := natMod_of_modP (h.trans (modP_feSub a b).symm)
  have hlt : feSub a b < p25519 := Nat.mod_lt _ (by decide)
  rwa [Nat.mod_eq_of_lt hlt] at h1

private theorem feAdd_congr_mod {a₁ a₂ b₁ b₂ : Nat}
    (ha : a₁ % p25519 = a₂ % p25519) (hb : b₁ % p25519 = b₂ % p25519) :
    feAdd a₁ b₁ = feAdd a₂ b₂ := by
  unfold feAdd; rw [Nat.add_mod a₁, ha, hb, ← Nat.add_mod]

private theorem feSub_congr_mod {a₁ a₂ b₁ b₂ : Nat}
    (ha : a₁ % p25519 = a₂ % p25519) (hb : b₁ % p25519 = b₂ % p25519) :
    feSub a₁ b₁ = feSub a₂ b₂ := by
  have hlt : feSub a₁ b₁ < p25519 := Nat.mod_lt _ (by decide)
  rw [← Nat.mod_eq_of_lt hlt]
  exact natMod_feSub_of_intMod
    ((modP_feSub a₁ b₁).trans (modP_sub (modP_of_natMod ha) (modP_of_natMod hb)))

private theorem feMul_congr_mod {a₁ a₂ b₁ b₂ : Nat}
    (ha : a₁ % p25519 = a₂ % p25519) (hb : b₁ % p25519 = b₂ % p25519) :
    feMul a₁ b₁ = feMul a₂ b₂ := by
  unfold feMul; rw [Nat.mul_mod a₁, ha, hb, ← Nat.mul_mod]

private theorem edPointDouble_congr' {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    (h : P.Equiv Q) : (edPointDouble P).Equiv (edPointDouble Q) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointDouble_valid hQ),
    aff_edPointDouble hP, aff_edPointDouble hQ, (extPointEquiv_iff_aff hP hQ).mp h]

private theorem pfAdd8_mod_feAdd {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    limbs32Val (pfAdd8 a b) % p25519 = feAdd (limbs32Val a) (limbs32Val b) :=
  (pfAdd8_mod ha hb).2

private theorem pfSub8_mod_feSub {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    limbs32Val (pfSub8 a b) % p25519 = feSub (limbs32Val a) (limbs32Val b) :=
  natMod_feSub_of_intMod (pfSub8_mod ha hb).2

private theorem pfAdd8Words_mod_feAdd {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    limbs32Val (pfAdd8Words a b) % p25519 = feAdd (limbs32Val a) (limbs32Val b) :=
  (pfAdd8Words_spec a b ha hb).2

private theorem pfSub8Words_mod_feSub {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    limbs32Val (pfSub8Words a b) % p25519 = feSub (limbs32Val a) (limbs32Val b) := by
  have h := modP_of_natMod (pfSub8Words_spec a b ha hb).2
  have hsub := modP_sub h (rfl : ModP (limbs32Val b : Int) _)
  rw [Int.natCast_add, show (limbs32Val (pfSub8Words a b) : Int) + limbs32Val b - limbs32Val b =
    limbs32Val (pfSub8Words a b) by omega] at hsub
  exact natMod_feSub_of_intMod hsub

private theorem feDbl8Words_mod_feAdd {a : List (BitVec 32)} (ha : a.length = 8) :
    limbs32Val (feDbl8Words a) % p25519 = feAdd (limbs32Val a) (limbs32Val a) := by
  have h := (feDbl8Words_spec a ha).2
  unfold feAdd
  rwa [show 2 * limbs32Val a = limbs32Val a + limbs32Val a by omega] at h

private theorem pfDblAdd8Words_mod_feAdd {z g : List (BitVec 32)}
    (hz : z.length = 8) (hg : g.length = 8) :
    limbs32Val (pfDblAdd8Words z g) % p25519 =
      feAdd (limbs32Val g) (feAdd (limbs32Val z) (limbs32Val z)) := by
  have h := (pfDblAdd8Words_spec z g hz hg).2
  unfold feAdd
  rw [Nat.add_mod (limbs32Val g), Nat.mod_mod, ← Nat.add_mod,
    show limbs32Val g + (limbs32Val z + limbs32Val z) = 2 * limbs32Val z + limbs32Val g by omega]
  exact h

private theorem feMulWords_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    limbs32Val (feMulWords a b) % p25519 = feMul (limbs32Val a) (limbs32Val b) :=
  (feMulWords_spec a b ha hb).2.2.2

/-- Scaling a valid `ExtPoint` by any nonzero `λ mod p25519` yields a valid equivalent point. -/
private theorem extPoint_scale_valid_equiv {Q : ExtPoint} (hQ : Q.Valid) {lam : Nat}
    (hLamNz : lam % p25519 ≠ 0) :
    let P : ExtPoint := ⟨feMul lam Q.X, feMul lam Q.Y, feMul lam Q.Z, feMul lam Q.T⟩
    P.Valid ∧ P.Equiv Q := by
  have hInvL := Boot0.feMul_feInv hLamNz
  have hQZ : Q.Z % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQ.1.2.2.1]; exact hQ.2
  have hPZnz : feMul lam Q.Z ≠ 0 := by
    intro h0
    have h1 : (feInv lam * (lam * Q.Z)) % p25519 = 0 := by
      rw [Nat.mul_mod, show (lam * Q.Z) % p25519 = 0 from h0, Nat.mul_zero, Nat.zero_mod]
    rw [← Nat.mul_assoc, Nat.mul_comm (feInv lam) lam, Nat.mul_mod, hInvL,
      Nat.one_mul, Nat.mod_mod] at h1
    exact hQZ h1
  have hXEq : (feMul lam Q.X * Q.Z) % p25519 = (Q.X * feMul lam Q.Z) % p25519 := by
    unfold feMul; rw [Nat.mod_mul_mod, Nat.mul_mod Q.X, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; grind
  have hYEq : (feMul lam Q.Y * Q.Z) % p25519 = (Q.Y * feMul lam Q.Z) % p25519 := by
    unfold feMul; rw [Nat.mod_mul_mod, Nat.mul_mod Q.Y, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; grind
  have hTvalid : (feMul lam Q.X * feMul lam Q.Y) % p25519 =
      (feMul lam Q.Z * feMul lam Q.T) % p25519 := by
    have hQT := hQ.1.2.2.2.2.2
    unfold feMul
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod ((lam * Q.Z) % p25519), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [show lam * Q.X * (lam * Q.Y) = (lam * lam) * (Q.X * Q.Y) by grind,
      show lam * Q.Z * (lam * Q.T) = (lam * lam) * (Q.Z * Q.T) by grind,
      Nat.mul_mod (lam * lam), hQT, ← Nat.mul_mod]
  have hCurve : (feMul lam Q.Y * feMul lam Q.Y) % p25519 =
      (feMul lam Q.X * feMul lam Q.X + feMul lam Q.Z * feMul lam Q.Z +
        edD * (feMul lam Q.T * feMul lam Q.T)) % p25519 := by
    have hMul : ∀ a : Nat, ModP (feMul lam a : Int) ((lam : Int) * a) := fun a => by
      unfold feMul ModP; rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod, Int.natCast_mul]
    have hSq : ∀ a : Nat, ModP ((feMul lam a * feMul lam a : Nat) : Int)
        (((lam : Int) * lam) * ((a : Int) * a)) := fun a => by
      have h1 := modP_mul (hMul a) (hMul a)
      have h2 : ((lam : Int) * a) * ((lam : Int) * a) = ((lam : Int) * lam) * ((a : Int) * a) := by
        grind
      rw [h2] at h1; simpa [Int.natCast_mul] using h1
    have hQc := modP_of_natMod hQ.1.2.2.2.2.1
    have hScale := modP_mul (rfl : ModP ((lam : Int) * lam) _) hQc
    have hR : ModP (((feMul lam Q.X * feMul lam Q.X + feMul lam Q.Z * feMul lam Q.Z +
        edD * (feMul lam Q.T * feMul lam Q.T) : Nat) : Int))
        (((lam : Int) * lam) * ((Q.X * Q.X + Q.Z * Q.Z + edD * (Q.T * Q.T) : Nat) : Int)) := by
      have h1 := modP_add (modP_add (hSq Q.X) (hSq Q.Z))
        (modP_mul (rfl : ModP (edD : Int) _) (hSq Q.T))
      have h2 : ((lam : Int) * lam) * (Q.X * Q.X) + ((lam : Int) * lam) * (Q.Z * Q.Z) +
          (edD : Int) * (((lam : Int) * lam) * (Q.T * Q.T)) =
          ((lam : Int) * lam) * ((Q.X * Q.X + Q.Z * Q.Z + edD * (Q.T * Q.T) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]; grind
      rw [h2] at h1; simpa [Int.natCast_add, Int.natCast_mul] using h1
    exact natMod_of_modP ((hSq Q.Y).trans (by simpa [Int.natCast_mul] using hScale.trans hR.symm))
  exact ⟨⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), hCurve, hTvalid⟩, hPZnz⟩, hXEq, hYEq⟩

/-! ## 4. `2×6`-Comb Algebraic Correctness (`ed3Comb_correct`) -/

/-- `ed3MaddStep` adds `[combDigit 6 22 b h j]B` to `P`! -/
private theorem ed3MaddStep_correct (h : Fin 2) (b j : Nat) (acc : Int)
    (x y z d t2 : List (BitVec 32))
    (hx : x.length = 8) (hy : y.length = 8) (_hz : z.length = 8)
    (hd : d.length = 8) (ht : t2.length = 8)
    (hD : limbs32Val d % p25519 = feAdd (limbs32Val z) (limbs32Val z))
    (hP : let P : ExtPoint := ⟨limbs32Val x % p25519, limbs32Val y % p25519,
            limbs32Val z % p25519, limbs32Val t2 % p25519⟩
          P.Valid ∧ P.Equiv (edZMul acc edPointBase)) :
    let r := ed3MaddStep (combCmdWord h b j) x y d t2
    let R : ExtPoint := ⟨limbs32Val r.1 % p25519, limbs32Val r.2.1 % p25519,
      limbs32Val r.2.2.1 % p25519, limbs32Val (feMulWords r.2.2.2.2.2.1 r.2.2.2.2.2.2.1) % p25519⟩
    R.Valid ∧ R.Equiv (edZMul (acc + combDigit 6 22 b h.val j) edPointBase) := by
  have htbl := tblWords_eq_rodata h b j
  rcases hdec : combDecodeCmd 6 (combExtractBits 6 22 b h.val j) with ⟨neg, idx⟩
  rw [hdec] at htbl
  dsimp only at htbl
  obtain ⟨hidx, hmsb, hymx, hypx, hdxy⟩ := htbl
  let Q := edComb6Point h ⟨idx, hidx⟩
  have hQcert := ed25519_3core_comb_rodata_cert h ⟨idx, hidx⟩
  have hQeq := edComb6Point_valid_equiv h ⟨idx, hidx⟩
  dsimp only [ed3MaddStep, c2MaddLoStep]
  have hcmd := combCmdWord_isC2TblCmd h b j
  generalize combCmdWord h b j = cmd at hmsb hymx hypx hdxy hcmd ⊢
  have hu0L := c0AddSubCtOut_length cmd.msb x y hx hy
  have hu1L := c1AddSubCtOut_length cmd.msb y x hy hx
  have hm0L := (feMulWords_spec _ _ hu0L (c0TblWords_length cmd hcmd)).1
  have hm1L := (feMulWords_spec _ _ hu1L (c1TblWords_length cmd hcmd)).1
  have heL := c0AddSubCtOut_length cmd.msb _ _ hm0L hm1L
  have hhL := c1AddSubCtOut_length cmd.msb _ _ hm1L hm0L
  have hcL := (feMulWords_spec t2 _ ht (c2TblWords_length cmd hcmd)).1
  have hfL := ite_len8 cmd.msb _ _ (pfAdd8Words_spec _ _ hd hcL).1 (pfSub8Words_spec _ _ hd hcL).1
  have hgL := ite_len8 cmd.msb _ _ (pfSub8Words_spec _ _ hd hcL).1 (pfAdd8Words_spec _ _ hd hcL).1
  have hU0 : limbs32Val (c0AddSubCtOut cmd.msb x y) % p25519 =
      if neg then feAdd (limbs32Val y % p25519) (limbs32Val x % p25519)
      else feSub (limbs32Val y % p25519) (limbs32Val x % p25519) := by
    rw [hmsb]; cases neg with
    | true =>
      dsimp only [c0AddSubCtOut]; simp only [↓reduceIte]; rw [pfAdd8_mod_feAdd hx hy]
      unfold feAdd; rw [Nat.add_comm (limbs32Val x), Nat.add_mod (limbs32Val y)]
    | false =>
      dsimp only [c0AddSubCtOut]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pfSub8_mod_feSub hy hx]
      exact feSub_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
  have hU1 : limbs32Val (c1AddSubCtOut cmd.msb y x) % p25519 =
      if neg then feSub (limbs32Val x % p25519) (limbs32Val y % p25519)
      else feAdd (limbs32Val y % p25519) (limbs32Val x % p25519) := by
    rw [hmsb]; cases neg with
    | true =>
      dsimp only [c1AddSubCtOut]; simp only [↓reduceIte]; rw [pfSub8_mod_feSub hx hy]
      exact feSub_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
    | false =>
      dsimp only [c1AddSubCtOut]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pfAdd8_mod_feAdd hy hx]
      exact feAdd_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
  have hM0 : limbs32Val (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)) % p25519 =
      feMul (limbs32Val (c0AddSubCtOut cmd.msb x y)) (rodataYmx h ⟨idx, hidx⟩) := by
    rw [feMulWords_mod hu0L (c0TblWords_length cmd hcmd), hymx]
  have hM1 : limbs32Val (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)) % p25519 =
      feMul (limbs32Val (c1AddSubCtOut cmd.msb y x)) (rodataYpx h ⟨idx, hidx⟩) := by
    rw [feMulWords_mod hu1L (c1TblWords_length cmd hcmd), hypx]
  have hE : limbs32Val (c0AddSubCtOut cmd.msb
      (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))
      (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd))) % p25519 =
      if neg then feAdd (limbs32Val (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)))
        (limbs32Val (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))
      else feSub (limbs32Val (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))
        (limbs32Val (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))) := by
    rw [hmsb] at hm0L hm1L ⊢; cases neg with
    | true =>
      dsimp only [c0AddSubCtOut]; simp only [↓reduceIte]; exact pfAdd8_mod_feAdd hm0L hm1L
    | false =>
      dsimp only [c0AddSubCtOut]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact pfSub8_mod_feSub hm1L hm0L
  have hH : limbs32Val (c1AddSubCtOut cmd.msb
      (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd))
      (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))) % p25519 =
      if neg then feSub (limbs32Val (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)))
        (limbs32Val (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))
      else feAdd (limbs32Val (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))
        (limbs32Val (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))) := by
    rw [hmsb] at hm0L hm1L ⊢; cases neg with
    | true =>
      dsimp only [c1AddSubCtOut]; simp only [↓reduceIte]; exact pfSub8_mod_feSub hm0L hm1L
    | false =>
      dsimp only [c1AddSubCtOut]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact pfAdd8_mod_feAdd hm1L hm0L
  have hC : limbs32Val (feMulWords t2 (c2TblWords cmd)) % p25519 =
      feMul (limbs32Val t2 % p25519) (rodata2Dxy h ⟨idx, hidx⟩) := by
    rw [feMulWords_mod ht (c2TblWords_length cmd hcmd), hdxy]
    exact feMul_congr_mod (Nat.mod_mod ..).symm rfl
  have hDm : limbs32Val d % p25519 = feAdd (limbs32Val z % p25519) (limbs32Val z % p25519) :=
    hD.trans (feAdd_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm)
  have hFe : limbs32Val (if cmd.msb then pfAdd8Words d (feMulWords t2 (c2TblWords cmd))
      else pfSub8Words d (feMulWords t2 (c2TblWords cmd))) % p25519 =
      if neg then feAdd (limbs32Val d) (limbs32Val (feMulWords t2 (c2TblWords cmd)))
      else feSub (limbs32Val d) (limbs32Val (feMulWords t2 (c2TblWords cmd))) := by
    rw [hmsb]; cases neg with
    | true => simp only [↓reduceIte]; exact pfAdd8Words_mod_feAdd hd hcL
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact pfSub8Words_mod_feSub hd hcL
  have hGe : limbs32Val (if cmd.msb then pfSub8Words d (feMulWords t2 (c2TblWords cmd))
      else pfAdd8Words d (feMulWords t2 (c2TblWords cmd))) % p25519 =
      if neg then feSub (limbs32Val d) (limbs32Val (feMulWords t2 (c2TblWords cmd)))
      else feAdd (limbs32Val d) (limbs32Val (feMulWords t2 (c2TblWords cmd))) := by
    rw [hmsb]; cases neg with
    | true => simp only [↓reduceIte]; exact pfSub8Words_mod_feSub hd hcL
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact pfAdd8Words_mod_feAdd hd hcL
  have hZmul : limbs32Val (feMulWords (pfSub8Words d (feMulWords t2 (c2TblWords cmd)))
      (pfAdd8Words d (feMulWords t2 (c2TblWords cmd)))) % p25519 =
      feMul (limbs32Val (if cmd.msb then pfAdd8Words d (feMulWords t2 (c2TblWords cmd))
        else pfSub8Words d (feMulWords t2 (c2TblWords cmd))))
        (limbs32Val (if cmd.msb then pfSub8Words d (feMulWords t2 (c2TblWords cmd))
        else pfAdd8Words d (feMulWords t2 (c2TblWords cmd)))) := by
    rw [feMulWords_mod (pfSub8Words_spec _ _ hd hcL).1 (pfAdd8Words_spec _ _ hd hcL).1]
    cases cmd.msb with
    | false => rfl
    | true => simp only [↓reduceIte]; unfold feMul; rw [Nat.mul_comm]
  have hTmul : limbs32Val (feMulWords
      (c0AddSubCtOut cmd.msb (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))
        (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))
      (c1AddSubCtOut cmd.msb (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd))
        (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)))) % p25519 =
      feMul (limbs32Val (c1AddSubCtOut cmd.msb
        (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd))
        (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))))
        (limbs32Val (c0AddSubCtOut cmd.msb
          (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd))
          (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)))) := by
    rw [feMulWords_mod heL hhL]; unfold feMul; rw [Nat.mul_comm]
  have hMadd := ed3Madd_valid_equiv hP.1 hQeq.1 hQcert.2.2.2.2.1 hQcert.2.2.2.2.2.1
    hQcert.2.2.2.2.2.2 neg hU0 hU1 hM0 hM1 hE hH hC hDm hFe hGe
    (feMulWords_mod hfL heL) (feMulWords_mod hgL hhL) hZmul hTmul
  refine ⟨hMadd.1, ?_⟩
  have hDig : combDigit 6 22 b h.val j =
      if neg then -(combTableVal 6 22 h.val idx) else combTableVal 6 22 h.val idx := by
    unfold combDigit; rw [hdec]
  rw [hDig]
  have hQ' : (if neg then Boot0.edPointNeg Q else Q).Valid ∧
      (if neg then Boot0.edPointNeg Q else Q).Equiv
        (edZMul (if neg then -(combTableVal 6 22 h.val idx) else combTableVal 6 22 h.val idx)
          edPointBase) := by
    cases neg with
    | false => exact hQeq
    | true =>
      exact ⟨edPointNeg_valid hQeq.1,
        extPointEquiv_trans (edPointNeg_valid (edZMul_valid edPointBase_valid _))
          (edPointNeg_congr hQeq.1 (edZMul_valid edPointBase_valid _) hQeq.2)
          (extPointEquiv_symm (edZMul_neg_pub edPointBase_valid _))⟩
  have hAddC := edPointAdd_congr hP.1 (edZMul_valid edPointBase_valid acc)
    hQ'.1 (edZMul_valid edPointBase_valid _) hP.2 hQ'.2
  exact extPointEquiv_trans
    (edPointAdd_valid (edZMul_valid edPointBase_valid _) (edZMul_valid edPointBase_valid _))
    (extPointEquiv_trans (edPointAdd_valid hP.1 hQ'.1) hMadd.2 hAddC)
    (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))

/-- `j = 21` direct 1-mul init
(`X2 = 2*(ypx-ymx), Y2 = 2*(ypx+ymx), Z2 = 4, T2 = (ypx-ymx)*(ypx+ymx)`)
represents `[combDigit 6 22 b 1 21]B`! -/
private theorem ed3Init_valid_equiv (r : Nat) (hr : r < 2 ^ 256) :
    let b := combBits 264 (oddAdjustL r)
    let cmdHi21 := combCmdWord ⟨1, by decide⟩ b 21
    let ymx21 := c0TblWords cmdHi21
    let ypx21 := c1TblWords cmdHi21
    let eInit := pfSub8 ypx21 ymx21
    let hInit := pfAdd8 ypx21 ymx21
    let x2Init := feDbl8Words eInit
    let y2Init := feDbl8Words hInit
    let t2Init := feMulWords eInit hInit
    let P : ExtPoint :=
      ⟨limbs32Val x2Init % p25519, limbs32Val y2Init % p25519, 4, limbs32Val t2Init % p25519⟩
    P.Valid ∧ P.Equiv (edZMul (combDigit 6 22 b 1 21) edPointBase) := by
  have hrec := ed3Comb2x6_reconstruct_all256 r hr
  dsimp only at hrec ⊢
  let b := combBits 264 (oddAdjustL r)
  have htbl := tblWords_eq_rodata ⟨1, by decide⟩ b 21
  rcases hdec : combDecodeCmd 6 (combExtractBits 6 22 b 1 21) with ⟨neg, idx⟩
  rw [hdec] at htbl hrec
  dsimp only at htbl hrec
  obtain ⟨hidx, _, hymx, hypx, _⟩ := htbl
  have hnegF : neg = false := hrec.2
  subst hnegF
  let Q := edComb6Point ⟨1, by decide⟩ ⟨idx, hidx⟩
  have hQcert := ed25519_3core_comb_rodata_cert ⟨1, by decide⟩ ⟨idx, hidx⟩
  have hQeq := edComb6Point_valid_equiv ⟨1, by decide⟩ ⟨idx, hidx⟩
  have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b 21
  have hElen := (pfSub8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hHlen := (pfAdd8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hEm : limbs32Val (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
      (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 =
      feSub (rodataYpx ⟨1, by decide⟩ ⟨idx, hidx⟩) (rodataYmx ⟨1, by decide⟩ ⟨idx, hidx⟩) := by
    rw [pfSub8_mod_feSub (c1TblWords_length _ hch) (c0TblWords_length _ hch), hypx, hymx]
  have hHm : limbs32Val (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
      (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 =
      feAdd (rodataYpx ⟨1, by decide⟩ ⟨idx, hidx⟩) (rodataYmx ⟨1, by decide⟩ ⟨idx, hidx⟩) := by
    rw [pfAdd8_mod_feAdd (c1TblWords_length _ hch) (c0TblWords_length _ hch), hypx, hymx]
  -- P is literally Q scaled by λ = 4 * feInv Q.Z!
  have hQZ : Q.Z % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQeq.1.1.2.2.1]; exact hQcert.2.2.2.1
  have hInvZ := Boot0.feMul_feInv hQZ
  let lam := feMul 4 (feInv Q.Z)
  have hLamZ : feMul lam Q.Z = 4 := by
    unfold lam feMul
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (feInv Q.Z), Nat.mul_mod 4, hInvZ]
    decide
  have hLamNz : lam % p25519 ≠ 0 := by
    intro h0
    have : feMul lam Q.Z = 0 := by unfold feMul; rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    rw [hLamZ] at this; cases this
  have hSc := extPoint_scale_valid_equiv hQeq.1 hLamNz
  let ymx := rodataYmx ⟨1, by decide⟩ ⟨idx, hidx⟩
  let ypx := rodataYpx ⟨1, by decide⟩ ⟨idx, hidx⟩
  have hQXZ : (feSub ypx ymx * Q.Z) % p25519 = (2 * Q.X) % p25519 := by
    have h1 := modP_mul (modP_feSub ypx ymx) (rfl : ModP (Q.Z : Int) _)
    have h2 : ((ypx : Int) - ymx) * Q.Z = (ypx : Int) * Q.Z - (ymx : Int) * Q.Z := by grind
    have h3 := (modP_of_natMod
      (hQcert.2.2.2.2.2.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)).trans
      (modP_feAdd Q.Y Q.X)
    have h4 := (modP_of_natMod
      (hQcert.2.2.2.2.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)).trans
      (modP_feSub Q.Y Q.X)
    have h5 := modP_sub (by simpa [Int.natCast_mul] using h3) (by simpa [Int.natCast_mul] using h4)
    rw [show ((Q.Y : Int) + Q.X) - ((Q.Y : Int) - Q.X) = ((2 * Q.X : Nat) : Int) by grind] at h5
    rw [h2] at h1
    exact natMod_of_modP (by simpa [Int.natCast_mul] using h1.trans h5)
  have hQYZ : (feAdd ypx ymx * Q.Z) % p25519 = (2 * Q.Y) % p25519 := by
    have h1 := modP_mul (modP_feAdd ypx ymx) (rfl : ModP (Q.Z : Int) _)
    have h2 : ((ypx : Int) + ymx) * Q.Z = (ypx : Int) * Q.Z + (ymx : Int) * Q.Z := by grind
    have h3 := (modP_of_natMod
      (hQcert.2.2.2.2.2.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)).trans
      (modP_feAdd Q.Y Q.X)
    have h4 := (modP_of_natMod
      (hQcert.2.2.2.2.1.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)).trans
      (modP_feSub Q.Y Q.X)
    have h5 := modP_add (by simpa [Int.natCast_mul] using h3) (by simpa [Int.natCast_mul] using h4)
    rw [show ((Q.Y : Int) + Q.X) + ((Q.Y : Int) - Q.X) = ((2 * Q.Y : Nat) : Int) by grind] at h5
    rw [h2] at h1
    exact natMod_of_modP (by simpa [Int.natCast_mul] using h1.trans h5)
  have hXeq : limbs32Val (feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
      (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 = feMul lam Q.X := by
    have hL : limbs32Val (feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
        (2 * feSub ypx ymx) % p25519 := by
      have hEm' : limbs32Val (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 = feSub ypx ymx % p25519 :=
        hEm.trans
          (Nat.mod_eq_of_lt (show feSub ypx ymx < p25519 from Nat.mod_lt _ (by decide))).symm
      rw [feDbl8Words_mod_feAdd hElen, feAdd_congr_mod hEm' hEm']; unfold feAdd
      rw [show feSub ypx ymx + feSub ypx ymx = 2 * feSub ypx ymx by omega]
    rw [hL]
    unfold lam feMul
    rw [Nat.mod_mul_mod, show 4 * feInv Q.Z * Q.X = (2 * feInv Q.Z) * (2 * Q.X) by grind,
      Nat.mul_mod (2 * feInv Q.Z), ← hQXZ, ← Nat.mul_mod,
      show 2 * feInv Q.Z * (feSub ypx ymx * Q.Z) = (2 * feSub ypx ymx) * (Q.Z * feInv Q.Z) by grind,
      Nat.mul_mod (2 * feSub ypx ymx), hInvZ, Nat.mul_one, Nat.mod_mod]
  have hYeq : limbs32Val (feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
      (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 = feMul lam Q.Y := by
    have hL : limbs32Val (feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
        (2 * feAdd ypx ymx) % p25519 := by
      have hHm' : limbs32Val (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 = feAdd ypx ymx % p25519 :=
        hHm.trans
          (Nat.mod_eq_of_lt (show feAdd ypx ymx < p25519 from Nat.mod_lt _ (by decide))).symm
      rw [feDbl8Words_mod_feAdd hHlen, feAdd_congr_mod hHm' hHm']
      change (feAdd ypx ymx + feAdd ypx ymx) % p25519 = (2 * feAdd ypx ymx) % p25519
      rw [show feAdd ypx ymx + feAdd ypx ymx = 2 * feAdd ypx ymx by omega]
    rw [hL]
    unfold lam feMul
    rw [Nat.mod_mul_mod, show 4 * feInv Q.Z * Q.Y = (2 * feInv Q.Z) * (2 * Q.Y) by grind,
      Nat.mul_mod (2 * feInv Q.Z), ← hQYZ, ← Nat.mul_mod,
      show 2 * feInv Q.Z * (feAdd ypx ymx * Q.Z) = (2 * feAdd ypx ymx) * (Q.Z * feInv Q.Z) by grind,
      Nat.mul_mod (2 * feAdd ypx ymx), hInvZ, Nat.mul_one, Nat.mod_mod]
  have hTeq : limbs32Val (feMulWords
      (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))
      (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
      feMul lam Q.T := by
    have hL : limbs32Val (feMulWords
        (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))
        (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
        feMul (feSub ypx ymx) (feAdd ypx ymx) := by
      rw [feMulWords_mod hElen hHlen]
      exact feMul_congr_mod (hEm.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)
        (hHm.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm)
    have h4 : (4 * feMul (feSub ypx ymx) (feAdd ypx ymx)) % p25519 =
        (4 * feMul lam Q.T) % p25519 := by
      have h1 := hSc.1.1.2.2.2.2.2
      rw [← hXeq, ← hYeq, hLamZ] at h1
      rw [← h1]
      have hX2 : limbs32Val (feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
          (2 * feSub ypx ymx) % p25519 := by
        have hEm' : limbs32Val (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
            (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 = feSub ypx ymx % p25519 :=
          hEm.trans
            (Nat.mod_eq_of_lt (show feSub ypx ymx < p25519 from Nat.mod_lt _ (by decide))).symm
        rw [feDbl8Words_mod_feAdd hElen, feAdd_congr_mod hEm' hEm']; unfold feAdd
        rw [show feSub ypx ymx + feSub ypx ymx = 2 * feSub ypx ymx by omega]
      have hY2 : limbs32Val (feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519 =
          (2 * feAdd ypx ymx) % p25519 := by
        have hHm' : limbs32Val (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
            (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) % p25519 = feAdd ypx ymx % p25519 :=
          hHm.trans
            (Nat.mod_eq_of_lt (show feAdd ypx ymx < p25519 from Nat.mod_lt _ (by decide))).symm
        rw [feDbl8Words_mod_feAdd hHlen, feAdd_congr_mod hHm' hHm']
        change (feAdd ypx ymx + feAdd ypx ymx) % p25519 = (2 * feAdd ypx ymx) % p25519
        rw [show feAdd ypx ymx + feAdd ypx ymx = 2 * feAdd ypx ymx by omega]
      rw [hX2, hY2]; unfold feMul
      rw [Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod ((2 * feSub ypx ymx) % p25519), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; grind
    have hInv4 : (4 * feInv 4) % p25519 = 1 := Boot0.feMul_feInv (by decide)
    have hCancel : (feInv 4 * (4 * feMul (feSub ypx ymx) (feAdd ypx ymx))) % p25519 =
        (feInv 4 * (4 * feMul lam Q.T)) % p25519 := by
      rw [Nat.mul_mod (feInv 4), h4, ← Nat.mul_mod]
    have hLt1 : feMul (feSub ypx ymx) (feAdd ypx ymx) < p25519 := Nat.mod_lt _ (by decide)
    have hLt2 : feMul lam Q.T < p25519 := Nat.mod_lt _ (by decide)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (feInv 4) 4,
      Nat.mul_mod (4 * feInv 4), Nat.mul_mod (4 * feInv 4), hInv4,
      Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod,
      Nat.mod_eq_of_lt hLt1, Nat.mod_eq_of_lt hLt2] at hCancel
    exact hL.trans hCancel
  have hPeq : (⟨limbs32Val (feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519,
      limbs32Val (feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519,
      4,
      limbs32Val (feMulWords
        (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))
        (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
          (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))) % p25519⟩ : ExtPoint) =
      ⟨feMul lam Q.X, feMul lam Q.Y, feMul lam Q.Z, feMul lam Q.T⟩ := by
    rw [hXeq, hYeq, hLamZ, hTeq]
  have hDig : combDigit 6 22 b 1 21 = combTableVal 6 22 1 idx := by
    unfold combDigit; rw [hdec]; rfl
  rw [hPeq, hDig]
  exact ⟨hSc.1, extPointEquiv_trans hQeq.1 hSc.2 hQeq.2⟩

/-- One `.Lc{0,1,2}_loop` iteration advances the represented scalar from `acc` to
`2 * acc + combDigit 6 22 b 1 j + combDigit 6 22 b 0 j`! -/
private theorem ed3CombIterStep_correct (b j : Nat) (acc : Int) (x0 y0 z0 : List (BitVec 32))
    (t0 : Nat) (hx : x0.length = 8) (hy : y0.length = 8) (hz : z0.length = 8)
    (hP0 : let P0 : ExtPoint := ⟨limbs32Val x0 % p25519, limbs32Val y0 % p25519,
             limbs32Val z0 % p25519, t0 % p25519⟩
           P0.Valid ∧ P0.Equiv (edZMul acc edPointBase)) :
    let r := ed3CombIterStep b j x0 y0 z0
    let (x3, y3, z3) := r.2.2.2
    ∃ t3 : Nat,
      let P3 : ExtPoint := ⟨limbs32Val x3 % p25519, limbs32Val y3 % p25519,
        limbs32Val z3 % p25519, t3 % p25519⟩
      P3.Valid ∧
      P3.Equiv (edZMul (2 * acc + combDigit 6 22 b 1 j + combDigit 6 22 b 0 j) edPointBase) := by
  dsimp only [ed3CombIterStep]
  have haL := (feMulWords_spec x0 x0 hx hx).1
  have hbL := (feMulWords_spec y0 y0 hy hy).1
  have hs0L := (pfAdd8Words_spec x0 y0 hx hy).1
  have haM : limbs32Val (feMulWords x0 x0) % p25519 = feSqr (limbs32Val x0 % p25519) := by
    rw [feMulWords_mod hx hx]
    exact feMul_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
  have hbM : limbs32Val (feMulWords y0 y0) % p25519 = feSqr (limbs32Val y0 % p25519) := by
    rw [feMulWords_mod hy hy]
    exact feMul_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
  have hs0M : limbs32Val (pfAdd8Words x0 y0) % p25519 =
      feAdd (limbs32Val x0 % p25519) (limbs32Val y0 % p25519) :=
    (pfAdd8Words_mod_feAdd hx hy).trans
      (feAdd_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm)
  have hz2L := (feMulWords_spec z0 z0 hz hz).1
  have hz2M : limbs32Val (feMulWords z0 z0) % p25519 = feSqr (limbs32Val z0 % p25519) := by
    rw [feMulWords_mod hz hz]
    exact feMul_congr_mod (Nat.mod_mod ..).symm (Nat.mod_mod ..).symm
  generalize feMulWords x0 x0 = aA at haL haM ⊢
  generalize feMulWords y0 y0 = bB at hbL hbM ⊢
  generalize pfAdd8Words x0 y0 = s0 at hs0L hs0M ⊢
  generalize feMulWords z0 z0 = z2 at hz2L hz2M ⊢
  have hsL := (feMulWords_spec s0 s0 hs0L hs0L).1
  have hsM : limbs32Val (feMulWords s0 s0) % p25519 =
      feSqr (feAdd (limbs32Val x0 % p25519) (limbs32Val y0 % p25519)) := by
    rw [feMulWords_mod hs0L hs0L]; unfold feSqr
    have h1 : limbs32Val s0 % p25519 =
        feAdd (limbs32Val x0 % p25519) (limbs32Val y0 % p25519) % p25519 :=
      hs0M.trans (Nat.mod_eq_of_lt (show feAdd _ _ < p25519 from Nat.mod_lt _ (by decide))).symm
    exact feMul_congr_mod h1 h1
  have hh'L := (pfAdd8_mod haL hbL).1
  have hg'L := (pfSub8_mod haL hbL).1
  have hh'M := pfAdd8_mod_feAdd haL hbL
  have hg'M := pfSub8_mod_feSub haL hbL
  generalize feMulWords s0 s0 = sC2 at hsL hsM ⊢
  generalize pfAdd8 aA bB = h' at hh'L hh'M ⊢
  generalize pfSub8 aA bB = g' at hg'L hg'M ⊢
  have he'L := (pfSub8_mod hh'L hsL).1
  have he'M := pfSub8_mod_feSub hh'L hsL
  have hf'L := (pfDblAdd8Words_spec z2 g' hz2L hg'L).1
  have hf'M := pfDblAdd8Words_mod_feAdd hz2L hg'L
  generalize pfSub8 h' sC2 = e' at he'L he'M ⊢
  generalize pfDblAdd8Words z2 g' = f' at hf'L hf'M ⊢
  have ht1L := (feMulWords_spec e' h' he'L hh'L).1
  have hx1L := (feMulWords_spec e' f' he'L hf'L).1
  have hy1L := (feMulWords_spec g' h' hg'L hh'L).1
  have hz1L := (feMulWords_spec f' g' hf'L hg'L).1
  have ht1M := feMulWords_mod he'L hh'L
  have hx1M := feMulWords_mod he'L hf'L
  have hy1M := feMulWords_mod hg'L hh'L
  have hz1M := feMulWords_mod hf'L hg'L
  generalize feMulWords e' h' = t1 at ht1L ht1M ⊢
  generalize feMulWords e' f' = x1 at hx1L hx1M ⊢
  generalize feMulWords g' h' = y1 at hy1L hy1M ⊢
  generalize feMulWords f' g' = z1 at hz1L hz1M ⊢
  have hDbl := ed3Dbl_valid_equiv hP0.1
    (A := limbs32Val aA) (B := limbs32Val bB)
    (C := feAdd (limbs32Val z2) (limbs32Val z2))
    (S := limbs32Val sC2) (H' := limbs32Val h') (G' := limbs32Val g')
    (F' := limbs32Val f') (E' := limbs32Val e')
    (X3 := limbs32Val x1) (Y3 := limbs32Val y1) (Z3 := limbs32Val z1) (T3 := limbs32Val t1)
    haM hbM
    (by
      have h1 : limbs32Val z2 % p25519 = feSqr (limbs32Val z0 % p25519) % p25519 :=
        hz2M.trans (Nat.mod_eq_of_lt (show feSqr _ < p25519 from Nat.mod_lt _ (by decide))).symm
      rw [Nat.mod_eq_of_lt (show feAdd _ _ < p25519 from Nat.mod_lt _ (by decide))]
      exact feAdd_congr_mod h1 h1)
    hsM hh'M hg'M he'M hf'M hx1M hy1M hz1M ht1M
  have hP1Eq : (⟨limbs32Val x1 % p25519, limbs32Val y1 % p25519, limbs32Val z1 % p25519,
      limbs32Val t1 % p25519⟩ : ExtPoint).Equiv (edZMul (2 * acc) edPointBase) :=
    extPointEquiv_trans (edPointDouble_valid (edZMul_valid edPointBase_valid acc))
      (extPointEquiv_trans (edPointDouble_valid hP0.1) hDbl.2
        (edPointDouble_congr' hP0.1 (edZMul_valid edPointBase_valid acc) hP0.2))
      (edZMul_double_pub edPointBase_valid acc)
  have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b j
  have hMaddH := ed3MaddStep_correct ⟨1, by decide⟩ b j (2 * acc) x1 y1 z1 (feDbl8Words z1) t1
    hx1L hy1L hz1L (feDbl8Words_spec z1 hz1L).1 ht1L (feDbl8Words_mod_feAdd hz1L) ⟨hDbl.1, hP1Eq⟩
  have hMaddHL := ed3MaddStep_lengths (combCmdWord ⟨1, by decide⟩ b j) x1 y1 (feDbl8Words z1) t1
    hch hx1L hy1L (feDbl8Words_spec z1 hz1L).1 ht1L
  dsimp only [ed3MaddStep, c2MaddLoStep] at hMaddH hMaddHL
  generalize feDbl8Words z1 = dH at hMaddH hMaddHL ⊢
  generalize (if (combCmdWord ⟨1, by decide⟩ b j).msb
      then pfAdd8Words dH (feMulWords t1 (c2TblWords (combCmdWord ⟨1, by decide⟩ b j)))
      else pfSub8Words dH (feMulWords t1 (c2TblWords (combCmdWord ⟨1, by decide⟩ b j)))) = fH
    at hMaddH hMaddHL ⊢
  generalize (if (combCmdWord ⟨1, by decide⟩ b j).msb
      then pfSub8Words dH (feMulWords t1 (c2TblWords (combCmdWord ⟨1, by decide⟩ b j)))
      else pfAdd8Words dH (feMulWords t1 (c2TblWords (combCmdWord ⟨1, by decide⟩ b j)))) = gH
    at hMaddH hMaddHL ⊢
  generalize c0AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb
      (feMulWords (c0AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb x1 y1)
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b j)))
      (feMulWords (c1AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb y1 x1)
        (c1TblWords (combCmdWord ⟨1, by decide⟩ b j))) = eH at hMaddH hMaddHL ⊢
  generalize c1AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb
      (feMulWords (c1AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb y1 x1)
        (c1TblWords (combCmdWord ⟨1, by decide⟩ b j)))
      (feMulWords (c0AddSubCtOut (combCmdWord ⟨1, by decide⟩ b j).msb x1 y1)
        (c0TblWords (combCmdWord ⟨1, by decide⟩ b j))) = hH at hMaddH hMaddHL ⊢
  have hX2Comm : limbs32Val (feMulWords eH fH) % p25519 =
      limbs32Val (feMulWords fH eH) % p25519 := by
    rw [feMulWords_mod hMaddHL.2.2.2.2.2.1 hMaddHL.2.2.2.2.2.2.2.1,
      feMulWords_mod hMaddHL.2.2.2.2.2.2.2.1 hMaddHL.2.2.2.2.2.1]
    unfold feMul; rw [Nat.mul_comm]
  rw [← hX2Comm] at hMaddH
  have hMaddL := ed3MaddStep_correct ⟨0, by decide⟩ b j (2 * acc + combDigit 6 22 b 1 j)
    (feMulWords eH fH) (feMulWords gH hH) _ (feDbl8Words _) (feMulWords eH hH)
    (feMulWords_spec eH fH hMaddHL.2.2.2.2.2.1 hMaddHL.2.2.2.2.2.2.2.1).1
    hMaddHL.2.1 hMaddHL.2.2.1 (feDbl8Words_spec _ hMaddHL.2.2.1).1
    (feMulWords_spec eH hH hMaddHL.2.2.2.2.2.1 hMaddHL.2.2.2.2.2.2.1).1
    (feDbl8Words_mod_feAdd hMaddHL.2.2.1) hMaddH
  exact ⟨limbs32Val (feMulWords (ed3MaddStep (combCmdWord ⟨0, by decide⟩ b j) _ _ _ _).2.2.2.2.2.1
    (ed3MaddStep (combCmdWord ⟨0, by decide⟩ b j) _ _ _ _).2.2.2.2.2.2.1), hMaddL⟩

private theorem ed3CombRun_correct (b n : Nat) (acc : Int) (x0 y0 z0 : List (BitVec 32))
    (t0 : Nat) (hx : x0.length = 8) (hy : y0.length = 8) (hz : z0.length = 8)
    (hP0 : let P0 : ExtPoint := ⟨limbs32Val x0 % p25519, limbs32Val y0 % p25519,
             limbs32Val z0 % p25519, t0 % p25519⟩
           P0.Valid ∧ P0.Equiv (edZMul acc edPointBase)) :
    let fin := (ed3CombRun b n x0 y0 z0).2.2.2
    ∃ tf : Nat,
      let Pf : ExtPoint := ⟨limbs32Val fin.1 % p25519, limbs32Val fin.2.1 % p25519,
        limbs32Val fin.2.2 % p25519, tf % p25519⟩
      Pf.Valid ∧ Pf.Equiv (edZMul (combHornerAux 6 22 b n acc) edPointBase) := by
  induction n generalizing acc x0 y0 z0 t0 with
  | zero => exact ⟨t0, hP0⟩
  | succ k ih =>
    dsimp only [ed3CombRun, combHornerAux]
    have hVal := ed3CombIterStep_valid b k x0 y0 z0 hx hy hz
    have hStep := ed3CombIterStep_correct b k acc x0 y0 z0 t0 hx hy hz hP0
    rcases hs : ed3CombIterStep b k x0 y0 z0 with ⟨i0, i1, i2, x', y', z'⟩
    rw [hs] at hVal hStep
    obtain ⟨t', hP'⟩ := hStep
    exact ih (2 * acc + combDigit 6 22 b 1 k + combDigit 6 22 b 0 k) x' y' z' t'
      hVal.2.2.2.1 hVal.2.2.2.2.1 hVal.2.2.2.2.2.1 hP'

public section

/-- **End-to-End 22-Round `2×6`-Comb Correctness (`ed3Comb_correct`):**
For EVERY 8-word scalar `rs`, `(d.xFin, d.yFin, d.zFin)` of `d := ed3Run rs` represents a valid
twisted-Edwards point projectively equivalent to `Ed25519.edScalarmultBase (limbs32Val rs)`. -/
theorem ed3Comb_correct (rs : List (BitVec 32)) (hrLen : rs.length = 8) :
    let d := ed3Run rs
    ∃ tf : Nat,
      let P : ExtPoint :=
        ⟨limbs32Val d.xFin % p25519, limbs32Val d.yFin % p25519,
         limbs32Val d.zFin % p25519, tf % p25519⟩
      P.Valid ∧ P.Equiv (edScalarmultBase (limbs32Val rs)) ∧
      d.xFin.length = 8 ∧ d.yFin.length = 8 ∧ d.zFin.length = 8 ∧
      limbs32Val d.zFin % p25519 ≠ 0 := by
  have hrLt : limbs32Val rs < 2 ^ 256 := by
    have := X25519_1Bio.limbs32Val_lt_pow rs; rw [hrLen] at this; exact this
  have hInit := ed3Init_valid_equiv (limbs32Val rs) hrLt
  have hHorn0 := (ed3Comb2x6_reconstruct_all256 (limbs32Val rs) hrLt).1
  dsimp only [ed3Run]
  dsimp only at hInit hHorn0
  generalize hbDef : combBits 264 (oddAdjustL (limbs32Val rs)) = b at hInit hHorn0 ⊢
  have hch := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b 21
  have hcl := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b 21
  have hElen := (pfSub8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hHlen := (pfAdd8_mod (c1TblWords_length _ hch) (c0TblWords_length _ hch)).1
  have hX2len := (feDbl8Words_spec _ hElen).1
  have hY2len := (feDbl8Words_spec _ hHlen).1
  have hT2len := (feMulWords_spec _ _ hElen hHlen).1
  have hZ4 : limbs32Val [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] % p25519 = 4 := by decide
  have hD8 : limbs32Val c2InitDWords % p25519 =
      feAdd (limbs32Val [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32])
        (limbs32Val [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]) := by decide
  rw [← hZ4] at hInit
  generalize feDbl8Words (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
    (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) = x2i at hX2len hInit ⊢
  generalize feDbl8Words (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
    (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) = y2i at hY2len hInit ⊢
  generalize feMulWords (pfSub8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
    (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21)))
    (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b 21))
    (c0TblWords (combCmdWord ⟨1, by decide⟩ b 21))) = t2i at hT2len hInit ⊢
  have hMl21 := ed3MaddStep_correct ⟨0, by decide⟩ b 21 (combDigit 6 22 b 1 21)
    x2i y2i [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] c2InitDWords t2i
    hX2len hY2len rfl rfl hT2len hD8 hInit
  have hMl21L := ed3MaddStep_lengths (combCmdWord ⟨0, by decide⟩ b 21)
    x2i y2i c2InitDWords t2i hcl hX2len hY2len rfl hT2len
  generalize ed3MaddStep (combCmdWord ⟨0, by decide⟩ b 21) x2i y2i c2InitDWords t2i = ml21
    at hMl21 hMl21L ⊢
  have hRunV := ed3CombRun_valid b 21 ml21.1 ml21.2.1 ml21.2.2.1 hMl21L.1 hMl21L.2.1 hMl21L.2.2.1
  have hRunC := ed3CombRun_correct b 21 (combDigit 6 22 b 1 21 + combDigit 6 22 b 0 21)
    ml21.1 ml21.2.1 ml21.2.2.1 _ hMl21L.1 hMl21L.2.1 hMl21L.2.2.1 hMl21
  generalize ed3CombRun b 21 ml21.1 ml21.2.1 ml21.2.2.1 = cr at hRunV hRunC ⊢
  obtain ⟨tf, hPfV, hPfEq⟩ := hRunC
  have hHorn : combHornerAux 6 22 b 21 (combDigit 6 22 b 1 21 + combDigit 6 22 b 0 21) =
      (oddAdjustL (limbs32Val rs) : Int) := by
    unfold combHorner at hHorn0
    rw [combHornerAux] at hHorn0
    simpa [Int.mul_zero, Int.zero_add] using hHorn0
  rw [hHorn] at hPfEq
  have hFinEq := extPointEquiv_trans (edZMul_valid edPointBase_valid _) hPfEq
    (edZMul_oddAdjustL_equiv_edScalarmultBase hrLt)
  exact ⟨tf, hPfV, hFinEq, hRunV.2.2.2.2.2.2.1, hRunV.2.2.2.2.2.2.2.1,
    hRunV.2.2.2.2.2.2.2.2.1, hPfV.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
