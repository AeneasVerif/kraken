/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x BIO SFR Bank Structural Lemmas (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps`)

O(N) DAG-preserving helper lemmas over `ApbSfr` and `SfrBank` used by top-level `BioBdmaProps`:
1. `qPeel`, `qVar`, `qFst`, `qSnd`: O(1) peeling combinators for arbitrarily deep `QEExpr`
   `let`/`bind` chains without beta-reduction or `QPath.plug` transparency traps.
2. `bioSfrBank_cfginfo_readback`: APB read of `0x004` returns `0x10000408` (`pready = 1`,
   `pslverr = 0`).
3. `bioSfrBank_disableFilterMem`: `main.disableFilterMem` is `st.main.coreFifo.config[7]`.
4. `bioSfrBank_ignore_bit6`: flipping `sfr_config[6]` (`disable_filter_peri`) preserves every
   control/action output of `qBioSfrBank` other than `main.apbx` and `main.disableFilterPeri`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank

public section

/-! ## 1. O(1) DAG-Peeling (`qPeel`, `qVar`, `qFst`, `qSnd`), `BitVec`, & `QVec 4` Helpers -/

/-- Generalizes the goal predicate `P` over a `QEExpr.interp` result to an opaque variable `Q`,
preventing beta-reduction so arbitrarily long `qLet`/`qBind`/`qSL`/`qSB` spines peel in O(1). -/
theorem qPeel {t : QType} (P : t.interp → Prop) {e : QEExpr QType.interp QType.interpFn t}
    (h : ∀ (Q : t.interp → Prop), (∀ v, P v → Q v) → Q e.interp) : P e.interp :=
  h P (fun _ hp => hp)

/-- Generalize any target `P x` to `Q x` BEFORE unfolding `x`, so `dsimp` only touches a single
copy of `x` and never beta-reduces `Q`. -/
theorem qPeelAny {α : Type} (P : α → Prop) (x : α)
    (h : ∀ (Q : α → Prop), (∀ v, P v → Q v) → Q x) : P x :=
  h P (fun _ hp => hp)

/-- Peel `let v := $x` (a `QExpr.var` binding) giving clean `v = x`. -/
theorem qVar {tx t : QType} {nm : String} {x : tx.interp}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ v : tx.interp, v = x → P (body v).interp) :
    P (QEExpr.letE nm (QExpr.var x) body).interp :=
  h x rfl

/-- Peel `let v := x.1` giving clean `v = x.1` without `QExpr.get (QPath.pairL ...)`. -/
theorem qFst {a b t : QType} {nm : String} {x : (QType.pair a b).interp}
    {body : a.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ v : a.interp, v = x.1 → P (body v).interp) :
    P (QEExpr.letE nm (QExpr.get (QPath.pairL .hole b) (QExpr.var x) QExpr.tt) body).interp :=
  h x.1 rfl

/-- Peel `let v := x.2` giving clean `v = x.2` without `QExpr.get (QPath.pairR ...)`. -/
theorem qSnd {a b t : QType} {nm : String} {x : (QType.pair a b).interp}
    {body : b.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ v : b.interp, v = x.2 → P (body v).interp) :
    P (QEExpr.letE nm (QExpr.get (QPath.pairR a .hole) (QExpr.var x) QExpr.tt) body).interp :=
  h x.2 rfl

/-- Exact denotation of Quartz `hi ++ lo` (`QBinop.app`). -/
abbrev qCat {n m : Nat} (hi : BitVec n) (lo : BitVec m) : BitVec (m + n) :=
  (hi ++ lo).cast (Nat.add_comm n m)

theorem bv_zext_zero (n m : Nat) : BitVec.zeroExtend m (0#n) = 0#m :=
  BitVec.setWidth_zero m n

theorem qvec4_eta {α : Type} (d : α) (v : QVec α 4) :
    QVec.cons (v.getD d 0) (QVec.cons (v.getD d 1)
      (QVec.cons (v.getD d 2) (QVec.cons (v.getD d 3) .nil))) = v := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with | nil => rfl

theorem qvec4_getD_0 {α : Type} (d a0 a1 a2 a3 : α) :
    (QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil)))).getD d 0 = a0 := rfl
theorem qvec4_getD_1 {α : Type} (d a0 a1 a2 a3 : α) :
    (QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil)))).getD d 1 = a1 := rfl
theorem qvec4_getD_2 {α : Type} (d a0 a1 a2 a3 : α) :
    (QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil)))).getD d 2 = a2 := rfl
theorem qvec4_getD_3 {α : Type} (d a0 a1 a2 a3 : α) :
    (QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil)))).getD d 3 = a3 := rfl

theorem qvec4_build {α : Type} (d : QVec α 4) (x0 x1 x2 x3 : α) :
    (((d.set 0 x0).set 1 x1).set 2 x2).set 3 x3 =
      QVec.cons x0 (QVec.cons x1 (QVec.cons x2 (QVec.cons x3 .nil))) := by
  cases d with
  | cons _ t1 => cases t1 with
    | cons _ t2 => cases t2 with
      | cons _ t3 => cases t3 with
        | cons _ t4 => cases t4 with | nil => rfl

/-! ## 2. O(1) `ApbSfr` Primitive Output Lemmas -/

private theorem stepApbSfr2Word_out (dw iv rmask srmask : Nat)
    (st : (ApbSfr2WordState.qtype dw).interp) (inp : (ApbSfr2WordIn.qtype dw).interp) :
    (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn) dw iv rmask srmask
      (.var st) (.var inp)).interp.2.2.1 = st.1 ∧
    (inp.2.1.2.1 ≠ inp.2.2.2.1 →
      (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn) dw iv rmask srmask
        (.var st) (.var inp)).interp.2.1 = 0#dw) := by
  rcases st with ⟨cur, ⟨⟩⟩
  rcases inp with ⟨rstn, ⟨psel, paddr, pen, pwr, pwdata, ⟨⟩⟩, lk, pA, sr, fr, ⟨⟩⟩
  refine ⟨rfl, ?_⟩
  intro hNe
  change (if ((psel &&& (pen &&& BitVec.ofBool (pwr == 0#1))) &&&
      BitVec.ofBool (paddr == pA)) != 0#1
    then ((cur &&& ~~~BitVec.ofNat dw srmask) ||| (sr &&& BitVec.ofNat dw srmask)) &&&
      BitVec.ofNat dw rmask
    else 0#dw) = 0#dw
  have hEqF : (paddr == pA) = false := beq_false_of_ne hNe
  rw [hEqF]
  have h0 : ((psel &&& (pen &&& BitVec.ofBool (pwr == 0#1))) &&& BitVec.ofBool false) = 0#1 := by
    have : BitVec.ofBool false = 0#1 := rfl
    rw [this, BitVec.and_zero]
  rw [h0]; rfl

private theorem stepApbCr_out (p : ApbSfr2Params) (hRev : p.revX = false)
    (stE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype p.dw))
    (inp : ApbCrIn.qtype.interp) :
    (stepApbCr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.2.1 =
      stE.interp.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr →
      (stepApbCr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.1 =
        0#32) := by
  dsimp only [stepApbCr, qSfrDatRevWord, hRev, Bool.false_eq_true, ↓reduceIte, qZext32]
  apply qPeel (fun res : (QType.pair (ApbSfr2WordState.qtype p.dw) (ApbCrOut.qtype p.dw)).interp =>
    res.2.2.1 = stE.interp.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr → res.2.1 = 0#32))
  intro Q hQ
  refine qLet fun st_ hSt => qVar fun inp_ hInp =>
    qBind fun sfrIn hSfrIn => qBind fun tup hTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qLet fun crOut hCrOut => qBind fun out hOut => ?_
  apply hQ
  have hW := stepApbSfr2Word_out p.dw p.iv p.rmask 0 st_ sfrIn
  have hSfrOEq : sfrOut = (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      p.dw p.iv p.rmask 0 (.var st_) (.var sfrIn)).interp.2 := by rw [hSfrOut, hTup]
  rw [← hSfrOEq] at hW
  have hSfrP : sfrIn.2.1.2.1 = inp.2.1.2.1 ∧ sfrIn.2.2.2.1 = BitVec.ofNat 12 p.addr := by
    rw [hSfrIn, hInp]; exact ⟨rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_⟩
  · change crOut = stE.interp.1
    have hCr : crOut = sfrOut.2.1 := by rw [hCrOut, hRev]; rfl
    rw [hCr, hW.1, hSt]
  · intro hNe
    change BitVec.zeroExtend 32 sfrOut.1 = 0#32
    rw [hW.2 (by rw [hSfrP.1, hSfrP.2]; exact hNe)]
    exact bv_zext_zero p.dw 32

private theorem stepApbSr_prdata_ne (p : ApbSfr2Params)
    (stE : QExpr QType.interp QType.interpFn (ApbSfr2WordState.qtype p.dw))
    (inp : (ApbSrIn.qtype p.dw).interp)
    (hNe : inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2 = 0#32 := by
  dsimp only [stepApbSr, qZext32]
  apply qPeel (fun res : (QType.pair (ApbSfr2WordState.qtype p.dw) (.bits 32)).interp =>
    res.2 = 0#32)
  intro Q hQ
  refine qLet fun st_ _ => qVar fun inp_ hInp => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qBind fun tup hTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => ?_
  apply hQ
  have hW := stepApbSfr2Word_out p.dw 0 p.rmask p.srmask st_ sfrIn
  have hSfrOEq : sfrOut = (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      p.dw 0 p.rmask p.srmask (.var st_) (.var sfrIn)).interp.2 := by rw [hSfrOut, hTup]
  rw [← hSfrOEq] at hW
  have hSfrP : sfrIn.2.1.2.1 = inp.2.1.2.1 ∧ sfrIn.2.2.2.1 = BitVec.ofNat 12 p.addr := by
    rw [hSfrIn, hInp]; exact ⟨rfl, rfl⟩
  change BitVec.zeroExtend 32 sfrOut.1 = 0#32
  rw [hW.2 (by rw [hSfrP.1, hSfrP.2]; exact hNe)]
  exact bv_zext_zero p.dw 32

private theorem stepApbSr_cfginfo_eq (st : (ApbSfr2WordState.qtype 32).interp)
    (rstn : BitVec 1) (pwdata : BitVec 32) :
    (stepApbSr (var := QType.interp) (fn := QType.interpFn)
      { addr := addrCfginfo, dw := 32, srmask := 0xffffffff }
      (.var st)
      (.var (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()), 0#1, 0x10000408#32, ()))).interp.2 =
      0x10000408#32 := by
  rcases st with ⟨cur, ⟨⟩⟩
  change BitVec.zeroExtend 32
    (if ((1#1 &&& (1#1 &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1))) &&&
          BitVec.ofBool ((0x004#12 : BitVec 12) == 0x004#12)) != 0#1 then
      ((cur &&& ~~~0xffffffff#32) ||| (0x10000408#32 &&& 0xffffffff#32)) &&& 0xffffffff#32
    else 0#32) = 0x10000408#32
  have hC : (((1#1 &&& (1#1 &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1))) &&&
      BitVec.ofBool ((0x004#12 : BitVec 12) == 0x004#12)) != 0#1) = true := rfl
  simp only [hC, ↓reduceIte]
  have h0 : ~~~(0xffffffff#32 : BitVec 32) = 0#32 := rfl
  rw [h0, BitVec.and_zero, BitVec.zero_or]
  rfl

private theorem stepApbAcr_out (p : ApbSfr2Params)
    (stE : QExpr QType.interp QType.interpFn (ApbAcrState.qtype p.dw))
    (inp : ApbCrIn.qtype.interp) :
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.2.1 =
      stE.interp.1 ∧
    (stepApbAcr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.2.2.1 =
      stE.interp.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr →
      (stepApbAcr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.1 =
        0#32) := by
  dsimp only [stepApbAcr, qZext32]
  apply qPeel (fun res : (QType.pair (ApbAcrState.qtype p.dw) (ApbAcrOut.qtype p.dw)).interp =>
    res.2.2.1 = stE.interp.1 ∧ res.2.2.2.1 = stE.interp.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr → res.2.1 = 0#32))
  intro Q hQ
  refine qLet fun st_ hSt => qVar fun inp_ hInp =>
    qBind fun sfrSt hSfrSt => qBind fun sfrIn hSfrIn =>
    qBind fun tup hTup => qSL fun _ => qSnd fun sfrOut hSfrOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hW := stepApbSfr2Word_out p.dw p.iv p.rmask 0 sfrSt sfrIn
  have hSfrOEq : sfrOut = (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      p.dw p.iv p.rmask 0 (.var sfrSt) (.var sfrIn)).interp.2 := by rw [hSfrOut, hTup]
  rw [← hSfrOEq] at hW
  have hStEq : sfrSt.1 = stE.interp.1 := by rw [hSfrSt, hSt]; rfl
  have hSfrP : sfrIn.2.1.2.1 = inp.2.1.2.1 ∧ sfrIn.2.2.2.1 = BitVec.ofNat 12 p.addr := by
    rw [hSfrIn, hInp]; exact ⟨rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_⟩
  · change sfrOut.2.1 = stE.interp.1
    exact hW.1.trans hStEq
  · change st_.2.1 = stE.interp.2.1
    rw [hSt]
  · intro hNe
    change BitVec.zeroExtend 32 sfrOut.1 = 0#32
    rw [hW.2 (by rw [hSfrP.1, hSfrP.2]; exact hNe)]
    exact bv_zext_zero p.dw 32

private theorem stepApbAsr_out (p : ApbSfr2Params)
    (stE : QExpr QType.interp QType.interpFn (ApbAsrState.qtype p.dw))
    (inp : (ApbSrIn.qtype p.dw).interp) :
    (stepApbAsr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.2.1 =
      stE.interp.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr →
      (stepApbAsr (var := QType.interp) (fn := QType.interpFn) p stE (.var inp)).interp.2.1 =
        0#32) := by
  dsimp only [stepApbAsr, qZext32]
  apply qPeel (fun res : (QType.pair (ApbAsrState.qtype p.dw) ApbAsrOut.qtype).interp =>
    res.2.2.1 = stE.interp.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 p.addr → res.2.1 = 0#32))
  intro Q hQ
  refine qLet fun st_ hSt => qVar fun inp_ hInp =>
    qBind fun sfrSt _ => qBind fun sfrIn hSfrIn =>
    qBind fun tup hTup => qSL fun _ => qSnd fun sfrOut hSfrOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hW := stepApbSfr2Word_out p.dw 0 p.rmask p.srmask sfrSt sfrIn
  have hSfrOEq : sfrOut = (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      p.dw 0 p.rmask p.srmask (.var sfrSt) (.var sfrIn)).interp.2 := by rw [hSfrOut, hTup]
  rw [← hSfrOEq] at hW
  have hSfrP : sfrIn.2.1.2.1 = inp.2.1.2.1 ∧ sfrIn.2.2.2.1 = BitVec.ofNat 12 p.addr := by
    rw [hSfrIn, hInp]; exact ⟨rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_⟩
  · change st_.2.1 = stE.interp.2.1
    rw [hSt]
  · intro hNe
    change BitVec.zeroExtend 32 sfrOut.1 = 0#32
    rw [hW.2 (by rw [hSfrP.1, hSfrP.2]; exact hNe)]
    exact bv_zext_zero p.dw 32

private theorem stepApbAc2r_out (addr iv rmask : Nat)
    (stE : QExpr QType.interp QType.interpFn ApbAc2rState.qtype)
    (inp : ApbAc2rIn.qtype.interp) :
    (stepApbAc2r (var := QType.interp) (fn := QType.interpFn)
      addr iv rmask stE (.var inp)).interp.2.2.1 =
      stE.interp.2.1 ++ stE.interp.1.extractLsb' 0 4 ∧
    (stepApbAc2r (var := QType.interp) (fn := QType.interpFn)
      addr iv rmask stE (.var inp)).interp.2.2.2.1 =
      stE.interp.2.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 addr →
      (stepApbAc2r (var := QType.interp) (fn := QType.interpFn)
        addr iv rmask stE (.var inp)).interp.2.1 =
        0#32) := by
  dsimp only [stepApbAc2r, qZext32]
  apply qPeel (fun res : (QType.pair ApbAc2rState.qtype ApbAc2rOut.qtype).interp =>
    res.2.2.1 = stE.interp.2.1 ++ stE.interp.1.extractLsb' 0 4 ∧
    res.2.2.2.1 = stE.interp.2.2.1 ∧
    (inp.2.1.2.1 ≠ BitVec.ofNat 12 addr → res.2.1 = 0#32))
  intro Q hQ
  refine qLet fun st_ hSt => qVar fun inp_ hInp =>
    qBind fun sfrSt _ => qBind fun sfrIn hSfrIn =>
    qBind fun tup hTup => qSL fun _ => qSnd fun sfrOut hSfrOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qLet fun pr4 hPr4 => qLet fun crOut hCrOut => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hW := stepApbSfr2Word_out 12 iv rmask 0 sfrSt sfrIn
  have hSfrOEq : sfrOut = (stepApbSfr2Word (var := QType.interp) (fn := QType.interpFn)
      12 iv rmask 0 (.var sfrSt) (.var sfrIn)).interp.2 := by rw [hSfrOut, hTup]
  rw [← hSfrOEq] at hW
  have hSfrP : sfrIn.2.1.2.1 = inp.2.1.2.1 ∧ sfrIn.2.2.2.1 = BitVec.ofNat 12 addr := by
    rw [hSfrIn, hInp]; exact ⟨rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_⟩
  · change crOut = stE.interp.2.1 ++ stE.interp.1.extractLsb' 0 4
    rw [hCrOut, hSt]; rfl
  · change st_.2.2.1 = stE.interp.2.2.1
    rw [hSt]
  · intro hNe
    change BitVec.zeroExtend 32 pr4 = 0#32
    have hP : pr4 = sfrOut.1.extractLsb' 0 4 := hPr4
    rw [hP, hW.2 (by rw [hSfrP.1, hSfrP.2]; exact hNe)]; rfl

private theorem stepApbSfr2Multi_prdata_ne_004 (dw iv rmask srmask sfrcnt : Nat)
    (baseAddr : Nat)
    (hBase : ∀ k < sfrcnt,
      (0x004#12 : BitVec 12) ≠ BitVec.ofNat 12 baseAddr + BitVec.ofNat 12 (4 * k))
    (st : (ApbSfr2MultiState.qtype dw sfrcnt).interp)
    (rstn : BitVec 1) (pwdata : BitVec 32) (lk : BitVec 1)
    (sr fr : (QType.array (.bits dw) sfrcnt).interp) :
    (stepApbSfr2Multi (var := QType.interp) (fn := QType.interpFn) dw iv rmask srmask sfrcnt
      (.var st)
      (.var (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()),
        lk, BitVec.ofNat 12 baseAddr, sr, fr, ()))).interp.2.1 =
      0#dw := by
  have hGo : ∀ (rstnE : QExpr QType.interp QType.interpFn .bool)
      (apbsE : QExpr QType.interp QType.interpFn ApbSlaveIn.qtype)
      (lkE : QExpr QType.interp QType.interpFn .bool)
      (baseE : QExpr QType.interp QType.interpFn (.bits 12))
      (srE curE : QExpr QType.interp QType.interpFn (.array (.bits dw) sfrcnt))
      (_hApbs : apbsE.interp.2.1 = 0x004#12)
      (_hBaseE : baseE.interp = BitVec.ofNat 12 baseAddr)
      (k : Nat) (hk : k ≤ sfrcnt)
      (nxtE : QExpr QType.interp QType.interpFn (.array (.bits dw) sfrcnt))
      (prE : QExpr QType.interp QType.interpFn (.bits dw)),
      (stepApbSfr2MultiGo (var := QType.interp) (fn := QType.interpFn) dw iv rmask srmask sfrcnt
        rstnE apbsE lkE baseE srE curE k nxtE prE).interp.2 = prE.interp := by
    intro rstnE apbsE lkE baseE srE curE hApbs hBaseE k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk nxtE prE
      dsimp only [stepApbSfr2MultiGo]
      have hNe : (0x004#12 : BitVec 12) ≠ BitVec.ofNat 12 baseAddr + BitVec.ofNat 12 (4 * k) :=
        hBase k (by omega)
      have hEqF :
          ((0x004#12 : BitVec 12) ==
            BitVec.ofNat 12 baseAddr + BitVec.ofNat 12 (4 * k)) = false :=
        beq_false_of_ne hNe
      apply qPeel (fun res : (QType.pair (.array (.bits dw) sfrcnt) (.bits dw)).interp =>
        res.2 = prE.interp)
      intro Q hQ
      refine qLet fun sel hSel => qSL fun _ => qSL fun _ => qSL fun _ => qSB fun _ =>
        qSL fun _ => qSL fun _ => qSL fun _ => qLet fun prk hPrk => qSB fun _ =>
        qLet fun prAcc' hAcc' => ?_
      apply hQ
      have hSel0 : sel = 0#1 := by
        have hS :
            sel = BitVec.ofBool (apbsE.interp.2.1 == baseE.interp + BitVec.ofNat 12 (4 * k)) :=
          hSel
        rw [hS, hApbs, hBaseE, hEqF]; rfl
      have hPrk0 : prk = 0#dw := by
        rw [hPrk]
        change (if (_ &&& sel) != 0#1 then _ else 0#dw) = 0#dw
        rw [hSel0, BitVec.and_zero]; rfl
      have hAccEq : prAcc' = prE.interp := by
        have hA : prAcc' = (prE.interp ||| prk) := hAcc'
        rw [hA, hPrk0, BitVec.or_zero]
      exact (ih (by omega) _ (.var prAcc')).trans hAccEq
  dsimp only [stepApbSfr2Multi]
  apply qPeel (fun res : (QType.pair (ApbSfr2MultiState.qtype dw sfrcnt)
      (ApbSfr2MultiOut.qtype dw sfrcnt)).interp => res.2.1 = 0#dw)
  intro Q hQ
  refine qVar fun st_ hSt => qVar fun inp_ hInp => qLet fun curArr hCur =>
    qBind fun tup hTup => qSL fun _ => qSnd fun prOut hPrOut =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change prOut = 0#dw
  subst st_; subst inp_
  rw [hPrOut, hTup]
  exact hGo _ _ _ _ _ _ rfl rfl sfrcnt (Nat.le_refl _) _ (.const 0#dw)

/-! ## 3. `SfrBank` Top-Level Lemmas (`cfginfo`, `disableFilterMem`, `ignore_bit6`) -/

private theorem mainGrpCoreFifoFn_cfginfo (st : MainCoreFifoState.qtype.interp)
    (rstn : BitVec 1) (pwdata : BitVec 32) (ctlAck : BitVec 1)
    (fLvl : (QType.array (.bits 4) 4).interp) (fdout : (QType.array (.bits 32) 4).interp)
    (evStat : BitVec 32) :
    (evalQFns mainGrpCoreFifoFn (st,
      (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()), ctlAck, fLvl, fdout, evStat, ()))).2.1 =
      0x10000408#32 := by
  dsimp only [evalQFns, mainGrpCoreFifoFn, QFns.interp]
  apply qPeel (fun res : (QType.pair MainCoreFifoState.qtype MainCoreFifoOut.qtype).interp =>
    res.2.1 = 0x10000408#32)
  intro Q hQ
  refine qFst fun st_ _ => qSnd fun inp_ hInp =>
    qBind fun crIn hCrIn => qBind fun ctrlIn hCtrlIn =>
    qBind fun tCtrl hCtrl => qSL fun _ => qSnd fun ctrlOut hCtrlO =>
    qBind fun cfginfoIn hCfgIn => qBind fun cfginfoSt _ =>
    qBind fun tCfg hCfg => qSL fun _ => qSnd fun prCfg hPrCfg =>
    qBind fun cfgSt _ => qBind fun tConf hConf => qSL fun _ => qSnd fun confOut hConfO =>
    qSL fun _ => qBind fun flIn hFlIn => qBind fun flSt _ =>
    qBind fun tFl hFl => qSL fun _ => qSnd fun prFl hPrFl =>
    qBind fun tT0 hT0 => qSL fun _ => qSnd fun t0O hT0O =>
    qBind fun tT1 hT1 => qSL fun _ => qSnd fun t1O hT1O =>
    qBind fun tT2 hT2 => qSL fun _ => qSnd fun t2O hT2O =>
    qBind fun tT3 hT3 => qSL fun _ => qSnd fun t3O hT3O =>
    qBind fun r0In hR0In => qBind fun r1In hR1In => qBind fun r2In hR2In => qBind fun r3In hR3In =>
    qBind fun tR0 hR0 => qSL fun _ => qSnd fun r0O hR0O =>
    qBind fun tR1 hR1 => qSL fun _ => qSnd fun r1O hR1O =>
    qBind fun tR2 hR2 => qSL fun _ => qSnd fun r2O hR2O =>
    qBind fun tR3 hR3 => qSL fun _ => qSnd fun r3O hR3O =>
    qBind fun elSt _ => qBind fun tEl hEl => qSL fun _ => qSnd fun elO hElO =>
    qBind fun etSt _ => qBind fun tEt hEt => qSL fun _ => qSnd fun etO hEtO =>
    qBind fun tEs hEs => qSL fun _ => qSnd fun esO hEsO =>
    qBind fun tEc hEc => qSL fun _ => qSnd fun ecO hEcO =>
    qBind fun evsIn hEvsIn => qBind fun evsSt _ =>
    qBind fun tEvs hEvs => qSL fun _ => qSnd fun prEvs hPrEvs =>
    qBind fun excSt _ => qBind fun tExc hExc => qSL fun _ => qSnd fun excO hExcO =>
    qBind fun tFc hFc => qSL fun _ => qSnd fun fcO hFcO =>
    qLet fun prA hPrA => qLet fun prB hPrB => qLet fun prC hPrC =>
    qLet fun prD hPrD => qLet fun prE hPrE => qLet fun prGrp hPrGrp =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun out hOut => ?_
  apply hQ
  have hCrPaddr : crIn.2.1.2.1 = 0x004#12 := by rw [hCrIn, hInp]; rfl
  have hCtrlPaddr : ctrlIn.2.1.2.1 = 0x004#12 := by rw [hCtrlIn, hInp]; rfl
  have hFlPaddr : flIn.2.1.2.1 = 0x004#12 := by rw [hFlIn, hInp]; rfl
  have hR0Paddr : r0In.2.1.2.1 = 0x004#12 := by rw [hR0In, hInp]; rfl
  have hR1Paddr : r1In.2.1.2.1 = 0x004#12 := by rw [hR1In, hInp]; rfl
  have hR2Paddr : r2In.2.1.2.1 = 0x004#12 := by rw [hR2In, hInp]; rfl
  have hR3Paddr : r3In.2.1.2.1 = 0x004#12 := by rw [hR3In, hInp]; rfl
  have hEvsPaddr : evsIn.2.1.2.1 = 0x004#12 := by rw [hEvsIn, hInp]; rfl
  have h1 : ctrlOut.1 = 0#32 := by
    rw [hCtrlO, hCtrl]
    exact (stepApbAc2r_out addrCtrl 0 0xfff _ ctrlIn).2.2 (by rw [hCtrlPaddr]; decide)
  have h2 : prCfg = 0x10000408#32 := by
    rw [hPrCfg, hCfg]
    have hInEq :
        cfginfoIn = (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()), 0#1, 0x10000408#32, ()) := by
      rw [hCfgIn, hInp]; rfl
    rw [hInEq]; exact stepApbSr_cfginfo_eq cfginfoSt rstn pwdata
  have h3 : confOut.1 = 0#32 := by
    rw [hConfO, hConf]
    exact (stepApbCr_out { addr := addrConfig, dw := 10 } rfl _ crIn).2 (by rw [hCrPaddr]; decide)
  have h4 : prFl = 0#32 := by
    rw [hPrFl, hFl]
    exact stepApbSr_prdata_ne { addr := addrFlevel, dw := 16, srmask := 0xffffffff } _ flIn
      (by rw [hFlPaddr]; decide)
  have h5 : t0O.1 = 0#32 := by
    rw [hT0O, hT0]
    exact (stepApbAcr_out { addr := addrTxf0, dw := 32 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h6 : t1O.1 = 0#32 := by
    rw [hT1O, hT1]
    exact (stepApbAcr_out { addr := addrTxf1, dw := 32 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h7 : t2O.1 = 0#32 := by
    rw [hT2O, hT2]
    exact (stepApbAcr_out { addr := addrTxf2, dw := 32 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h8 : t3O.1 = 0#32 := by
    rw [hT3O, hT3]
    exact (stepApbAcr_out { addr := addrTxf3, dw := 32 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h9 : r0O.1 = 0#32 := by
    rw [hR0O, hR0]
    exact (stepApbAsr_out { addr := addrRxf0, dw := 32, srmask := 0xffffffff } _ r0In).2
      (by rw [hR0Paddr]; decide)
  have h10 : r1O.1 = 0#32 := by
    rw [hR1O, hR1]
    exact (stepApbAsr_out { addr := addrRxf1, dw := 32, srmask := 0xffffffff } _ r1In).2
      (by rw [hR1Paddr]; decide)
  have h11 : r2O.1 = 0#32 := by
    rw [hR2O, hR2]
    exact (stepApbAsr_out { addr := addrRxf2, dw := 32, srmask := 0xffffffff } _ r2In).2
      (by rw [hR2Paddr]; decide)
  have h12 : r3O.1 = 0#32 := by
    rw [hR3O, hR3]
    exact (stepApbAsr_out { addr := addrRxf3, dw := 32, srmask := 0xffffffff } _ r3In).2
      (by rw [hR3Paddr]; decide)
  have h13 : elO.1 = 0#32 := by
    rw [hElO, hEl]
    exact (stepApbCr_out { addr := addrElevel, dw := 32 } rfl _ crIn).2 (by rw [hCrPaddr]; decide)
  have h14 : etO.1 = 0#32 := by
    rw [hEtO, hEt]
    exact (stepApbCr_out { addr := addrEtype, dw := 24 } rfl _ crIn).2 (by rw [hCrPaddr]; decide)
  have h15 : esO.1 = 0#32 := by
    rw [hEsO, hEs]
    exact (stepApbAcr_out { addr := addrEventSet, dw := 24 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h16 : ecO.1 = 0#32 := by
    rw [hEcO, hEc]
    exact (stepApbAcr_out { addr := addrEventClr, dw := 24 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  have h17 : prEvs = 0#32 := by
    rw [hPrEvs, hEvs]
    exact stepApbSr_prdata_ne { addr := addrEventStatus, dw := 32, srmask := 0xffffffff } _ evsIn
      (by rw [hEvsPaddr]; decide)
  have h18 : excO.1 = 0#32 := by
    rw [hExcO, hExc]
    exact (stepApbCr_out { addr := addrExtclock, dw := 24 } rfl _ crIn).2 (by rw [hCrPaddr]; decide)
  have h19 : fcO.1 = 0#32 := by
    rw [hFcO, hFc]
    exact (stepApbAcr_out { addr := addrFifoClr, dw := 4 } _ crIn).2.2 (by rw [hCrPaddr]; decide)
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change prGrp = 0x10000408#32
  have hG : prGrp = ((prA ||| prB) ||| ((prC ||| prD) ||| prE)) := hPrGrp
  have hA : prA = ((ctrlOut.1 ||| prCfg) ||| (confOut.1 ||| prFl)) := hPrA
  have hB : prB = ((t0O.1 ||| t1O.1) ||| (t2O.1 ||| t3O.1)) := hPrB
  have hC : prC = ((r0O.1 ||| r1O.1) ||| (r2O.1 ||| r3O.1)) := hPrC
  have hD : prD = ((elO.1 ||| etO.1) ||| (esO.1 ||| ecO.1)) := hPrD
  have hE : prE = (prEvs ||| (excO.1 ||| fcO.1)) := hPrE
  rw [hG, hA, hB, hC, hD, hE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19]
  rfl

private theorem mainGrpQdivIoIrqFn_cfginfo (st : MainQdivIoIrqState.qtype.interp)
    (rstn : BitVec 1) (pwdata : BitVec 32) (gOut gDir : BitVec 32) (trap : BitVec 4)
    (dbgPc : (QType.array (.bits 12) 4).interp) :
    (evalQFns mainGrpQdivIoIrqFn (st,
      (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()), gOut, gDir, trap, dbgPc, ()))).2.1 = 0#32 := by
  dsimp only [evalQFns, mainGrpQdivIoIrqFn, QFns.interp]
  apply qPeel (fun res : (QType.pair MainQdivIoIrqState.qtype MainQdivIoIrqOut.qtype).interp =>
    res.2.1 = 0#32)
  intro Q hQ
  refine qSL fun _ => qSnd fun inp_ hInp =>
    qBind fun crIn hCrIn =>
    qSB fun _ => qBind fun t0 h0 => qSL fun _ => qSnd fun o0 hO0 =>
    qSB fun _ => qBind fun t1 h1 => qSL fun _ => qSnd fun o1 hO1 =>
    qSB fun _ => qBind fun t2 h2 => qSL fun _ => qSnd fun o2 hO2 =>
    qSB fun _ => qBind fun t3 h3 => qSL fun _ => qSnd fun o3 hO3 =>
    qSB fun _ => qBind fun t4 h4 => qSL fun _ => qSnd fun o4 hO4 =>
    qSB fun _ => qBind fun t5 h5 => qSL fun _ => qSnd fun o5 hO5 =>
    qSB fun _ => qBind fun t6 h6 => qSL fun _ => qSnd fun o6 hO6 =>
    qSB fun _ => qBind fun t7 h7 => qSL fun _ => qSnd fun o7 hO7 =>
    qSB fun _ => qBind fun t8 h8 => qSL fun _ => qSnd fun o8 hO8 =>
    qSB fun _ => qBind fun t9 h9 => qSL fun _ => qSnd fun o9 hO9 =>
    qSB fun _ => qBind fun t10 h10 => qSL fun _ => qSnd fun o10 hO10 =>
    qSB fun _ => qBind fun t11 h11 => qSL fun _ => qSnd fun o11 hO11 =>
    qSB fun _ => qBind fun t12 h12 => qSL fun _ => qSnd fun o12 hO12 =>
    qSB fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun d0In hD0In => qBind fun d1In hD1In => qBind fun d2In hD2In => qBind fun d3In hD3In =>
    qSB fun _ => qBind fun tD0 hD0 => qSL fun _ => qSnd fun prD0 hPrD0 =>
    qSB fun _ => qBind fun tD1 hD1 => qSL fun _ => qSnd fun prD1 hPrD1 =>
    qSB fun _ => qBind fun tD2 hD2 => qSL fun _ => qSnd fun prD2 hPrD2 =>
    qSB fun _ => qBind fun tD3 hD3 => qSL fun _ => qSnd fun prD3 hPrD3 =>
    qLet fun prA hPrA => qLet fun prB hPrB => qLet fun prC hPrC =>
    qLet fun prD hPrD => qLet fun prGrp hPrGrp =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hCrP : crIn.2.1.2.1 = 0x004#12 := by rw [hCrIn, hInp]; rfl
  have hD0P : d0In.2.1.2.1 = 0x004#12 := by rw [hD0In, hInp]; rfl
  have hD1P : d1In.2.1.2.1 = 0x004#12 := by rw [hD1In, hInp]; rfl
  have hD2P : d2In.2.1.2.1 = 0x004#12 := by rw [hD2In, hInp]; rfl
  have hD3P : d3In.2.1.2.1 = 0x004#12 := by rw [hD3In, hInp]; rfl
  have z0 : o0.1 = 0#32 := by
    rw [hO0, h0]
    exact (stepApbCr_out { addr := addrQdiv0, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z1 : o1.1 = 0#32 := by
    rw [hO1, h1]
    exact (stepApbCr_out { addr := addrQdiv1, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z2 : o2.1 = 0#32 := by
    rw [hO2, h2]
    exact (stepApbCr_out { addr := addrQdiv2, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z3 : o3.1 = 0#32 := by
    rw [hO3, h3]
    exact (stepApbCr_out { addr := addrQdiv3, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z4 : o4.1 = 0#32 := by
    rw [hO4, h4]
    exact (stepApbCr_out { addr := addrSyncBypass, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z5 : o5.1 = 0#32 := by
    rw [hO5, h5]
    exact (stepApbCr_out { addr := addrIoOeInv, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z6 : o6.1 = 0#32 := by
    rw [hO6, h6]
    exact (stepApbCr_out { addr := addrIoOInv, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z7 : o7.1 = 0#32 := by
    rw [hO7, h7]
    exact (stepApbCr_out { addr := addrIoIInv, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z8 : o8.1 = 0#32 := by
    rw [hO8, h8]
    exact (stepApbCr_out { addr := addrIrqmask0, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z9 : o9.1 = 0#32 := by
    rw [hO9, h9]
    exact (stepApbCr_out { addr := addrIrqmask1, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z10 : o10.1 = 0#32 := by
    rw [hO10, h10]
    exact (stepApbCr_out { addr := addrIrqmask2, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z11 : o11.1 = 0#32 := by
    rw [hO11, h11]
    exact (stepApbCr_out { addr := addrIrqmask3, dw := 32 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have z12 : o12.1 = 0#32 := by
    rw [hO12, h12]
    exact (stepApbCr_out { addr := addrIrqEdge, dw := 4 } rfl _ crIn).2 (by rw [hCrP]; decide)
  have zd0 : prD0 = 0#32 := by
    rw [hPrD0, hD0]
    exact stepApbSr_prdata_ne { addr := addrDbg0, dw := 13, srmask := 0xffffffff } _ d0In
      (by rw [hD0P]; decide)
  have zd1 : prD1 = 0#32 := by
    rw [hPrD1, hD1]
    exact stepApbSr_prdata_ne { addr := addrDbg1, dw := 13, srmask := 0xffffffff } _ d1In
      (by rw [hD1P]; decide)
  have zd2 : prD2 = 0#32 := by
    rw [hPrD2, hD2]
    exact stepApbSr_prdata_ne { addr := addrDbg2, dw := 13, srmask := 0xffffffff } _ d2In
      (by rw [hD2P]; decide)
  have zd3 : prD3 = 0#32 := by
    rw [hPrD3, hD3]
    exact stepApbSr_prdata_ne { addr := addrDbg3, dw := 13, srmask := 0xffffffff } _ d3In
      (by rw [hD3P]; decide)
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change prGrp = 0#32
  have hG : prGrp = ((prA ||| prB) ||| (prC ||| prD)) := hPrGrp
  have hA : prA = ((o0.1 ||| o1.1) ||| (o2.1 ||| o3.1)) := hPrA
  have hB : prB = ((o4.1 ||| o5.1) ||| (o6.1 ||| o7.1)) := hPrB
  have hC : prC = ((o8.1 ||| o9.1) ||| (o10.1 ||| o11.1)) := hPrC
  have hD : prD = (o12.1 ||| ((prD0 ||| prD1) ||| (prD2 ||| prD3))) := hPrD
  rw [hG, hA, hB, hC, hD, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, zd0, zd1, zd2, zd3]
  rfl

private theorem mainGrpDmaFilterFn_cfginfo (st : MainDmaFilterState.qtype.interp)
    (rstn : BitVec 1) (pwdata : BitVec 32) (srEv : (QType.array (.bits 32) 6).interp) :
    (evalQFns mainGrpDmaFilterFn (st,
      (rstn, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()), srEv, ()))).2.1 = 0#32 := by
  dsimp only [evalQFns, mainGrpDmaFilterFn, QFns.interp]
  apply qPeel (fun res : (QType.pair MainDmaFilterState.qtype MainDmaFilterOut.qtype).interp =>
    res.2.1 = 0#32)
  intro Q hQ
  refine qSL fun _ => qSnd fun inp_ hInp =>
    qBind fun crIn hCrIn =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun dmMapSt _ => qBind fun tMap hMap => qSL fun _ => qSnd fun mapO hMapO =>
    qBind fun dmStatIn hStatIn => qBind fun dmStatSt _ =>
    qBind fun tStat hStat => qSL fun _ => qSnd fun prStat hPrStat =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qLet fun prGrp hPrGrp => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hMap0 : mapO.1 = 0#32 := by
    rw [hMapO, hMap]
    dsimp only [stepApbCrMulti, qZext32]
    apply qPeel
      (fun res : (QType.pair (ApbSfr2MultiState.qtype 32 6) (ApbCrMultiOut.qtype 32 6)).interp =>
      res.2.1 = 0#32)
    intro Q' hQ'
    refine qVar fun st_ _ => qVar fun cr_ hCr =>
      qBind fun sfrIn hSfrIn => qBind fun tup hTup =>
      qSL fun _ => qSnd fun sfrO hSfrO => qSB fun _ => qBind fun out_ hOut_ => ?_
    apply hQ'
    have hSfrInEq : sfrIn = (crIn.1, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()),
        crIn.2.2.1, BitVec.ofNat 12 addrDmareqMap,
        QType.default (.array (.bits 32) 6), QType.default (.array (.bits 32) 6), ()) := by
      have hApbs : crIn.2.1 = (1#1, 0x004#12, 1#1, 0#1, pwdata, ()) := by rw [hCrIn, hInp]; rfl
      rw [hSfrIn, hCr]
      change (crIn.1, crIn.2.1, crIn.2.2.1, BitVec.ofNat 12 addrDmareqMap,
        QType.default (.array (.bits 32) 6), QType.default (.array (.bits 32) 6), ()) = _
      rw [hApbs]; rfl
    have hM := stepApbSfr2Multi_prdata_ne_004 32 0 0xffffffff 0 6 addrDmareqMap
      (by intro k hk; match k, hk with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide
          | 3, _ => decide | 4, _ => decide | 5, _ => decide)
      st_ crIn.1 pwdata crIn.2.2.1
      (QType.default (.array (.bits 32) 6)) (QType.default (.array (.bits 32) 6))
    dsimp only [QEExpr.interp, QExpr.interp]
    rw [hOut_]
    change BitVec.zeroExtend 32 sfrO.1 = 0#32
    have hSfr0 : sfrO.1 = 0#32 := by rw [hSfrO, hTup, hSfrInEq]; exact hM
    rw [hSfr0]; rfl
  have hStat0 : prStat = 0#32 := by
    rw [hPrStat, hStat]
    dsimp only [stepApbSrMulti, qZext32]
    apply qPeel (fun res : (QType.pair (ApbSfr2MultiState.qtype 32 6) (.bits 32)).interp =>
      res.2 = 0#32)
    intro Q' hQ'
    refine qVar fun st_ _ => qVar fun si_ hSi => qBind fun sr0 _ =>
      qBind fun sfrIn hSfrIn => qBind fun tup hTup =>
      qSL fun _ => qSnd fun sfrO hSfrO => ?_
    apply hQ'
    have hSfrInEq : sfrIn = (dmStatIn.1, (1#1, 0x004#12, 1#1, 0#1, pwdata, ()),
        dmStatIn.2.2.1, BitVec.ofNat 12 addrDmareqStat,
        sr0, QType.default (.array (.bits 32) 6), ()) := by
      have hApbs : dmStatIn.2.1 = (1#1, 0x004#12, 1#1, 0#1, pwdata, ()) := by
        rw [hStatIn, hInp]; rfl
      rw [hSfrIn, hSi]
      change (dmStatIn.1, dmStatIn.2.1, dmStatIn.2.2.1, BitVec.ofNat 12 addrDmareqStat,
        sr0, QType.default (.array (.bits 32) 6), ()) = _
      rw [hApbs]; rfl
    have hM := stepApbSfr2Multi_prdata_ne_004 32 0 0xffffffff 0xffffffff 6 addrDmareqStat
      (by intro k hk; match k, hk with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide
          | 3, _ => decide | 4, _ => decide | 5, _ => decide)
      st_ dmStatIn.1 pwdata dmStatIn.2.2.1
      sr0 (QType.default (.array (.bits 32) 6))
    change BitVec.zeroExtend 32 sfrO.1 = 0#32
    have hSfr0 : sfrO.1 = 0#32 := by rw [hSfrO, hTup, hSfrInEq]; exact hM
    rw [hSfr0]; rfl
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change prGrp = 0#32
  have hG : prGrp = (mapO.1 ||| prStat) := hPrGrp
  rw [hG, hMap0, hStat0]; rfl

/-- APB read of `sfr_cfginfo` (`0x004`) through `qBioSfrBank` returns `0x10000408` (`pready = 1`,
`pslverr = 0`). -/
theorem bioSfrBank_cfginfo_readback (st : BioSfrBankState.qtype.interp)
    (inp : BioSfrBankIn.qtype.interp)
    (hPsel : qget(inp.apbs.psel) = 1#1)
    (hPaddr : qget(inp.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.apbs.penable) = 1#1)
    (hPwrite : qget(inp.apbs.pwrite) = 0#1) :
    (qBioSfrBank.stepFn st inp).2.1.1 = (0x10000408#32, 1#1, 0#1, ()) := by
  dsimp only [QSeqModule.stepFn, qBioSfrBank, mkSeq, bioSfrBankStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).interp =>
    res.2.1.1 = (0x10000408#32, 1#1, 0#1, ()))
  intro Q hQ
  refine qFst fun st_ _ => qSnd fun inp_ hInp =>
    qBind fun mainIn hMainIn => qLet fun mTup hMTup =>
    qSL fun _ => qSnd fun mainOut hMainOut =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change mainOut.1 = (0x10000408#32, 1#1, 0#1, ())
  rw [hMainOut, hMTup]
  dsimp only [QExpr.interp, QBinop.interp, mainSfrBankStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  have hMainApbs : mainIn.2.1 = (1#1, 0x004#12, 1#1, 0#1, inp.2.1.2.2.2.2.1, ()) := by
    have hA : mainIn.2.1 = inp.2.1 := by rw [hMainIn, hInp]; rfl
    rw [hA]
    rcases hT : inp.2.1 with ⟨ps, pa, pe, pw, pwd, ⟨⟩⟩
    have h1 : ps = 1#1 := by rw [← hPsel]; exact congrArg Prod.fst hT.symm
    have h2 : pa = 0x004#12 := by rw [← hPaddr]; exact congrArg (fun x => x.2.1) hT.symm
    have h3 : pe = 1#1 := by rw [← hPenable]; exact congrArg (fun x => x.2.2.1) hT.symm
    have h4 : pw = 0#1 := by rw [← hPwrite]; exact congrArg (fun x => x.2.2.2.1) hT.symm
    have h5 : pwd = inp.2.1.2.2.2.2.1 := congrArg (fun x => x.2.2.2.2.1) hT.symm
    rw [h1, h2, h3, h4, h5]
  apply qPeel (fun res : (QType.pair MainSfrState.qtype MainSfrOut.qtype).interp =>
    res.2.1 = (0x10000408#32, 1#1, 0#1, ()))
  intro Q' hQ'
  refine qSL fun _ => qSnd fun mIn hMIn =>
    qBind fun g1In hG1In => qBind fun g2In hG2In => qBind fun g3In hG3In =>
    qLet fun t1 hT1 => qSL fun _ => qSnd fun g1O hG1O =>
    qLet fun t2 hT2 => qSL fun _ => qSnd fun g2O hG2O =>
    qLet fun t3 hT3 => qSL fun _ => qSnd fun g3O hG3O =>
    qLet fun prd hPrd => qSB fun _ => qBind fun apbxO hApbxO => qBind fun mOut hMOut => ?_
  apply hQ'
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hMOut]
  change apbxO = (0x10000408#32, 1#1, 0#1, ())
  have h1 : g1O.1 = 0x10000408#32 := by
    rw [hG1O, hT1]
    have hEq : g1In = (mainIn.1, (1#1, 0x004#12, 1#1, 0#1, inp.2.1.2.2.2.2.1, ()),
        mainIn.2.2.1, mainIn.2.2.2.1, mainIn.2.2.2.2.1, mainIn.2.2.2.2.2.1, ()) := by
      rw [hG1In, hMIn]
      change (mainIn.1, mainIn.2.1, mainIn.2.2.1, mainIn.2.2.2.1,
        mainIn.2.2.2.2.1, mainIn.2.2.2.2.2.1, ()) = _
      rw [hMainApbs]; rfl
    dsimp only [QExpr.interp, QBinop.interp]
    rw [hEq]; exact mainGrpCoreFifoFn_cfginfo _ _ _ _ _ _ _
  have h2 : g2O.1 = 0#32 := by
    rw [hG2O, hT2]
    have hEq : g2In = (mainIn.1, (1#1, 0x004#12, 1#1, 0#1, inp.2.1.2.2.2.2.1, ()),
        mainIn.2.2.2.2.2.2.1, mainIn.2.2.2.2.2.2.2.1,
        mainIn.2.2.2.2.2.2.2.2.1, mainIn.2.2.2.2.2.2.2.2.2.1, ()) := by
      rw [hG2In, hMIn]
      change (mainIn.1, mainIn.2.1, mainIn.2.2.2.2.2.2.1, mainIn.2.2.2.2.2.2.2.1,
        mainIn.2.2.2.2.2.2.2.2.1, mainIn.2.2.2.2.2.2.2.2.2.1, ()) = _
      rw [hMainApbs]; rfl
    dsimp only [QExpr.interp, QBinop.interp]
    rw [hEq]; exact mainGrpQdivIoIrqFn_cfginfo _ _ _ _ _ _ _
  have h3 : g3O.1 = 0#32 := by
    rw [hG3O, hT3]
    have hEq : g3In = (mainIn.1, (1#1, 0x004#12, 1#1, 0#1, inp.2.1.2.2.2.2.1, ()),
        mainIn.2.2.2.2.2.2.2.2.2.2.1, ()) := by
      rw [hG3In, hMIn]
      change (mainIn.1, mainIn.2.1, mainIn.2.2.2.2.2.2.2.2.2.2.1, ()) = _
      rw [hMainApbs]; rfl
    dsimp only [QExpr.interp, QBinop.interp]; rw [hEq]; exact mainGrpDmaFilterFn_cfginfo _ _ _ _
  have hApbx : apbxO = (prd, 1#1, 0#1, ()) := hApbxO
  have hP : prd = ((g1O.1 ||| g2O.1) ||| g3O.1) := hPrd
  rw [hApbx, hP, h1, h2, h3]; rfl

private theorem bv10_xor40_slices (cfg : BitVec 10) :
    (cfg ^^^ 0x040#10).extractLsb' 0 2 = cfg.extractLsb' 0 2 ∧
    (cfg ^^^ 0x040#10).extractLsb' 2 1 = cfg.extractLsb' 2 1 ∧
    (cfg ^^^ 0x040#10).extractLsb' 3 2 = cfg.extractLsb' 3 2 ∧
    (cfg ^^^ 0x040#10).extractLsb' 5 1 = cfg.extractLsb' 5 1 ∧
    (cfg ^^^ 0x040#10).extractLsb' 7 1 = cfg.extractLsb' 7 1 ∧
    (cfg ^^^ 0x040#10).extractLsb' 8 2 = cfg.extractLsb' 8 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i hi; match i, hi with | 0, _ => simp | 1, _ => simp
  · ext i hi; match i, hi with | 0, _ => simp
  · ext i hi; match i, hi with | 0, _ => simp | 1, _ => simp
  · ext i hi; match i, hi with | 0, _ => simp
  · ext i hi; match i, hi with | 0, _ => simp
  · ext i hi; match i, hi with | 0, _ => simp | 1, _ => simp

private theorem mainGrpCoreFifoFn_disableFilterMem (st : MainCoreFifoState.qtype.interp)
    (inp : MainCoreFifoIn.qtype.interp) :
    (evalQFns mainGrpCoreFifoFn (st, inp)).2.2.2.2.2.2.2.2.2.2.2.1 =
      st.2.2.1.extractLsb' 7 1 := by
  dsimp only [evalQFns, mainGrpCoreFifoFn, QFns.interp]
  apply qPeel (fun res : (QType.pair MainCoreFifoState.qtype MainCoreFifoOut.qtype).interp =>
    res.2.2.2.2.2.2.2.2.2.2.2.1 = st.2.2.1.extractLsb' 7 1)
  intro Q hQ
  refine qFst fun st_ hSt => qSL fun _ =>
    qBind fun crIn _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun cfgSt hCfgSt => qBind fun tConf hConf => qSL fun _ => qSnd fun confOut hConfO =>
    qSL fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qLet fun cfgCr hCfgCr =>
    qSL fun _ => qSL fun _ => qSL fun _ => qBind fun out hOut => ?_
  apply hQ
  have hCr : confOut.2.1 = st.2.2.1 := by
    rw [hConfO, hConf]
    have h1 := (stepApbCr_out { addr := addrConfig, dw := 10 } rfl (.var cfgSt) crIn).1
    have hStEq : cfgSt.1 = st.2.2.1 := by rw [hCfgSt, hSt]; rfl
    exact h1.trans hStEq
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change cfgCr.extractLsb' 7 1 = st.2.2.1.extractLsb' 7 1
  have hC : cfgCr = confOut.2.1 := hCfgCr
  rw [hC, hCr]

/-- `qBioSfrBank.main.disableFilterMem` equals bit 7 of `sfr_config`. -/
theorem bioSfrBank_disableFilterMem (st : BioSfrBankState.qtype.interp)
    (inp : BioSfrBankIn.qtype.interp) :
    (qBioSfrBank.stepFn st inp).2.1.2.2.2.2.2.2.2.2.2.2.1 =
      qget(st.main.coreFifo.config).extractLsb' 7 1 := by
  dsimp only [QSeqModule.stepFn, qBioSfrBank, mkSeq, bioSfrBankStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).interp =>
    res.2.1.2.2.2.2.2.2.2.2.2.2.1 = qget(st.main.coreFifo.config).extractLsb' 7 1)
  intro Q hQ
  refine qFst fun st_ hSt => qSL fun _ => qBind fun mainIn _ =>
    qLet fun mTup hMTup => qSL fun _ => qSnd fun mainOut hMainOut =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change mainOut.2.2.2.2.2.2.2.2.2.2.1 = qget(st.main.coreFifo.config).extractLsb' 7 1
  rw [hMainOut, hMTup]
  dsimp only [QExpr.interp, QBinop.interp, mainSfrBankStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair MainSfrState.qtype MainSfrOut.qtype).interp =>
    res.2.2.2.2.2.2.2.2.2.2.2.1 = qget(st.main.coreFifo.config).extractLsb' 7 1)
  intro Q' hQ'
  refine qFst fun mSt hMSt => qSL fun _ =>
    qBind fun g1In _ => qSB fun _ => qSB fun _ =>
    qLet fun t1 hT1 => qSL fun _ => qSnd fun g1O hG1O =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSB fun _ => qSB fun _ => qBind fun mOut hMOut => ?_
  apply hQ'
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hMOut]
  change g1O.2.2.2.2.2.2.2.2.2.2.1 = qget(st.main.coreFifo.config).extractLsb' 7 1
  rw [hG1O, hT1]
  dsimp only [QExpr.interp, QBinop.interp]
  have h2 : mSt.1 = st.1.1 := by rw [hMSt, hSt]; rfl
  exact (mainGrpCoreFifoFn_disableFilterMem mSt.1 g1In).trans
    (congrArg (fun x : MainCoreFifoState.qtype.interp => x.2.2.1.extractLsb' 7 1) h2)

private theorem mainGrpCoreFifoFn_ignore_bit6 (st : MainCoreFifoState.qtype.interp)
    (inp : MainCoreFifoIn.qtype.interp) :
    let st' : MainCoreFifoState.qtype.interp :=
      qupd(st with config := qget(st.config) ^^^ 0x040#10)
    (evalQFns mainGrpCoreFifoFn (st', inp)).2 =
      qupd((evalQFns mainGrpCoreFifoFn (st, inp)).2 with
        prdata := (evalQFns mainGrpCoreFifoFn (st', inp)).2.1,
        disableFilterPeri := (evalQFns mainGrpCoreFifoFn (st', inp)).2.2.2.2.2.2.2.2.2.2.1) := by
  intro st'
  generalize hO1 : (evalQFns mainGrpCoreFifoFn (st, inp)).2 = o1
  apply qPeelAny (fun res2 : (QType.pair MainCoreFifoState.qtype MainCoreFifoOut.qtype).interp =>
    res2.2 = qupd(o1 with prdata := res2.2.1, disableFilterPeri := res2.2.2.2.2.2.2.2.2.2.2.1))
    (evalQFns mainGrpCoreFifoFn (st', inp))
  intro Q2 hQ2
  dsimp only [evalQFns, mainGrpCoreFifoFn, QFns.interp]
  refine qFst fun st2 hSt2 => qSnd fun inp2 hInp2 =>
    qBind fun crIn2 hCrIn2 => qBind fun ctrlIn2 hCtrlIn2 =>
    qBind fun tCtrl2 hCtrl2 => qSL fun _ => qSnd fun ctrlOut2 hCtrlO2 =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun cfgSt2 hCfgSt2 => qBind fun tConf2 hConf2 => qSL fun _ => qSnd fun confOut2 hConfO2 =>
    qSL fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun tT02 hT02 => qSL fun _ => qSnd fun t0O2 hT0O2 =>
    qBind fun tT12 hT12 => qSL fun _ => qSnd fun t1O2 hT1O2 =>
    qBind fun tT22 hT22 => qSL fun _ => qSnd fun t2O2 hT2O2 =>
    qBind fun tT32 hT32 => qSL fun _ => qSnd fun t3O2 hT3O2 =>
    qBind fun r0In2 hR0In2 => qBind fun r1In2 hR1In2 =>
    qBind fun r2In2 hR2In2 => qBind fun r3In2 hR3In2 =>
    qBind fun tR02 hR02 => qSL fun _ => qSnd fun r0O2 hR0O2 =>
    qBind fun tR12 hR12 => qSL fun _ => qSnd fun r1O2 hR1O2 =>
    qBind fun tR22 hR22 => qSL fun _ => qSnd fun r2O2 hR2O2 =>
    qBind fun tR32 hR32 => qSL fun _ => qSnd fun r3O2 hR3O2 =>
    qBind fun elSt2 hElSt2 => qBind fun tEl2 hEl2 => qSL fun _ => qSnd fun elO2 hElO2 =>
    qBind fun etSt2 hEtSt2 => qBind fun tEt2 hEt2 => qSL fun _ => qSnd fun etO2 hEtO2 =>
    qBind fun tEs2 hEs2 => qSL fun _ => qSnd fun esO2 hEsO2 =>
    qBind fun tEc2 hEc2 => qSL fun _ => qSnd fun ecO2 hEcO2 =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun excSt2 hExcSt2 => qBind fun tExc2 hExc2 => qSL fun _ => qSnd fun excO2 hExcO2 =>
    qBind fun tFc2 hFc2 => qSL fun _ => qSnd fun fcO2 hFcO2 =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun prGrp2 _ =>
    qSB fun _ =>
    qLet fun cCr2 hCCr2 => qLet fun cfgCr2 hCfgCr2 => qLet fun elCr2 hElCr2 =>
    qLet fun etCr2 hEtCr2 => qLet fun exCr2 hExCr2 => qBind fun out2 hOut2 => ?_
  apply hQ2
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [← hO1]
  dsimp only [evalQFns, mainGrpCoreFifoFn, QFns.interp]
  apply qPeel (fun res1 : (QType.pair MainCoreFifoState.qtype MainCoreFifoOut.qtype).interp =>
    out2 = qupd(res1.2 with prdata := out2.1, disableFilterPeri := out2.2.2.2.2.2.2.2.2.2.1))
  intro Q1 hQ1
  refine qFst fun st1 hSt1 => qSnd fun inp1 hInp1 =>
    qBind fun crIn1 hCrIn1 => qBind fun ctrlIn1 hCtrlIn1 =>
    qBind fun tCtrl1 hCtrl1 => qSL fun _ => qSnd fun ctrlOut1 hCtrlO1 =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun cfgSt1 hCfgSt1 => qBind fun tConf1 hConf1 => qSL fun _ => qSnd fun confOut1 hConfO1 =>
    qSL fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun tT01 hT01 => qSL fun _ => qSnd fun t0O1 hT0O1 =>
    qBind fun tT11 hT11 => qSL fun _ => qSnd fun t1O1 hT1O1 =>
    qBind fun tT21 hT21 => qSL fun _ => qSnd fun t2O1 hT2O1 =>
    qBind fun tT31 hT31 => qSL fun _ => qSnd fun t3O1 hT3O1 =>
    qBind fun r0In1 hR0In1 => qBind fun r1In1 hR1In1 =>
    qBind fun r2In1 hR2In1 => qBind fun r3In1 hR3In1 =>
    qBind fun tR01 hR01 => qSL fun _ => qSnd fun r0O1 hR0O1 =>
    qBind fun tR11 hR11 => qSL fun _ => qSnd fun r1O1 hR1O1 =>
    qBind fun tR21 hR21 => qSL fun _ => qSnd fun r2O1 hR2O1 =>
    qBind fun tR31 hR31 => qSL fun _ => qSnd fun r3O1 hR3O1 =>
    qBind fun elSt1 hElSt1 => qBind fun tEl1 hEl1 => qSL fun _ => qSnd fun elO1 hElO1 =>
    qBind fun etSt1 hEtSt1 => qBind fun tEt1 hEt1 => qSL fun _ => qSnd fun etO1 hEtO1 =>
    qBind fun tEs1 hEs1 => qSL fun _ => qSnd fun esO1 hEsO1 =>
    qBind fun tEc1 hEc1 => qSL fun _ => qSnd fun ecO1 hEcO1 =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun excSt1 hExcSt1 => qBind fun tExc1 hExc1 => qSL fun _ => qSnd fun excO1 hExcO1 =>
    qBind fun tFc1 hFc1 => qSL fun _ => qSnd fun fcO1 hFcO1 =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun prGrp1 _ =>
    qSB fun _ =>
    qLet fun cCr1 hCCr1 => qLet fun cfgCr1 hCfgCr1 => qLet fun elCr1 hElCr1 =>
    qLet fun etCr1 hEtCr1 => qLet fun exCr1 hExCr1 => qBind fun out1 hOut1 => ?_
  apply hQ1
  subst st1; subst st2; subst inp1; subst inp2
  rcases st with ⟨s0, s1, cfg, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, ⟨⟩⟩
  have eCrIn : crIn2 = crIn1 := by rw [hCrIn2, hCrIn1]
  have eCtrlIn : ctrlIn2 = ctrlIn1 := by rw [hCtrlIn2, hCtrlIn1]
  have eR0In : r0In2 = r0In1 := by rw [hR0In2, hR0In1]
  have eR1In : r1In2 = r1In1 := by rw [hR1In2, hR1In1]
  have eR2In : r2In2 = r2In1 := by rw [hR2In2, hR2In1]
  have eR3In : r3In2 = r3In1 := by rw [hR3In2, hR3In1]
  have eCtrlO : ctrlOut2 = ctrlOut1 := by rw [hCtrlO2, hCtrl2, hCtrlO1, hCtrl1, eCtrlIn]; rfl
  have eT0O : t0O2 = t0O1 := by rw [hT0O2, hT02, hT0O1, hT01, eCrIn]; rfl
  have eT1O : t1O2 = t1O1 := by rw [hT1O2, hT12, hT1O1, hT11, eCrIn]; rfl
  have eT2O : t2O2 = t2O1 := by rw [hT2O2, hT22, hT2O1, hT21, eCrIn]; rfl
  have eT3O : t3O2 = t3O1 := by rw [hT3O2, hT32, hT3O1, hT31, eCrIn]; rfl
  have eR0O : r0O2 = r0O1 := by rw [hR0O2, hR02, hR0O1, hR01, eR0In]; rfl
  have eR1O : r1O2 = r1O1 := by rw [hR1O2, hR12, hR1O1, hR11, eR1In]; rfl
  have eR2O : r2O2 = r2O1 := by rw [hR2O2, hR22, hR2O1, hR21, eR2In]; rfl
  have eR3O : r3O2 = r3O1 := by rw [hR3O2, hR32, hR3O1, hR31, eR3In]; rfl
  have eElO : elO2 = elO1 := by
    have hS : elSt2 = elSt1 := by rw [hElSt2, hElSt1]; rfl
    rw [hElO2, hEl2, hElO1, hEl1, hS, eCrIn]
  have eEtO : etO2 = etO1 := by
    have hS : etSt2 = etSt1 := by rw [hEtSt2, hEtSt1]; rfl
    rw [hEtO2, hEt2, hEtO1, hEt1, hS, eCrIn]
  have eEsO : esO2 = esO1 := by rw [hEsO2, hEs2, hEsO1, hEs1, eCrIn]; rfl
  have eEcO : ecO2 = ecO1 := by rw [hEcO2, hEc2, hEcO1, hEc1, eCrIn]; rfl
  have eExcO : excO2 = excO1 := by
    have hS : excSt2 = excSt1 := by rw [hExcSt2, hExcSt1]; rfl
    rw [hExcO2, hExc2, hExcO1, hExc1, hS, eCrIn]
  have eFcO : fcO2 = fcO1 := by rw [hFcO2, hFc2, hFcO1, hFc1, eCrIn]; rfl
  have eCCr : cCr2 = cCr1 := by rw [hCCr2, hCCr1, eCtrlO]
  have eElCr : elCr2 = elCr1 := by rw [hElCr2, hElCr1, eElO]
  have eEtCr : etCr2 = etCr1 := by rw [hEtCr2, hEtCr1, eEtO]
  have eExCr : exCr2 = exCr1 := by rw [hExCr2, hExCr1, eExcO]
  have hCfg1 : cfgCr1 = cfg := by
    have h1 : cfgCr1 = confOut1.2.1 := hCfgCr1
    have h2 : cfgSt1.1 = cfg := by rw [hCfgSt1]; rfl
    rw [h1, hConfO1, hConf1]
    exact (stepApbCr_out { addr := addrConfig, dw := 10 } rfl (.var cfgSt1) crIn1).1.trans h2
  have hCfg2 : cfgCr2 = cfg ^^^ 0x040#10 := by
    have h1 : cfgCr2 = confOut2.2.1 := hCfgCr2
    have h2 : cfgSt2.1 = cfg ^^^ 0x040#10 := by rw [hCfgSt2]; rfl
    rw [h1, hConfO2, hConf2]
    exact (stepApbCr_out { addr := addrConfig, dw := 10 } rfl (.var cfgSt2) crIn2).1.trans h2
  have hSl := bv10_xor40_slices cfg
  have h1 : out1 = (prGrp1, cCr1.extractLsb' 0 4, cCr1.extractLsb' 4 4, cCr1.extractLsb' 8 4,
      ctrlOut1.2.2.1, cfg.extractLsb' 0 2, cfg.extractLsb' 2 1, cfg.extractLsb' 3 2,
      cfg.extractLsb' 5 1, cfg.extractLsb' 6 1, cfg.extractLsb' 7 1, cfg.extractLsb' 8 2,
      out1.2.2.2.2.2.2.2.2.2.2.2.2) := by rw [hOut1, hCfg1]; rfl
  have h2 : out2 = (prGrp2, cCr1.extractLsb' 0 4, cCr1.extractLsb' 4 4, cCr1.extractLsb' 8 4,
      ctrlOut1.2.2.1, (cfg ^^^ 0x040#10).extractLsb' 0 2, (cfg ^^^ 0x040#10).extractLsb' 2 1,
      (cfg ^^^ 0x040#10).extractLsb' 3 2, (cfg ^^^ 0x040#10).extractLsb' 5 1,
      (cfg ^^^ 0x040#10).extractLsb' 6 1, (cfg ^^^ 0x040#10).extractLsb' 7 1,
      (cfg ^^^ 0x040#10).extractLsb' 8 2, out1.2.2.2.2.2.2.2.2.2.2.2.2) := by
    rw [hOut2, hOut1, eCtrlO, eT0O, eT1O, eT2O, eT3O, eR0O, eR1O, eR2O, eR3O,
      eEsO, eEcO, eFcO, eCCr, eElCr, eEtCr, eExCr, hCfg2]; rfl
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [h2, h1, hSl.1, hSl.2.1, hSl.2.2.1, hSl.2.2.2.1, hSl.2.2.2.2.1, hSl.2.2.2.2.2]
  rfl

/-- Flipping `sfr_config[6]` (`disable_filter_peri`) preserves `pages` and every field of
`qBioSfrBank.main` other than `apbx` and `disableFilterPeri`. -/
theorem bioSfrBank_ignore_bit6 (st : BioSfrBankState.qtype.interp)
    (inp : BioSfrBankIn.qtype.interp) :
    let st' : BioSfrBankState.qtype.interp := qupd(st with main :=
      qupd(qget(st.main) with coreFifo :=
        qupd(qget(st.main.coreFifo) with config := qget(st.main.coreFifo.config) ^^^ 0x040#10)))
    (qBioSfrBank.stepFn st' inp).2.2.1 = (qBioSfrBank.stepFn st inp).2.2.1 ∧
    (qBioSfrBank.stepFn st' inp).2.1 = qupd((qBioSfrBank.stepFn st inp).2.1 with
      apbx := (qBioSfrBank.stepFn st' inp).2.1.1,
      disableFilterPeri := (qBioSfrBank.stepFn st' inp).2.1.2.2.2.2.2.2.2.2.2.1) := by
  let st' : BioSfrBankState.qtype.interp := qupd(st with main :=
    qupd(qget(st.main) with coreFifo :=
      qupd(qget(st.main.coreFifo) with config := qget(st.main.coreFifo.config) ^^^ 0x040#10)))
  have hPeel : ∀ (s : BioSfrBankState.qtype.interp),
      ∃ (mainIn : MainSfrIn.qtype.interp),
        mainIn = (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2.1, inp.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.2.2.2.2.2.1, ()) ∧
        (qBioSfrBank.stepFn s inp).2.1 = (qBioMainSfrBank.stepFn s.1 mainIn).2 ∧
        (qBioSfrBank.stepFn s inp).2.2.1 =
          QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 0,
              (0#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 0,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 0, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 1,
              (1#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 1,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 1, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 2,
              (2#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 2,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 2, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 3,
              (3#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 3,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 3, inp.2.2.2.2.2.2.1, ()))).2 .nil))) := by
    intro s
    dsimp only [QSeqModule.stepFn, qBioSfrBank, mkSeq, bioSfrBankStepFn]
    rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    apply qPeel (fun res : (QType.pair BioSfrBankState.qtype BioSfrBankOut.qtype).interp =>
      ∃ (mainIn : MainSfrIn.qtype.interp),
        mainIn = (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2.1, inp.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.2.2.2.1, inp.2.2.2.2.2.2.2.2.2.2.1,
          inp.2.2.2.2.2.2.2.2.2.2.2.1, ()) ∧
        res.2.1 = (qBioMainSfrBank.stepFn s.1 mainIn).2 ∧
        res.2.2.1 =
          QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 0,
              (0#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 0,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 0, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 1,
              (1#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 1,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 1, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 2,
              (2#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 2,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 2, inp.2.2.2.2.2.2.1, ()))).2
          (QVec.cons (evalQFns aliasSfrBankStepFn (s.2.1.getD (QType.default AliasSfrState.qtype) 3,
              (3#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 3,
               inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 3, inp.2.2.2.2.2.2.1, ()))).2 .nil))))
    intro Q hQ
    refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
      qBind fun mainIn hMainIn => qLet fun mTup hMTup =>
      qSL fun _ => qSnd fun mainOut hMainOut =>
      qBind fun p0In hP0In => qBind fun p1In hP1In =>
      qBind fun p2In hP2In => qBind fun p3In hP3In =>
      qLet fun t0 hT0 => qSL fun _ => qSnd fun p0O hP0O =>
      qLet fun t1 hT1 => qSL fun _ => qSnd fun p1O hP1O =>
      qLet fun t2 hT2 => qSL fun _ => qSnd fun p2O hP2O =>
      qLet fun t3 hT3 => qSL fun _ => qSnd fun p3O hP3O =>
      qSB fun _ => qBind fun out hOut => ?_
    apply hQ
    refine ⟨mainIn, ?_, ?_, ?_⟩
    · rw [hMainIn, hInp]; rfl
    · dsimp only [QEExpr.interp, QExpr.interp]
      rw [hOut]
      change mainOut = (qBioMainSfrBank.stepFn s.1 mainIn).2
      rw [hMainOut, hMTup, hSt]; rfl
    · dsimp only [QEExpr.interp, QExpr.interp]
      rw [hOut]
      change QVec.cons p0O (QVec.cons p1O (QVec.cons p2O (QVec.cons p3O .nil))) = _
      have eP0 : p0In = (0#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 0,
          inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 0, inp.2.2.2.2.2.2.1, ()) := by
        rw [hP0In, hInp]; rfl
      have eP1 : p1In = (1#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 1,
          inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 1, inp.2.2.2.2.2.2.1, ()) := by
        rw [hP1In, hInp]; rfl
      have eP2 : p2In = (2#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 2,
          inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 2, inp.2.2.2.2.2.2.1, ()) := by
        rw [hP2In, hInp]; rfl
      have eP3 : p3In = (3#2, inp.1, inp.2.2.1.getD (QType.default ApbSlaveIn.qtype) 3,
          inp.2.2.2.2.1, inp.2.2.2.2.2.1.getD 0#32 3, inp.2.2.2.2.2.2.1, ()) := by
        rw [hP3In, hInp]; rfl
      rw [hP0O, hT0, hP1O, hT1, hP2O, hT2, hP3O, hT3, hSt, eP0, eP1, eP2, eP3]; rfl
  rcases hPeel st with ⟨mIn1, hMIn1, hM1, hP1⟩
  rcases hPeel st' with ⟨mIn2, hMIn2, hM2, hP2⟩
  have hMInEq : mIn2 = mIn1 := hMIn2.trans hMIn1.symm
  have hPagesEq : (qBioSfrBank.stepFn st' inp).2.2.1 = (qBioSfrBank.stepFn st inp).2.2.1 := by
    have hPSt : st'.2.1 = st.2.1 := by rcases st with ⟨_, _, ⟨⟩⟩; rfl
    rw [hP2, hP1, hPSt]
  refine ⟨hPagesEq, ?_⟩
  rw [hM1, hM2, hMInEq]
  have hMainIg : ∀ (ms : MainSfrState.qtype.interp) (mIn : MainSfrIn.qtype.interp),
      let ms' : MainSfrState.qtype.interp := qupd(ms with coreFifo :=
        qupd(qget(ms.coreFifo) with config := qget(ms.coreFifo.config) ^^^ 0x040#10))
      (qBioMainSfrBank.stepFn ms' mIn).2 =
        qupd((qBioMainSfrBank.stepFn ms mIn).2 with
          apbx := (qBioMainSfrBank.stepFn ms' mIn).2.1,
          disableFilterPeri := (qBioMainSfrBank.stepFn ms' mIn).2.2.2.2.2.2.2.2.2.2.1) := by
    intro ms mIn ms'
    generalize hO1 : (qBioMainSfrBank.stepFn ms mIn).2 = o1
    apply qPeelAny (fun res2 : (QType.pair MainSfrState.qtype MainSfrOut.qtype).interp =>
      res2.2 = qupd(o1 with
        apbx := res2.2.1, disableFilterPeri := res2.2.2.2.2.2.2.2.2.2.2.1))
      (qBioMainSfrBank.stepFn ms' mIn)
    intro Q2 hQ2
    dsimp only [QSeqModule.stepFn, qBioMainSfrBank, mkSeq, mainSfrBankStepFn]
    repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    refine qFst fun st2 hSt2 => qSnd fun inp2 hInp2 =>
      qBind fun g1In2 hG1In2 => qBind fun g2In2 hG2In2 => qBind fun g3In2 hG3In2 =>
      qLet fun t12 hT12 => qSL fun _ => qSnd fun g1O2 hG1O2 =>
      qLet fun t22 hT22 => qSL fun _ => qSnd fun g2O2 hG2O2 =>
      qLet fun t32 hT32 => qSL fun _ => qSnd fun g3O2 hG3O2 =>
      qSL fun _ => qSB fun _ => qBind fun apbx2 _ => qBind fun out2 hOut2 => ?_
    apply hQ2
    dsimp only [QEExpr.interp, QExpr.interp]
    rw [← hO1]
    dsimp only [QSeqModule.stepFn, qBioMainSfrBank, mkSeq, mainSfrBankStepFn]
    repeat rw [FastWf.bindQFns_interp]
    dsimp only [QFns.interp]
    apply qPeel (fun res1 : (QType.pair MainSfrState.qtype MainSfrOut.qtype).interp =>
      out2 = qupd(res1.2 with apbx := out2.1, disableFilterPeri := out2.2.2.2.2.2.2.2.2.2.1))
    intro Q1 hQ1
    refine qFst fun st1 hSt1 => qSnd fun inp1 hInp1 =>
      qBind fun g1In1 hG1In1 => qBind fun g2In1 hG2In1 => qBind fun g3In1 hG3In1 =>
      qLet fun t11 hT11 => qSL fun _ => qSnd fun g1O1 hG1O1 =>
      qLet fun t21 hT21 => qSL fun _ => qSnd fun g2O1 hG2O1 =>
      qLet fun t31 hT31 => qSL fun _ => qSnd fun g3O1 hG3O1 =>
      qSL fun _ => qSB fun _ => qBind fun apbx1 _ => qBind fun out1 hOut1 => ?_
    apply hQ1
    have eInp : inp2 = inp1 := by rw [hInp2, hInp1]
    have eG1In : g1In2 = g1In1 := by rw [hG1In2, hG1In1, eInp]
    have eG2In : g2In2 = g2In1 := by rw [hG2In2, hG2In1, eInp]
    have eG3In : g3In2 = g3In1 := by rw [hG3In2, hG3In1, eInp]
    have eSt2 : st2.2.1 = st1.2.1 ∧ st2.2.2.1 = st1.2.2.1 := by
      rw [hSt2, hSt1]; rcases ms with ⟨_, _, _, ⟨⟩⟩; exact ⟨rfl, rfl⟩
    have eG2O : g2O2 = g2O1 := by
      rw [hG2O2, hT22, hG2O1, hT21, eG2In]
      change (evalQFns mainGrpQdivIoIrqFn (st2.2.1, g2In1)).2 =
             (evalQFns mainGrpQdivIoIrqFn (st1.2.1, g2In1)).2
      rw [eSt2.1]
    have eG3O : g3O2 = g3O1 := by
      rw [hG3O2, hT32, hG3O1, hT31, eG3In]
      change (evalQFns mainGrpDmaFilterFn (st2.2.2.1, g3In1)).2 =
             (evalQFns mainGrpDmaFilterFn (st1.2.2.1, g3In1)).2
      rw [eSt2.2]
    have eG1O : g1O2 = qupd(g1O1 with prdata := g1O2.1,
        disableFilterPeri := g1O2.2.2.2.2.2.2.2.2.2.1) := by
      rw [hG1O2, hT12, hG1O1, hT11, eG1In, hSt2, hSt1]
      rcases ms with ⟨cf, _, _, ⟨⟩⟩
      exact mainGrpCoreFifoFn_ignore_bit6 cf g1In1
    dsimp only [QEExpr.interp, QExpr.interp]
    rw [hOut2, hOut1, eG2O, eG3O, eG1O]
    rcases g1O1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨⟩⟩
    rfl
  have hMSt : st'.1 =
      let m := st.1
      qupd(m with coreFifo :=
        qupd(qget(m.coreFifo) with config := qget(m.coreFifo.config) ^^^ 0x040#10)) := by
    rcases st with ⟨_, _, ⟨⟩⟩; rfl
  rw [hMSt]
  exact hMainIg st.1 mIn1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
