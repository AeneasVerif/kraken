/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core3Ops
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside p25519Words getSReg setSReg)

@[expose] public section

/-! ## 1. Core 3 Witness, Exact IO Trace & Strict PC-Uniformity -/

structure Core3CombRound where
  dblX : L32
  dblY : L32
  dblH' : L32
  hiIdx : Fin 32
  hiNeg : Bool
  hiE : L32
  hiH : L32
  loIdx : Fin 32
  loNeg : Bool

def Core3CombRound.Valid (r : Core3CombRound) : Prop :=
  r.dblX.length = 8 ∧ r.dblY.length = 8 ∧ r.dblH'.length = 8 ∧
  r.hiE.length = 8 ∧ r.hiH.length = 8

structure Core3SgRound where
  u : W32
  v : W32
  q : W32
  r : W32

structure Core3Witness where
  initE : L32
  initH : L32
  initLoIdx : Fin 32
  initLoNeg : Bool
  combRounds : List Core3CombRound
  zFolded : L32
  sgRounds : List Core3SgRound
  u20 : W32
  v20 : W32

def Core3Witness.Valid (w : Core3Witness) : Prop :=
  w.initE.length = 8 ∧ w.initH.length = 8 ∧ w.combRounds.length = 21 ∧
  (∀ r ∈ w.combRounds, r.Valid) ∧ w.zFolded.length = 8 ∧ w.sgRounds.length = 19

noncomputable def mkCombCmd (h : Fin 2) (idx : Fin 32) (neg : Bool) : W32 :=
  (if neg then 0x80000000#32 else 0#32) ||| w32 (32 * (32 * h.val + idx.val))

noncomputable def c3SgN (rem : Nat) : Nat := min (rem / 2 + 2) 8

noncomputable def c3Phase1InitTr (w : Core3Witness) : IoTr :=
  let t21 := reduce512_8 (win4Mul16 w.initE w.initH)
  let cLo21 := reduce512_8 (win4Mul16 t21 (coreTblWords 3 0 w.initLoIdx))
  let cmd21 := mkCombCmd 0 w.initLoIdx w.initLoNeg
  let pop18 := (w.initE.map fun v =>
    [(0x662#32, .fifoPop 2 v), (0x664#32, .pure), (0x666#32, .pure),
     (0x668#32, .pure), (0x66a#32, .pure)]).flatten
  purePcs ([0x0, 0x4, 0x654, 0x658, 0x65a].map w32) ++
  c3WaitEvTr 1#32 ++
  purePcs ([0x65c, 0x65e, 0x660].map w32) ++ pop18 ++
  purePcs ([0x66c, 0x66e].map w32) ++ c3PopX19Tr w.initH ++
  [(0x670#32, .pure), (0x672#32, .evSet 4#24), (0x674#32, .pure),
   (0x676#32, .pure), (0x678#32, .pure), (0x67a#32, .pure)] ++
  feMulTr 3 ++ [(0x67c#32, .pure)] ++ c3MaddS1Tr cmd21 cLo21 ++
  [(0x67e#32, .pure), (0x680#32, .pure)]

noncomputable def c3CombRoundTr (r : Core3CombRound) : IoTr :=
  let xy := pfAdd8 r.dblX r.dblY
  let s := reduce512_8 (win4Mul16 xy xy)
  let eNeg := pfSub8 s r.dblH'
  let tDbl := reduce512_8 (win4Mul16 eNeg r.dblH')
  let cmdHi := mkCombCmd 1 r.hiIdx r.hiNeg
  let cHi := reduce512_8 (win4Mul16 tDbl (coreTblWords 3 1 r.hiIdx))
  let tHi := reduce512_8 (win4Mul16 r.hiH r.hiE)
  let cmdLo := mkCombCmd 0 r.loIdx r.loNeg
  let cLo := reduce512_8 (win4Mul16 tHi (coreTblWords 3 0 r.loIdx))
  [(0x682#32, BioIoOp.pure), (0x684#32, .pure)] ++ c3WaitEvTr 1#32 ++
  [(0x686#32, BioIoOp.pure), (0x688#32, .pure)] ++ c3WaitEvTr 2#32 ++
  [(0x68a#32, BioIoOp.pure), (0x68c#32, .pure)] ++ c3AddX18X19Tr r.dblX r.dblY ++
  [(0x68e#32, BioIoOp.pure), (0x690#32, .evSet 8#24), (0x692#32, .pure), (0x694#32, .pure)] ++
  feSqrTr 3 ++
  [(0x696#32, BioIoOp.pure), (0x698#32, .pure), (0x69a#32, .pure)] ++
  c3SubPopX19PushX17Tr s r.dblH' ++
  [(0x69c#32, BioIoOp.pure), (0x69e#32, .pure), (0x6a0#32, .pure), (0x6a2#32, .pure)] ++
  feMulTr 3 ++ [(0x6a4#32, BioIoOp.pure)] ++ c3MaddS1Tr cmdHi cHi ++
  [(0x6a6#32, BioIoOp.pure), (0x6a8#32, .pure)] ++ c3WaitEvTr 1#32 ++
  [(0x6aa#32, BioIoOp.pure), (0x6ac#32, .pure)] ++ c3PopX16Tr r.hiE ++
  [(0x6ae#32, BioIoOp.pure), (0x6b0#32, .pure)] ++ c3WaitEvTr 2#32 ++
  [(0x6b2#32, BioIoOp.pure), (0x6b4#32, .pure), (0x6b6#32, .pure)] ++
  feMulAFifoTr 3 r.hiH ++
  [(0x6b8#32, BioIoOp.pure)] ++ c3MaddS1Tr cmdLo cLo ++
  purePcs ([0x6ba, 0x6bc, 0x6be, 0x6c0].map w32)

noncomputable def c3Phase4InitTr (zFolded : L32) : IoTr :=
  [(0x6c2#32, BioIoOp.pure), (0x6c4#32, .pure), (0x6c6#32, .pure)] ++ c3WaitEvTr 8#32 ++
  [(0x6c8#32, BioIoOp.pure), (0x6ca#32, .pure)] ++ c3PopX19Tr zFolded ++
  purePcs ([0x6cc, 0x6ce, 0x6d0, 0x6d2, 0x6d4, 0x6d6, 0x6d8, 0x6da, 0x6dc, 0x6de,
    0x6e0, 0x6e2, 0x6e4, 0x6e6, 0x6e8].map w32)

noncomputable def c3SgRoundStep (rem : Nat) (f g : L32) (sr : Core3SgRound) :
    IoTr × L32 × L32 :=
  let n := c3SgN rem
  let f0' := sgLimb0 sr.u sr.v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
  let g0' := sgLimb0 sr.q sr.r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
  let fUpd := sgUpdateFg sr.u sr.v (f.take (n + 1)) (g.take (n + 1))
  let gUpd := sgUpdateFg sr.q sr.r (f.take (n + 1)) (g.take (n + 1))
  let clampPc := if rem / 2 + 2 < 8 then [] else [(0x71e#32, BioIoOp.pure)]
  let cpyTr := purePcs ((List.replicate (n + 1)
    [0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e]).flatten.map w32)
  let tr : IoTr :=
    [(0x6ea#32, BioIoOp.fifoPop 3 sr.u), (0x6ec#32, .fifoPop 3 sr.v),
     (0x6ee#32, .pure), (0x6f0#32, .pure), (0x6f2#32, .pure), (0x6f4#32, .pure),
     (0x6f8#32, .pure), (0x6fa#32, .pure), (0x6fc#32, .pure)] ++
    sgLimb0Tr ++
    [(0x6fe#32, BioIoOp.fifoPush 2 f0'), (0x700#32, .pure), (0x702#32, .pure),
     (0x704#32, .fifoPop 3 sr.q), (0x706#32, .fifoPop 3 sr.r), (0x708#32, .pure)] ++
    sgLimb0Tr ++
    [(0x70a#32, BioIoOp.fifoPush 2 g0')] ++
    purePcs ([0x70c, 0x70e, 0x710, 0x712, 0x716, 0x718, 0x71a].map w32) ++
    clampPc ++
    purePcs ([0x720, 0x722, 0x724, 0x726, 0x728, 0x72a, 0x72c].map w32) ++
    sgUpdateFgTr n ++
    purePcs ([0x72e, 0x730, 0x732, 0x734, 0x736, 0x738, 0x73a].map w32) ++
    sgUpdateFgTr n ++
    purePcs ([0x73c, 0x73e, 0x740, 0x742].map w32) ++
    cpyTr ++ [(0x752#32, BioIoOp.pure)]
  (tr, fUpd ++ f.drop (n + 1), gUpd ++ g.drop (n + 1))

noncomputable def c3SgLoopTrace (f g : L32) :
    List Core3SgRound → IoTr × L32 × L32
  | [] => ([], f, g)
  | sr :: rest =>
    let (tr1, f1, g1) := c3SgRoundStep (rest.length + 1) f g sr
    let (tr2, f2, g2) := c3SgLoopTrace f1 g1 rest
    (tr1 ++ tr2, f2, g2)

noncomputable def c3SgLastTr (f g : L32)
    (u20 v20 : W32) : IoTr :=
  let fSign := (sgUpdateFg u20 v20 (f.take 3) (g.take 3)).getLastD 0#32
  [(0x6ea#32, BioIoOp.fifoPop 3 u20), (0x6ec#32, .fifoPop 3 v20),
   (0x6ee#32, .pure), (0x6f0#32, .pure), (0x6f2#32, .pure), (0x6f4#32, .pure),
   (0x754#32, .pure), (0x756#32, .pure), (0x758#32, .pure),
   (0x75a#32, .pure), (0x75c#32, .pure)] ++
  sgUpdateFgTr 2 ++
  [(0x75e#32, BioIoOp.fifoPush 3 fSign), (0x760#32, .pure), (0x762#32, .evSet 8#24)]

noncomputable def core3FullTr (w : Core3Witness) : IoTr :=
  let f0 := p25519Words ++ [0#32]
  let g0 := w.zFolded ++ [0#32]
  let (sgTr, f19, g19) := c3SgLoopTrace f0 g0 w.sgRounds
  c3Phase1InitTr w ++
  (w.combRounds.map c3CombRoundTr).flatten ++
  c3Phase4InitTr w.zFolded ++
  sgTr ++
  c3SgLastTr f19 g19 w.u20 w.v20

noncomputable def core3DummyWitness : Core3Witness :=
  let z8 := List.replicate 8 0#32
  let r0 : Core3CombRound := ⟨z8, z8, z8, ⟨0, by decide⟩, false, z8, z8, ⟨0, by decide⟩, false⟩
  ⟨z8, z8, ⟨0, by decide⟩, false, List.replicate 21 r0, z8,
   List.replicate 19 ⟨0#32, 0#32, 0#32, 0#32⟩, 0#32, 0#32⟩

noncomputable def core3FullPcs : L32 :=
  (core3FullTr core3DummyWitness).map Prod.fst

end

/-! ## 2. PC-Uniformity Lemmas (Zero Secret-Dependent Branches on Core 3) -/

private theorem congrArg₂_app {α : Type} {a b c d : List α} (h1 : a = b) (h2 : c = d) :
    a ++ c = b ++ d := by rw [h1, h2]

private theorem list_eq_8 {α : Type} {l : List α} (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases l with _ | ⟨a0, _ | ⟨a1,
    _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

private theorem c3WaitEvTr_pcs (m1 m2 : W32) :
    (c3WaitEvTr m1).map Prod.fst = (c3WaitEvTr m2).map Prod.fst := rfl

private theorem c3PopX19Tr_pcs {a b : L32} (ha : a.length = 8) (hb : b.length = 8) :
    (c3PopX19Tr a).map Prod.fst = (c3PopX19Tr b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hb
  rfl

private theorem c3PopX16Tr_pcs {a b : L32} (ha : a.length = 8) (hb : b.length = 8) :
    (c3PopX16Tr a).map Prod.fst = (c3PopX16Tr b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hb
  rfl

private theorem c3PushX18Tr_pcs {a b : L32} (ha : a.length = 8) (hb : b.length = 8) :
    (c3PushX18Tr a).map Prod.fst = (c3PushX18Tr b).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 ha
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hb
  rfl

private theorem c3AddX18X19Tr_pcs {x1 y1 x2 y2 : L32}
    (hx1 : x1.length = 8) (hy1 : y1.length = 8) (hx2 : x2.length = 8) (hy2 : y2.length = 8) :
    (c3AddX18X19Tr x1 y1).map Prod.fst = (c3AddX18X19Tr x2 y2).map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hx1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hy1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hx2
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hy2
  simp_map [c3AddX18X19Tr]

private theorem c3SubPopX19PushX17Tr_pcs {s1 h1 s2 h2 : L32}
    (hs1 : s1.length = 8) (hh1 : h1.length = 8) (hs2 : s2.length = 8) (hh2 : h2.length = 8) :
    (c3SubPopX19PushX17Tr s1 h1).map Prod.fst = (c3SubPopX19PushX17Tr s2 h2).map Prod.fst := by
  unfold c3SubPopX19PushX17Tr
  have hl1 := (pfSub8_mod hs1 hh1).1
  have hl2 := (pfSub8_mod hs2 hh2).1
  generalize pfSub8 s1 h1 = e1 at hl1
  generalize pfSub8 s2 h2 = e2 at hl2
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hl1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hh1
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hl2
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq_8 hh2
  simp only [List.map_append, List.map_cons, List.map_nil]

private theorem c3MaddS1Tr_pcs (cmd1 cmd2 : W32) {c1 c2 : L32}
    (hc1 : c1.length = 8) (hc2 : c2.length = 8) :
    (c3MaddS1Tr cmd1 c1).map Prod.fst = (c3MaddS1Tr cmd2 c2).map Prod.fst := by
  simp only [c3MaddS1Tr, List.map_append, List.map_cons, List.map_nil,
    c3PushX18Tr_pcs hc1 hc2]

private theorem c3CombRoundTr_pcs {r1 r2 : Core3CombRound} (h1 : r1.Valid) (h2 : r2.Valid) :
    (c3CombRoundTr r1).map Prod.fst = (c3CombRoundTr r2).map Prod.fst := by
  rcases h1 with ⟨hx1, hy1, hh1, he1, hH1⟩
  rcases h2 with ⟨hx2, hy2, hh2, he2, hH2⟩
  have hxy1 := (pfAdd8_mod hx1 hy1).1
  have hxy2 := (pfAdd8_mod hx2 hy2).1
  have hs1 := (feMul8_mod hxy1 hxy1).1
  have hs2 := (feMul8_mod hxy2 hxy2).1
  have heN1 := (pfSub8_mod hs1 hh1).1
  have heN2 := (pfSub8_mod hs2 hh2).1
  have htD1 := (feMul8_mod heN1 hh1).1
  have htD2 := (feMul8_mod heN2 hh2).1
  have hcH1 := (feMul8_mod htD1 (coreTblWords_len 3 1 r1.hiIdx rfl)).1
  have hcH2 := (feMul8_mod htD2 (coreTblWords_len 3 1 r2.hiIdx rfl)).1
  have htH1 := (feMul8_mod hH1 he1).1
  have htH2 := (feMul8_mod hH2 he2).1
  have hcL1 := (feMul8_mod htH1 (coreTblWords_len 3 0 r1.loIdx rfl)).1
  have hcL2 := (feMul8_mod htH2 (coreTblWords_len 3 0 r2.loIdx rfl)).1
  have hAf1 := feMulAFifoTr_pcs 3 r1.hiH hH1
  have hAf2 := feMulAFifoTr_pcs 3 r2.hiH hH2
  have hadd := c3AddX18X19Tr_pcs hx1 hy1 hx2 hy2
  have hsub := c3SubPopX19PushX17Tr_pcs hs1 hh1 hs2 hh2
  have hmh :=
    c3MaddS1Tr_pcs (mkCombCmd 1 r1.hiIdx r1.hiNeg) (mkCombCmd 1 r2.hiIdx r2.hiNeg) hcH1 hcH2
  have hpop := c3PopX16Tr_pcs he1 he2
  have haf : (feMulAFifoTr 3 r1.hiH).map Prod.fst = (feMulAFifoTr 3 r2.hiH).map Prod.fst :=
    hAf1.trans hAf2.symm
  have hml :=
    c3MaddS1Tr_pcs (mkCombCmd 0 r1.loIdx r1.loNeg) (mkCombCmd 0 r2.loIdx r2.loNeg) hcL1 hcL2
  have appEq : ∀ {α : Type} {a b c d : List α}, a = b → c = d → a ++ c = b ++ d :=
    fun h1 h2 => by rw [h1, h2]
  unfold c3CombRoundTr
  dsimp only
  simp only [List.map_append]
  refine appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq
    (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq
    (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq
    rfl rfl) rfl) rfl) rfl) hadd) rfl) rfl) rfl) hsub) rfl) rfl) rfl) hmh) rfl) rfl) rfl)
    hpop) rfl) rfl) rfl) haf) rfl) hml) rfl

private theorem c3SgLoopTrace_pcs (f1 g1 f2 g2 : L32)
    (rs1 rs2 : List Core3SgRound) (hlen : rs1.length = rs2.length) :
    (c3SgLoopTrace f1 g1 rs1).1.map Prod.fst = (c3SgLoopTrace f2 g2 rs2).1.map Prod.fst := by
  induction rs1 generalizing f1 g1 f2 g2 rs2 with
  | nil =>
    cases rs2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons s2 t2 =>
      have htl : t1.length = t2.length := by simpa using hlen
      simp only [c3SgLoopTrace, htl, List.map_append]
      refine congrArg₂_app ?_ (ih _ _ _ _ t2 htl)
      · unfold c3SgRoundStep
        dsimp only
        simp only [List.map_append]
        exact congrArg₂_app (congrArg₂_app (congrArg₂_app (congrArg₂_app (congrArg₂_app
          (congrArg₂_app (congrArg₂_app (congrArg₂_app (congrArg₂_app (congrArg₂_app
          (congrArg₂_app (congrArg₂_app (congrArg₂_app
          rfl rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl

public section

theorem core3FullTr_pcs_eq (w1 w2 : Core3Witness) (h1 : w1.Valid) (h2 : w2.Valid) :
    (core3FullTr w1).map Prod.fst = (core3FullTr w2).map Prod.fst := by
  rcases h1 with ⟨he, hh, hcr, hcrV, hz, hsg⟩
  rcases h2 with ⟨heD, hhD, hcrD, hcrVD, hzD, hsgD⟩
  unfold core3FullTr
  simp only [List.map_append]
  have hP1 : (c3Phase1InitTr w1).map Prod.fst = (c3Phase1InitTr w2).map Prod.fst := by
    have ht1 := (feMul8_mod he hh).1
    have ht2 := (feMul8_mod heD hhD).1
    have hc1 := (feMul8_mod ht1 (coreTblWords_len 3 0 w1.initLoIdx rfl)).1
    have hc2 := (feMul8_mod ht2 (coreTblWords_len 3 0 w2.initLoIdx rfl)).1
    have hPop : (w1.initE.map fun v => [(0x662#32, BioIoOp.fifoPop 2 v), (0x664#32, .pure),
        (0x666#32, .pure), (0x668#32, .pure), (0x66a#32, .pure)]).flatten.map Prod.fst =
      (w2.initE.map fun v => [(0x662#32, BioIoOp.fifoPop 2 v), (0x664#32, .pure),
        (0x666#32, .pure), (0x668#32, .pure), (0x66a#32, .pure)]).flatten.map Prod.fst := by
      obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := list_eq_8 he
      obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := list_eq_8 heD
      rw [h1, h2]
      rfl
    unfold c3Phase1InitTr
    dsimp only
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [hPop, c3PopX19Tr_pcs hh hhD, c3MaddS1Tr_pcs _ _ hc1 hc2]
  have hLoop : (w1.combRounds.map c3CombRoundTr).flatten.map Prod.fst =
      (w2.combRounds.map c3CombRoundTr).flatten.map Prod.fst := by
    have hEq : ∀ (l1 l2 : List Core3CombRound), l1.length = l2.length →
        (∀ r ∈ l1, r.Valid) → (∀ r ∈ l2, r.Valid) →
        (l1.map c3CombRoundTr).flatten.map Prod.fst =
          (l2.map c3CombRoundTr).flatten.map Prod.fst := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 hl _ _
        cases l2 with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons a t1 ih =>
        intro l2 hl hv1 hv2
        cases l2 with
        | nil => simp at hl
        | cons b t2 =>
          simp only [List.map_cons, List.flatten_cons, List.map_append]
          rw [c3CombRoundTr_pcs (hv1 a List.mem_cons_self) (hv2 b List.mem_cons_self),
            ih t2 (by simpa using hl)
              (fun r hr => hv1 r (List.mem_cons_of_mem _ hr))
              (fun r hr => hv2 r (List.mem_cons_of_mem _ hr))]
    exact hEq _ _ (hcr.trans hcrD.symm) hcrV hcrVD
  have hP4 : (c3Phase4InitTr w1.zFolded).map Prod.fst =
      (c3Phase4InitTr w2.zFolded).map Prod.fst := by
    simp only [c3Phase4InitTr, List.map_append, List.map_cons, List.map_nil, c3PopX19Tr_pcs hz hzD]
  have hSg := c3SgLoopTrace_pcs (p25519Words ++ [0#32]) (w1.zFolded ++ [0#32])
    (p25519Words ++ [0#32]) (w2.zFolded ++ [0#32]) w1.sgRounds w2.sgRounds (hsg.trans hsgD.symm)
  have hLast : (c3SgLastTr (c3SgLoopTrace (p25519Words ++ [0#32]) (w1.zFolded ++
    [0#32]) w1.sgRounds).2.1
      (c3SgLoopTrace (p25519Words ++ [0#32]) (w1.zFolded ++
        [0#32]) w1.sgRounds).2.2 w1.u20 w1.v20).map Prod.fst =
      (c3SgLastTr (c3SgLoopTrace (p25519Words ++ [0#32]) (w2.zFolded ++ [0#32]) w2.sgRounds).2.1
      (c3SgLoopTrace (p25519Words ++ [0#32]) (w2.zFolded ++
        [0#32]) w2.sgRounds).2.2 w2.u20 w2.v20).map Prod.fst := by
    simp_map [c3SgLastTr]
  rw [hP1, hLoop, hP4, hSg, hLast]

theorem core3FullTr_pcs (w : Core3Witness) (hw : w.Valid) :
    (core3FullTr w).map Prod.fst = core3FullPcs := by
  have hd : core3DummyWitness.Valid := by
    refine ⟨by simp [core3DummyWitness], by simp [core3DummyWitness],
      by simp [core3DummyWitness], fun r hr => ?_, by simp [core3DummyWitness],
      by simp [core3DummyWitness]⟩
    simp only [core3DummyWitness, List.mem_replicate] at hr
    rw [hr.2]
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  exact core3FullTr_pcs_eq w core3DummyWitness hw hd

end

/-! ## 3. Decoded Block Definitions, Certificates & Helpers -/

private noncomputable def c3StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c3Init1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x654, .imm .addi .x2 .x2 (-72), 4), (0x658, .imm .addi .x10 .x0 1, 2)]

private noncomputable def c3Init2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x65c, .imm .addi .x10 .x2 32, 2), (0x65e, .bin .add .x12 .x0 .x10, 2),
   (0x660, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c3Pop18StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x662, .fifoPop .x14 2, 2), (0x664, .sw .x14 .x12 0, 2),
   (0x666, .imm .addi .x12 .x12 4, 2), (0x668, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c3Init3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x66c, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c3Init4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x670, .imm .addi .x10 .x0 4, 2), (0x672, .evSet .x10, 2),
   (0x674, .bin .add .x10 .x0 .x2, 2), (0x676, .imm .addi .x11 .x2 32, 2),
   (0x678, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c3Init5Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x67e, .imm .addi .x10 .x0 21, 2), (0x680, .sw .x10 .x2 64, 2)]

private noncomputable def c3LpW1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x682, .imm .addi .x10 .x0 1, 2)]

private noncomputable def c3LpW2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x686, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c3LpAddOps : List (Nat × MiniOp4 × Nat) :=
  [(0x68a, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c3LpSqrOps : List (Nat × MiniOp4 × Nat) :=
  [(0x68e, .imm .addi .x13 .x0 8, 2), (0x690, .evSet .x13, 2),
   (0x692, .bin .add .x11 .x0 .x10, 2)]

private noncomputable def c3LpSubOps : List (Nat × MiniOp4 × Nat) :=
  [(0x696, .imm .addi .x10 .x2 32, 2), (0x698, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c3LpMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x69c, .bin .add .x10 .x0 .x2, 2), (0x69e, .imm .addi .x11 .x2 32, 2),
   (0x6a0, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c3LpHiW1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6a6, .imm .addi .x10 .x0 1, 2)]

private noncomputable def c3LpPop16Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6aa, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c3LpHiW2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x6ae, .imm .addi .x10 .x0 2, 2)]

private noncomputable def c3LpMulFifoOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6b2, .bin .add .x10 .x0 .x2, 2), (0x6b4, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c3LpDecOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6ba, .lw .x10 .x2 64, 2), (0x6bc, .imm .addi .x10 .x10 (-1), 2),
   (0x6be, .sw .x10 .x2 64, 2)]

private noncomputable def c3P4PreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6c2, .imm .addi .x2 .x2 (-64), 2), (0x6c4, .imm .addi .x10 .x0 8, 2)]

private noncomputable def c3P4PopOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6c8, .imm .addi .x10 .x2 72, 2)]

private noncomputable def c3P4SetupOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6cc, .sw .x0 .x2 104, 2), (0x6ce, .imm .addi .x13 .x0 (-19), 2),
   (0x6d0, .sw .x13 .x2 36, 2), (0x6d2, .imm .addi .x13 .x0 (-1), 2),
   (0x6d4, .sw .x13 .x2 40, 2), (0x6d6, .sw .x13 .x2 44, 2),
   (0x6d8, .sw .x13 .x2 48, 2), (0x6da, .sw .x13 .x2 52, 2),
   (0x6dc, .sw .x13 .x2 56, 2), (0x6de, .sw .x13 .x2 60, 2),
   (0x6e0, .imm .srli .x13 .x13 1, 2), (0x6e2, .sw .x13 .x2 64, 2),
   (0x6e4, .sw .x0 .x2 68, 2), (0x6e6, .imm .addi .x10 .x0 20, 2),
   (0x6e8, .sw .x10 .x2 124, 2)]

private noncomputable def c3SgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6ea, .fifoPop .x8 3, 2), (0x6ec, .fifoPop .x9 3, 2),
   (0x6ee, .lw .x5 .x2 124, 2), (0x6f0, .imm .addi .x5 .x5 (-1), 2),
   (0x6f2, .sw .x5 .x2 124, 2)]

private noncomputable def c3SgL0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6f8, .imm .addi .x11 .x2 36, 2), (0x6fa, .imm .addi .x12 .x2 72, 2)]

private noncomputable def c3SgL0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x6fe, .fifoPush 2 .x13, 2), (0x700, .sw .x8 .x2 108, 2),
   (0x702, .sw .x9 .x2 112, 2), (0x704, .fifoPop .x8 3, 2),
   (0x706, .fifoPop .x9 3, 2)]

private noncomputable def c3SgNOps : List (Nat × MiniOp4 × Nat) :=
  [(0x70a, .fifoPush 2 .x13, 2), (0x70c, .sw .x8 .x2 116, 2),
   (0x70e, .sw .x9 .x2 120, 2), (0x710, .lw .x13 .x2 124, 2),
   (0x712, .imm .srli .x6 .x13 1, 4), (0x716, .imm .addi .x6 .x6 2, 2),
   (0x718, .imm .addi .x14 .x0 8, 2)]

private noncomputable def c3SgClampOps : List (Nat × MiniOp4 × Nat) :=
  [(0x71e, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c3SgFg1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x720, .sw .x6 .x2 128, 2), (0x722, .lw .x8 .x2 108, 2),
   (0x724, .lw .x9 .x2 112, 2), (0x726, .bin .add .x10 .x0 .x2, 2),
   (0x728, .imm .addi .x11 .x2 36, 2), (0x72a, .imm .addi .x12 .x2 72, 2)]

private noncomputable def c3SgFg2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x72e, .lw .x6 .x2 128, 2), (0x730, .lw .x8 .x2 116, 2),
   (0x732, .lw .x9 .x2 120, 2), (0x734, .imm .addi .x10 .x2 72, 2),
   (0x736, .imm .addi .x11 .x2 36, 2), (0x738, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c3SgCpyInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x73c, .lw .x6 .x2 128, 2), (0x73e, .imm .addi .x6 .x6 1, 2),
   (0x740, .bin .add .x10 .x0 .x2, 2), (0x742, .imm .addi .x11 .x2 36, 2)]

private noncomputable def c3SgCpyStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x744, .lw .x14 .x10 0, 2), (0x746, .sw .x14 .x11 0, 2),
   (0x748, .imm .addi .x10 .x10 4, 2), (0x74a, .imm .addi .x11 .x11 4, 2),
   (0x74c, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c3SgLastPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0x754, .imm .addi .x6 .x0 2, 2), (0x756, .bin .add .x10 .x0 .x2, 2),
   (0x758, .imm .addi .x11 .x2 36, 2), (0x75a, .imm .addi .x12 .x2 72, 2)]

private noncomputable def c3SgLastPostOps : List (Nat × MiniOp4 × Nat) :=
  [(0x75e, .fifoPush 3 .x15, 2), (0x760, .imm .addi .x10 .x0 8, 2),
   (0x762, .evSet .x10, 2)]

set_option maxRecDepth 4000 in
private theorem c3MainA_dec :
    decodeSLBlock4 3 0x0 1 = some c3StartOps ∧ checkJal4At 3 0x4 .x0 1616 2 = true ∧
    decodeSLBlock4 3 0x654 2 = some c3Init1Ops ∧ checkJal4At 3 0x65a .x1 (-1620) 2 = true ∧
    decodeSLBlock4 3 0x65c 3 = some c3Init2Ops ∧ decodeSLBlock4 3 0x662 4 = some c3Pop18StepOps ∧
    checkBranch4At 3 0x66a 1 .x11 .x0 (-8) 2 = true ∧ decodeSLBlock4 3 0x66c 1 = some c3Init3Ops ∧
    checkJal4At 3 0x66e .x1 (-290) 2 = true ∧ decodeSLBlock4 3 0x670 5 = some c3Init4Ops ∧
    checkJal4At 3 0x67a .x1 (-1626) 2 = true ∧ checkJal4At 3 0x67c .x1 (-68) 2 = true ∧
    decodeSLBlock4 3 0x67e 2 = some c3Init5Ops :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
private theorem c3MainB_dec :
    decodeSLBlock4 3 0x682 1 = some c3LpW1Ops ∧ checkJal4At 3 0x684 .x1 (-1662) 2 = true ∧
    decodeSLBlock4 3 0x686 1 = some c3LpW2Ops ∧ checkJal4At 3 0x688 .x1 (-1666) 2 = true ∧
    decodeSLBlock4 3 0x68a 1 = some c3LpAddOps ∧ checkJal4At 3 0x68c .x1 (-260) 2 = true ∧
    decodeSLBlock4 3 0x68e 3 = some c3LpSqrOps ∧ checkJal4At 3 0x694 .x1 (-1654) 2 = true ∧
    decodeSLBlock4 3 0x696 2 = some c3LpSubOps ∧ checkJal4At 3 0x69a .x1 (-180) 2 = true ∧
    decodeSLBlock4 3 0x69c 3 = some c3LpMulOps ∧ checkJal4At 3 0x6a2 .x1 (-1666) 2 = true ∧
    checkJal4At 3 0x6a4 .x1 (-108) 2 = true ∧ decodeSLBlock4 3 0x6a6 1 = some c3LpHiW1Ops ∧
    checkJal4At 3 0x6a8 .x1 (-1698) 2 = true ∧ decodeSLBlock4 3 0x6aa 1 = some c3LpPop16Ops ∧
    checkJal4At 3 0x6ac .x1 (-338) 2 = true ∧ decodeSLBlock4 3 0x6ae 1 = some c3LpHiW2Ops ∧
    checkJal4At 3 0x6b0 .x1 (-1706) 2 = true ∧ decodeSLBlock4 3 0x6b2 2 = some c3LpMulFifoOps ∧
    checkJal4At 3 0x6b6 .x1 (-1702) 2 = true ∧ checkJal4At 3 0x6b8 .x1 (-128) 2 = true ∧
    decodeSLBlock4 3 0x6ba 3 = some c3LpDecOps ∧
    checkBranch4At 3 0x6c0 1 .x10 .x0 (-62) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
private theorem c3MainC_dec :
    decodeSLBlock4 3 0x6c2 2 = some c3P4PreOps ∧ checkJal4At 3 0x6c6 .x1 (-1728) 2 = true ∧
    decodeSLBlock4 3 0x6c8 1 = some c3P4PopOps ∧ checkJal4At 3 0x6ca .x1 (-382) 2 = true ∧
    decodeSLBlock4 3 0x6cc 15 = some c3P4SetupOps ∧ decodeSLBlock4 3 0x6ea 5 = some c3SgHeadOps ∧
    checkBranch4At 3 0x6f4 0 .x5 .x0 96 4 = true ∧ decodeSLBlock4 3 0x6f8 2 = some c3SgL0AOps ∧
    checkJal4At 3 0x6fc .x1 (-592) 2 = true ∧ decodeSLBlock4 3 0x6fe 5 = some c3SgL0BOps ∧
    checkJal4At 3 0x708 .x1 (-604) 2 = true ∧ decodeSLBlock4 3 0x70a 7 = some c3SgNOps ∧
    checkBranch4At 3 0x71a 2 .x6 .x14 6 4 = true ∧ decodeSLBlock4 3 0x71e 1 = some c3SgClampOps ∧
    decodeSLBlock4 3 0x720 6 = some c3SgFg1Ops ∧ checkJal4At 3 0x72c .x1 (-586) 2 = true ∧
    decodeSLBlock4 3 0x72e 6 = some c3SgFg2Ops ∧ checkJal4At 3 0x73a .x1 (-600) 2 = true ∧
    decodeSLBlock4 3 0x73c 4 = some c3SgCpyInitOps ∧
    decodeSLBlock4 3 0x744 5 = some c3SgCpyStepOps ∧
    checkBranch4At 3 0x74e 1 .x6 .x0 (-10) 4 = true ∧ checkJal4At 3 0x752 .x0 (-104) 2 = true ∧
    decodeSLBlock4 3 0x754 4 = some c3SgLastPreOps ∧ checkJal4At 3 0x75c .x1 (-634) 2 = true ∧
    decodeSLBlock4 3 0x75e 3 = some c3SgLastPostOps ∧ checkJal4At 3 0x764 .x0 0 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reassoc_c3P1S2 {α : Type} (a b c d e f g h i : α) (t1 t2 : List α) :
    ((([a, b, c, d, e] ++ [f]) ++ t1) ++ ([g] ++ t2)) ++ [h, i] =
    [a, b, c, d, e, f] ++ t1 ++ [g] ++ t2 ++ [h, i] := by
  simp_app

private theorem reassoc_c3Dbl {α : Type} (a1 a2 b1 b2 b3 b4 c1 c2 c3 d1 d2 d3 d4 e1 : α)
    (t1 t2 t3 t4 t5 : List α) :
    ((((([a1] ++ [a2]) ++ t1) ++ (([b1, b2, b3] ++ [b4]) ++ t2)) ++
      (([c1, c2] ++ [c3]) ++ t3)) ++ (([d1, d2, d3] ++ [d4]) ++ t4)) ++ ([e1] ++ t5) =
    [a1, a2] ++ t1 ++ [b1, b2, b3, b4] ++ t2 ++ [c1, c2, c3] ++ t3 ++
    [d1, d2, d3, d4] ++ t4 ++ [e1] ++ t5 := by
  simp_app

private theorem reassoc_c3Tail {α : Type} (a b c d e f g h : α) (t1 t2 : List α) :
    ((([a, b] ++ [c]) ++ t1) ++ ([d] ++ t2)) ++ ([e, f, g] ++ [h]) =
    [a, b, c] ++ t1 ++ [d] ++ t2 ++ [e, f, g, h] := by
  simp_app

private theorem reassoc_c3P1Init {α : Type} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List α) :
    ((a1 ++ a2) ++ (a3 ++ a4 ++ a5 ++ a6)) ++ (a7 ++ a8 ++ a9 ++ a10 ++ a11) =
    a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 := by
  simp only [List.append_assoc]

private theorem reassoc_c3CombRound {α : Type} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 : List α) :
    ((((((a1 ++ a2) ++ (a3 ++ a4)) ++
      (a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14)) ++
      (a15 ++ a16)) ++ (a17 ++ a18)) ++ (a19 ++ a20)) ++
      (a21 ++ a22 ++ a23 ++ a24 ++ a25) =
    a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12 ++
    a13 ++ a14 ++ a15 ++ a16 ++ a17 ++ a18 ++ a19 ++ a20 ++ a21 ++ a22 ++ a23 ++ a24 ++ a25 := by
  simp only [List.append_assoc]

private theorem coreIoExec_cast {cid : CoreId} {tr1 tr2 : IoTr}
    {P Q : CSt → Imem → Prop} (h : CoreIoExec cid tr1 P Q) (heq : tr1 = tr2) :
    CoreIoExec cid tr2 P Q := heq ▸ h

private theorem coreIoExec_bind {cid : CoreId} {tr : IoTr}
    {P Q : CSt → Imem → Prop}
    (h : ∀ c im, P c im → CoreIoExec cid tr (fun c' im' => c' = c ∧ im' = im) Q) :
    CoreIoExec cid tr P Q :=
  (coreIoExec_exists_left fun (x : { p : CSt × Imem // P p.1 p.2 }) =>
    h x.1.1 x.1.2 x.2).conseq
    (fun c im hp => ⟨⟨⟨c, im⟩, hp⟩, rfl, rfl⟩) (fun _ _ hq => hq)

private theorem bv32_add_4_mul_succ (base : W32) (m : Nat) :
    base + w32 (4 * (m + 1)) = (base + 4#32) + w32 (4 * m) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [show 4 * (m + 1) = 4 + 4 * m by omega, BitVec.ofNat_add]

private theorem readWords_take {im : Imem} {base : W32} {n k : Nat} (hk : k ≤ n) :
    readWords im base k = (readWords im base n).take k := by
  induction k generalizing base n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [readWords, List.take_succ_cons]
      rw [ih (n := n') (by omega)]

private theorem readWords_drop {im : Imem} {base : W32} {n k : Nat} (hk : k ≤ n) :
    readWords im (base + w32 (4 * k)) (n - k) = (readWords im base n).drop k := by
  induction k generalizing base n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [bv32_add_4_mul_succ, show n' + 1 - (m + 1) = n' - m by omega, ih (n := n') (by omega)]
      rfl

private theorem readWords_split {im : Imem} {base : W32} {n k : Nat} (hk : k ≤ n) :
    readWords im base n =
      readWords im base k ++ readWords im (base + w32 (4 * k)) (n - k) := by
  rw [readWords_take hk, readWords_drop hk, List.take_append_drop]

private theorem readWord_at_k {im : Imem} {base : W32} {xs : L32}
    (h : readWords im base xs.length = xs) (k : Nat) (hk : k < xs.length) :
    im.readWord ((base + w32 (4 * k)).extractLsb' 2 10) = xs.getD k 0#32 := by
  induction k generalizing base xs with
  | zero =>
    cases xs with
    | nil => simp at hk
    | cons a t =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getD_cons_zero]
      simp only [List.length_cons, readWords, List.cons.injEq] at h
      exact h.1
  | succ m ih =>
    cases xs with
    | nil => simp at hk
    | cons a t =>
      simp only [List.length_cons, readWords, List.cons.injEq] at h
      rw [bv32_add_4_mul_succ]
      simpa using ih h.2 (by simpa using hk)

private theorem bv32_ofNat_sub1' (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    w32 k + 0xffffffff#32 = w32 (k - 1) := by
  have hm : (0xffffffff#32 : W32).toNat = 2 ^ 32 - 1 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private def C3CombState (pc : W32) (T : L32) (iter : Option Nat)
    (c : CSt) (im : Imem) : Prop :=
  coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = pc ∧ c.regs.X2 = 0x0fb8#32 ∧
  readWords im 0x0fb8#32 8 = T ∧
  (match iter with
   | none => True
   | some k => im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)

private def C3SgState (pc : W32) (f g : L32) (iter : Nat)
    (c : CSt) (im : Imem) : Prop :=
  coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = pc ∧ c.regs.X2 = 0x0f78#32 ∧
  readWords im (0x0f78#32 + 36#32) 9 = f ∧
  readWords im (0x0f78#32 + 72#32) 9 = g ∧
  im.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10) = w32 iter

private theorem eval_c3P4Pre (c0 : CSt) (im0 : Imem) (hpc : c0.pc = 0x6c2#32)
    (hsp : c0.regs.X2 = 0x0fb8#32) (k : Int64) (sp1 : W32)
    (hsub : 0x0fb8#32 + k.toBitVec.setWidth 32 = sp1) :
    evalSLBlock4 [(0x6c2, .imm .addi .x2 .x2 k, 2), (0x6c4, .imm .addi .x10 .x0 8, 2)] c0 im0 [] =
      ({ c0 with pc := 0x6c6#32, regs := { c0.regs with X2 := sp1, X10 := 8#32 } },
       im0, [], [(0x6c2#32, BioIoOp.pure), (0x6c4#32, .pure)]) := by
  have h8 := i64w4 8 8#32
  have hpc2 : (0x6c2#32 : W32) + 2#32 + 2#32 = 0x6c6#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, hpc, hsp, hsub, h8, BitVec.zero_add, hpc2,
    getSReg, BioRegs.get]

private theorem eval_c3Init1 (c2 : CSt) (im0 : Imem) (hpc : c2.pc = 0x654#32)
    (hsp : c2.regs.X2 = 0x1000#32) (k : Int64) (sp1 : W32)
    (hsub : 0x1000#32 + k.toBitVec.setWidth 32 = sp1) :
    evalSLBlock4 [(0x654, .imm .addi .x2 .x2 k, 4), (0x658, .imm .addi .x10 .x0 1, 2)] c2 im0 [] =
      ({ c2 with pc := 0x65a#32, regs := { c2.regs with X2 := sp1, X10 := 1#32 } },
       im0, [], [(0x654#32, BioIoOp.pure), (0x658#32, .pure)]) := by
  have h1 := i64w4 1 1#32
  have hpc2 : (0x654#32 : W32) + 4#32 + 2#32 = 0x65a#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, hpc, hsp, hsub, h1, BitVec.zero_add, hpc2,
    getSReg, BioRegs.get]

private theorem eval_c3Pop18Step (c0 : CSt) (im0 : Imem) (x : W32)
    (hpc : c0.pc = 0x662#32) (k : Int64) (p p' cnt' : W32)
    (hp : c0.regs.X12 = p) (hp' : p + 4#32 = p')
    (hcnt' : c0.regs.X11 + k.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4 [(0x662, .fifoPop .x14 2, 2), (0x664, .sw .x14 .x12 0, 2),
        (0x666, .imm .addi .x12 .x12 4, 2), (0x668, .imm .addi .x11 .x11 k, 2)] c0 im0 [x] =
      ({ c0 with pc := 0x66a#32, regs := { c0.regs with X11 := cnt', X12 := p', X14 := x } },
       im0.writeWord (p.extractLsb' 2 10) x,
       [], [(0x662#32, .fifoPop 2 x), (0x664#32, .pure), (0x666#32, .pure), (0x668#32, .pure)]) :=
         by
  have h0 := i64w4 0 0#32
  have h4 := i64w4 4 4#32
  have hpc2 : (0x662#32 : W32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x66a#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, List.headD_cons, List.tail_cons, hpc, h0,
    h4, BitVec.add_zero, hp, hp', hcnt', hpc2, getSReg, BioRegs.get]

private theorem pre_c3Pop18Step (c0 : CSt) (im0 : Imem) (x : W32) (k : Int64)
    (hs : isCoreStackAddr 3 c0.regs.X12) :
    SLBlock4Pre 3 [(0x662, .fifoPop .x14 2, 2), (0x664, .sw .x14 .x12 0, 2),
      (0x666, .imm .addi .x12 .x12 4, 2), (0x668, .imm .addi .x11 .x11 k, 2)] c0 im0 [x] := by
  have h0 := i64w4 0 0#32
  simp_sreg4 [SLBlock4Pre, Mini4Pre, execMini4, h0, BitVec.add_zero, getSReg, BioRegs.get]
  exact ⟨List.cons_ne_nil _ _, hs, trivial, trivial, trivial⟩

private theorem eval_c3SgCpyStep (c0 : CSt) (im0 : Imem) (hpc : c0.pc = 0x744#32)
    (k : Int64) (x p10' p11 p11' cnt' : W32)
    (hrx : im0.readWord (c0.regs.X10.extractLsb' 2 10) = x)
    (hp10' : c0.regs.X10 + 4#32 = p10') (hp11 : c0.regs.X11 = p11)
    (hp11' : p11 + 4#32 = p11') (hcnt' : c0.regs.X6 + k.toBitVec.setWidth 32 = cnt') :
    evalSLBlock4 [(0x744, .lw .x14 .x10 0, 2), (0x746, .sw .x14 .x11 0, 2),
        (0x748, .imm .addi .x10 .x10 4, 2), (0x74a, .imm .addi .x11 .x11 4, 2),
        (0x74c, .imm .addi .x6 .x6 k, 2)] c0 im0 [] =
      ({ c0 with pc := 0x74e#32, regs := { c0.regs with
          X6 := cnt', X10 := p10', X11 := p11', X14 := x } },
       im0.writeWord (p11.extractLsb' 2 10) x,
       [], [(0x744#32, BioIoOp.pure), (0x746#32, .pure), (0x748#32, .pure),
         (0x74a#32, .pure), (0x74c#32, .pure)]) := by
  have h0 := i64w4 0 0#32
  have h4 := i64w4 4 4#32
  have hpc2 : (0x744#32 : W32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x74e#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, hpc, h0, h4, BitVec.add_zero, hrx, hp10',
    hp11, hp11', hcnt', hpc2, getSReg, BioRegs.get]

private theorem pre_c3SgCpyStep (c0 : CSt) (im0 : Imem) (k : Int64)
    (hl : isLocalWordAddr c0.regs.X10) (hs : isCoreStackAddr 3 c0.regs.X11) :
    SLBlock4Pre 3 [(0x744, .lw .x14 .x10 0, 2), (0x746, .sw .x14 .x11 0, 2),
      (0x748, .imm .addi .x10 .x10 4, 2), (0x74a, .imm .addi .x11 .x11 4, 2),
      (0x74c, .imm .addi .x6 .x6 k, 2)] c0 im0 [] := by
  have h0 := i64w4 0 0#32
  simp_sreg4 [SLBlock4Pre, Mini4Pre, execMini4, h0, BitVec.add_zero, getSReg, BioRegs.get]
  exact ⟨hl, hs, trivial, trivial, trivial, trivial⟩

private theorem pre_c3LpDec (c5 : CSt) (im2 : Imem) (hsp : c5.regs.X2 = 0x0fb8#32)
    (k : Int64) :
    SLBlock4Pre 3 [(0x6ba, .lw .x10 .x2 64, 2), (0x6bc, .imm .addi .x10 .x10 k, 2),
      (0x6be, .sw .x10 .x2 64, 2)] c5 im2 [] := by
  simp_sreg4 [SLBlock4Pre, Mini4Pre, execMini4, hsp, isLocalWordAddr, isCoreStackAddr,
    coreStackBase, getSReg, BioRegs.get]
  exact ⟨by decide, trivial, by decide, trivial⟩

private theorem eval_c3LpDec (c5 : CSt) (im2 : Imem) (hpc : c5.pc = 0x6ba#32)
    (hsp : c5.regs.X2 = 0x0fb8#32) (k : Int64) (vOld vNew : W32)
    (hread : im2.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    evalSLBlock4 [(0x6ba, .lw .x10 .x2 64, 2), (0x6bc, .imm .addi .x10 .x10 k, 2),
        (0x6be, .sw .x10 .x2 64, 2)] c5 im2 [] =
      ({ c5 with pc := 0x6c0#32, regs := { c5.regs with X10 := vNew } },
       im2.writeWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) vNew,
       [], [(0x6ba#32, BioIoOp.pure), (0x6bc#32, .pure), (0x6be#32, .pure)]) := by
  have h64 := i64w4 64 64#32
  have hpc2 : (0x6ba#32 : W32) + 2#32 + 2#32 + 2#32 = 0x6c0#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, hpc, hsp, h64, hread, hsub, hpc2, getSReg,
    BioRegs.get]

private def c3P4Im2 (im1 : Imem) (v19 v1 vhi : W32) : Imem :=
  ((((((((((im1.writeWord ((0x0f78#32 + 104#32).extractLsb' 2 10) 0#32)
    |>.writeWord ((0x0f78#32 + 36#32).extractLsb' 2 10) v19)
    |>.writeWord ((0x0f78#32 + 40#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 44#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 48#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 52#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 56#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 60#32).extractLsb' 2 10) v1)
    |>.writeWord ((0x0f78#32 + 64#32).extractLsb' 2 10) vhi)
    |>.writeWord ((0x0f78#32 + 68#32).extractLsb' 2 10) 0#32)
    |>.writeWord ((0x0f78#32 + 124#32).extractLsb' 2 10) 20#32

private noncomputable def c3P4SetupOpsK (k19 k1 : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(0x6cc, .sw .x0 .x2 104, 2), (0x6ce, .imm .addi .x13 .x0 k19, 2),
   (0x6d0, .sw .x13 .x2 36, 2), (0x6d2, .imm .addi .x13 .x0 k1, 2),
   (0x6d4, .sw .x13 .x2 40, 2), (0x6d6, .sw .x13 .x2 44, 2),
   (0x6d8, .sw .x13 .x2 48, 2), (0x6da, .sw .x13 .x2 52, 2),
   (0x6dc, .sw .x13 .x2 56, 2), (0x6de, .sw .x13 .x2 60, 2),
   (0x6e0, .imm .srli .x13 .x13 1, 2), (0x6e2, .sw .x13 .x2 64, 2),
   (0x6e4, .sw .x0 .x2 68, 2), (0x6e6, .imm .addi .x10 .x0 20, 2),
   (0x6e8, .sw .x10 .x2 124, 2)]

private theorem pre_c3P4Setup (c3 : CSt) (im1 : Imem) (hsp : c3.regs.X2 = 0x0f78#32)
    (k19 k1 : Int64) (v19 v1 : W32)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1) :
    SLBlock4Pre 3 (c3P4SetupOpsK k19 k1) c3 im1 [] := by
  simp_sreg4 [c3P4SetupOpsK, SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, hsp, hv19, hv1,
    isCoreStackAddr, coreStackBase, getSReg, BioRegs.get]
  exact ⟨by decide, trivial, by decide, trivial, by decide, by decide, by decide, by decide,
    by decide, by decide, trivial, by decide, by decide, trivial, by decide, trivial⟩

private theorem eval_c3P4Setup (c3 : CSt) (im1 : Imem) (hpc : c3.pc = 0x6cc#32)
    (hsp : c3.regs.X2 = 0x0f78#32) (k19 k1 : Int64) (v19 v1 vhi : W32)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1)
    (hvhi : v1.ushiftRight 1 = vhi) :
    evalSLBlock4 (c3P4SetupOpsK k19 k1) c3 im1 [] =
      ({ c3 with pc := 0x6ea#32, regs := { c3.regs with X10 := 20#32, X13 := vhi } },
       c3P4Im2 im1 v19 v1 vhi, [],
       purePcs ([0x6cc, 0x6ce, 0x6d0, 0x6d2, 0x6d4, 0x6d6, 0x6d8, 0x6da, 0x6dc, 0x6de,
         0x6e0, 0x6e2, 0x6e4, 0x6e6, 0x6e8].map w32)) := by
  simp only [c3P4SetupOpsK, c3P4Im2, evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, hpc, hsp, hv19, hv1, i64n4 1 1,
    hvhi, BitVec.zero_add,
    i64w4 104 104#32,
    i64w4 36 36#32,
    i64w4 40 40#32,
    i64w4 44 44#32,
    i64w4 48 48#32,
    i64w4 52 52#32,
    i64w4 56 56#32,
    i64w4 60 60#32,
    i64w4 64 64#32,
    i64w4 68 68#32,
    i64w4 20 20#32,
    i64w4 124 124#32,
    bve4 (0x6cc#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x6ea#32,
    purePcs, List.map_cons, List.map_nil]

private theorem pre_c3SgHead (c0 : CSt) (im0 : Imem) (u v : W32)
    (hsp : c0.regs.X2 = 0x0f78#32) (k : Int64) :
    SLBlock4Pre 3 [(0x6ea, .fifoPop .x8 3, 2), (0x6ec, .fifoPop .x9 3, 2),
      (0x6ee, .lw .x5 .x2 124, 2), (0x6f0, .imm .addi .x5 .x5 k, 2),
      (0x6f2, .sw .x5 .x2 124, 2)] c0 im0 [u, v] := by
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set, hsp,
    List.tail_cons, isLocalWordAddr, isCoreStackAddr, coreStackBase]
  exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, by decide, trivial, by decide, trivial⟩

private theorem eval_c3SgHead (c0 : CSt) (im0 : Imem) (u v : W32)
    (hpc : c0.pc = 0x6ea#32) (hsp : c0.regs.X2 = 0x0f78#32) (k : Int64) (vOld vNew : W32)
    (hread : im0.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    evalSLBlock4 [(0x6ea, .fifoPop .x8 3, 2), (0x6ec, .fifoPop .x9 3, 2),
        (0x6ee, .lw .x5 .x2 124, 2), (0x6f0, .imm .addi .x5 .x5 k, 2),
        (0x6f2, .sw .x5 .x2 124, 2)] c0 im0 [u, v] =
      ({ c0 with pc := 0x6f4#32, regs := { c0.regs with X5 := vNew, X8 := u, X9 := v } },
       im0.writeWord ((0x0f78#32 + 124#32).extractLsb' 2 10) vNew,
       [], [(0x6ea#32, .fifoPop 3 u), (0x6ec#32, .fifoPop 3 v),
         (0x6ee#32, .pure), (0x6f0#32, .pure), (0x6f2#32, .pure)]) := by
  have h124 := i64w4 124 124#32
  have hpc2 : (0x6ea#32 : W32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x6f4#32 := by decide
  simp_sreg4 [evalSLBlock4, execMini4, evalImmOp4, List.headD_cons, List.tail_cons, hpc, hsp,
    h124, hread, hsub, hpc2, getSReg, BioRegs.get]

private theorem c3_pop18_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : CSt) (im0 : Imem) (xs : L32) (hxl : xs.length = k)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x662#32)
    (h11 : c0.regs.X11 = w32 k)
    (h12 : c0.regs.X12 = 0x0fd8#32 + w32 (4 * (8 - k))) :
    ∃ (cF : CSt) (imF : Imem),
      CoreIoExec 3
        ((xs.map fun v =>
          [(0x662#32, .fifoPop 2 v), (0x664#32, .pure), (0x666#32, .pure),
           (0x668#32, .pure), (0x66a#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (0x0fd8#32 + w32 (4 * (8 - k))) k = xs ∧
      imemAgreeOutside im0 imF (0x0fd8 / 4 + (8 - k)) (0x0fd8 / 4 + 8) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0x66c#32 ∧ cF.regs.X2 = c0.regs.X2 := by
  induction k generalizing c0 im0 xs with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩
    · simp at hxl
    have h4 := i64w4 4 4#32
    have h0 := i64w4 0 0#32
    have hm1 := i64w4 (-1) 0xffffffff#32
    have haddrNat : (0x0fd8#32 + w32 (4 * (8 - (m + 1)))).toNat =
        0x0fd8 + 4 * (8 - (m + 1)) := by
      simp [BitVec.toNat_add]
      omega
    have hadd4 : 0x0fd8#32 + w32 (4 * (8 - (m + 1))) + 4#32 =
        0x0fd8#32 + w32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
      omega
    have hcnt' : c0.regs.X11 + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
      rw [h11, hm1]
      exact bv32_ofNat_sub1' (m + 1) (by omega) (by omega)
    have hp12' : c0.regs.X12 + 4#32 = 0x0fd8#32 + w32 (4 * (8 - m)) := by
      rw [h12, hadd4]
    have hS := coreIoExec_of_slBlock4 3 4 0x662 c3Pop18StepOps c0 im0 [x]
      c3MainA_dec.2.2.2.2.2.1 hload hnt hnp hpc (pre_c3Pop18Step c0 im0 x (-1)
        (by rw [h12]; exact ⟨by simp only [coreStackBase]; omega, by omega, by omega⟩))
    let im1 := im0.writeWord ((0x0fd8#32 + w32 (4 * (8 - (m + 1)))).extractLsb' 2 10) x
    let c1 : CSt := { c0 with
      pc := 0x66a#32
      regs := { c0.regs with
        X11 := w32 m
        X12 := 0x0fd8#32 + w32 (4 * (8 - m))
        X14 := x } }
    have heqS : evalSLBlock4 c3Pop18StepOps c0 im0 [x] =
        (c1, im1, [], [(0x662#32, .fifoPop 2 x), (0x664#32, .pure),
          (0x666#32, .pure), (0x668#32, .pure)]) :=
      eval_c3Pop18Step c0 im0 x hpc (-1) _ _ _ h12 hadd4 hcnt'
    rw [heqS] at hS
    dsimp only at hS
    have heS := hS.1
    have hld1 := hS.2.1
    have hBr := coreIoExec_branch4_tgt 3 0x66a 1 .x11 .x0 (-8) 2 0x662#32 0x66c#32 c1 im1
      c3MainA_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (w32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx : ((0x0fd8#32 + w32 (4 * (8 - (m + 1)))).extractLsb' 2 10).toNat =
        0x0fd8 / 4 + (8 - (m + 1)) := by
      simp_ext [haddrNat]
      omega
    have hag01 : imemAgreeOutside im0 im1 (0x0fd8 / 4 + (8 - (m + 1)))
        (0x0fd8 / 4 + (8 - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp_ite [ne_eq, not_true_eq_false, decide_false] at hBr
      refine ⟨{ c1 with pc := 0x66c#32 }, im1, heS.trans hBr, ?_, hag01, hld1, hnt, hnp, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0x662#32 } im1 rest (by simpa using hxl)
          hld1 hnt hnp rfl rfl rfl
      refine ⟨cF, imF, by
          simpa [List.map_cons, List.flatten_cons, List.append_assoc] using
            (heS.trans hBr).trans heR,
        ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2⟩
      conv => lhs; unfold readWords
      rw [hadd4, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

private theorem c3_phase1_init_exec (w : Core3Witness) (he : w.initE.length = 8)
    (hh : w.initH.length = 8) :
    let t21 := reduce512_8 (win4Mul16 w.initE w.initH)
    CoreIoExec 3 (c3Phase1InitTr w)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (C3CombState 0x682#32 t21 (some 21)) := by
  intro t21
  have hS0 : CoreIoExec 3 (purePcs ([0x0, 0x4, 0x654, 0x658, 0x65a].map w32) ++
      c3WaitEvTr 1#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x65c#32 ∧ c.regs.X2 = 0x0fb8#32) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc⟩ => ?_
    have h0 := coreIoExec_of_slBlock4 3 1 0x0 c3StartOps c0 im0 [] c3MainA_dec.1 hload hnt hnp hpc
      (by dsimp_pre4 [c3StartOps]; trivial)
    have he0 := h0.1
    dsimp_sl4 [c3StartOps] at he0
    simp only [hpc, show (0#32 : W32) + 4#32 = 0x4#32 from by decide,
      show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 from by decide] at he0
    let c1 : CSt := { c0 with pc := 0x4#32, regs := { c0.regs with X2 := 0x1000#32 } }
    have hJ0 := coreIoExec_jal4_tgt 3 0x4 .x0 1616 2 0x6#32 0x654#32 c1 im0
      c3MainA_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
    dsimp only [setSReg] at hJ0
    let c2 : CSt := { c1 with pc := 0x654#32 }
    have h1 := coreIoExec_of_slBlock4 3 2 0x654 c3Init1Ops c2 im0 [] c3MainA_dec.2.2.1
      hload hnt hnp rfl (by dsimp_pre4 [c3Init1Ops]; trivial)
    let c3 : CSt := { c2 with
      pc := 0x65a#32, regs := { c2.regs with X2 := 0x0fb8#32, X10 := 1#32 } }
    have heq1 : evalSLBlock4 c3Init1Ops c2 im0 [] =
        (c3, im0, [], [(0x654#32, BioIoOp.pure), (0x658#32, .pure)]) :=
      eval_c3Init1 c2 im0 rfl rfl (-72) 0x0fb8#32 (by decide)
    rw [heq1] at h1
    dsimp only at h1
    have he1 := h1.1
    have hJ1 := coreIoExec_jal4_tgt 3 0x65a .x1 (-1620) 2 0x65c#32 0x6#32 c3 im0
      c3MainA_dec.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c4 : CSt := { setSReg c3 .x1 0x65c#32 with pc := 0x6#32 }
    have hW := c3_wait_ev_exec c4 im0 hload hnt hnp rfl
      (by dsimp_sreg4 [c4, c3]; decide)
    exact ((((he0.trans hJ0).trans he1).trans hJ1).trans hW).conseq
      (fun _ _ h => h) (fun c im ⟨v, hc, him⟩ => by
        subst hc him
        exact ⟨hload, hnt, hnp, by dsimp_sreg4 [c4]; decide, rfl⟩)
  have hS1 : CoreIoExec 3
      (purePcs ([0x65c, 0x65e, 0x660].map w32) ++
        (w.initE.map fun v => [(0x662#32, .fifoPop 2 v), (0x664#32, .pure),
          (0x666#32, .pure), (0x668#32, .pure), (0x66a#32, .pure)]).flatten ++
        purePcs ([0x66c, 0x66e].map w32) ++ c3PopX19Tr w.initH)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x65c#32 ∧ c.regs.X2 = 0x0fb8#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x670#32 ∧ c.regs.X2 = 0x0fb8#32 ∧
        readWords im 0x0fd8#32 8 = w.initE ∧ readWords im 0x0fb8#32 8 = w.initH) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
    have h2 := coreIoExec_of_slBlock4 3 3 0x65c c3Init2Ops c0 im0 [] c3MainA_dec.2.2.2.2.1
      hload hnt hnp hpc (by dsimp_pre4 [c3Init2Ops]; trivial)
    have he2 := h2.1
    dsimp_sl4 [c3Init2Ops] at he2
    simp only [hpc, hsp, BitVec.zero_add,
      bve4 (0x65c#32 + 2#32 + 2#32 + 2#32) 0x662#32,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      i64w4 8 8#32] at he2
    let c1 : CSt := { c0 with
      pc := 0x662#32
      regs := { c0.regs with X2 := 0x0fb8#32, X10 := 0x0fd8#32, X11 := 8#32, X12 := 0x0fd8#32 } }
    obtain ⟨c2, im1, heP18, hrE, _, hld1, hnt2, hnp2, hpc2, h2x2⟩ :=
      c3_pop18_loop_exec 8 (by decide) (by decide) c1 im0 w.initE he hload hnt hnp rfl rfl
        (by dsimp only [c1]; decide)
    simp only [show (8 - 8 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrE
    have h2sp : c2.regs.X2 = 0x0fb8#32 := h2x2
    have h3 := coreIoExec_of_slBlock4 3 1 0x66c c3Init3Ops c2 im1 []
      c3MainA_dec.2.2.2.2.2.2.2.1 hld1 hnt2 hnp2 hpc2
      (by dsimp_pre4 [c3Init3Ops]; trivial)
    have he3 := h3.1
    dsimp_sl4 [c3Init3Ops] at he3
    simp only [hpc2, h2sp, BitVec.zero_add,
      bve4 (0x66c#32 + 2#32) 0x66e#32] at he3
    let c3 : CSt := { c2 with
      pc := 0x66e#32, regs := { c2.regs with X2 := 0x0fb8#32, X10 := 0x0fb8#32 } }
    have hJ2 := coreIoExec_jal4_tgt 3 0x66e .x1 (-290) 2 0x670#32 0x54c#32 c3 im1
      c3MainA_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt2 hnp2 rfl
    let c4 : CSt := { setSReg c3 .x1 0x670#32 with pc := 0x54c#32 }
    obtain ⟨c5, im2, heP19, hrH, hag12, hld2, hnt5, hnp5, hpc5, _, h5x2⟩ :=
      c3_pop_x19_exec c4 im1 w.initH hh hld1 hnt2 hnp2 rfl
        (by dsimp_sreg4 [c4, c3]; decide)
        (by dsimp_sreg4 [c4, c3]; decide)
        (by dsimp_sreg4 [c4, c3]; decide)
    dsimp_sreg4 [c4, c3] at hrH hag12 hpc5 h5x2
    have hrE2 : readWords im2 0x0fd8#32 8 = w.initE := by
      rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide))]
      exact hrE
    exact (coreIoExec_cast (((he2.trans heP18).trans (he3.trans hJ2)).trans heP19) (by
      generalize (w.initE.map fun v => [(0x662#32, BioIoOp.fifoPop 2 v), (0x664#32, .pure),
        (0x666#32, .pure), (0x668#32, .pure), (0x66a#32, .pure)]).flatten = p18
      generalize c3PopX19Tr w.initH = p19
      simp_app [purePcs, List.map_cons, List.map_nil])).conseq
      (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc him
        exact ⟨hld2, hnt5, hnp5, by rw [hpc5]; decide, h5x2, hrE2, hrH⟩)
  have hS2 : CoreIoExec 3
      ([(0x670#32, .pure), (0x672#32, .evSet 4#24), (0x674#32, .pure),
        (0x676#32, .pure), (0x678#32, .pure), (0x67a#32, .pure)] ++
       feMulTr 3 ++ [(0x67c#32, .pure)] ++
       c3MaddS1Tr (mkCombCmd 0 w.initLoIdx w.initLoNeg)
         (reduce512_8 (win4Mul16 t21 (coreTblWords 3 0 w.initLoIdx))) ++
       [(0x67e#32, .pure), (0x680#32, .pure)])
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x670#32 ∧ c.regs.X2 = 0x0fb8#32 ∧
        readWords im 0x0fd8#32 8 = w.initE ∧ readWords im 0x0fb8#32 8 = w.initH)
      (C3CombState 0x682#32 t21 (some 21)) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrE, hrH⟩ => ?_
    have h4 := coreIoExec_of_slBlock4 3 5 0x670 c3Init4Ops c0 im0 []
      c3MainA_dec.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (by dsimp_pre4 [c3Init4Ops]; trivial)
    have he4 := h4.1
    dsimp_sl4 [c3Init4Ops] at he4
    simp only [hpc, hsp, BitVec.zero_add,
      i64w4 4 4#32,
      show (4#32 : W32).extractLsb' 0 24 = 4#24 from by decide,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x670#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x67a#32] at he4
    let c1 : CSt := { c0 with
      pc := 0x67a#32
      regs :=
        { c0.regs with
          X2 := 0x0fb8#32, X10 := 0x0fb8#32, X11 := 0x0fd8#32, X12 := 0x0fb8#32 } }
    have hJ3 := coreIoExec_jal4_tgt 3 0x67a .x1 (-1626) 2 0x67c#32 0x0020#32 c1 im0
      c3MainA_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x67c#32 with pc := 0x0020#32 }
    obtain ⟨c3, im1, heM, hrT, _, hld1, hnt3, hnp3, hpc3, _, h3x2, _⟩ :=
      fe_mul_exec_all 3 c2 im0 w.initE w.initH hload hnt hnp
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; exact .inl (by decide))
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; exact .inl (by decide))
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; exact .inl (by decide))
        (by dsimp_sreg4 [c2, c1]; exact hrE)
        (by dsimp_sreg4 [c2, c1]; exact hrH)
    dsimp_sreg4 [c2, c1] at hrT hpc3 h3x2
    have h3pc : c3.pc = 0x67c#32 := by rw [hpc3]; decide
    have h3sp : c3.regs.X2 = 0x0fb8#32 := h3x2
    have hJ4 := coreIoExec_jal4_tgt 3 0x67c .x1 (-68) 2 0x67e#32 0x638#32 c3 im1
      c3MainA_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 h3pc
    let c4 : CSt := { setSReg c3 .x1 0x67e#32 with pc := 0x638#32 }
    have heMd :=
      c3_madd_s1_exec c4 im1 0 w.initLoIdx w.initLoNeg t21 hld1 hnt3 hnp3 rfl
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; exact hrT)
    have heMd5 := heMd.trans (coreIoExec_bind (Q :=
      C3CombState 0x682#32 t21 (some 21)) fun c5 im2 hPost => by
      rcases hPost with ⟨hrT2, _, _, hld2, hnt5, hnp5, hpc5, _, h5x2⟩
      dsimp_sreg4 [c4] at hrT2 hpc5 h5x2
      have h5pc : c5.pc = 0x67e#32 := by rw [hpc5]; decide
      have h5sp : c5.regs.X2 = 0x0fb8#32 := h5x2.trans h3sp
      have h5 := coreIoExec_of_slBlock4 3 2 0x67e c3Init5Ops c5 im2 []
        c3MainA_dec.2.2.2.2.2.2.2.2.2.2.2.2 hld2 hnt5 hnp5 h5pc (by
          dsimp_pre4 [c3Init5Ops]
          rw [h5sp]
          simp only [isCoreStackAddr, coreStackBase]
          exact ⟨trivial, by decide, trivial⟩)
      have he5 := h5.1
      have hld3 := h5.2.1
      dsimp_sl4 [c3Init5Ops] at he5 hld3
      simp only [h5pc, h5sp, BitVec.zero_add,
        i64w4 21 21#32,
        i64w4 64 64#32,
        bve4 (0x67e#32 + 2#32 + 2#32) 0x682#32] at he5 hld3
      let im3 := im2.writeWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) 21#32
      have hag23 : imemAgreeOutside im2 im3 (0x0fb8 / 4 + 16) (0x0fb8 / 4 + 17) :=
        imemAgreeOutside_writeWord (by decide) (by decide) _
      have hrT3 : readWords im3 0x0fb8#32 8 = t21 := by
        rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide))]
        exact h3sp ▸ hrT2
      exact he5.conseq (fun _ _ h => h) fun c im ⟨hc, him⟩ => by
        subst hc him
        refine ⟨hld3, hnt5, hnp5, rfl, rfl, hrT3, ?_⟩
        simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte])
    exact coreIoExec_cast ((((he4.trans hJ3).trans heM).trans hJ4).trans heMd5)
      (by
        dsimp only [mkCombCmd]
        generalize feMulTr 3 = m
        generalize c3MaddS1Tr _ _ = md
        simp_app)
  exact coreIoExec_cast ((hS0.trans hS1).trans hS2)
    (reassoc_c3P1Init _ _ _ _ _ _ _ _ _ _ _)

/-! ## 4. Main `2×6`-Comb Loop & Phase 4 SafeGCD Execution -/

private theorem c3_wait_helper (pc0 : Nat) (ofs : Int64) (mask : W32)
    (ops : List (Nat × MiniOp4 × Nat))
    (hDec : decodeSLBlock4 3 pc0 1 = some ops)
    (hOps : ops = [(pc0, .imm .addi .x10 .x0 (Int64.ofInt mask.toNat), 2)])
    (hMaskEq : (Int64.ofInt mask.toNat).toBitVec.setWidth 32 = mask)
    (hMaskNe : mask ≠ 0#32)
    (hJal : checkJal4At 3 (pc0 + 2) .x1 ofs 2 = true)
    (hTgt : (w32 (pc0 + 2) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = 0x6#32)
    (hPc2 : w32 pc0 + 2#32 = w32 (pc0 + 2))
    (hPc4 : w32 (pc0 + 2) + 2#32 = w32 (pc0 + 4))
    (hPc4Ev : w32 (pc0 + 4) &&& ~~~1#32 = w32 (pc0 + 4))
    {Inv : CSt → Imem → Prop}
    (hInv : ∀ c im v, Inv c im → Inv { c with
      pc := w32 (pc0 + 4)
      regs := { c.regs with X1 := w32 (pc0 + 4), X10 := mask, X11 := v }
      eventMask := mask } im) :
    CoreIoExec 3 ([(w32 pc0, .pure), (w32 (pc0 + 2), .pure)] ++
        c3WaitEvTr mask)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = w32 pc0 ∧ Inv c im)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = w32 (pc0 + 4) ∧ Inv c im) := by
  subst hOps
  refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hI⟩ => ?_
  have h1 := coreIoExec_of_slBlock4 3 1 pc0 _ c0 im0 [] hDec hload hnt hnp hpc
    (by dsimp_pre4; trivial)
  have he1 := h1.1
  dsimp_sl4 at he1
  simp only [hpc, BitVec.zero_add, hMaskEq, hPc2] at he1
  let c1 : CSt := { c0 with
    pc := w32 (pc0 + 2), regs := { c0.regs with X10 := mask } }
  have hJ := coreIoExec_jal4_tgt 3 (pc0 + 2) .x1 ofs 2 (w32 (pc0 + 4)) 0x6#32 c1 im0
    hJal hPc4 hTgt hload hnt hnp rfl
  let c2 : CSt := { setSReg c1 .x1 (w32 (pc0 + 4)) with pc := 0x6#32 }
  have hW := c3_wait_ev_exec c2 im0 hload hnt hnp rfl (by simpa [c2, setSReg, BioRegs.set, c1])
  exact ((he1.trans hJ).trans hW).conseq (fun _ _ h => h) (fun c im ⟨v, hc, him⟩ => by
    subst hc
    subst him
    dsimp_sreg4 [c2, c1]
    rw [hPc4Ev]
    exact ⟨hload, hnt, hnp, rfl, hInv c0 im v hI⟩)

private theorem c3_comb_round_exec (r : Core3CombRound) (hr : r.Valid)
    (T : L32) (k : Nat) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    let tNext := reduce512_8 (win4Mul16 r.hiH r.hiE)
    CoreIoExec 3 (c3CombRoundTr r)
      (C3CombState 0x682#32 T (some k))
      (C3CombState (if k = 1 then 0x6c2#32 else 0x682#32) tNext (some (k - 1))) := by
  intro tNext
  rcases hr with ⟨hxLen, hyLen, hhLen, heLen, hHLen⟩
  let xy := pfAdd8 r.dblX r.dblY
  let s := reduce512_8 (win4Mul16 xy xy)
  let eNeg := pfSub8 s r.dblH'
  let tDbl := reduce512_8 (win4Mul16 eNeg r.dblH')
  let cmdHi := mkCombCmd 1 r.hiIdx r.hiNeg
  let cHi := reduce512_8 (win4Mul16 tDbl (coreTblWords 3 1 r.hiIdx))
  let cmdLo := mkCombCmd 0 r.loIdx r.loNeg
  let cLo := reduce512_8 (win4Mul16 tNext (coreTblWords 3 0 r.loIdx))
  have hW1 : CoreIoExec 3 ([(0x682#32, .pure), (0x684#32, .pure)] ++ c3WaitEvTr 1#32)
      (C3CombState 0x682#32 T (some k)) (C3CombState 0x686#32 T (some k)) := by
    refine (c3_wait_helper 0x682 (-1662) 1#32 c3LpW1Ops c3MainB_dec.1 rfl (by decide) (by decide)
      c3MainB_dec.2.1 (by decide) (by decide) (by decide) (by decide)
      (Inv := fun c im => c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fb8#32 8 = T ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)
      (fun _ _ _ h => h)).conseq (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  have hW2 : CoreIoExec 3 ([(0x686#32, .pure), (0x688#32, .pure)] ++ c3WaitEvTr 2#32)
      (C3CombState 0x686#32 T (some k)) (C3CombState 0x68a#32 T (some k)) := by
    refine (c3_wait_helper 0x686 (-1666) 2#32 c3LpW2Ops c3MainB_dec.2.2.1 rfl (by decide)
      (by decide) c3MainB_dec.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
      (Inv := fun c im => c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fb8#32 8 = T ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)
      (fun _ _ _ h => h)).conseq (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  have hDbl : CoreIoExec 3
      ([(0x68a#32, BioIoOp.pure), (0x68c#32, .pure)] ++ c3AddX18X19Tr r.dblX r.dblY ++
       [(0x68e#32, BioIoOp.pure), (0x690#32, .evSet 8#24), (0x692#32, .pure), (0x694#32, .pure)] ++
       feSqrTr 3 ++
       [(0x696#32, BioIoOp.pure), (0x698#32, .pure), (0x69a#32, .pure)] ++
       c3SubPopX19PushX17Tr s r.dblH' ++
       [(0x69c#32, BioIoOp.pure), (0x69e#32, .pure), (0x6a0#32, .pure), (0x6a2#32, .pure)] ++
       feMulTr 3 ++ [(0x6a4#32, BioIoOp.pure)] ++ c3MaddS1Tr cmdHi cHi)
      (C3CombState 0x68a#32 T (some k))
      (C3CombState 0x6a6#32 tDbl (some k)) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, _, hit0⟩ => ?_
    have hA1 := coreIoExec_of_slBlock4 3 1 0x68a c3LpAddOps c0 im0 []
      c3MainB_dec.2.2.2.2.1 hload hnt hnp hpc
      (by dsimp_pre4 [c3LpAddOps]; trivial)
    have heA1 := hA1.1
    dsimp_sl4 [c3LpAddOps] at heA1
    simp only [hpc, hsp,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x68a#32 + 2#32) 0x68c#32] at heA1
    let c1 : CSt :=
      { c0 with pc := 0x68c#32, regs := { c0.regs with X2 := 0x0fb8#32, X10 := 0x0fd8#32 } }
    have hJ1 := coreIoExec_jal4_tgt 3 0x68c .x1 (-260) 2 0x68e#32 0x588#32 c1 im0
      c3MainB_dec.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x68e#32 with pc := 0x588#32 }
    obtain ⟨c3, im1, heAdd, hrXY, hag01, hld1, hnt3, hnp3, hpc3, _, h3x2, h3x10⟩ :=
      c3_add_x18_x19_exec c2 im0 r.dblX r.dblY hxLen hyLen hload hnt hnp rfl
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
    dsimp_sreg4 [c2, c1] at hrXY hag01 hpc3 h3x2 h3x10
    have h3pc : c3.pc = 0x68e#32 := by rw [hpc3]; decide
    have h3sp : c3.regs.X2 = 0x0fb8#32 := h3x2
    have hit1 : im1.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
      rw [hag01 _ (.inr (by decide))]; exact hit0
    have hS1 := coreIoExec_of_slBlock4 3 3 0x68e c3LpSqrOps c3 im1 []
      c3MainB_dec.2.2.2.2.2.2.1 hld1 hnt3 hnp3 h3pc
      (by dsimp_pre4 [c3LpSqrOps]; trivial)
    have heS1 := hS1.1
    dsimp_sl4 [c3LpSqrOps] at heS1
    simp only [h3pc, h3x10, BitVec.zero_add,
      i64w4 8 8#32,
      show (8#32 : W32).extractLsb' 0 24 = 8#24 from by decide,
      bve4 (0x68e#32 + 2#32 + 2#32 + 2#32) 0x694#32] at heS1
    let c4 : CSt := { c3 with
      pc := 0x694#32, regs := { c3.regs with X10 := 0x0fd8#32, X11 := 0x0fd8#32, X13 := 8#32 } }
    have hJ2 := coreIoExec_jal4_tgt 3 0x694 .x1 (-1654) 2 0x696#32 0x001e#32 c4 im1
      c3MainB_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 rfl
    let c5 : CSt := { setSReg c4 .x1 0x696#32 with pc := 0x001e#32 }
    obtain ⟨c6, im2, heSqr, hrS, hAg12, hld2, hnt6, hnp6, hpc6, _, h6x2, _⟩ :=
      fe_sqr_exec_all 3 c5 im1 xy hld1 hnt3 hnp3
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c5, c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c5, c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; rw [h3sp]; exact .inl (by decide))
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; decide)
        (by dsimp_sreg4 [c5, c4]; rw [h3sp]; exact .inl (by decide))
        (by dsimp_sreg4 [c5, c4]; exact hrXY)
    dsimp_sreg4 [c5, c4] at hrS hAg12 hpc6 h6x2
    have h6pc : c6.pc = 0x696#32 := by rw [hpc6]; decide
    have h6sp : c6.regs.X2 = 0x0fb8#32 := h6x2.trans h3sp
    have hit2 : im2.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
      rw [hAg12 _ (by rw [h3sp]; exact .inr (by decide)) (.inr (by decide))]; exact hit1
    have hSb1 := coreIoExec_of_slBlock4 3 2 0x696 c3LpSubOps c6 im2 []
      c3MainB_dec.2.2.2.2.2.2.2.2.1 hld2 hnt6 hnp6 h6pc
      (by dsimp_pre4 [c3LpSubOps]; trivial)
    have heSb1 := hSb1.1
    dsimp_sl4 [c3LpSubOps] at heSb1
    simp only [h6pc, h6sp, BitVec.zero_add,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x696#32 + 2#32 + 2#32) 0x69a#32] at heSb1
    let c7 : CSt := { c6 with
      pc := 0x69a#32, regs := { c6.regs with X2 := 0x0fb8#32, X10 := 0x0fd8#32, X12 := 0x0fb8#32 } }
    have hJ3 := coreIoExec_jal4_tgt 3 0x69a .x1 (-180) 2 0x69c#32 0x5e6#32 c7 im2
      c3MainB_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt6 hnp6 rfl
    let c8 : CSt := { setSReg c7 .x1 0x69c#32 with pc := 0x5e6#32 }
    obtain ⟨c9, im3, heSub, hrEN, hrH', hAg23, hld3, hnt9, hnp9, hpc9, _, h9x2, _⟩ :=
      c3_sub_pop_x19_push_x17_exec c8 im2 s r.dblH' hhLen hld2 hnt6 hnp6 rfl
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; decide)
        (by dsimp_sreg4 [c8, c7]; exact .inr (by decide))
        (by dsimp_sreg4 [c8, c7]; exact hrS)
    dsimp_sreg4 [c8, c7] at hrEN hrH' hAg23 hpc9 h9x2
    have h9pc : c9.pc = 0x69c#32 := by rw [hpc9]; decide
    have h9sp : c9.regs.X2 = 0x0fb8#32 := h9x2
    have hit3 : im3.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
      rw [hAg23 _ (.inr (by decide)) (.inr (by decide))]; exact hit2
    have hM1 := coreIoExec_of_slBlock4 3 3 0x69c c3LpMulOps c9 im3 []
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt9 hnp9 h9pc
      (by dsimp_pre4 [c3LpMulOps]; trivial)
    have heM1 := hM1.1
    dsimp_sl4 [c3LpMulOps] at heM1
    simp only [h9pc, h9sp, BitVec.zero_add,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x69c#32 + 2#32 + 2#32 + 2#32) 0x6a2#32] at heM1
    let c10 : CSt := { c9 with
      pc := 0x6a2#32
      regs :=
        { c9.regs with
          X2 := 0x0fb8#32, X10 := 0x0fb8#32, X11 := 0x0fd8#32, X12 := 0x0fb8#32 } }
    have hJ4 := coreIoExec_jal4_tgt 3 0x6a2 .x1 (-1666) 2 0x6a4#32 0x0020#32 c10 im3
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt9 hnp9 rfl
    let c11 : CSt := { setSReg c10 .x1 0x6a4#32 with pc := 0x0020#32 }
    obtain ⟨c12, im4, heMul, hrTd, hAg34, hld4, hnt12, hnp12, hpc12, _, h12x2, _⟩ :=
      fe_mul_exec_all 3 c11 im3 eNeg r.dblH' hld3 hnt9 hnp9
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; exact .inl (by decide))
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; exact .inl (by decide))
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; decide)
        (by dsimp_sreg4 [c11, c10]; exact .inl (by decide))
        (by dsimp_sreg4 [c11, c10]; exact hrEN)
        (by dsimp_sreg4 [c11, c10]; exact hrH')
    dsimp_sreg4 [c11, c10] at hrTd hAg34 hpc12 h12x2
    have h12pc : c12.pc = 0x6a4#32 := by rw [hpc12]; decide
    have h12sp : c12.regs.X2 = 0x0fb8#32 := h12x2
    have hit4 : im4.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
      rw [hAg34 _ (.inr (by decide)) (.inr (by decide))]; exact hit3
    have hJ5 := coreIoExec_jal4_tgt 3 0x6a4 .x1 (-108) 2 0x6a6#32 0x638#32 c12 im4
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt12 hnp12 h12pc
    let c13 : CSt := { setSReg c12 .x1 0x6a6#32 with pc := 0x638#32 }
    have heMd :=
      c3_madd_s1_exec c13 im4 1 r.hiIdx r.hiNeg tDbl hld4 hnt12 hnp12 rfl
        (by dsimp_sreg4 [c13]; rw [h12sp]; decide)
        (by dsimp_sreg4 [c13]; rw [h12sp]; decide)
        (by dsimp_sreg4 [c13]; rw [h12sp]; decide)
        (by dsimp_sreg4 [c13]; rw [h12sp]; decide)
        (by dsimp_sreg4 [c13]; rw [h12sp]; exact hrTd)
    have hFull := (((((heA1.trans hJ1).trans heAdd).trans ((heS1.trans hJ2).trans heSqr)).trans
      ((heSb1.trans hJ3).trans heSub)).trans ((heM1.trans hJ4).trans heMul)).trans (hJ5.trans heMd)
    exact (coreIoExec_cast hFull
      (reassoc_c3Dbl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).conseq (fun _ _ h => h)
      fun c im ⟨hrTd2, _, hAg45, hld5, hnt14, hnp14, hpc14, _, h14x2⟩ => by
        dsimp_sreg4 [c13] at hrTd2 hAg45 hpc14 h14x2
        have hit5 : im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
          rw [hAg45 _ (by rw [h12sp]; exact .inr (by decide))
            (by rw [h12sp]; exact .inr (.inl (by decide)))]
          exact hit4
        exact ⟨hld5, hnt14, hnp14, by rw [hpc14]; decide, h14x2.trans h12sp, h12sp ▸ hrTd2, hit5⟩
  have hW3 : CoreIoExec 3 ([(0x6a6#32, .pure), (0x6a8#32, .pure)] ++ c3WaitEvTr 1#32)
      (C3CombState 0x6a6#32 tDbl (some k)) (C3CombState 0x6aa#32 tDbl (some k)) := by
    refine (c3_wait_helper 0x6a6 (-1698) 1#32 c3LpHiW1Ops
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl (by decide) (by decide)
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
      (Inv := fun c im => c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fb8#32 8 = tDbl ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)
      (fun _ _ _ h => h)).conseq (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun c im h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  have hPop16 : CoreIoExec 3
      ([(0x6aa#32, .pure), (0x6ac#32, .pure)] ++ c3PopX16Tr r.hiE)
      (C3CombState 0x6aa#32 tDbl (some k))
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6ae#32 ∧ c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fd8#32 8 = r.hiE ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, _, hit0⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 3 1 0x6aa c3LpPop16Ops c0 im0 []
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (by dsimp_pre4 [c3LpPop16Ops]; trivial)
    have he1 := h1.1
    dsimp_sl4 [c3LpPop16Ops] at he1
    simp only [hpc, hsp,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x6aa#32 + 2#32) 0x6ac#32] at he1
    let c1 : CSt :=
      { c0 with pc := 0x6ac#32, regs := { c0.regs with X2 := 0x0fb8#32, X10 := 0x0fd8#32 } }
    have hJ := coreIoExec_jal4_tgt 3 0x6ac .x1 (-338) 2 0x6ae#32 0x55a#32 c1 im0
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x6ae#32 with pc := 0x55a#32 }
    obtain ⟨c3, im1, heP, hrE, hag, hld1, hnt3, hnp3, hpc3, _, h3x2⟩ :=
      c3_pop_x16_exec c2 im0 r.hiE heLen hload hnt hnp rfl
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
    dsimp_sreg4 [c2, c1] at hrE hag hpc3 h3x2
    exact ((he1.trans hJ).trans heP).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
      subst hc him
      refine ⟨hld1, hnt3, hnp3, by rw [hpc3]; decide, h3x2, hrE, ?_⟩
      rw [hag _ (.inr (by decide))]; exact hit0)
  have hW4 : CoreIoExec 3 ([(0x6ae#32, .pure), (0x6b0#32, .pure)] ++ c3WaitEvTr 2#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6ae#32 ∧ c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fd8#32 8 = r.hiE ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6b2#32 ∧ c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fd8#32 8 = r.hiE ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k) :=
    c3_wait_helper 0x6ae (-1706) 2#32 c3LpHiW2Ops
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl (by decide) (by decide)
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
      (by decide) (fun _ _ _ h => h)
  have hTail : CoreIoExec 3
      ([(0x6b2#32, .pure), (0x6b4#32, .pure), (0x6b6#32, .pure)] ++ feMulAFifoTr 3 r.hiH ++
       [(0x6b8#32, .pure)] ++ c3MaddS1Tr cmdLo cLo ++
       purePcs ([0x6ba, 0x6bc, 0x6be, 0x6c0].map w32))
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6b2#32 ∧ c.regs.X2 = 0x0fb8#32 ∧ readWords im 0x0fd8#32 8 = r.hiE ∧
        im.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k)
      (C3CombState (if k = 1 then 0x6c2#32 else 0x682#32) tNext (some (k - 1))) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrE, hit0⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 3 2 0x6b2 c3LpMulFifoOps c0 im0 []
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (by dsimp_pre4 [c3LpMulFifoOps]; trivial)
    have he1 := h1.1
    dsimp_sl4 [c3LpMulFifoOps] at he1
    simp only [hpc, hsp, BitVec.zero_add,
      show (0x0fb8#32 : W32) + (32 : Int64).toBitVec.setWidth 32 = 0x0fd8#32 from by decide,
      bve4 (0x6b2#32 + 2#32 + 2#32) 0x6b6#32] at he1
    let c1 : CSt := { c0 with
      pc := 0x6b6#32, regs := { c0.regs with X2 := 0x0fb8#32, X10 := 0x0fb8#32, X12 := 0x0fd8#32 } }
    have hJ1 := coreIoExec_jal4_tgt 3 0x6b6 .x1 (-1702) 2 0x6b8#32 0x0010#32 c1 im0
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x6b8#32 with pc := 0x0010#32 }
    obtain ⟨c3, im1, heMF, hrTn, hAg01, hld1, hnt3, hnp3, hpc3, _, h3x2, _⟩ :=
      fe_mul_a_fifo_exec_all 3 (by decide) c2 im0 r.hiH r.hiE hHLen hload hnt hnp
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; exact .inl (by decide))
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; exact .inl (by decide))
        (by dsimp_sreg4 [c2, c1]; exact hrE)
    dsimp_sreg4 [c2, c1] at hrTn hAg01 hpc3 h3x2
    have h3pc : c3.pc = 0x6b8#32 := by rw [hpc3]; decide
    have h3sp : c3.regs.X2 = 0x0fb8#32 := h3x2
    have hit1 : im1.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
      rw [hAg01 _ (.inr (by decide)) (.inr (by decide))]; exact hit0
    have hJ2 := coreIoExec_jal4_tgt 3 0x6b8 .x1 (-128) 2 0x6ba#32 0x638#32 c3 im1
      c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hld1 hnt3 hnp3 h3pc
    let c4 : CSt := { setSReg c3 .x1 0x6ba#32 with pc := 0x638#32 }
    have heMd :=
      c3_madd_s1_exec c4 im1 0 r.loIdx r.loNeg tNext hld1 hnt3 hnp3 rfl
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; decide)
        (by dsimp_sreg4 [c4]; rw [h3sp]; exact hrTn)
    have heMdDec := heMd.trans
      (coreIoExec_bind (Q :=
        C3CombState (if k = 1 then 0x6c2#32 else 0x682#32) tNext (some (k - 1)))
        fun c5 im2 hPost => by
      rcases hPost with ⟨hrTn2, _, hAg12, hld2, hnt5, hnp5, hpc5, _, h5x2⟩
      dsimp_sreg4 [c4] at hrTn2 hAg12 hpc5 h5x2
      have h5pc : c5.pc = 0x6ba#32 := by rw [hpc5]; decide
      have h5sp : c5.regs.X2 = 0x0fb8#32 := h5x2.trans h3sp
      have hit2 : im2.readWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) = w32 k := by
        rw [hAg12 _ (by rw [h3sp]; exact .inr (by decide))
          (by rw [h3sp]; exact .inr (.inl (by decide)))]
        exact hit1
      have hkm1 : w32 k + (-1 : Int64).toBitVec.setWidth 32 = w32 (k - 1) :=
        by
        rw [i64w4 (-1) 0xffffffff#32]
        exact bv32_ofNat_sub1' k hk1 (by omega)
      have hD := coreIoExec_of_slBlock4 3 3 0x6ba c3LpDecOps c5 im2 []
        c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt5 hnp5 h5pc
        (pre_c3LpDec c5 im2 h5sp (-1))
      let im3 := im2.writeWord ((0x0fb8#32 + 64#32).extractLsb' 2 10) (w32 (k - 1))
      let c6 : CSt := { c5 with
        pc := 0x6c0#32, regs := { c5.regs with X10 := w32 (k - 1) } }
      have heqD : evalSLBlock4 c3LpDecOps c5 im2 [] =
          (c6, im3, [], [(0x6ba#32, BioIoOp.pure), (0x6bc#32, .pure), (0x6be#32, .pure)]) :=
        eval_c3LpDec c5 im2 h5pc h5sp (-1) (w32 k) (w32 (k - 1)) hit2 hkm1
      rw [heqD] at hD
      dsimp only at hD
      have heD := hD.1
      have hld3 := hD.2.1
      have hBr := coreIoExec_branch4_tgt 3 0x6c0 1 .x10 .x0 (-62) 2 0x682#32 0x6c2#32 c6 im3
        c3MainB_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
        hld3 hnt5 hnp5 rfl
      have hpcEnd : (if (w32 (k - 1) != 0#32) = true then 0x682#32 else 0x6c2#32) =
          if k = 1 then 0x6c2#32 else 0x682#32 := by
        by_cases h1 : k = 1
        · subst h1
          decide
        · have hne : w32 (k - 1) ≠ 0#32 := fun h => by
            have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at this
            omega
          simp only [h1, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
      have hag23 : imemAgreeOutside im2 im3 (0x0fb8 / 4 + 16) (0x0fb8 / 4 + 17) :=
        imemAgreeOutside_writeWord (by decide) (by decide) _
      have hrTn3 : readWords im3 0x0fb8#32 8 = tNext := by
        rw [readWords_eq_of_agreeOutside hag23 (by decide) (by decide) (.inl (by decide))]
        exact h3sp ▸ hrTn2
      exact (heD.trans hBr).conseq (fun _ _ h => h) fun c im ⟨hc, him⟩ => by
        subst hc him
        refine ⟨hld3, hnt5, hnp5, ?_, h5sp, hrTn3, ?_⟩
        · simpa [getSReg, BioRegs.get, c6] using hpcEnd
        · simp only [im3, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte])
    have hFull := (((he1.trans hJ1).trans heMF).trans hJ2).trans heMdDec
    exact coreIoExec_cast hFull (by
      dsimp only [cmdLo, cLo, mkCombCmd]
      generalize feMulAFifoTr 3 _ = mf
      generalize c3MaddS1Tr _ _ = md
      simp_app [purePcs, List.map_cons, List.map_nil])
  exact coreIoExec_cast
    ((((((hW1.trans hW2).trans hDbl).trans hW3).trans hPop16).trans hW4).trans hTail)
    (reassoc_c3CombRound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem c3_comb_loop_exec (rs : List Core3CombRound) (T : L32)
    (hLen : 1 ≤ rs.length) (hLe21 : rs.length ≤ 21) (hVal : ∀ r ∈ rs, r.Valid) :
    CoreIoExec 3 (rs.map c3CombRoundTr).flatten
      (C3CombState 0x682#32 T (some rs.length))
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c2#32 ∧ c.regs.X2 = 0x0fb8#32) := by
  induction rs generalizing T with
  | nil => simp at hLen
  | cons r rest ih =>
    have hr := c3_comb_round_exec r (hVal r List.mem_cons_self) T (rest.length + 1)
      (by omega) (by simpa using hLe21)
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.zero_add, ↓reduceIte, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil] at hr ⊢
      exact hr.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    | cons r2 rest2 =>
      have hne : (r2 :: rest2).length + 1 ≠ 1 := by simp
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel] at hr
      have hRest := ih (reduce512_8 (win4Mul16 r.hiH r.hiE)) (by simp)
        (by simp only [List.length_cons] at hLe21 ⊢; omega)
        (fun x hx => hVal x (List.mem_cons_of_mem _ hx))
      simpa only [List.map_cons, List.flatten_cons, List.length_cons] using hr.trans hRest

private theorem c3_phase4_init_exec (zFolded : L32) (hz : zFolded.length = 8) :
    CoreIoExec 3 (c3Phase4InitTr zFolded)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c2#32 ∧ c.regs.X2 = 0x0fb8#32)
      (C3SgState 0x6ea#32 (p25519Words ++ [0#32]) (zFolded ++ [0#32]) 20) := by
  have hS0 : CoreIoExec 3
      ([(0x6c2#32, .pure), (0x6c4#32, .pure), (0x6c6#32, .pure)] ++ c3WaitEvTr 8#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c2#32 ∧ c.regs.X2 = 0x0fb8#32)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c8#32 ∧ c.regs.X2 = 0x0f78#32) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 3 2 0x6c2 c3P4PreOps c0 im0 [] c3MainC_dec.1
      hload hnt hnp hpc (by dsimp_pre4 [c3P4PreOps]; trivial)
    let c1 : CSt := { c0 with
      pc := 0x6c6#32, regs := { c0.regs with X2 := 0x0f78#32, X10 := 8#32 } }
    have heq1 : evalSLBlock4 c3P4PreOps c0 im0 [] =
        (c1, im0, [], [(0x6c2#32, BioIoOp.pure), (0x6c4#32, .pure)]) :=
      eval_c3P4Pre c0 im0 hpc hsp (-64) 0x0f78#32 (by decide)
    rw [heq1] at h1
    dsimp only at h1
    have he1 := h1.1
    have hJ := coreIoExec_jal4_tgt 3 0x6c6 .x1 (-1728) 2 0x6c8#32 0x6#32 c1 im0
      c3MainC_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x6c8#32 with pc := 0x6#32 }
    have hW := c3_wait_ev_exec c2 im0 hload hnt hnp rfl
      (by dsimp_sreg4 [c2, c1]; decide)
    exact ((he1.trans hJ).trans hW).conseq (fun _ _ h => h) (fun c im ⟨v, hc, him⟩ => by
      subst hc him
      exact ⟨hload, hnt, hnp, by dsimp_sreg4 [c2]; decide, rfl⟩)
  have hS1 : CoreIoExec 3
      ([(0x6c8#32, .pure), (0x6ca#32, .pure)] ++ c3PopX19Tr zFolded ++
       purePcs ([0x6cc, 0x6ce, 0x6d0, 0x6d2, 0x6d4, 0x6d6, 0x6d8, 0x6da, 0x6dc, 0x6de,
         0x6e0, 0x6e2, 0x6e4, 0x6e6, 0x6e8].map w32))
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x6c8#32 ∧ c.regs.X2 = 0x0f78#32)
      (C3SgState 0x6ea#32 (p25519Words ++ [0#32]) (zFolded ++ [0#32]) 20) := by
    refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 3 1 0x6c8 c3P4PopOps c0 im0 [] c3MainC_dec.2.2.1
      hload hnt hnp hpc (by dsimp_pre4 [c3P4PopOps]; trivial)
    have he1 := h1.1
    dsimp_sl4 [c3P4PopOps] at he1
    simp only [hpc, hsp,
      show (0x0f78#32 : W32) + (72 : Int64).toBitVec.setWidth 32 = 0x0fc0#32 from by decide,
      bve4 (0x6c8#32 + 2#32) 0x6ca#32] at he1
    let c1 : CSt :=
      { c0 with pc := 0x6ca#32, regs := { c0.regs with X2 := 0x0f78#32, X10 := 0x0fc0#32 } }
    have hJ := coreIoExec_jal4_tgt 3 0x6ca .x1 (-382) 2 0x6cc#32 0x54c#32 c1 im0
      c3MainC_dec.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : CSt := { setSReg c1 .x1 0x6cc#32 with pc := 0x54c#32 }
    obtain ⟨c3, im1, heP, hrZ, _, hld1, hnt3, hnp3, hpc3, _, h3x2⟩ :=
      c3_pop_x19_exec c2 im0 zFolded hz hload hnt hnp rfl
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
        (by dsimp_sreg4 [c2, c1]; decide)
    dsimp_sreg4 [c2, c1] at hrZ hpc3 h3x2
    have h3pc : c3.pc = 0x6cc#32 := by rw [hpc3]; decide
    have h3sp : c3.regs.X2 = 0x0f78#32 := h3x2
    obtain ⟨v19, hv19eq⟩ : ∃ v : W32, v = 0xffffffed#32 := ⟨_, rfl⟩
    obtain ⟨v1, hv1eq⟩ : ∃ v : W32, v = 0xffffffff#32 := ⟨_, rfl⟩
    obtain ⟨vhi, hvhieq⟩ : ∃ v : W32, v = 0x7fffffff#32 := ⟨_, rfl⟩
    have hv19 : 0#32 + (-19 : Int64).toBitVec.setWidth 32 = v19 := by rw [hv19eq]; decide
    have hv1 : 0#32 + (-1 : Int64).toBitVec.setWidth 32 = v1 := by rw [hv1eq]; decide
    have hvhi : v1.ushiftRight 1 = vhi := by rw [hv1eq, hvhieq]; decide
    have h2 := coreIoExec_of_slBlock4 3 15 0x6cc c3P4SetupOps c3 im1 [] c3MainC_dec.2.2.2.2.1
      hld1 hnt3 hnp3 h3pc (pre_c3P4Setup c3 im1 h3sp (-19) (-1) v19 v1 hv19 hv1)
    let im2 := c3P4Im2 im1 v19 v1 vhi
    have heq2 : evalSLBlock4 c3P4SetupOps c3 im1 [] =
        ({ c3 with pc := 0x6ea#32, regs := { c3.regs with X10 := 20#32, X13 := vhi } },
         im2, [], purePcs ([0x6cc, 0x6ce, 0x6d0, 0x6d2, 0x6d4, 0x6d6, 0x6d8, 0x6da, 0x6dc, 0x6de,
           0x6e0, 0x6e2, 0x6e4, 0x6e6, 0x6e8].map w32)) :=
      eval_c3P4Setup c3 im1 h3pc h3sp (-19) (-1) v19 v1 vhi hv19 hv1 hvhi
    rw [heq2] at h2
    dsimp only at h2
    have he2 := h2.1
    have hld2 := h2.2.1
    have hWr : ∀ (m : Imem) (a b : BitVec 10) (v : W32), a ≠ b →
        (m.writeWord a v).readWord b = m.readWord b := fun m a b v hne => by
      simp only [readWord_writeWord_ite, beq_false_of_ne (Ne.symm hne), Bool.false_eq_true,
        ↓reduceIte]
    have hWrEq : ∀ (m : Imem) (a : BitVec 10) (v : W32), (m.writeWord a v).readWord a = v :=
      fun m a v => by simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    have hWrAt : ∀ (m : Imem) (a b : BitVec 10) (v : W32), a = b →
        (m.writeWord a v).readWord b = v := fun m a b v h => h ▸ hWrEq m a v
    have hRdIm2 : ∀ (w : BitVec 10),
        (w.toNat < 0x0f78 / 4 + 9 ∨ 0x0f78 / 4 + 18 ≤ w.toNat) →
        w.toNat ≠ 0x0f78 / 4 + 26 → w.toNat ≠ 0x0f78 / 4 + 31 →
        im2.readWord w = im1.readWord w := fun w h1 h26 h31 => by
      dsimp only [im2, c3P4Im2]
      repeat rw [hWr _ _ w _ (fun heq => by have := congrArg BitVec.toNat heq; simp at this; omega)]
    have hF : readWords im2 (0x0f78#32 + 36#32) 9 = p25519Words ++ [0#32] := by
      have hAt : ∀ (k : Nat) (hk : k < 9),
          im2.readWord (((0x0f78#32 + 36#32) + w32 (4 * k)).extractLsb' 2 10) =
            [v19, v1, v1, v1, v1, v1, v1, vhi, 0#32][k]'(by simp; omega) := fun k hk => by
        have hcc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          dsimp only [im2, c3P4Im2]
          repeat first
            | exact hWrAt _ _ _ _ (by decide)
            | (rw [hWr _ _ _ _ (by decide)]))
      have hEq : readWords im2 (0x0f78#32 + 36#32) 9 = [v19, v1, v1, v1, v1, v1, v1, vhi, 0#32] :=
        by
        have cc : ∀ {a b : W32} {l1 l2 : L32},
            a = b → l1 = l2 → a :: l1 = b :: l2 := fun h1 h2 => by rw [h1, h2]
        simp only [readWords, BitVec.add_assoc]
        exact cc (by simpa only [Nat.mul_zero, BitVec.add_zero,
          List.getElem_cons_zero] using hAt 0 (by decide))
          (cc (hAt 1 (by decide)) (cc (hAt 2 (by decide)) (cc (hAt 3 (by decide))
          (cc (hAt 4 (by decide)) (cc (hAt 5 (by decide)) (cc (hAt 6 (by decide))
          (cc (hAt 7 (by decide)) (cc (hAt 8 (by decide)) rfl))))))))
      rw [hEq, hv19eq, hv1eq, hvhieq]
      rfl
    have hG : readWords im2 (0x0f78#32 + 72#32) 9 = zFolded ++ [0#32] := by
      rw [readWords_split (k := 8) (by decide)]
      have hG8 : readWords im2 (0x0f78#32 + 72#32) 8 = readWords im1 0x0fc0#32 8 := by
        have hEq1 : (0x0f78#32 + 72#32 : W32) = 0x0fc0#32 := by decide
        rw [hEq1]
        have hLoop : ∀ k (hk : k ≤ 8),
            readWords im2 (0x0fc0#32 + w32 (4 * (8 - k))) k =
            readWords im1 (0x0fc0#32 + w32 (4 * (8 - k))) k := fun k hk => by
          induction k with
          | zero => rfl
          | succ m ih =>
            unfold readWords
            have ha : 0x0fc0#32 + w32 (4 * (8 - (m + 1))) + 4#32 =
                0x0fc0#32 + w32 (4 * (8 - m)) := by
              rw [BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add]
              omega
            rw [ha, ih (by omega), hRdIm2 _ (.inr (by
              simp_ext [BitVec.toNat_add]; omega))
              (by
                simp_ext [BitVec.toNat_add]; omega)
              (by
                simp_ext [BitVec.toNat_add]; omega)]
        simpa [BitVec.add_zero] using hLoop 8 (Nat.le_refl _)
      have hG9 : readWords im2 (0x0f78#32 + 72#32 + w32 (4 * 8)) (9 - 8) = [0#32] :=
        congrArg (· :: []) (by
          dsimp only [im2, c3P4Im2]
          repeat first | exact hWrAt _ _ _ _ (by decide) | (rw [hWr _ _ _ _ (by decide)]))
      rw [hG8, hrZ, hG9]
    have hIt : im2.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10) = 20#32 := hWrEq _ _ _
    have hFull := ((he1.trans hJ).trans heP).trans he2
    exact (coreIoExec_cast hFull (by
      generalize c3PopX19Tr zFolded = p
      simp only [purePcs, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append])).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
      subst hc him
      exact ⟨hld2, hnt3, hnp3, rfl, h3sp, hF, hG, hIt⟩)
  exact coreIoExec_cast (hS0.trans hS1) (by
    unfold c3Phase4InitTr
    simp only [List.append_assoc])

private theorem c3_sg_cpy_loop_exec (total k : Nat) (hk1 : 1 ≤ k) (hkT : k ≤ total)
    (ht9 : total ≤ 9) (c0 : CSt) (im0 : Imem) (src : L32)
    (hsl : src.length = k)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x744#32) (h6 : c0.regs.X6 = w32 k)
    (h10 : c0.regs.X10 = 0x0f78#32 + w32 (4 * (total - k)))
    (h11 : c0.regs.X11 = (0x0f78#32 + 36#32) + w32 (4 * (total - k)))
    (hSrc : readWords im0 (0x0f78#32 + w32 (4 * (total - k))) k = src) :
    ∃ (cF : CSt) (imF : Imem),
      CoreIoExec 3
        (purePcs ((List.replicate k [0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e]).flatten.map
          w32))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF ((0x0f78#32 + 36#32) + w32 (4 * (total - k))) k = src ∧
      imemAgreeOutside im0 imF (0x0f78 / 4 + 9 + (total - k)) (0x0f78 / 4 + 9 + total) ∧
      coreImemLoaded 3 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0x752#32 ∧ cF.regs.X2 = c0.regs.X2 := by
  induction k generalizing c0 im0 src with
  | zero => omega
  | succ m ih =>
    rcases src with _ | ⟨x, rest⟩
    · simp at hsl
    have hx : im0.readWord ((0x0f78#32 + w32 (4 * (total - (m + 1)))).extractLsb' 2 10)
        = x := by
      simp only [readWords, List.cons.injEq] at hSrc
      exact hSrc.1
    have h0 := i64w4 0 0#32
    have h4 := i64w4 4 4#32
    have hm1 := i64w4 (-1) 0xffffffff#32
    have hA10 : (0x0f78#32 + w32 (4 * (total - (m + 1)))).toNat =
        0x0f78 + 4 * (total - (m + 1)) := by
      simp [BitVec.toNat_add]
      omega
    have hA11 : ((0x0f78#32 + 36#32) + w32 (4 * (total - (m + 1)))).toNat =
        0x0f78 + 36 + 4 * (total - (m + 1)) := by
      simp [BitVec.toNat_add]
      omega
    have hadd10 : 0x0f78#32 + w32 (4 * (total - (m + 1))) + 4#32 =
        0x0f78#32 + w32 (4 * (total - m)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
      omega
    have hadd11 : (0x0f78#32 + 36#32) + w32 (4 * (total - (m + 1))) + 4#32 =
        (0x0f78#32 + 36#32) + w32 (4 * (total - m)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
      omega
    have hcnt' : c0.regs.X6 + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
      rw [h6, hm1]; exact bv32_ofNat_sub1' (m + 1) (by omega) (by omega)
    have hrx : im0.readWord (c0.regs.X10.extractLsb' 2 10) = x := by rw [h10, hx]
    have hp10' : c0.regs.X10 + 4#32 = 0x0f78#32 + w32 (4 * (total - m)) := by
      rw [h10, hadd10]
    have hp11' : c0.regs.X11 + 4#32 = (0x0f78#32 + 36#32) + w32 (4 * (total - m)) := by
      rw [h11, hadd11]
    have hS := coreIoExec_of_slBlock4 3 5 0x744 c3SgCpyStepOps c0 im0 []
      c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (pre_c3SgCpyStep c0 im0 (-1) (by rw [h10]; exact ⟨by omega, by omega⟩)
        (by rw [h11]; exact ⟨by simp only [coreStackBase]; omega, by omega, by omega⟩))
    let im1 := im0.writeWord
      (((0x0f78#32 + 36#32) + w32 (4 * (total - (m + 1)))).extractLsb' 2 10) x
    let c1 : CSt := { c0 with
      pc := 0x74e#32
      regs := { c0.regs with
        X6 := w32 m
        X10 := 0x0f78#32 + w32 (4 * (total - m))
        X11 := (0x0f78#32 + 36#32) + w32 (4 * (total - m))
        X14 := x } }
    have heqS : evalSLBlock4 c3SgCpyStepOps c0 im0 [] =
        (c1, im1, [], [(0x744#32, BioIoOp.pure), (0x746#32, .pure), (0x748#32, .pure),
          (0x74a#32, .pure), (0x74c#32, .pure)]) :=
      eval_c3SgCpyStep c0 im0 hpc (-1) x _ _ _ _ hrx hp10' h11 hadd11 hcnt'
    rw [heqS] at hS
    dsimp only at hS
    have heS := hS.1
    have hld1 := hS.2.1
    have hBr := coreIoExec_branch4_tgt 3 0x74e 1 .x6 .x0 (-10) 4 0x744#32 0x752#32 c1 im1
      c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      hld1 hnt hnp rfl
    have hcond : (w32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx : (((0x0f78#32 + 36#32) +
      w32 (4 * (total - (m + 1)))).extractLsb' 2 10).toNat =
        0x0f78 / 4 + 9 + (total - (m + 1)) := by
      simp_ext [hA11]
      omega
    have hag01 : imemAgreeOutside im0 im1 (0x0f78 / 4 + 9 + (total - (m + 1)))
        (0x0f78 / 4 + 9 + (total - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hsl)
      subst hnil
      simp_ite [ne_eq, not_true_eq_false, decide_false] at hBr
      refine ⟨{ c1 with pc := 0x752#32 }, im1, heS.trans hBr, ?_,
        imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega), hld1, hnt, hnp, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hRestSrc : readWords im1 (0x0f78#32 + w32 (4 * (total - (m' + 1))))
          (m' + 1) = rest := by
        have hA' : (0x0f78#32 + w32 (4 * (total - (m' + 1)))).toNat =
            0x0f78 + 4 * (total - (m' + 1)) := by
          simp [BitVec.toNat_add]
          omega
        rw [readWords_eq_of_agreeOutside hag01 (by omega) (by omega) (.inl (by omega))]
        simp only [readWords, hadd10, List.cons.injEq] at hSrc
        exact hSrc.2
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0x744#32 } im1 rest (by simpa using hsl)
          hld1 hnt hnp rfl rfl rfl rfl hRestSrc
      have htr : (purePcs ([0x744, 0x746, 0x748, 0x74a, 0x74c].map w32) ++
          [(0x74e#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e]).flatten.map
            w32) =
          purePcs ((List.replicate (m' + 2) [0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e]).flatten.map
            w32) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, htr ▸ (heS.trans hBr).trans heR, ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2⟩
      conv => lhs; unfold readWords
      rw [hadd11, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]

private theorem sgUpdateFg_len {u v : W32} {f g : L32}
    (hf : 2 ≤ f.length) (hfg : f.length = g.length) :
    (sgUpdateFg u v f g).length = f.length := by
  have hLoop : ∀ (f' g' : L32) (prev acc : W32),
      f'.length = g'.length → 1 ≤ f'.length →
      (sgFgLoop u v f' g' prev acc).length = f'.length + 1 := by
    intro f'
    induction f' with
    | nil => intro g' _ _ _ h1; simp at h1
    | cons a ta ih =>
      intro g' prev acc hlen _
      cases g' with
      | nil => simp at hlen
      | cons b tb =>
        cases ta with
        | nil =>
          cases tb with
          | nil => simp [sgFgLoop]
          | cons _ _ => simp at hlen
        | cons a2 ta2 =>
          cases tb with
          | nil => simp at hlen
          | cons b2 tb2 =>
            simp only [sgFgLoop, List.length_cons]
            rw [ih (b2 :: tb2) _ _ (by simpa using hlen) (by simp)]
            simp
  rcases f with _ | ⟨f0, ft⟩
  · simp at hf
  rcases g with _ | ⟨g0, gt⟩
  · simp at hfg
  simp only [sgUpdateFg]
  rw [hLoop ft gt _ _ (by simpa using hfg) (by simpa using hf)]
  simp

private theorem c3_sg_round_exec (rem : Nat) (hrem1 : 1 ≤ rem) (hrem19 : rem ≤ 19)
    (f g : L32) (hfl : f.length = 9) (hgl : g.length = 9) (sr : Core3SgRound) :
    let step := c3SgRoundStep rem f g sr
    CoreIoExec 3 step.1
      (C3SgState 0x6ea#32 f g (rem + 1))
      (C3SgState 0x6ea#32 step.2.1 step.2.2 rem) := by
  intro step
  let n := c3SgN rem
  have hn2 : 2 ≤ n := by unfold n c3SgN; omega
  have hn8 : n ≤ 8 := by unfold n c3SgN; omega
  let f0' := sgLimb0 sr.u sr.v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
  let g0' := sgLimb0 sr.q sr.r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
  let fUpd := sgUpdateFg sr.u sr.v (f.take (n + 1)) (g.take (n + 1))
  let gUpd := sgUpdateFg sr.q sr.r (f.take (n + 1)) (g.take (n + 1))
  have hfUpdLen : fUpd.length = n + 1 := by
    have h1 : (f.take (n + 1)).length = n + 1 := by simp [hfl]; omega
    have h2 : (g.take (n + 1)).length = n + 1 := by simp [hgl]; omega
    exact (sgUpdateFg_len (by omega) (h1.trans h2.symm)).trans h1
  have hgUpdLen : gUpd.length = n + 1 := by
    have h1 : (f.take (n + 1)).length = n + 1 := by simp [hfl]; omega
    have h2 : (g.take (n + 1)).length = n + 1 := by simp [hgl]; omega
    exact (sgUpdateFg_len (by omega) (h1.trans h2.symm)).trans h1
  refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrF, hrG, hit0⟩ => ?_
  have hremSub : w32 (rem + 1) + (-1 : Int64).toBitVec.setWidth 32 =
      w32 rem := by
    rw [i64w4 (-1) 0xffffffff#32]
    exact bv32_ofNat_sub1' (rem + 1) (by omega) (by omega)
  have hHd := coreIoExec_of_slBlock4 3 5 0x6ea c3SgHeadOps c0 im0 [sr.u, sr.v]
    c3MainC_dec.2.2.2.2.2.1 hload hnt hnp hpc (pre_c3SgHead c0 im0 sr.u sr.v hsp (-1))
  let im1 := im0.writeWord ((0x0f78#32 + 124#32).extractLsb' 2 10) (w32 rem)
  let c1 : CSt := { c0 with
    pc := 0x6f4#32
    regs := { c0.regs with X5 := w32 rem, X8 := sr.u, X9 := sr.v } }
  have heqHd : evalSLBlock4 c3SgHeadOps c0 im0 [sr.u, sr.v] =
      (c1, im1, [], [(0x6ea#32, .fifoPop 3 sr.u), (0x6ec#32, .fifoPop 3 sr.v),
        (0x6ee#32, .pure), (0x6f0#32, .pure), (0x6f2#32, .pure)]) :=
    eval_c3SgHead c0 im0 sr.u sr.v hpc hsp (-1) (w32 (rem + 1)) (w32 rem)
      hit0 hremSub
  rw [heqHd] at hHd
  dsimp only at hHd
  have heHd := hHd.1
  have hld1 := hHd.2.1
  have hBr0 := coreIoExec_branch4_tgt 3 0x6f4 0 .x5 .x0 96 4 0x754#32 0x6f8#32 c1 im1
    c3MainC_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  have hremNe : (w32 rem == 0#32) = false := by
    apply beq_false_of_ne
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  simp_ite [getSReg, BioRegs.get, c1, hremNe] at hBr0
  dsimp only [c1] at heHd
  rw [hsp] at heHd hBr0
  let c2 : CSt := { c1 with pc := 0x6f8#32 }
  have hL0A := coreIoExec_of_slBlock4 3 2 0x6f8 c3SgL0AOps c2 im1 []
    c3MainC_dec.2.2.2.2.2.2.2.1 hld1 hnt hnp rfl
    (by dsimp_pre4 [c3SgL0AOps]; trivial)
  have heL0A := hL0A.1
  dsimp_sl4 [c3SgL0AOps, c2, c1] at heL0A
  simp only [hsp, i64w4 36 36#32,
    i64w4 72 72#32,
    bve4 (0x6f8#32 + 2#32 + 2#32) 0x6fc#32] at heL0A
  let c3 : CSt := { c2 with
    pc := 0x6fc#32
    regs := { c2.regs with X2 := 0x0f78#32, X11 := 0x0f78#32 + 36#32, X12 := 0x0f78#32 + 72#32 } }
  have hJL0A := coreIoExec_jal4_tgt 3 0x6fc .x1 (-592) 2 0x6fe#32 0x4ac#32 c3 im1
    c3MainC_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c4 : CSt := { setSReg c3 .x1 0x6fe#32 with pc := 0x4ac#32 }
  obtain ⟨c5, heL01, hnt5, hnp5, hpc5, _, h5x2, h5x8, h5x9, h5x11, h5x12, h5x13⟩ :=
    sg_limb0_exec c4 im1 hld1 hnt hnp rfl
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
  dsimp_sreg4 [c4, c3, c2, c1] at hpc5 h5x2 h5x8 h5x9 h5x11 h5x12 h5x13
  have hag01 : imemAgreeOutside im0 im1 (0x0f78 / 4 + 31) (0x0f78 / 4 + 32) :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hrF1 : readWords im1 (0x0f78#32 + 36#32) 9 = f := by
    rw [readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide))]; exact hrF
  have hrG1 : readWords im1 (0x0f78#32 + 72#32) 9 = g := by
    rw [readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide))]; exact hrG
  have hf0Eq : im1.readWord ((0x0f78#32 + 36#32).extractLsb' 2 10) = f.getD 0 0#32 := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using readWord_at_k (hfl ▸ hrF1) 0 (by omega)
  have hf1Eq : im1.readWord ((0x0f78#32 + 36#32 + 4#32).extractLsb' 2 10) = f.getD 1 0#32 := by
    simpa only [Nat.mul_one] using readWord_at_k (hfl ▸ hrF1) 1 (by omega)
  have hg0Eq : im1.readWord ((0x0f78#32 + 72#32).extractLsb' 2 10) = g.getD 0 0#32 := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using readWord_at_k (hgl ▸ hrG1) 0 (by omega)
  have hg1Eq : im1.readWord ((0x0f78#32 + 72#32 + 4#32).extractLsb' 2 10) = g.getD 1 0#32 := by
    simpa only [Nat.mul_one] using readWord_at_k (hgl ▸ hrG1) 1 (by omega)
  have h5x13' : c5.regs.X13 = f0' := by rw [h5x13, hf0Eq, hf1Eq, hg0Eq, hg1Eq]
  have h5pc : c5.pc = 0x6fe#32 := by rw [hpc5]; decide
  have h5sp : c5.regs.X2 = 0x0f78#32 := h5x2
  have hL0B := coreIoExec_of_slBlock4 3 5 0x6fe c3SgL0BOps c5 im1 [sr.q, sr.r]
    c3MainC_dec.2.2.2.2.2.2.2.2.2.1 hld1 hnt5 hnp5 h5pc (by
      simp only [SLBlock4Pre, c3SgL0BOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, h5sp, List.tail_cons, isCoreStackAddr, coreStackBase]
      exact ⟨trivial, by decide, by decide, List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial⟩)
  have heL0B := hL0B.1
  have hld2 := hL0B.2.1
  dsimp_sl4 [c3SgL0BOps] at heL0B hld2
  simp only [h5pc, h5sp, h5x8, h5x9, h5x13', List.headD_cons, List.tail_cons,
    i64w4 108 108#32,
    i64w4 112 112#32,
    bve4 (0x6fe#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x708#32] at heL0B hld2
  let im2 := (im1.writeWord ((0x0f78#32 + 108#32).extractLsb' 2 10) sr.u).writeWord
    ((0x0f78#32 + 112#32).extractLsb' 2 10) sr.v
  let c6 : CSt := { c5 with pc := 0x708#32, regs := { c5.regs with
    X2 := 0x0f78#32, X8 := sr.q, X9 := sr.r, X13 := f0' } }
  have hJL0B := coreIoExec_jal4_tgt 3 0x708 .x1 (-604) 2 0x70a#32 0x4ac#32 c6 im2
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt5 hnp5 rfl
  let c7 : CSt := { setSReg c6 .x1 0x70a#32 with pc := 0x4ac#32 }
  obtain ⟨c8, heL02, hnt8, hnp8, hpc8, _, h8x2, h8x8, h8x9, _, _, h8x13⟩ :=
    sg_limb0_exec c7 im2 hld2 hnt5 hnp5 rfl
      (by dsimp_sreg4 [c7, c6]; rw [h5x11]; decide)
      (by dsimp_sreg4 [c7, c6]; rw [h5x11]; decide)
      (by dsimp_sreg4 [c7, c6]; rw [h5x12]; decide)
      (by dsimp_sreg4 [c7, c6]; rw [h5x12]; decide)
  dsimp_sreg4 [c7, c6] at hpc8 h8x2 h8x8 h8x9 h8x13
  have hag12 : imemAgreeOutside im1 im2 (0x0f78 / 4 + 27) (0x0f78 / 4 + 29) :=
    (imemAgreeOutside_writeWord (by decide) (by decide) _).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)
  have hrF2 : readWords im2 (0x0f78#32 + 36#32) 9 = f := by
    rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inl (by decide))]; exact hrF1
  have hrG2 : readWords im2 (0x0f78#32 + 72#32) 9 = g := by
    rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inl (by decide))]; exact hrG1
  have h8x13' : c8.regs.X13 = g0' := by
    rw [h8x13, h5x11, h5x12,
      show im2.readWord ((0x0f78#32 + 36#32).extractLsb' 2 10) = f.getD 0 0#32 by
        simpa only [Nat.mul_zero, BitVec.add_zero] using readWord_at_k (hfl ▸ hrF2) 0 (by omega),
      show im2.readWord ((0x0f78#32 + 36#32 + 4#32).extractLsb' 2 10) = f.getD 1 0#32 by
        simpa only [Nat.mul_one] using readWord_at_k (hfl ▸ hrF2) 1 (by omega),
      show im2.readWord ((0x0f78#32 + 72#32).extractLsb' 2 10) = g.getD 0 0#32 by
        simpa only [Nat.mul_zero, BitVec.add_zero] using readWord_at_k (hgl ▸ hrG2) 0 (by omega),
      show im2.readWord ((0x0f78#32 + 72#32 + 4#32).extractLsb' 2 10) = g.getD 1 0#32 by
        simpa only [Nat.mul_one] using readWord_at_k (hgl ▸ hrG2) 1 (by omega)]
  have h8pc : c8.pc = 0x70a#32 := by rw [hpc8]; decide
  have h8sp : c8.regs.X2 = 0x0f78#32 := h8x2
  have hN1 := coreIoExec_of_slBlock4 3 7 0x70a c3SgNOps c8 im2 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt8 hnp8 h8pc (by
      simp only [SLBlock4Pre, c3SgNOps, Mini4Pre, execMini4, getSReg,
        BioRegs.get, h8sp, isLocalWordAddr, isCoreStackAddr, coreStackBase]
      exact ⟨trivial, by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩)
  have heN1 := hN1.1
  have hld3 := hN1.2.1
  dsimp_sl4 [c3SgNOps] at heN1 hld3
  let im3 := (im2.writeWord ((0x0f78#32 + 116#32).extractLsb' 2 10) sr.q).writeWord
    ((0x0f78#32 + 120#32).extractLsb' 2 10) sr.r
  have hrem3 : im3.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10) = w32 rem := by
    simp only [im3, im2, im1, readWord_writeWord_ite]
    rfl
  have hNval : (w32 rem).ushiftRight (1 : Int64).toBitVec.toNat + 2#32 =
      w32 (rem / 2 + 2) := by
    have hcc : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 ∨ rem = 8 ∨
      rem = 9 ∨ rem = 10 ∨ rem = 11 ∨ rem = 12 ∨ rem = 13 ∨ rem = 14 ∨ rem = 15 ∨ rem = 16 ∨
      rem = 17 ∨ rem = 18 ∨ rem = 19 := by omega
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [h8pc, h8sp, h8x8, h8x9, h8x13', BitVec.zero_add,
    i64w4 116 116#32,
    i64w4 120 120#32,
    i64w4 124 124#32,
    i64w4 2 2#32,
    i64w4 8 8#32,
    bve4 (0x70a#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) 0x71a#32] at heN1 hld3
  change CoreIoExec 3 _ _ (fun c im => c = { c8 with
      pc := 0x71a#32
      regs := { c8.regs with
        X2 := 0x0f78#32
        X6 := (im3.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10)).ushiftRight
            (1 : Int64).toBitVec.toNat + 2#32
        X8 := sr.q, X9 := sr.r
        X13 := im3.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10)
        X14 := 8#32 } } ∧ im = im3) at heN1
  rw [hrem3, hNval] at heN1
  let c9 : CSt := { c8 with
    pc := 0x71a#32
    regs := { c8.regs with
      X2 := 0x0f78#32, X6 := w32 (rem / 2 + 2), X8 := sr.q, X9 := sr.r,
      X13 := w32 rem, X14 := 8#32 } }
  have hBrN := coreIoExec_branch4_tgt 3 0x71a 2 .x6 .x14 6 4 0x720#32 0x71e#32 c9 im3
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hnt8 hnp8 rfl
  have hslt : (w32 (rem / 2 + 2)).slt 8#32 = decide (rem / 2 + 2 < 8) := by
    have hcc : rem / 2 + 2 = 2 ∨ rem / 2 + 2 = 3 ∨ rem / 2 + 2 = 4 ∨ rem / 2 + 2 = 5 ∨
      rem / 2 + 2 = 6 ∨ rem / 2 + 2 = 7 ∨ rem / 2 + 2 = 8 ∨ rem / 2 + 2 = 9 ∨
      rem / 2 + 2 = 10 ∨ rem / 2 + 2 = 11 := by omega
    rcases hcc with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  simp only [getSReg, BioRegs.get, c9, hslt] at hBrN
  let c10 : CSt :=
    { c9 with pc := 0x720#32, regs := { c9.regs with X6 := w32 n } }
  have hClamp : CoreIoExec 3
      ([(0x71a#32, BioIoOp.pure)] ++ if rem / 2 + 2 < 8 then [] else [(0x71e#32, .pure)])
      (fun c im => c = c9 ∧ im = im3) (fun c im => c = c10 ∧ im = im3) := by
    by_cases hlt : rem / 2 + 2 < 8
    · have hnEq : n = rem / 2 + 2 := by unfold n c3SgN; omega
      simp only [hlt, decide_true, ↓reduceIte, List.append_nil] at hBrN ⊢
      simpa [c10, c9, hnEq] using hBrN
    · have hnEq : n = 8 := by unfold n c3SgN; omega
      simp_ite [hlt, decide_false] at hBrN ⊢
      have hCl := coreIoExec_of_slBlock4 3 1 0x71e c3SgClampOps { c9 with pc := 0x71e#32 } im3 []
        c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt8 hnp8 rfl
        (by dsimp_pre4 [c3SgClampOps]; trivial)
      have heCl := hCl.1
      dsimp_sl4 [c3SgClampOps] at heCl
      simp only [BitVec.zero_add, i64w4 8 8#32,
        bve4 (0x71e#32 + 2#32) 0x720#32] at heCl
      simpa [c10, c9, hnEq] using hBrN.trans heCl
  have hFg1Pre := coreIoExec_of_slBlock4 3 6 0x720 c3SgFg1Ops c10 im3 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt8 hnp8 rfl (by
      simp_sreg4 [SLBlock4Pre, c3SgFg1Ops, Mini4Pre, execMini4, c10, c9, isLocalWordAddr,
        isCoreStackAddr, coreStackBase, getSReg, BioRegs.get]
      exact ⟨by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩)
  have heFg1Pre := hFg1Pre.1
  have hld4 := hFg1Pre.2.1
  dsimp_sl4 [c3SgFg1Ops, c10, c9] at heFg1Pre hld4
  let im4 := im3.writeWord ((0x0f78#32 + 128#32).extractLsb' 2 10) (w32 n)
  have hu4 : im4.readWord ((0x0f78#32 + 108#32).extractLsb' 2 10) = sr.u := by
    simp only [im4, im3, im2, readWord_writeWord_ite]
    rfl
  have hv4 : im4.readWord ((0x0f78#32 + 112#32).extractLsb' 2 10) = sr.v := by
    simp only [im4, im3, im2, readWord_writeWord_ite]
    rfl
  simp only [BitVec.zero_add,
    i64w4 128 128#32,
    i64w4 108 108#32,
    i64w4 112 112#32,
    i64w4 36 36#32,
    i64w4 72 72#32,
    bve4 (0x720#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x72c#32] at heFg1Pre hld4
  change CoreIoExec 3 _ _ (fun c im => c = { c10 with
      pc := 0x72c#32
      regs := { c10.regs with
        X8 := im4.readWord ((0x0f78#32 + 108#32).extractLsb' 2 10)
        X9 := im4.readWord ((0x0f78#32 + 112#32).extractLsb' 2 10)
        X10 := 0x0f78#32, X11 := 0x0f78#32 + 36#32, X12 :=
          0x0f78#32 + 72#32 } } ∧ im = im4) at heFg1Pre
  rw [hu4, hv4] at heFg1Pre
  let c11 : CSt := { c10 with
    pc := 0x72c#32
    regs := { c10.regs with
      X8 := sr.u, X9 := sr.v, X10 := 0x0f78#32, X11 := 0x0f78#32 + 36#32, X12 :=
        0x0f78#32 + 72#32 } }
  have hJFg1 := coreIoExec_jal4_tgt 3 0x72c .x1 (-586) 2 0x72e#32 0x4e2#32 c11 im4
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt8 hnp8 rfl
  let c12 : CSt := { setSReg c11 .x1 0x72e#32 with pc := 0x4e2#32 }
  have hag24 : imemAgreeOutside im2 im4 (0x0f78 / 4 + 29) (0x0f78 / 4 + 33) :=
    ((imemAgreeOutside_writeWord (by decide) (by decide) _).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
      (imemAgreeOutside_writeWord (by decide) (by decide) _)
  have hrF4 : readWords im4 (0x0f78#32 + 36#32) 9 = f := by
    rw [readWords_eq_of_agreeOutside hag24 (by decide) (by decide) (.inl (by decide))]; exact hrF2
  have hrG4 : readWords im4 (0x0f78#32 + 72#32) 9 = g := by
    rw [readWords_eq_of_agreeOutside hag24 (by decide) (by decide) (.inl (by decide))]; exact hrG2
  obtain ⟨c13, im5, heFg1, hrFnew, hag45, hld5, hnt13, hnp13, hpc13, _, h13x2, _⟩ :=
    sg_update_fg_exec c12 im4 n (f.take (n + 1)) (g.take (n + 1)) (by omega) hn8
      (by simp [hfl]; omega) (by simp [hgl]; omega) hld4 hnt8 hnp8 rfl rfl
      (by dsimp_sreg4 [c12, c11]; decide)
      (by dsimp_sreg4 [c12, c11]; simp; omega)
      (by dsimp_sreg4 [c12, c11]; decide)
      (by dsimp_sreg4 [c12, c11]; simp; omega)
      (by dsimp_sreg4 [c12, c11]; decide)
      (by dsimp_sreg4 [c12, c11]; simp; omega)
      (by dsimp_sreg4 [c12, c11]; decide)
      (by dsimp_sreg4 [c12, c11]; exact .inr (.inl (by simp; omega)))
      (by dsimp_sreg4 [c12, c11]; exact .inr (.inl (by simp; omega)))
      (by
        dsimp_sreg4 [c12, c11]
        rw [readWords_take (n := 9) (by omega), hrF4])
      (by
        dsimp_sreg4 [c12, c11]
        rw [readWords_take (n := 9) (by omega), hrG4])
  dsimp_sreg4 [c12, c11, c10, c9] at hrFnew hag45 hpc13 h13x2
  have h13pc : c13.pc = 0x72e#32 := by rw [hpc13]; decide
  have h13sp : c13.regs.X2 = 0x0f78#32 := h13x2
  have hFg2Pre := coreIoExec_of_slBlock4 3 6 0x72e c3SgFg2Ops c13 im5 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt13 hnp13 h13pc (by
      simp_sreg4 [SLBlock4Pre, c3SgFg2Ops, Mini4Pre, execMini4, h13sp, isLocalWordAddr,
        getSReg, BioRegs.get]
      exact ⟨by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩)
  have heFg2Pre := hFg2Pre.1
  dsimp_sl4 [c3SgFg2Ops] at heFg2Pre
  have hn5 : im5.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = w32 n := by
    rw [hag45 _ (.inr (by simp; omega))]; simp only [im4, readWord_writeWord_ite]; rfl
  have hq5 : im5.readWord ((0x0f78#32 + 116#32).extractLsb' 2 10) = sr.q := by
    rw [hag45 _ (.inr (by simp; omega))]; simp only [im4, im3, readWord_writeWord_ite]; rfl
  have hr5 : im5.readWord ((0x0f78#32 + 120#32).extractLsb' 2 10) = sr.r := by
    rw [hag45 _ (.inr (by simp; omega))]; simp only [im4, im3, readWord_writeWord_ite]; rfl
  simp only [h13pc, h13sp, BitVec.zero_add,
    i64w4 128 128#32,
    i64w4 116 116#32,
    i64w4 120 120#32,
    i64w4 36 36#32,
    i64w4 72 72#32, hn5, hq5, hr5,
    bve4 (0x72e#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x73a#32] at heFg2Pre
  let c14 : CSt := { c13 with
    pc := 0x73a#32
    regs := { c13.regs with
      X2 := 0x0f78#32, X6 := w32 n, X8 := sr.q, X9 := sr.r,
      X10 := 0x0f78#32 + 72#32, X11 := 0x0f78#32 + 36#32, X12 := 0x0f78#32 + 72#32 } }
  have hJFg2 := coreIoExec_jal4_tgt 3 0x73a .x1 (-600) 2 0x73c#32 0x4e2#32 c14 im5
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt13 hnp13 rfl
  let c15 : CSt := { setSReg c14 .x1 0x73c#32 with pc := 0x4e2#32 }
  have hrF5 : readWords im5 (0x0f78#32 + 36#32) 9 = f := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inr (by simp; omega))]
    exact hrF4
  have hrG5 : readWords im5 (0x0f78#32 + 72#32) 9 = g := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inr (by simp; omega))]
    exact hrG4
  obtain ⟨c16, im6, heFg2, hrGnew, hag56, hld6, hnt16, hnp16, hpc16, _, h16x2, _⟩ :=
    sg_update_fg_exec c15 im5 n (f.take (n + 1)) (g.take (n + 1)) (by omega) hn8
      (by simp [hfl]; omega) (by simp [hgl]; omega) hld5 hnt13 hnp13 rfl rfl
      (by dsimp_sreg4 [c15, c14]; decide)
      (by dsimp_sreg4 [c15, c14]; simp; omega)
      (by dsimp_sreg4 [c15, c14]; decide)
      (by dsimp_sreg4 [c15, c14]; simp; omega)
      (by dsimp_sreg4 [c15, c14]; decide)
      (by dsimp_sreg4 [c15, c14]; simp; omega)
      (by dsimp_sreg4 [c15, c14]; decide)
      (by dsimp_sreg4 [c15, c14]; exact .inr (.inr (by simp; omega)))
      (by dsimp_sreg4 [c15, c14]; exact .inl rfl)
      (by
        dsimp_sreg4 [c15, c14]
        rw [readWords_take (n := 9) (by omega), hrF5])
      (by
        dsimp_sreg4 [c15, c14]
        rw [readWords_take (n := 9) (by omega), hrG5])
  dsimp_sreg4 [c15, c14] at hrGnew hag56 hpc16 h16x2
  have h16pc : c16.pc = 0x73c#32 := by rw [hpc16]; decide
  have h16sp : c16.regs.X2 = 0x0f78#32 := h16x2
  have hCpyI := coreIoExec_of_slBlock4 3 4 0x73c c3SgCpyInitOps c16 im6 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt16 hnp16 h16pc (by
      simp only [SLBlock4Pre, c3SgCpyInitOps, Mini4Pre, getSReg,
        BioRegs.get, h16sp, isLocalWordAddr]
      exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
  have heCpyI := hCpyI.1
  dsimp_sl4 [c3SgCpyInitOps] at heCpyI
  have hn6 : im6.readWord ((0x0f78#32 + 128#32).extractLsb' 2 10) = w32 n := by
    rw [hag56 _ (.inr (by simp; omega))]; exact hn5
  have hnp1 : w32 n + 1#32 = w32 (n + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  simp only [h16pc, h16sp, BitVec.zero_add,
    i64w4 128 128#32,
    i64w4 1 1#32,
    i64w4 36 36#32, hn6, hnp1,
    bve4 (0x73c#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x744#32] at heCpyI
  let c17 : CSt := { c16 with
    pc := 0x744#32
    regs := { c16.regs with
      X2 := 0x0f78#32, X6 := w32 (n + 1), X10 := 0x0f78#32, X11 := 0x0f78#32 + 36#32 } }
  have hrFnew6 : readWords im6 0x0f78#32 (n + 1) = fUpd := by
    rw [readWords_eq_of_agreeOutside hag56 (by simp; omega) (by decide) (.inl (by simp; omega))]
    exact hrFnew
  obtain ⟨c18, im7, heCpy, hrFcp, hag67, hld7, hnt18, hnp18, hpc18, h18x2⟩ :=
    c3_sg_cpy_loop_exec (n + 1) (n + 1) (by omega) (Nat.le_refl _) (by omega) c17 im6 fUpd
      hfUpdLen hld6 hnt16 hnp16 rfl rfl (by simp [c17]) (by simp [c17]) (by simpa using hrFnew6)
  simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero] at hrFcp hag67
  have h18sp : c18.regs.X2 = 0x0f78#32 := h18x2
  have hJBack := coreIoExec_jal4_tgt 3 0x752 .x0 (-104) 2 0x754#32 0x6ea#32 c18 im7
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    hld7 hnt18 hnp18 hpc18
  dsimp only [setSReg] at hJBack
  have hrFFin : readWords im7 (0x0f78#32 + 36#32) 9 = fUpd ++ f.drop (n + 1) := by
    rw [readWords_split (k := n + 1) (by omega), hrFcp]
    congr 1
    have hA : ((0x0f78#32 + 36#32) + w32 (4 * (n + 1))).toNat =
        0x0f78 + 36 + 4 * (n + 1) := by
      simp [BitVec.toNat_add]
      omega
    rw [readWords_eq_of_agreeOutside hag67 (by omega) (by omega) (.inr (by omega)),
      readWords_eq_of_agreeOutside hag56 (by omega) (by omega) (.inl (by simp; omega)),
      readWords_drop (n := 9) (by omega), hrF5]
  have hrGFin : readWords im7 (0x0f78#32 + 72#32) 9 = gUpd ++ g.drop (n + 1) := by
    rw [readWords_split (k := n + 1) (by omega)]
    have hG1 : readWords im7 (0x0f78#32 + 72#32) (n + 1) = gUpd := by
      rw [readWords_eq_of_agreeOutside hag67 (by simp; omega) (by decide) (.inr (by simp; omega))]
      exact hrGnew
    have hG2 : readWords im7 ((0x0f78#32 + 72#32) + w32 (4 * (n + 1))) (9 - (n + 1)) =
        g.drop (n + 1) := by
      have hA : ((0x0f78#32 + 72#32) + w32 (4 * (n + 1))).toNat =
          0x0f78 + 72 + 4 * (n + 1) := by
        simp [BitVec.toNat_add]
        omega
      rw [readWords_eq_of_agreeOutside hag67 (by omega) (by omega) (.inr (by omega)),
        readWords_eq_of_agreeOutside hag56 (by omega) (by omega) (.inr (by simp; omega)),
        readWords_drop (n := 9) (by omega), hrG5]
    rw [hG1, hG2]
  have hitFin : im7.readWord ((0x0f78#32 + 124#32).extractLsb' 2 10) = w32 rem := by
    rw [hag67 _ (.inr (by simp; omega)), hag56 _ (.inr (by simp; omega)),
      hag45 _ (.inr (by simp; omega))]
    simp only [im4, readWord_writeWord_ite]
    exact hrem3
  have hFull := ((((((heHd.trans hBr0).trans ((heL0A.trans hJL0A).trans heL01)).trans
    ((heL0B.trans hJL0B).trans heL02)).trans (heN1.trans hClamp)).trans
    ((heFg1Pre.trans hJFg1).trans heFg1)).trans ((heFg2Pre.trans hJFg2).trans heFg2)).trans
    ((heCpyI.trans heCpy).trans hJBack)
  exact (coreIoExec_cast hFull (by
    dsimp only [step, c3SgRoundStep, n, f0', g0', fUpd, gUpd]
    generalize sgLimb0Tr = s0
    generalize sgUpdateFgTr (c3SgN rem) = s1
    generalize (if rem / 2 + 2 < 8 then [] else [(0x71e#32, BioIoOp.pure)]) = cl
    generalize purePcs ((List.replicate (c3SgN rem + 1)
      [0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e]).flatten.map w32) = cp
    simp_app [purePcs, List.map_cons, List.map_nil])).conseq (fun _ _ h => h) (fun c im ⟨hc,
      him⟩ => by
    subst hc him
    exact ⟨hld7, hnt18, hnp18, rfl, h18sp, hrFFin, hrGFin, hitFin⟩)

private theorem c3_sg_loop_exec (f g : L32) (hfl : f.length = 9) (hgl : g.length = 9)
    (rs : List Core3SgRound) (hLe19 : rs.length ≤ 19) :
    let res := c3SgLoopTrace f g rs
    CoreIoExec 3 res.1
      (C3SgState 0x6ea#32 f g (rs.length + 1))
      (C3SgState 0x6ea#32 res.2.1 res.2.2 1) ∧
    res.2.1.length = 9 ∧ res.2.2.length = 9 := by
  induction rs generalizing f g with
  | nil =>
    exact ⟨CoreIoExec.nil fun _ _ h => h, hfl, hgl⟩
  | cons sr rest ih =>
    have h1 := c3_sg_round_exec (rest.length + 1) (by omega) (by simpa using hLe19) f g hfl hgl sr
    let st := c3SgRoundStep (rest.length + 1) f g sr
    have hn2 : 2 ≤ c3SgN (rest.length + 1) := by unfold c3SgN; omega
    have hn8 : c3SgN (rest.length + 1) ≤ 8 := by unfold c3SgN; omega
    have hf1 : st.2.1.length = 9 := by
      dsimp only [st, c3SgRoundStep]
      rw [List.length_append, sgUpdateFg_len (by simp [hfl]; omega) (by simp [hfl, hgl])]
      simp [hfl]
      omega
    have hg1 : st.2.2.length = 9 := by
      dsimp only [st, c3SgRoundStep]
      rw [List.length_append, sgUpdateFg_len (by simp [hfl]; omega) (by simp [hfl, hgl])]
      simp [hfl, hgl]
      omega
    have ⟨hRest, hF2, hG2⟩ := ih st.2.1 st.2.2 hf1 hg1
      (by simp only [List.length_cons] at hLe19; omega)
    exact ⟨h1.trans hRest, hF2, hG2⟩

private theorem c3_sg_last_exec (f g : L32) (hfl : f.length = 9) (hgl : g.length = 9)
    (u20 v20 : W32) :
    CoreIoExec 3 (c3SgLastTr f g u20 v20)
      (C3SgState 0x6ea#32 f g 1)
      (fun c im => CoreEndState 3 c im ∧ c.pc = 0x0764#32 ∧ coreImemLoaded 3 im) := by
  refine coreIoExec_bind fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrF, hrG, hit0⟩ => ?_
  have hHd := coreIoExec_of_slBlock4 3 5 0x6ea c3SgHeadOps c0 im0 [u20, v20]
    c3MainC_dec.2.2.2.2.2.1 hload hnt hnp hpc (pre_c3SgHead c0 im0 u20 v20 hsp (-1))
  let im1 := im0.writeWord ((0x0f78#32 + 124#32).extractLsb' 2 10) 0#32
  let c1 : CSt := { c0 with
    pc := 0x6f4#32, regs := { c0.regs with X5 := 0#32, X8 := u20, X9 := v20 } }
  have heqHd : evalSLBlock4 c3SgHeadOps c0 im0 [u20, v20] =
      (c1, im1, [], [(0x6ea#32, .fifoPop 3 u20), (0x6ec#32, .fifoPop 3 v20),
        (0x6ee#32, .pure), (0x6f0#32, .pure), (0x6f2#32, .pure)]) :=
    eval_c3SgHead c0 im0 u20 v20 hpc hsp (-1) 1#32 0#32 hit0 (by decide)
  rw [heqHd] at hHd
  dsimp only at hHd
  have heHd := hHd.1
  have hld1 := hHd.2.1
  have hBr0 := coreIoExec_branch4_tgt 3 0x6f4 0 .x5 .x0 96 4 0x754#32 0x6f8#32 c1 im1
    c3MainC_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  simp only [getSReg, BioRegs.get, c1, beq_self_eq_true, ↓reduceIte] at hBr0
  let c2 : CSt := { c1 with pc := 0x754#32 }
  have hPre := coreIoExec_of_slBlock4 3 4 0x754 c3SgLastPreOps c2 im1 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt hnp rfl
    (by dsimp_pre4 [c3SgLastPreOps]; trivial)
  have hePre := hPre.1
  dsimp_sl4 [c3SgLastPreOps, c2, c1] at hePre
  simp only [hsp, BitVec.zero_add,
    i64w4 2 2#32,
    i64w4 36 36#32,
    i64w4 72 72#32,
    bve4 (0x754#32 + 2#32 + 2#32 + 2#32 + 2#32) 0x75c#32] at hePre
  dsimp only [c1] at heHd
  rw [hsp] at heHd hBr0
  let c3 : CSt := { c2 with
    pc := 0x75c#32
    regs := { c2.regs with
      X2 := 0x0f78#32, X6 := 2#32, X10 := 0x0f78#32, X11 := 0x0f78#32 + 36#32,
      X12 := 0x0f78#32 + 72#32 } }
  have hJ := coreIoExec_jal4_tgt 3 0x75c .x1 (-634) 2 0x75e#32 0x4e2#32 c3 im1
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    hld1 hnt hnp rfl
  let c4 : CSt := { setSReg c3 .x1 0x75e#32 with pc := 0x4e2#32 }
  have hag01 : imemAgreeOutside im0 im1 (0x0f78 / 4 + 31) (0x0f78 / 4 + 32) :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hrF1 : readWords im1 (0x0f78#32 + 36#32) 3 = f.take 3 := by
    rw [readWords_take (n := 9) (by decide),
      readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide)), hrF]
  have hrG1 : readWords im1 (0x0f78#32 + 72#32) 3 = g.take 3 := by
    rw [readWords_take (n := 9) (by decide),
      readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inl (by decide)), hrG]
  obtain ⟨c5, im2, heFg, _, _, hld2, hnt5, hnp5, hpc5, _, _, h5x15⟩ :=
    sg_update_fg_exec c4 im1 2 (f.take 3) (g.take 3) (by decide) (by decide)
      (by simp [hfl]) (by simp [hgl]) hld1 hnt hnp rfl rfl
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; decide)
      (by dsimp_sreg4 [c4, c3]; exact .inr (.inl (by decide)))
      (by dsimp_sreg4 [c4, c3]; exact .inr (.inl (by decide)))
      (by dsimp_sreg4 [c4, c3]; exact hrF1)
      (by dsimp_sreg4 [c4, c3]; exact hrG1)
  dsimp_sreg4 [c4, c3, c2, c1] at hpc5 h5x15
  have h5pc : c5.pc = 0x75e#32 := by rw [hpc5]; decide
  have hPost := coreIoExec_of_slBlock4 3 3 0x75e c3SgLastPostOps c5 im2 []
    c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt5 hnp5 h5pc
    (by dsimp_pre4 [c3SgLastPostOps]; trivial)
  have hePost := hPost.1
  dsimp_sl4 [c3SgLastPostOps] at hePost
  simp only [h5pc, h5x15, BitVec.zero_add,
    i64w4 8 8#32,
    show (8#32 : W32).extractLsb' 0 24 = 8#24 from by decide,
    bve4 (0x75e#32 + 2#32 + 2#32 + 2#32) 0x764#32] at hePost
  have hFull := (((heHd.trans hBr0).trans (hePre.trans hJ)).trans heFg).trans hePost
  exact (coreIoExec_cast hFull (by
    dsimp only [c3SgLastTr]
    generalize sgUpdateFgTr 2 = s
    simp only [List.cons_append,
      List.nil_append])).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc him
    exact ⟨coreEndState_selfLoop 3 (by decide) 0x764 2 _ im
      c3MainC_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hld2 hnt5 hnp5 rfl, rfl, hld2⟩)

public section

theorem core3_full_exec (w : Core3Witness) (hw : w.Valid) :
    CoreIoExec 3 (core3FullTr w)
      (fun c im => coreImemLoaded 3 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 3 c im ∧ c.pc = 0x0764#32 ∧ coreImemLoaded 3 im) := by
  rcases hw with ⟨he, hh, hcr, hcrV, hz, hsg⟩
  have hP1 := c3_phase1_init_exec w he hh
  have hLoop := c3_comb_loop_exec w.combRounds (reduce512_8 (win4Mul16 w.initE w.initH))
    (by omega) (by omega) hcrV
  rw [hcr] at hLoop
  have hP4 := c3_phase4_init_exec w.zFolded hz
  have ⟨hSg, hF19, hG19⟩ := c3_sg_loop_exec (p25519Words ++ [0#32]) (w.zFolded ++ [0#32])
    (by decide) (by simp [hz]) w.sgRounds (by omega)
  rw [hsg] at hSg
  have hLast := c3_sg_last_exec _ _ hF19 hG19 w.u20 w.v20
  have hAll := (((hP1.trans hLoop).trans hP4).trans hSg).trans hLast
  simpa only [core3FullTr, List.append_assoc] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
