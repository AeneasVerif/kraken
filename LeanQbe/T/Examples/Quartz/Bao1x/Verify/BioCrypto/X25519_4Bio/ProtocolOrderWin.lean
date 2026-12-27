/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrder

/-!
# 6 Local-Window Causal Certificates & Global Projection (`ProtocolOrderWin`)

Defines the 6 finite local windows (`W1_InitLad0`, `W2_LadMid`, `W3_Lad254Fin`, `W4_Sg0`,
`W5_SgMid`, `W6_Sg18Last`), certifies ALL FIFO push/pop indices and pop-edge inductive closures
by pure kernel `decide`, and projects global `x4Toks` states into each local window.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Window Token & Edge Builders -/

/-- Ladder-round causal edges shifted by per-core offsets `(o0, o1, o2, o3)`. -/
def ladEdges (o0 o1 o2 o3 : Nat) (withEntry : Bool) : List CEdge :=
  [(0, o0 + 17, 2, o2 + 16), (1, o1 + 17, 3, o3 + 16), (3, o3 + 17, 1, o1 + 16),
   (1, o1 + 18, 0, o0 + 18), (3, o3 + 18, 0, o0 + 18),
   (0, o0 + 19, 1, o1 + 19), (2, o2 + 18, 3, o3 + 19), (3, o3 + 34, 2, o2 + 32),
   (0, o0 + 35, 3, o3 + 35), (1, o1 + 35, 3, o3 + 35),
   (2, o2 + 41, 0, o0 + 43), (1, o1 + 59, 0, o0 + 51),
   (2, o2 + 42, 1, o1 + 60), (3, o3 + 44, 2, o2 + 43),
   (3, o3 + 59, 2, o2 + 57), (0, o0 + 60, 3, o3 + 63),
   (3, o3 + 70, 0, o0 + 63), (3, o3 + 83, 2, o2 + 72), (3, o3 + 87, 0, o0 + 73),
   (0, o0 + 74, 3, o3 + 89), (1, o1 + 61, 3, o3 + 89), (2, o2 + 73, 3, o3 + 89)] ++
  if withEntry then [(2, o2 + 1, 0, o0 + 1), (3, o3 + 1, 1, o1 + 1)] else []

/-- FinInit causal edges shifted by per-core offsets `(o0, o1, o2, o3)`. -/
def finEdges (o0 o1 o2 o3 : Nat) : List CEdge :=
  [(0, o0 + 16, 2, o2 + 15), (1, o1 + 16, 3, o3 + 16), (1, o1 + 17, 0, o0 + 18),
   (0, o0 + 26, 1, o1 + 25), (1, o1 + 33, 0, o0 + 34)]

/-- SafeGCD-round causal edges shifted by per-core offsets `(o0, o1, o2)` and prev C1 `evSet 256`.
    -/
def sgEdges (o0 o1 o2 prev1 : Nat) : List CEdge :=
  [(2, o2 + 1, 1, prev1), (1, o1 + 1, 0, o0 + 1), (2, o2 + 7, 0, o0 + 3),
   (0, o0 + 9, 1, o1 + 3), (0, o0 + 10, 2, o2 + 10), (1, o1 + 6, 0, o0 + 13)]

/-- SgLast causal edges shifted by per-core offsets `(o0, o1, o2)`. -/
def lastEdges (o0 o1 o2 : Nat) : List CEdge :=
  [(1, o1 + 1, 0, o0 + 1), (2, o2 + 1, 0, o0 + 3),
   (0, o0 + 5, 1, o1 + 3), (0, o0 + 13, 2, o2 + 10)]

/-- Init causal edges. -/
def initEdges : List CEdge :=
  [(1, 1, 0, 17), (1, 9, 0, 41), (2, 9, 0, 42), (3, 9, 1, 10)]

/-- Window 1: `Init + Lad0 + Lad1` (active: `Init + Lad0`). -/
def w1Toks (cid : CoreId) : List IoTok :=
  initToks cid ++ (ladTpl 0 cid).map (shiftTok ⟨8, 16, 8, 8⟩) ++
    (ladTpl 1 cid).map (shiftTok ⟨35, 51, 44, 52⟩)

def w1Edges : List CEdge :=
  initEdges ++ ladEdges 41 9 8 8 false ++ ladEdges 115 70 81 97 true

def w1ActiveEdges : List CEdge := initEdges ++ ladEdges 41 9 8 8 false

/-- Window 2: `Lad(r-1) + Lad(r) + Lad(r+1)` (active: middle `Lad(r)`, covers all `1 ≤ r ≤ 253`). -/
def w2Toks (cid : CoreId) : List IoTok :=
  ladTpl 0 cid ++ (ladTpl 1 cid).map (shiftTok ⟨27, 35, 36, 44⟩) ++
    (ladTpl 0 cid).map (shiftTok ⟨54, 70, 72, 88⟩)

def w2Edges : List CEdge :=
  ladEdges 0 0 0 0 false ++ ladEdges 74 61 73 89 true ++ ladEdges 148 122 146 178 true

def w2ActiveEdges : List CEdge := ladEdges 74 61 73 89 true

/-- Window 3: `Lad253 + Lad254 + Fin + Sg0` (active: `Lad254 + Fin`). -/
def w3Toks (cid : CoreId) : List IoTok :=
  ladTpl 1 cid ++ (ladTpl 0 cid).map (shiftTok ⟨27, 35, 36, 44⟩) ++
    (finTpl cid).map (shiftTok ⟨54, 70, 72, 88⟩) ++
    (sgTpl true cid).map (shiftTok ⟨70, 86, 80, 96⟩)

def w3Edges : List CEdge :=
  ladEdges 0 0 0 0 false ++ ladEdges 74 61 73 89 true ++
    finEdges 148 122 146 178 ++ sgEdges 182 160 162 160

def w3ActiveEdges : List CEdge := ladEdges 74 61 73 89 true ++ finEdges 148 122 146 178

/-- Window 4: `Fin + Sg0 + Sg1` (active: `Sg0`). -/
def w4Toks (cid : CoreId) : List IoTok :=
  finTpl cid ++ (sgTpl true cid).map (shiftTok ⟨16, 16, 8, 8⟩) ++
    (sgTpl true cid).map (shiftTok ⟨17, 20, 12, 13⟩)

def w4Edges : List CEdge :=
  finEdges 0 0 0 0 ++ sgEdges 34 38 16 38 ++ sgEdges 47 50 28 50

def w4ActiveEdges : List CEdge := sgEdges 34 38 16 38

/-- Window 5: `Sg(r-1) + Sg(r) + Sg(r+1)` (active: middle `Sg(r)`, covers all `1 ≤ r ≤ 17`). -/
def w5Toks (cid : CoreId) : List IoTok :=
  sgTpl true cid ++ (sgTpl true cid).map (shiftTok ⟨1, 4, 4, 5⟩) ++
    (sgTpl true cid).map (shiftTok ⟨2, 8, 8, 10⟩)

def w5Edges : List CEdge :=
  [(1, 1, 0, 1), (2, 7, 0, 3), (0, 9, 1, 3), (0, 10, 2, 10), (1, 6, 0, 13)] ++
    sgEdges 13 12 12 12 ++ sgEdges 26 24 24 24

def w5ActiveEdges : List CEdge := sgEdges 13 12 12 12

/-- Window 6: `Sg17 + Sg18 + SgLast` (active: `Sg18 + SgLast`). -/
def w6Toks (cid : CoreId) : List IoTok :=
  sgTpl true cid ++ (sgTpl false cid).map (shiftTok ⟨1, 4, 4, 5⟩) ++
    (lastTpl cid).map (shiftTok ⟨2, 8, 8, 10⟩)

def w6Edges : List CEdge :=
  [(1, 1, 0, 1), (2, 7, 0, 3), (0, 9, 1, 3), (0, 10, 2, 10), (1, 6, 0, 13)] ++
    sgEdges 13 12 12 12 ++ lastEdges 26 19 24

def w6ActiveEdges : List CEdge := sgEdges 13 12 12 12 ++ lastEdges 26 19 24

end

/-! ## 2. Pure Kernel `decide` Certificates for All 6 Windows -/

public section

set_option maxRecDepth 4096 in
theorem w1_toks_cert :
    checkWinToks w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 0 0 115 = true ∧
    checkWinToks w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 1 0 70 = true ∧
    checkWinToks w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 2 0 81 = true ∧
    checkWinToks w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 3 0 97 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 4096 in
theorem w1_edges_cert :
    checkWinPopEdges w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 w1ActiveEdges = true := by
  decide

set_option maxRecDepth 4096 in
theorem w2_toks_c0 : checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 0 74 148 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w2_toks_c1 : checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 1 61 122 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w2_toks_c2 : checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 2 73 146 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w2_toks_c3 : checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 3 89 178 = true := by
  decide

theorem w2_toks_cert :
    checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 0 74 148 = true ∧
    checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 1 61 122 = true ∧
    checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 2 73 146 = true ∧
    checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 3 89 178 = true :=
  ⟨w2_toks_c0, w2_toks_c1, w2_toks_c2, w2_toks_c3⟩

set_option maxRecDepth 4096 in
theorem w2_edges_cert :
    checkWinPopEdges w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 w2ActiveEdges = true := by
  decide

set_option maxRecDepth 4096 in
theorem w3_toks_c0 : checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 0 74 182 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w3_toks_c1 : checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 1 61 160 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w3_toks_c2 : checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 2 73 162 = true := by
  decide
set_option maxRecDepth 4096 in
theorem w3_toks_c3 : checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 3 89 194 = true := by
  decide

theorem w3_toks_cert :
    checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 0 74 182 = true ∧
    checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 1 61 160 = true ∧
    checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 2 73 162 = true ∧
    checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 3 89 194 = true :=
  ⟨w3_toks_c0, w3_toks_c1, w3_toks_c2, w3_toks_c3⟩

set_option maxRecDepth 4096 in
theorem w3_edges_cert :
    checkWinPopEdges w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 w3ActiveEdges = true := by
  decide

set_option maxRecDepth 2048 in
theorem w4_toks_cert :
    checkWinToks w4Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w4Edges 6 0 34 47 = true ∧
    checkWinToks w4Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w4Edges 6 1 38 50 = true ∧
    checkWinToks w4Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w4Edges 6 2 16 28 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 2048 in
theorem w4_edges_cert :
    checkWinPopEdges w4Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w4Edges 6 w4ActiveEdges = true := by
  decide

set_option maxRecDepth 2048 in
theorem w5_toks_cert :
    checkWinToks w5Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w5Edges 6 0 13 26 = true ∧
    checkWinToks w5Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w5Edges 6 1 12 24 = true ∧
    checkWinToks w5Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w5Edges 6 2 12 24 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 2048 in
theorem w5_edges_cert :
    checkWinPopEdges w5Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w5Edges 6 w5ActiveEdges = true := by
  decide

set_option maxRecDepth 2048 in
theorem w6_toks_cert :
    checkWinToks w6Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w6Edges 6 0 13 65 = true ∧
    checkWinToks w6Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w6Edges 6 1 12 22 = true ∧
    checkWinToks w6Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w6Edges 6 2 12 34 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 2048 in
theorem w6_edges_cert :
    checkWinPopEdges w6Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w6Edges 6 w6ActiveEdges = true := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
