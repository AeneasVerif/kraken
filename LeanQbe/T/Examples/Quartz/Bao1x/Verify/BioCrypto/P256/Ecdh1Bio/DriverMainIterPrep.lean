/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverMainMath

/-!
# 1-Core P-256 ECDH: Main-Loop Iteration First Half (`0x010a..0x01a0`)

Verifies `_start` `0x010a..0x01a0` for any `iter ≤ 84`:
1. `mainIter_dbl3_exec` (`0x010a..0x0116`): 3× `run_dbl_2y`, transforming `acc` into `8 • acc`.
2. `mainIter_extract_prep_pure` (`0x0116..0x01a0`): public-`iter` 4-bit Booth window extraction,
   signed Booth `w=3` recoding (`sign`, `mag`, `isMag0Mask`), `ct_scan_tbl`, `cneg_lazy`,
   24-word backup of `(S0, S1, S2)` to `sp+0x240..0x29f`, and `is_zero_frozen` on `sp+0x280`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem slots9At_eq (sp0 : BitVec 32) (S : Fin 9 → Fe8) :
    slots9At sp0 S =
      (fe8At (sp0 + 0x20#32) (S 0) ⋆ fe8At (sp0 + 0x40#32) (S 1) ⋆
       fe8At (sp0 + 0x60#32) (S 2) ⋆ fe8At (sp0 + 0x80#32) (S 3) ⋆
       fe8At (sp0 + 0xa0#32) (S 4) ⋆ fe8At (sp0 + 0xc0#32) (S 5) ⋆
       fe8At (sp0 + 0xe0#32) (S 6) ⋆ fe8At (sp0 + 0x100#32) (S 7) ⋆
       fe8At (sp0 + 0x120#32) (S 8)) := rfl

/-! ## 1. `Fe8` Word Extraction & 24-Word Triple Helpers -/

theorem fe8_triple_eq_wordsAt (base : BitVec 32) (a b c : Fe8) :
    (fe8At base a ⋆ fe8At (base + 32#32) b ⋆ fe8At (base + 64#32) c) =
      wordsAt base (a.toList ++ b.toList ++ c.toList) := by
  have hlen8 : ∀ x : Fe8, x.toList.length = 8 := fun _ => rfl
  have hlen16 : (a.toList ++ b.toList).length = 16 := rfl
  rw [wordsAt_append _ _ _ (by simp [hlen8]), wordsAt_append _ _ _ (by simp [hlen8]),
    hlen8, hlen16, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt, ← fe8At_eq_wordsAt]

private theorem sep_lcomm (A B C : Mem 32 → Prop) : A ⋆ (B ⋆ C) = B ⋆ (A ⋆ C) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm A B, Std.ExtHashMap.sep_assoc]

private theorem fe8At_split_word {base : BitVec 32} {x : Fe8} {i : Nat} (hi : i < 8) :
    ∃ Rest : Mem 32 → Prop,
      fe8At base x =
        (Eq ((UInt32.ofBitVec (x.toList.getD i 0#32)).At (base + BitVec.ofNat 32 (4 * i))) ⋆
          Rest) := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  let w0 : Mem 32 → Prop := Eq ((UInt32.ofBitVec l0).At base)
  let w (off : BitVec 32) (v : BitVec 32) : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec v).At (base + off))
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 0 0#32 = l0 from rfl,
      show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
    dsimp only [fe8At, w]; simp only [Std.ExtHashMap.sep_assoc]
  · refine ⟨w0 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 1 0#32 = l1 from rfl,
      show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]; rw [sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 2 0#32 = l2 from rfl,
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 3 0#32 = l3 from rfl,
      show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)),
      sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 4 0#32 = l4 from rfl,
      show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 24#32 l6 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 5 0#32 = l5 from rfl,
      show BitVec.ofNat 32 (4 * 5) = 20#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)),
        sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆
      w 28#32 l7))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 6 0#32 = l6 from rfl,
      show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l5).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆
      w 24#32 l6))))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 7 0#32 = l7 from rfl,
      show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [Std.ExtHashMap.sep_comm (Eq ((UInt32.ofBitVec l6).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l5).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm]

private theorem fe8At_split_word2 {base : BitVec 32} {x : Fe8} {i : Nat} (hi : i + 1 < 8) :
    ∃ Rest : Mem 32 → Prop,
      fe8At base x =
        (Eq ((UInt32.ofBitVec (x.toList.getD i 0#32)).At (base + BitVec.ofNat 32 (4 * i))) ⋆
         Eq ((UInt32.ofBitVec (x.toList.getD (i + 1) 0#32)).At
           (base + BitVec.ofNat 32 (4 * i) + 4#32)) ⋆ Rest) := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  let w0 : Mem 32 → Prop := Eq ((UInt32.ofBitVec l0).At base)
  let w (off : BitVec 32) (v : BitVec 32) : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec v).At (base + off))
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 0 0#32 = l0 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (0 + 1) 0#32 = l1 from rfl,
      show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
    dsimp only [fe8At, w]; simp only [Std.ExtHashMap.sep_assoc]
  · refine ⟨w0 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 1 0#32 = l1 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (1 + 1) 0#32 = l2 from rfl,
      show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl, BitVec.add_assoc,
      show (4#32 + 4#32 : BitVec 32) = 8#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 16#32 l4 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 2 0#32 = l2 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (2 + 1) 0#32 = l3 from rfl,
      show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl, BitVec.add_assoc,
      show (8#32 + 4#32 : BitVec 32) = 12#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 20#32 l5 ⋆ (w 24#32 l6 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 3 0#32 = l3 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (3 + 1) 0#32 = l4 from rfl,
      show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl, BitVec.add_assoc,
      show (12#32 + 4#32 : BitVec 32) = 16#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 24#32 l6 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 4 0#32 = l4 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (4 + 1) 0#32 = l5 from rfl,
      show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl, BitVec.add_assoc,
      show (16#32 + 4#32 : BitVec 32) = 20#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ w 28#32 l7)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 5 0#32 = l5 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (5 + 1) 0#32 = l6 from rfl,
      show BitVec.ofNat 32 (4 * 5) = 20#32 from rfl, BitVec.add_assoc,
      show (20#32 + 4#32 : BitVec 32) = 24#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]
  · refine ⟨w0 ⋆ (w 4#32 l1 ⋆ (w 8#32 l2 ⋆ (w 12#32 l3 ⋆ (w 16#32 l4 ⋆ w 20#32 l5)))), ?_⟩
    rw [show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD 6 0#32 = l6 from rfl,
      show (Fe8.mk l0 l1 l2 l3 l4 l5 l6 l7).toList.getD (6 + 1) 0#32 = l7 from rfl,
      show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl, BitVec.add_assoc,
      show (24#32 + 4#32 : BitVec 32) = 28#32 by decide]
    dsimp only [fe8At, w0, w]; simp only [Std.ExtHashMap.sep_assoc]
    rw [sep_lcomm (Eq ((UInt32.ofBitVec l5).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l0).At _)),
      Std.ExtHashMap.sep_comm (Eq ((UInt32.ofBitVec l5).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l4).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l3).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l2).At _)), sep_lcomm (Eq ((UInt32.ofBitVec l1).At _)),
      sep_lcomm (Eq ((UInt32.ofBitVec l0).At _))]

/-! ## 2. Public Trace Builders (`0x010a..0x01a0`, Depends ONLY on Public `iter`) -/

noncomputable def mainIterDblStepPcsObs (taken : Bool) : List (BitVec 32) × List BioObsStep :=
  let preL : LeakTrace 32 :=
    [.fetch 0x10c#32 2, .store (ecdhSp0 + 24#32) .W32, .fetch 0x10e#32 2, .jump]
  let (dp, do_) := runDbl2yPcsObs ecdhSp0 0x110#32
  let postL : LeakTrace 32 :=
    [.fetch 0x110#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x112#32 2,
     .fetch 0x114#32 2, .branch taken]
  (fetchPcsOfLeak preL ++ dp ++ fetchPcsOfLeak postL,
   obsTraceOfLeak preL ++ do_ ++ obsTraceOfLeak postL)

noncomputable def mainIterDbl3PcsObs : List (BitVec 32) × List BioObsStep :=
  let (d1p, d1o) := mainIterDblStepPcsObs true
  let (d2p, d2o) := mainIterDblStepPcsObs true
  let (d3p, d3o) := mainIterDblStepPcsObs false
  ([0x10a#32] ++ d1p ++ d2p ++ d3p, [mkStepObs 0x10a#32] ++ d1o ++ d2o ++ d3o)

noncomputable def mainIterWinExtractLeak (iter : Nat) : LeakTrace 32 :=
  let head : LeakTrace 32 :=
    [.fetch 0x116#32 2, .load (ecdhSp0 + 12#32) .W32,
     .fetch 0x118#32 4, .fetch 0x11c#32 2, .fetch 0x11e#32 2,
     .fetch 0x120#32 4, .branch (decide (iter ≠ 0))]
  if iter = 0 then
    head ++ [.fetch 0x124#32 4, .load (ecdhSp0 + 0x2a0#32) .W32,
             .fetch 0x128#32 2, .fetch 0x12a#32 2, .jump]
  else
    let bit := 3 * iter - 1
    let wi := bit / 32
    let sh := bit % 32
    let ptr := ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi)
    head ++
      [.fetch 0x12c#32 4, .fetch 0x130#32 4, .fetch 0x134#32 2, .fetch 0x136#32 2,
       .fetch 0x138#32 2, .fetch 0x13a#32 2, .load ptr .W32,
       .fetch 0x13c#32 4, .fetch 0x140#32 2, .fetch 0x142#32 4, .branch (decide (sh ≤ 28))] ++
      if sh ≤ 28 then []
      else
        [.fetch 0x146#32 4, .load (ptr + 4#32) .W32,
         .fetch 0x14a#32 4, .fetch 0x14e#32 4, .fetch 0x152#32 4, .fetch 0x156#32 4]

noncomputable def mainIterPrepTailLeak : LeakTrace 32 :=
  [.fetch 0x15a#32 2, .fetch 0x15c#32 4, .fetch 0x160#32 4, .fetch 0x164#32 2,
   .fetch 0x166#32 4, .fetch 0x16a#32 4, .fetch 0x16e#32 4, .fetch 0x172#32 4,
   .fetch 0x176#32 2, .fetch 0x178#32 2,
   .fetch 0x17a#32 2, .store (ecdhSp0 + 20#32) .W32,
   .fetch 0x17c#32 4, .fetch 0x180#32 4,
   .fetch 0x184#32 2, .store (ecdhSp0 + 16#32) .W32,
   .fetch 0x186#32 2, .fetch 0x188#32 2, .jump] ++
  ctScanTblLeak ecdhSp0 0x18a#32 ++
  [.fetch 0x18a#32 2, .fetch 0x18c#32 2, .load (ecdhSp0 + 20#32) .W32,
   .fetch 0x18e#32 2, .jump] ++
  cnegLazyLeak ecdhSp0 (ecdhSp0 + 0xa0#32) 0x190#32 ++
  [.fetch 0x190#32 2, .fetch 0x192#32 2, .fetch 0x194#32 2, .fetch 0x196#32 4, .jump] ++
  copyWLoopLeak 0xb20#32 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) 24 ++
  [.fetch (0xb20#32 + 12#32) 2, .jalr (0x19a#32 &&& ~~~1#32),
   .fetch 0x19a#32 2, .fetch 0x19c#32 2, .jump] ++
  isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x280#32) 0x19e#32 ++
  [.fetch 0x19e#32 2, .store (ecdhSp0 + 20#32) .W32]

noncomputable def mainIterPrepPcsObs (iter : Nat) : List (BitVec 32) × List BioObsStep :=
  let (d3p, d3o) := mainIterDbl3PcsObs
  let el := mainIterWinExtractLeak iter ++ mainIterPrepTailLeak
  (d3p ++ fetchPcsOfLeak el, d3o ++ obsTraceOfLeak el)

/-! ## 3. Block 1: 3× `run_dbl_2y` (`0x010a..0x0116`) -/

private theorem mainIter_dblStep_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {cnt : Nat} {r0 r1 r2 w0 w4 w18 : BitVec 32}
    {S : Fin 9 → Fe8} {R : Mem 32 → Prop} {A : AffPt}
    (hcnt : 1 ≤ cnt ∧ cnt ≤ 3) (hA : A.onCurve)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x10c) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hs0 : ks₀.data.regs.get .s0 = BitVec.ofNat 32 cnt)
    (hrep : Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩ A)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let taken := decide (cnt - 1 ≠ 0)
    let (pcs, obs) := mainIterDblStepPcsObs taken
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = (if taken then pcAt 0#32 0x10c else pcAt 0#32 0x116) ∧
      ks₁.data.regs.get .sp = ecdhSp0 ∧
      ks₁.data.regs.get .s0 = BitVec.ofNat 32 (cnt - 1) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' : BitVec 32) (S' : Fin 9 → Fe8),
        Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩ (affAdd A A) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          Eq ((UInt32.ofBitVec w0').At ecdhSp0) ⋆
          Eq ((UInt32.ofBitVec 0x110#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 cnt)).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R) := by
  dsimp only [mainIterDblStepPcsObs]
  let preL : LeakTrace 32 :=
    [.fetch 0x10c#32 2, .store (ecdhSp0 + 24#32) .W32, .fetch 0x10e#32 2, .jump]
  have hPre := EcdhRun.of_pure (L := preL)
    (P := fun ms => ms.pc = pcAt 0#32 0x2d0 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ms.data.regs.get .ra = 0x110#32 ∧
      (ms.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
        Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
        Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 cnt)).At (ecdhSp0 + 24#32)) ⋆
        slots9At ecdhSp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x10c#32) hrel₀ hpc]; decide))
    (by rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp hs0 hmem; subst hpc
        refine reloc_sw_off (pcOff := 0x10c) (sz := 2) (off := 24) (rs2 := .s0) (rs1 := .sp) (old :=
          w18)
          (R := feMulFrameAt ecdhSp0 r0 r1 r2 ⋆ Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
            Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
            slots9At ecdhSp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (by rw [hsp]; exact sep_of_ac (by ac_rfl) hmem)
          (by rw [hsp]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm1 hdm1 => ?_
        rw [hsp, hs0] at hdm1
        refine reloc_jal_step (off := 0x10e) (sz := 2) (rd := .ra) (delta := 0x1c2)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (by decide) (by decide) (by decide) ?_
        refine .done _ ⟨⟨by dsimp only [pcAt]; decide,
          by rw [RegFile.get_set_of_ne _ (by decide), hsp],
          by rw [RegFile.get_set_same _ (by decide)]; decide, sep_of_ac (by ac_rfl) hdm1⟩, ?_⟩
        rw [hsp]; dsimp only [preL]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add])
    (ecdhPureLeakOk_of_fetch_store (by dsimp only [preL, fetchPcsOfLeak]; decide +kernel)
      (fun a _ h => by
        dsimp only [preL] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩; decide))
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  simp only [List.append_assoc]
  refine hPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hsp1, hra1, hdm1⟩, hff1⟩ => ?_
  have hDbl := ecdh_runDbl2y_exec (sp0 := ecdhSp0) (oldRa := r0) (oldOut := r1) (oldA := r2)
    (oldSlot0 := w0) (oldSlot4 := w4) (S := S)
    (R := Eq ((UInt32.ofBitVec (BitVec.ofNat 32 cnt)).At (ecdhSp0 + 24#32)) ⋆ R)
    hrel1 hdom1 him1 hpc1 ecdhSp0_aligned ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra1]; decide)) hsp1
    (sep_of_ac (by ac_rfl) hdm1) (by rw [hff1, hf0]) (by rw [hff1, hf1])
  rw [hra1] at hDbl
  refine hDbl.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hsp2, _, hf02, hf12, hf22, hf32, S', r0', r1', r2', w0', hS', hdm2⟩ => ?_
  have hpc110 : ks2.pc = pcAt 0#32 0x110 := by rw [hpc2]; unfold pcAt; decide
  let postL : LeakTrace 32 :=
    [.fetch 0x110#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x112#32 2,
     .fetch 0x114#32 2, .branch (decide (cnt - 1 ≠ 0))]
  have hPost := EcdhRun.of_pure (L := postL)
    (P := fun ms => ms.pc = (if decide (cnt - 1 ≠ 0) then pcAt 0#32 0x10c else pcAt 0#32 0x116) ∧
      ms.data.regs.get .sp = ecdhSp0 ∧ ms.data.regs.get .s0 = BitVec.ofNat 32 (cnt - 1) ∧
      ms.data.dmem = ks2.data.dmem)
    hrel2 hdom2 him2
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x110#32) hrel2 hpc110]; decide))
    (by rcases ks2 with ⟨⟨rf2, dm2, cs2⟩, pc2⟩; dsimp only at hpc110 hsp2 hdm2; subst hpc110
        refine reloc_lw_off (pcOff := 0x110) (sz := 2) (off := 24) (rd := .s0) (rs1 := .sp)
          (v := BitVec.ofNat 32 cnt)
          (R := feMulFrameAt ecdhSp0 r0' r1' r2' ⋆ Eq ((UInt32.ofBitVec w0').At ecdhSp0) ⋆
            Eq ((UInt32.ofBitVec 0x110#32).At (ecdhSp0 + 4#32)) ⋆
            slots9At ecdhSp0 S' ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm2)
          (by rw [hsp2]; exact ecdhSp0_off_aligned 24 (by decide)) ?_
        refine ecdh_aluBlock_step (off := 0x112) (byteLen := 2)
          [(2, .ADDI .s0 .s0 (.int64 (-1)))]
          (by decide) (by decide) (by decide) (by decide +kernel) ?_
        have hs0' : (evalAluOps (rf2.set .s0 (BitVec.ofNat 32 cnt))
            [(2, .ADDI .s0 .s0 (.int64 (-1)))]).get .s0 = BitVec.ofNat 32 (cnt - 1) := by
          dsimp only [evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
          rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3) with rfl | rfl | rfl <;> decide
        have hbne : ((evalAluOps (rf2.set .s0 (BitVec.ofNat 32 cnt))
            [(2, .ADDI .s0 .s0 (.int64 (-1)))]).get .s0 !=
            (evalAluOps (rf2.set .s0 (BitVec.ofNat 32 cnt))
            [(2, .ADDI .s0 .s0 (.int64 (-1)))]).get .x0) = decide (cnt - 1 ≠ 0) := by
          rw [hs0', RegFile.get_x0]
          rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3) with rfl | rfl | rfl <;> decide
        refine reloc_bne_step (off := 0x114) (sz := 2) (rs1 := .s0) (rs2 := .x0) (delta := -8)
          (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
          (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
        dsimp only; rw [hbne]
        refine .done _ ⟨⟨by rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3) with rfl | rfl | rfl <;>
            (dsimp only [pcAt]; decide),
          by dsimp only [evalAluOps, evalAluOp32]
             rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2],
          hs0', rfl⟩, ?_⟩
        rw [hsp2]; dsimp only [postL, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add])
    (ecdhPureLeakOk_of_noStore (by dsimp only [postL, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by dsimp only [postL] at h; simp at h))
    (fun ks h => isValidEcdhPc_of_fast (by
      rw [h.1]
      rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3) with rfl | rfl | rfl <;>
        (dsimp only [pcAt]; decide)))
  refine hPost.conseq fun ks3 sh3 ⟨⟨hpc3, hsp3, hs03, hdm3⟩, hff3⟩ =>
    ⟨hpc3, hsp3, hs03, by rw [hff3, hf02], by rw [hff3, hf12],
      by rw [hff3, hf22, hff1], by rw [hff3, hf32, hff1],
      r0', r1', r2', w0', S',
      pt2Y_representsMont_dbl (S := fun i => (S i).val) (S' := fun i => (S' i).val) hA hrep hS',
      by rw [hdm3]; exact sep_of_ac (by ac_rfl) hdm2⟩

theorem mainIter_dbl3_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {r0 r1 r2 w0 w4 w18 : BitVec 32} {S : Fin 9 → Fe8} {R : Mem 32 → Prop}
    {P : AffPt} {acc : Nat}
    (hP : P.onCurve)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x10a) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hrep : Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩ (affScalarMul acc P))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := mainIterDbl3PcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x116 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' : BitVec 32) (S' : Fin 9 → Fe8),
        Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩ (affScalarMul (8 * acc) P) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          Eq ((UInt32.ofBitVec w0').At ecdhSp0) ⋆
          Eq ((UInt32.ofBitVec 0x110#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 1#32).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R) := by
  dsimp only [mainIterDbl3PcsObs]
  simp only [List.append_assoc]
  have hLi := ecdhRun_aluBlock_at (off := 0x10a) (byteLen := 2) [(2, .ADDI .s0 .x0 (.int64 3))]
    hrel₀ hdom₀ him₀ hpc (by decide) (by decide)
    (by simp [aluBlockLeak, fetchPcsOfLeak, BitVec.zero_add]; decide)
    rfl (by decide) (by decide) (by decide +kernel)
  have hfp : fetchPcsOfLeak (aluBlockLeak 0#32 0x10a [(2, .ADDI .s0 .x0 (.int64 3))]) =
    [0x10a#32] := rfl
  have hob : obsTraceOfLeak (aluBlockLeak 0#32 0x10a [(2, .ADDI .s0 .x0 (.int64 3))]) =
    [mkStepObs 0x10a#32] := rfl
  dsimp only at hLi
  rw [hfp, hob] at hLi
  refine hLi.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hpc1, hdm1, hrf1, hff1⟩ => ?_
  have h1 := mainIter_dblStep_exec (cnt := 3) (by decide) (affScalarMul_onCurve acc hP)
    hrel1 hdom1 him1 hpc1
    (by rw [hrf1]; dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide),
      hsp])
    (by rw [hrf1]; dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
      RegFile.get_x0]; decide)
    hrep (by rw [hdm1]; exact hmem) (by rw [hff1, hf0]) (by rw [hff1, hf1])
  refine h1.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hsp2, hs02, hf02, hf12, hf22, hf32, r0_2, r1_2, r2_2, w0_2, S2, hrep2, hdm2⟩ => ?_
  have h2eq : affAdd (affScalarMul acc P) (affScalarMul acc P) = affScalarMul (2 * acc) P := by
    rw [show 2 * acc = acc + acc by omega, affScalarMul_add _ _ hP]
  rw [h2eq] at hrep2
  have h2 := mainIter_dblStep_exec (cnt := 2) (by decide) (affScalarMul_onCurve (2 * acc) hP)
    hrel2 hdom2 him2 hpc2 hsp2 hs02 hrep2 hdm2 hf02 hf12
  refine h2.trans fun c3 sh3 ks3 hrel3 hdom3 him3
      ⟨hpc3, hsp3, hs03, hf03, hf13, hf23, hf33, r0_3, r1_3, r2_3, w0_3, S3, hrep3, hdm3⟩ => ?_
  have h4eq : affAdd (affScalarMul (2 * acc) P) (affScalarMul (2 * acc) P) =
    affScalarMul (4 * acc) P := by
    rw [show 4 * acc = 2 * acc + 2 * acc by omega, affScalarMul_add _ _ hP]
  rw [h4eq] at hrep3
  have h3 := mainIter_dblStep_exec (cnt := 1) (by decide) (affScalarMul_onCurve (4 * acc) hP)
    hrel3 hdom3 him3 hpc3 hsp3 hs03 hrep3 hdm3 hf03 hf13
  refine h3.conseq fun ks4 sh4
      ⟨hpc4, hsp4, _, hf04, hf14, hf24, hf34, r0_4, r1_4, r2_4, w0_4, S4, hrep4, hdm4⟩ => ?_
  have h8eq : affAdd (affScalarMul (4 * acc) P) (affScalarMul (4 * acc) P) =
    affScalarMul (8 * acc) P := by
    rw [show 8 * acc = 4 * acc + 4 * acc by omega, affScalarMul_add _ _ hP]
  rw [h8eq] at hrep4
  exact ⟨hpc4, hsp4, hf04, hf14, by rw [hf24, hf23, hf22, hff1], by rw [hf34, hf33, hf32, hff1],
    r0_4, r1_4, r2_4, w0_4, S4, hrep4, hdm4⟩

/-! ## 4. Block 2: Window Extract + Booth Recode + Table Scan + Cneg + Backup +
  `is_zero` (`0x0116..0x01a0`) -/

private theorem mainIterWinExtract_pure {iter : Nat} (hiter : iter ≤ 84)
    {kFe : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x15a ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        (st.ms.data.regs.get .a3 &&& 15#32) = BitVec.ofNat 32 (booth3Raw kFe.val iter) ∧
        st.ms.data.dmem = d.dmem ∧
        st.leak = [] ++ mainIterWinExtractLeak iter) ⟨⟨d, pcAt 0#32 0x116⟩, []⟩ := by
  have hrawEq := fe8_extract_booth3Raw kFe iter hiter
  rcases d with ⟨rf0, dm0, cs0⟩; dsimp only at hsp hmem
  refine reloc_lw_off (pcOff := 0x116) (sz := 2) (off := 12) (rd := .a0) (rs1 := .sp)
    (v := BitVec.ofNat 32 iter) (R := fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp]; exact sep_of_ac (by ac_rfl) hmem)
      (by rw [hsp]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  let idxOps : List (Nat × Operation) :=
    [(4, .SLLI .a3 .a0 1), (2, .ADD .a0 .a0 .a3), (2, .ADDI .a0 .a0 (.int64 (-1)))]
  refine ecdh_aluBlock_step (off := 0x118) (byteLen := 8) idxOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp1 : (evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .sp = ecdhSp0 := by
    dsimp only [idxOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  have ha0_1 : (evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .a0 =
      if iter = 0 then 0xffffffff#32 else BitVec.ofNat 32 (3 * iter - 1) := by
    dsimp only [idxOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    by_cases h0 : iter = 0
    · subst h0; decide
    · rw [ite_eq_right h0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  have hbge : ¬((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .a0).slt
      ((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .x0) ↔ iter ≠ 0 := by
    rw [ha0_1, RegFile.get_x0]
    by_cases h0 : iter = 0
    · subst h0; simp [BitVec.slt]
    · rw [ite_eq_right h0]
      have : (BitVec.ofNat 32 (3 * iter - 1)).slt 0#32 = false := by
        change decide ((BitVec.ofNat 32 (3 * iter - 1)).toInt < (0#32 : BitVec 32).toInt) = false
        rw [decide_eq_false_iff_not, BitVec.toInt, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), BitVec.toInt_zero]
        split <;> omega
      simp [this, h0]
  have hbgeBool : (!((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .a0).slt
      ((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .x0)) = decide (iter ≠ 0) := by
    cases h : ((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .a0).slt
        ((evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps).get .x0)
    · simp only [Bool.not_false]; exact (decide_eq_true (hbge.mp (by rw [h]; decide))).symm
    · simp only [Bool.not_true]
      exact (decide_eq_false fun hne => by
        have := hbge.mpr hne
        rw [h] at this
        exact this rfl).symm
  refine reloc_bge_step (off := 0x120) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := 12)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbgeBool]
  by_cases h0 : iter = 0
  · subst h0
    simp only [show decide ((0 : Nat) ≠ 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨Rk0, hk0⟩ := fe8At_split_word (base := ecdhSp0 + 0x2a0#32) (x := kFe) (i :=
      0) (by decide)
    rw [BitVec.add_zero] at hk0
    refine reloc_lw_off (pcOff := 0x124) (sz := 4) (off := 0x2a0) (rd := .a3) (rs1 := .sp)
      (v := kFe.toList.getD 0 0#32)
      (R := Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆ Rk0 ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp1]; rw [hk0] at hmem; exact sep_of_ac (by ac_rfl) hmem)
      (by rw [hsp1]; exact ecdhSp0_off_aligned 0x2a0 (by decide)) ?_
    refine ecdh_aluBlock_step (off := 0x128) (byteLen := 2) [(2, .SLLI .a3 .a3 1)]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine reloc_jal_step (off := 0x12a) (sz := 2) (rd := .x0) (delta := 48)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨by dsimp only [pcAt]; decide,
      by dsimp only [evalAluOps, evalAluOp32]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp1],
      by dsimp only [evalAluOps, evalAluOp32]
         rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
         simpa only [↓reduceIte] using hrawEq,
      rfl, ?_⟩
    rw [hsp, hsp1]; dsimp only [mainIterWinExtractLeak, idxOps, aluBlockLeak, blockByteSize]
    simp only [↓reduceIte, List.cons_append, List.nil_append, BitVec.zero_add]; rfl
  · simp only [show decide (iter ≠ 0) = true from decide_eq_true h0, ↓reduceIte]
    have hpc12c : pcAt 0#32 (((0x120 : Nat) : Int) + (12 : Int64).toInt).toNat = pcAt 0#32 0x12c :=
      by
      unfold pcAt; decide
    rw [hpc12c]
    rw [ite_eq_right h0] at ha0_1
    let bit := 3 * iter - 1
    let wi := bit / 32
    let sh := bit % 32
    have hwi : wi < 8 := by dsimp only [wi, bit]; omega
    let wOps : List (Nat × Operation) :=
      [(4, .SRLI .a4 .a0 5), (4, .ANDI .a5 .a0 (.int64 0x1f)), (2, .SLLI .a4 .a4 2),
       (2, .ADDI .a2 .sp (.int64 0x2a0)), (2, .ADD .a4 .a4 .a2)]
    refine ecdh_aluBlock_step (off := 0x12c) (byteLen := 14) wOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    let rf2 := evalAluOps (evalAluOps (rf0.set .a0 (BitVec.ofNat 32 iter)) idxOps) wOps
    have hsp2 : rf2.get .sp = ecdhSp0 := by
      dsimp only [rf2, wOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1]
    have ha5_2 : rf2.get .a5 = BitVec.ofNat 32 sh := by
      dsimp only [rf2, wOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ha0_1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show ((0x1f : Int64).toBitVec.setWidth 32).toNat = 2 ^ 5 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      dsimp only [sh, bit]; omega
    have ha4_2 : rf2.get .a4 = ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi) := by
      dsimp only [rf2, wOps, evalAluOps, evalAluOp32]
      simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ha0_1, hsp1]
      rw [show (0x2a0 : Int64).toBitVec.setWidth 32 = 0x2a0#32 from rfl,
        BitVec.add_comm _ (ecdhSp0 + 0x2a0#32)]
      refine congrArg ((ecdhSp0 + 0x2a0#32) + ·) ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show ((BitVec.ofNat 32 (3 * iter - 1)).ushiftRight 5).toNat = (3 * iter - 1) / 32 by
          change ((BitVec.ofNat 32 (3 * iter - 1)) >>> 5).toNat = _
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega,
        BitVec.toNat_ofNat]
      dsimp only [wi, bit]; omega
    dsimp only [rf2] at hsp2 ha5_2 ha4_2
    have hptrAl : isAligned .W32 (ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi)) = true :=
      isAligned32_add_const (ecdhSp0_off_aligned 0x2a0 (by decide)) (4 * wi) (by omega)
    let loOps : List (Nat × Operation) := [(4, .SRL .a3 .a3 .a5), (2, .ADDI .t0 .x0 (.int64 0x1c))]
    by_cases hle28 : sh ≤ 28
    · obtain ⟨Rk, hk⟩ := fe8At_split_word (base := ecdhSp0 + 0x2a0#32) (x := kFe) hwi
      refine reloc_lw_off (pcOff := 0x13a) (sz := 2) (off := 0) (rd := .a3) (rs1 := .a4)
        (v := kFe.toList.getD wi 0#32)
        (R := Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆ Rk ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha4_2, BitVec.add_zero]; rw [hk] at hmem; exact sep_of_ac (by ac_rfl) hmem)
        (by rw [ha4_2, BitVec.add_zero]; exact hptrAl) ?_
      refine ecdh_aluBlock_step (off := 0x13c) (byteLen := 6) loOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hbge28 : (!((evalAluOps (rf2.set .a3 (kFe.toList.getD wi 0#32)) loOps).get .t0).slt
          ((evalAluOps (rf2.set .a3 (kFe.toList.getD wi 0#32)) loOps).get .a5)) = true := by
        dsimp only [rf2, loOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
          ne_eq, reduceCtorEq, not_false_eq_true, ha5_2, BitVec.zero_add]
        have : ((0x1c : Int64).toBitVec.setWidth 32).slt (BitVec.ofNat 32 sh) = false := by
          change decide (((0x1c : Int64).toBitVec.setWidth 32).toInt < (BitVec.ofNat 32 sh).toInt) =
            false
          have h1c : ((0x1c : Int64).toBitVec.setWidth 32).toInt = 28 := by decide
          rw [h1c, decide_eq_false_iff_not, BitVec.toInt, BitVec.toNat_ofNat]
          dsimp only [sh]; split <;> omega
        rw [this]; rfl
      refine reloc_bge_step (off := 0x142) (sz := 4) (rs1 := .t0) (rs2 := .a5) (delta := 24)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only; rw [hbge28]; simp only [↓reduceIte]
      refine .done _ ⟨by dsimp only [pcAt]; decide,
        by dsimp only [loOps, evalAluOps, evalAluOp32]
           simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2],
        by dsimp only [loOps, evalAluOps, evalAluOp32]
           simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
             not_false_eq_true, ha5_2]
           rw [show ((BitVec.ofNat 32 sh).toNat % 32) = sh by
             rw [BitVec.toNat_ofNat]; dsimp only [sh]; omega]
           dsimp only at hrawEq
           rw [ite_eq_right h0, ite_eq_left (show (3 * iter - 1) % 32 ≤ 28 from hle28)] at hrawEq
           exact hrawEq,
        rfl, ?_⟩
      rw [hsp, ha4_2, BitVec.add_zero]
      dsimp only [mainIterWinExtractLeak, idxOps, wOps, loOps, aluBlockLeak, blockByteSize]
      rw [ite_eq_right h0, ite_eq_left (show (3 * iter - 1) % 32 ≤ 28 from hle28)]
      simp only [show decide (iter ≠ 0) = true from decide_eq_true h0,
        show decide ((3 * iter - 1) % 32 ≤ 28) = true from decide_eq_true hle28,
        List.cons_append, List.nil_append, List.append_nil, BitVec.zero_add]; rfl
    · have hwi1 : wi + 1 < 8 := by dsimp only [wi, sh, bit] at hle28 ⊢; omega
      obtain ⟨Rk, hk⟩ := fe8At_split_word2 (base := ecdhSp0 + 0x2a0#32) (x := kFe) hwi1
      refine reloc_lw_off (pcOff := 0x13a) (sz := 2) (off := 0) (rd := .a3) (rs1 := .a4)
        (v := kFe.toList.getD wi 0#32)
        (R := Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (kFe.toList.getD (wi + 1) 0#32)).At
            (ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi) + 4#32)) ⋆ Rk ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha4_2, BitVec.add_zero]; rw [hk] at hmem; exact sep_of_ac (by ac_rfl) hmem)
        (by rw [ha4_2, BitVec.add_zero]; exact hptrAl) ?_
      refine ecdh_aluBlock_step (off := 0x13c) (byteLen := 6) loOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hbge28 : (!((evalAluOps (rf2.set .a3 (kFe.toList.getD wi 0#32)) loOps).get .t0).slt
          ((evalAluOps (rf2.set .a3 (kFe.toList.getD wi 0#32)) loOps).get .a5)) = false := by
        dsimp only [rf2, loOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
          ne_eq, reduceCtorEq, not_false_eq_true, ha5_2, BitVec.zero_add]
        have : ((0x1c : Int64).toBitVec.setWidth 32).slt (BitVec.ofNat 32 sh) = true := by
          change decide (((0x1c : Int64).toBitVec.setWidth 32).toInt < (BitVec.ofNat 32 sh).toInt) =
            true
          have h1c : ((0x1c : Int64).toBitVec.setWidth 32).toInt = 28 := by decide
          rw [h1c, decide_eq_true_eq, BitVec.toInt, BitVec.toNat_ofNat]
          dsimp only [sh]; split <;> omega
        rw [this]; rfl
      refine reloc_bge_step (off := 0x142) (sz := 4) (rs1 := .t0) (rs2 := .a5) (delta := 24)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only; rw [hbge28]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ha4_3 : (evalAluOps (rf2.set .a3 (kFe.toList.getD wi 0#32)) loOps).get .a4 =
          ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi) := by
        dsimp only [rf2, loOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ha4_2]
      refine reloc_lw_off (pcOff := 0x146) (sz := 4) (off := 4) (rd := .t1) (rs1 := .a4)
        (v := kFe.toList.getD (wi + 1) 0#32)
        (R := Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (kFe.toList.getD wi 0#32)).At
            (ecdhSp0 + 0x2a0#32 + BitVec.ofNat 32 (4 * wi))) ⋆ Rk ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [ha4_3]; rw [hk] at hmem; exact sep_of_ac (by ac_rfl) hmem)
        (by rw [ha4_3]; exact isAligned32_add_const hptrAl 4 (by decide)) ?_
      let hiOps : List (Nat × Operation) :=
        [(4, .ADDI .t0 .x0 (.int64 0x20)), (4, .SUB .t0 .t0 .a5),
         (4, .SLL .t1 .t1 .t0), (4, .OR .a3 .a3 .t1)]
      refine ecdh_aluBlock_step (off := 0x14a) (byteLen := 16) hiOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      refine .done _ ⟨rfl,
        by dsimp only [hiOps, loOps, evalAluOps, evalAluOp32]
           simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2],
        by dsimp only [hiOps, loOps, evalAluOps, evalAluOp32]
           simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
             ne_eq, reduceCtorEq, not_false_eq_true, ha5_2, BitVec.zero_add]
           have hsh1 : (BitVec.ofNat 32 sh).toNat % 32 = sh := by
             rw [BitVec.toNat_ofNat]; dsimp only [sh]; omega
           have hsh2 : (((0x20 : Int64).toBitVec.setWidth 32 - BitVec.ofNat 32 sh).toNat % 32) =
               32 - sh := by
             have hshCases : sh = 29 ∨ sh = 30 ∨ sh = 31 := by dsimp only [sh] at hle28 ⊢; omega
             rcases hshCases with hs | hs | hs <;> (rw [hs]; decide)
           rw [hsh1, hsh2]
           dsimp only at hrawEq
           rw [ite_eq_right h0,
             ite_eq_right (show ¬((3 * iter - 1) % 32 ≤ 28) from hle28)] at hrawEq
           exact hrawEq,
        rfl, ?_⟩
      rw [hsp, ha4_2, ha4_3, BitVec.add_zero]
      dsimp only [mainIterWinExtractLeak, idxOps, wOps, loOps, hiOps, aluBlockLeak, blockByteSize]
      rw [ite_eq_right h0, ite_eq_right (show ¬((3 * iter - 1) % 32 ≤ 28) from hle28)]
      simp only [show decide (iter ≠ 0) = true from decide_eq_true h0,
        show decide ((3 * iter - 1) % 32 ≤ 28) = false from decide_eq_false hle28,
        List.cons_append, List.nil_append, BitVec.zero_add]; rfl

private theorem mainIterPrepTail_pure {iter : Nat} {kFe : Fe8}
    {w0 w4 w10 w14 w18 : BitVec 32} {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8}
    {b0 b1 b2 : Fe8} {d : MachineData 32} {tr : LeakTrace 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (ha3 : (d.regs.get .a3 &&& 15#32) = BitVec.ofNat 32 (booth3Raw kFe.val iter))
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R) :
    let raw := booth3Raw kFe.val iter
    let sign := booth3Sign raw
    let mag := booth3Mag raw
    let isMag0Mask : BitVec 32 := if mag = 0 then 0xffffffff#32 else 0#32
    let isZMask : BitVec 32 := if (S 2).val % p256 = 0 then 0xffffffff#32 else 0#32
    let scanRes : Fe8 × Fe8 :=
      if h : 1 ≤ mag ∧ mag ≤ 4 then T ⟨mag - 1, by omega⟩ else (fe8Zero, fe8Zero)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x1a0 ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ qy' s8' b2' : Fe8,
          qy'.val % p256 =
            (if sign = 0 then scanRes.2.val % p256 else (p256 - scanRes.2.val % p256) % p256) ∧
          b2'.val = (S 2).val % p256 ∧
          let S' : Fin 9 → Fe8 := fun i =>
            match i.val with
            | 3 => scanRes.1 | 4 => qy' | 8 => s8' | _ => S i
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec (ecdhSp0 + 0xa0#32)).At ecdhSp0) ⋆
            Eq ((UInt32.ofBitVec 0x19e#32).At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 sign)).At (ecdhSp0 + 24#32)) ⋆
            slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
            fe8At (ecdhSp0 + 0x240#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S 1) ⋆
            fe8At (ecdhSp0 + 0x280#32) b2' ⋆ R)) ∧
        st.leak = tr ++ mainIterPrepTailLeak) ⟨⟨d, pcAt 0#32 0x15a⟩, tr⟩ := by
  dsimp only
  have hraw : booth3Raw kFe.val iter < 16 := by
    unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
  have hmLe4 : booth3Mag (booth3Raw kFe.val iter) ≤ 4 := booth3Mag_le_four _ hraw
  have ⟨hSignBv, hMagBv, hSign01⟩ := booth3_recode_bv32 (booth3Raw kFe.val iter) hraw
  let recOps : List (Nat × Operation) :=
    [(2, .ANDI .a3 .a3 (.int64 0xf)), (4, .SRLI .a4 .a3 3), (4, .SUB .a5 .x0 .a4),
     (2, .ADDI .t0 .x0 (.int64 0xf)), (4, .SUB .t0 .t0 .a3), (4, .XOR .t0 .t0 .a3),
     (4, .AND .t0 .t0 .a5), (4, .XOR .a3 .a3 .t0), (2, .ADDI .a3 .a3 (.int64 1)),
     (2, .SRLI .a3 .a3 1)]
  refine ecdh_aluBlock_step (off := 0x15a) (byteLen := 32) recOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let rf1 := evalAluOps d.regs recOps
  have hsp1 : rf1.get .sp = ecdhSp0 := by
    dsimp only [rf1, recOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
  have ha4_1 : rf1.get .a4 = BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)) := by
    dsimp only [rf1, recOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [show (0xf : Int64).toBitVec.setWidth 32 = 15#32 from rfl, ha3]; exact hSignBv
  have ha3_1 : rf1.get .a3 = BitVec.ofNat 32 (booth3Mag (booth3Raw kFe.val iter)) := by
    dsimp only [rf1, recOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
      ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add]
    rw [show (0xf : Int64).toBitVec.setWidth 32 = 15#32 from rfl, ha3]; exact hMagBv
  refine reloc_sw_off (pcOff := 0x17a) (sz := 2) (off := 20) (rs2 := .a4) (rs1 := .sp) (old := w14)
    (R := Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp1]; exact sep_of_ac (by ac_rfl) hmem)
    (by rw [hsp1]; exact ecdhSp0_off_aligned 20 (by decide)) fun dm1 hdm1 => ?_
  rw [hsp1, ha4_1] at hdm1
  let m0Ops : List (Nat × Operation) := [(4, .SLTIU .t0 .a3 (.int64 1)), (4, .SUB .t0 .x0 .t0)]
  refine ecdh_aluBlock_step (off := 0x17c) (byteLen := 8) m0Ops
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let isMag0Mask : BitVec 32 :=
    if booth3Mag (booth3Raw kFe.val iter) = 0 then 0xffffffff#32 else 0#32
  have hsp2 : (evalAluOps rf1 m0Ops).get .sp = ecdhSp0 := by
    dsimp only [m0Ops, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp1]
  have ht0_2 : (evalAluOps rf1 m0Ops).get .t0 = isMag0Mask := by
    dsimp only [m0Ops, isMag0Mask, evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0,
      RegFile.get_set_same _ (by decide), ha3_1]
    rcases (by
      omega : booth3Mag (booth3Raw kFe.val iter) = 0 ∨
        booth3Mag (booth3Raw kFe.val iter) = 1 ∨ booth3Mag (booth3Raw kFe.val iter) = 2 ∨
      booth3Mag (booth3Raw kFe.val iter) = 3 ∨ booth3Mag (booth3Raw kFe.val iter) = 4) with
      h | h | h | h | h <;> (rw [h]; decide)
  refine reloc_sw_off (pcOff := 0x184) (sz := 2) (off := 16) (rs2 := .t0) (rs1 := .sp) (old := w10)
    (R := Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆ Eq ((UInt32.ofBitVec w4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
        20#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hsp2]; exact ecdhSp0_off_aligned 16 (by decide)) fun dm2 hdm2 => ?_
  rw [hsp2, ht0_2] at hdm2
  refine ecdh_aluBlock_step (off := 0x186) (byteLen := 2) [(2, .ADD .a0 .x0 .a3)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x188) (sz := 2) (rd := .ra) (delta := 0xe0)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCt : pcAt 0#32 (((0x188 : Nat) : Int) + (0xe0 : Int64).toInt).toNat =
      pcAt 0x268#32 0 := by unfold pcAt; decide
  rw [hpcCt]
  refine eventually_trans _ _ _ _
    (ecdh_ctScanTbl_spec (sp0 := ecdhSp0) (oldRa := w4) (mag := booth3Mag (booth3Raw kFe.val iter))
      (s3old := S 3) (s4old := S 4) (tbl := T)
      (R := Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          20#32)) ⋆
        Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
      hmLe4 ecdhSp0_aligned
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp2])
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32, m0Ops]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, BitVec.zero_add,
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha3_1])
      (by rw [slots9At_eq] at hdm2; unfold tbl4At at hdm2; exact sep_of_ac (by ac_rfl) hdm2))
    fun st1 ⟨hpc1, hsp3, _, hdm3, hlk1⟩ => ?_
  have hpc18a : st1.ms.pc = pcAt 0#32 0x18a := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st1 with ⟨⟨⟨rf2, dm3, cs2⟩, pc2⟩, _⟩; dsimp only at hpc18a hsp3 hdm3 hlk1
  subst hpc18a
  rw [RegFile.get_set_same _ (by decide)] at hdm3 hlk1
  have h18aEq : (0#32 + BitVec.ofNat 32 (0x188 + 2) : BitVec 32) = 0x18a#32 := by decide
  rw [h18aEq] at hdm3 hlk1
  let scanRes : Fe8 × Fe8 :=
    if h : 1 ≤ booth3Mag (booth3Raw kFe.val iter) ∧ booth3Mag (booth3Raw kFe.val iter) ≤ 4 then
      T ⟨booth3Mag (booth3Raw kFe.val iter) - 1, by omega⟩
    else (fe8Zero, fe8Zero)
  refine ecdh_aluBlock_step (off := 0x18a) (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0xa0))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hsp4 : (evalAluOps rf2 [(2, .ADDI .a0 .sp (.int64 0xa0))]).get .sp = ecdhSp0 := by
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp3]
  refine reloc_lw_off (pcOff := 0x18c) (sz := 2) (off := 20) (rd := .a2) (rs1 := .sp)
    (v := BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))
    (R := Eq ((UInt32.ofBitVec w0).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec 0x18a#32).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w18).At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0x80#32) scanRes.1 ⋆
      fe8At (ecdhSp0 + 0xa0#32) scanRes.2 ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
      fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp4]; dsimp only [scanRes]; unfold tbl4At; exact sep_of_ac (by ac_rfl) hdm3)
    (by rw [hsp4]; exact ecdhSp0_off_aligned 20 (by decide)) ?_
  refine reloc_jal_step (off := 0x18e) (sz := 2) (rd := .ra) (delta := 0x10e)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCn : pcAt 0#32 (((0x18e : Nat) : Int) + (0x10e : Int64).toInt).toNat =
      pcAt 0x29c#32 0 := by unfold pcAt; decide
  rw [hpcCn]
  have hSign01' : BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)) = 0#32 ∨
      BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)) = 1#32 := by
    rw [← hSignBv]; exact hSign01
  refine eventually_trans _ _ _ _
    (ecdh_cnegLazy_spec (sp0 := ecdhSp0) (ptr := ecdhSp0 + 0xa0#32)
      (old0 := w0) (old4 := 0x18a#32) (old24 := w18)
      (cond := BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))
      (x := scanRes.2) (s8old := S 8)
      (R := Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          20#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0x80#32) scanRes.1 ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ tbl4At T ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
      hSign01' ecdhSp0_aligned (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp4])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp3]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by dsimp only [scanRes]; unfold tbl4At; exact sep_of_ac (by ac_rfl) hdm3))
    fun st2 ⟨hpc2, hsp5, _, ⟨qy', s8', hqyMod, hdm4⟩, hlk2⟩ => ?_
  have hpc190 : st2.ms.pc = pcAt 0#32 0x190 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st2 with ⟨⟨⟨rf3, dm4, cs3⟩, pc3⟩, _⟩; dsimp only at hpc190 hsp5 hdm4 hlk2
  subst hpc190
  rw [RegFile.get_set_same _ (by decide)] at hdm4 hlk2
  have h190Eq : (0#32 + BitVec.ofNat 32 (0x18e + 2) : BitVec 32) = 0x190#32 := by decide
  rw [h190Eq] at hdm4 hlk2
  -- Backup 24 words: copy_w (S0,S1,S2) -> (sp+0x240, 0x260, 0x280)
  let bkOps : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x240)),
     (2, .ADDI .a2 .x0 (.int64 0x18))]
  refine ecdh_aluBlock_step (off := 0x190) (byteLen := 6) bkOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x196) (sz := 4) (rd := .ra) (delta := 0x98a)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCw : pcAt 0#32 (((0x196 : Nat) : Int) + (0x98a : Int64).toInt).toNat =
      pcAt 0xb20#32 0 := by unfold pcAt; decide
  rw [hpcCw]
  have htr1 := fe8_triple_eq_wordsAt (ecdhSp0 + 0x20#32) (S 0) (S 1) (S 2)
  have htr2 := fe8_triple_eq_wordsAt (ecdhSp0 + 0x240#32) b0 b1 b2
  have htr3 := fe8_triple_eq_wordsAt (ecdhSp0 + 0x240#32) (S 0) (S 1) (S 2)
  simp only [BitVec.add_assoc, show (0x20#32 + 32#32 : BitVec 32) = 0x40#32 by decide,
    show (0x20#32 + 64#32 : BitVec 32) = 0x60#32 by decide,
    show (0x240#32 + 32#32 : BitVec 32) = 0x260#32 by decide,
    show (0x240#32 + 64#32 : BitVec 32) = 0x280#32 by decide] at htr1 htr2 htr3
  refine eventually_trans _ _ _ _
    (ecdh_copyW_ptrs_spec (srcPtr := ecdhSp0 + 0x20#32) (dstPtr := ecdhSp0 + 0x240#32)
      (src := (S 0).toList ++ (S 1).toList ++ (S 2).toList)
      (dst := b0.toList ++ b1.toList ++ b2.toList)
      (R := Eq ((UInt32.ofBitVec (ecdhSp0 + 0xa0#32)).At ecdhSp0) ⋆
        Eq ((UInt32.ofBitVec 0x190#32).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          20#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          24#32)) ⋆
        fe8At (ecdhSp0 + 0x80#32) scanRes.1 ⋆ fe8At (ecdhSp0 + 0xa0#32) qy' ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) s8' ⋆ tbl4At T ⋆ R)
      (by change 1 ≤ 24; decide) (by change 24 < 2 ^ 32; decide) (by rfl) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [bkOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp5]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [bkOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp5]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [bkOps, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
          change (0#32 + BitVec.setWidth 32 (Int64.toBitVec 24)) = BitVec.ofNat 32 24; decide)
      (by rw [← htr1, ← htr2]; exact sep_of_ac (by ac_rfl) hdm4))
    fun st3 ⟨hpc3, _, _, hsp6, _, hdm5, hlk3⟩ => ?_
  have hpc19a : st3.ms.pc = pcAt 0#32 0x19a := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp6' : st3.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp6, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [bkOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp5]
  rcases st3 with ⟨⟨⟨rf4, dm5, cs4⟩, pc4⟩, _⟩; dsimp only at hpc19a hsp6' hdm5 hlk3
  subst hpc19a
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  rw [← htr1, ← htr3] at hdm5
  -- is_zero_frozen (sp + 0x280) -> sw a0, 0x14(sp)
  refine ecdh_aluBlock_step (off := 0x19a) (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0x280))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x19c) (sz := 2) (rd := .ra) (delta := 0x6a8)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcIz : pcAt 0#32 (((0x19c : Nat) : Int) + (0x6a8 : Int64).toInt).toNat =
      pcAt 0x844#32 0 := by unfold pcAt; decide
  rw [hpcIz]
  refine eventually_trans _ _ _ _
    (ecdh_isZeroFrozen_spec (sp0 := ecdhSp0) (ptr := ecdhSp0 + 0x280#32)
      (oldRa := 0x190#32) (x := S 2)
      (R := Eq ((UInt32.ofBitVec (ecdhSp0 + 0xa0#32)).At ecdhSp0) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          20#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
          24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0x80#32) scanRes.1 ⋆
        fe8At (ecdhSp0 + 0xa0#32) qy' ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
        fe8At (ecdhSp0 + 0x120#32) s8' ⋆ tbl4At T ⋆
        fe8At (ecdhSp0 + 0x240#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S 1) ⋆ R)
      ecdhSp0_aligned (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp6'])
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp6']; rfl)
      (sep_of_ac (by ac_rfl) hdm5))
    fun st4 ⟨hpc4, ha0_4, hsp7, _, ⟨b2', hb2Val, _, hdm6⟩, hlk4⟩ => ?_
  have hpc19e : st4.ms.pc = pcAt 0#32 0x19e := by
    rw [hpc4, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  rcases st4 with ⟨⟨⟨rf5, dm6, cs5⟩, pc5⟩, _⟩; dsimp only at hpc19e ha0_4 hsp7 hdm6 hlk4
  subst hpc19e
  rw [RegFile.get_set_same _ (by decide)] at hdm6 hlk4
  have h19eEq : (0#32 + BitVec.ofNat 32 (0x19c + 2) : BitVec 32) = 0x19e#32 := by decide
  rw [h19eEq] at hdm6 hlk4
  refine reloc_sw_off (pcOff := 0x19e) (sz := 2) (off := 20) (rs2 := .a0) (rs1 := .sp)
    (old := BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))
    (R := Eq ((UInt32.ofBitVec (ecdhSp0 + 0xa0#32)).At ecdhSp0) ⋆
      Eq ((UInt32.ofBitVec 0x19e#32).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
        24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) (S 2) ⋆ fe8At (ecdhSp0 + 0x80#32) scanRes.1 ⋆
      fe8At (ecdhSp0 + 0xa0#32) qy' ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
      fe8At (ecdhSp0 + 0x120#32) s8' ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x280#32) b2' ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp7]; exact sep_of_ac (by ac_rfl) hdm6)
    (by rw [hsp7]; exact ecdhSp0_off_aligned 20 (by decide)) fun dm7 hdm7 => ?_
  rw [hsp7, ha0_4] at hdm7
  have hqyMod' : qy'.val % p256 =
      (if booth3Sign (booth3Raw kFe.val iter) = 0 then scanRes.2.val % p256
       else (p256 - scanRes.2.val % p256) % p256) := by
    have hs01 : booth3Sign (booth3Raw kFe.val iter) = 0 ∨ booth3Sign (booth3Raw kFe.val iter) = 1 :=
      by
      unfold booth3Sign; omega
    rcases hs01 with h | h <;> simp [h] at hqyMod ⊢ <;> exact hqyMod
  refine .done _ ⟨⟨rfl, hsp7, qy', s8', b2', hqyMod', hb2Val, by
    rw [slots9At_eq]; dsimp only [isMag0Mask, scanRes] at hdm7 ⊢
    exact sep_of_ac (by ac_rfl) hdm7⟩, ?_⟩
  rw [hlk4, hlk3, hlk2, hlk1, hsp1, hsp2, hsp4, hsp7]
  dsimp only [mainIterPrepTailLeak, recOps, m0Ops, bkOps, aluBlockLeak, blockByteSize]
  have hlen24 : ((S 0).toList ++ (S 1).toList ++ (S 2).toList).length = 24 := rfl
  rw [hlen24]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

/-- Leak cert for `mainIterWinExtractLeak iter ++ mainIterPrepTailLeak`. -/
theorem ecdhPureLeakOk_mainIterPrep (iter : Nat) :
    EcdhPureLeakOk (mainIterWinExtractLeak iter ++ mainIterPrepTailLeak) := by
  refine EcdhPureLeakOk.append ?_ ?_
  · unfold mainIterWinExtractLeak
    by_cases h0 : iter = 0
    · rw [ite_eq_left h0]
      exact ecdhPureLeakOk_of_noStore
        (by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append]
            decide +kernel)
        (fun _ _ h => by simp at h)
    · rw [ite_eq_right h0]
      dsimp only
      split
      · exact ecdhPureLeakOk_of_noStore
          (by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append, List.append_nil]
              decide +kernel)
          (fun _ _ h => by simp at h)
      · exact ecdhPureLeakOk_of_noStore
          (by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append]
              decide +kernel)
          (fun _ _ h => by simp at h)
  · unfold mainIterPrepTailLeak
    refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun a _ h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
              LeakEvent.store.injEq] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide))
        (ecdhPureLeakOk_ctScanTbl (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_cnegLazy (by decide) (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_copyWLoop (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_isZeroFrozen (by decide) (by decide)))
        (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun a _ h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
              LeakEvent.store.injEq] at h
            rcases h with ⟨rfl, _⟩; decide))

/-- **Main-Loop Iteration First Half (`0x010a..0x01a0`):**
3× `run_dbl_2y`, Booth window extract + recode, `ct_scan_tbl`, `cneg_lazy`, 24-word backup,
and `is_zero_frozen` on `R.Z`. -/
theorem mainIter_prep_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {iter : Nat} {r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    {P : AffPt} (hiter : iter ≤ 84) (hP : P.onCurve)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x10a) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hrep : Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩
      (affScalarMul (booth3Acc kFe.val (iter + 1)) P))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 (BitVec.ofNat 32 iter) w10 w14 w18 w1C ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := mainIterPrepPcsObs iter
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x1a0 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      let raw := booth3Raw kFe.val iter
      let sign := booth3Sign raw
      let mag := booth3Mag raw
      let isMag0Mask : BitVec 32 := if mag = 0 then 0xffffffff#32 else 0#32
      let scanRes : Fe8 × Fe8 :=
        if h : 1 ≤ mag ∧ mag ≤ 4 then T ⟨mag - 1, by omega⟩ else (fe8Zero, fe8Zero)
      ∃ (r0' r1' r2' : BitVec 32) (S' : Fin 9 → Fe8) (b2' : Fe8),
        Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
          (affScalarMul (8 * booth3Acc kFe.val (iter + 1)) P) ∧
        S' 3 = scanRes.1 ∧
        (S' 4).val % p256 =
          (if sign = 0 then scanRes.2.val % p256 else (p256 - scanRes.2.val % p256) % p256) ∧
        b2'.val = (S' 2).val % p256 ∧
        let isZMask : BitVec 32 := if (S' 2).val % p256 = 0 then 0xffffffff#32 else 0#32
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt (ecdhSp0 + 0xa0#32) 0x19e#32 savedT6 (BitVec.ofNat 32 iter)
            isMag0Mask isZMask (BitVec.ofNat 32 sign) w1C ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
          fe8At (ecdhSp0 + 0x240#32) (S' 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S' 1) ⋆
          fe8At (ecdhSp0 + 0x280#32) b2' ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R) := by
  dsimp only [mainIterPrepPcsObs]
  let RroDbl : Mem 32 → Prop :=
    fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
    fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
    hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  have hDbl3 := mainIter_dbl3_exec (r0 := r0) (r1 := r1) (r2 := r2)
    (w0 := w0) (w4 := w4) (w18 := w18) (acc := booth3Acc kFe.val (iter + 1)) hP
    (R := Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
      tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ RroDbl)
    hrel₀ hdom₀ him₀ hpc hsp hrep
    (by
      unfold ecdhHdrAt ecdhRodataAt at hmem
      dsimp only [RroDbl]
      exact sep_of_ac (by ac_rfl) hmem)
    hf0 hf1
  refine hDbl3.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0_1, r1_1, r2_1, w0_1, S1, hrep1, hdm1⟩ => ?_
  let Rprep : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 r0_1 r1_1 r2_1 ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R
  let raw := booth3Raw kFe.val iter
  let sign := booth3Sign raw
  let mag := booth3Mag raw
  let isMag0Mask : BitVec 32 := if mag = 0 then 0xffffffff#32 else 0#32
  let isZMask : BitVec 32 := if (S1 2).val % p256 = 0 then 0xffffffff#32 else 0#32
  let scanRes : Fe8 × Fe8 :=
    if h : 1 ≤ mag ∧ mag ≤ 4 then T ⟨mag - 1, by omega⟩ else (fe8Zero, fe8Zero)
  have hPrepRun := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x1a0 ∧ ms.data.regs.get .sp = ecdhSp0 ∧
      ∃ qy' s8' b2' : Fe8,
        qy'.val % p256 =
          (if sign = 0 then scanRes.2.val % p256 else (p256 - scanRes.2.val % p256) % p256) ∧
        b2'.val = (S1 2).val % p256 ∧
        let S' : Fin 9 → Fe8 := fun i =>
          match i.val with
          | 3 => scanRes.1 | 4 => qy' | 8 => s8' | _ => S1 i
        (ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec (ecdhSp0 + 0xa0#32)).At ecdhSp0) ⋆
          Eq ((UInt32.ofBitVec 0x19e#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 sign)).At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
          fe8At (ecdhSp0 + 0x240#32) (S1 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S1 1) ⋆
          fe8At (ecdhSp0 + 0x280#32) b2' ⋆ Rprep))
    hrel1 hdom1 him1
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x116#32) hrel1 hpc1]; decide))
    (by rcases ks1 with ⟨d1, pc1⟩; dsimp only at hpc1 hsp1 hdm1; subst hpc1
        refine eventually_trans _ _ _ _
          (mainIterWinExtract_pure hiter (kFe := kFe)
            (R := feMulFrameAt ecdhSp0 r0_1 r1_1 r2_1 ⋆ Eq ((UInt32.ofBitVec w0_1).At ecdhSp0) ⋆
              Eq ((UInt32.ofBitVec 0x110#32).At (ecdhSp0 + 4#32)) ⋆
              Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
              Eq ((UInt32.ofBitVec w10).At (ecdhSp0 + 16#32)) ⋆
              Eq ((UInt32.ofBitVec w14).At (ecdhSp0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec 1#32).At (ecdhSp0 + 24#32)) ⋆
              Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
              slots9At ecdhSp0 S1 ⋆ tbl4At T ⋆
              fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
              fe8At (ecdhSp0 + 0x280#32) b2 ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ RroDbl)
            hsp1 (sep_of_ac (by ac_rfl) hdm1))
          fun st1 ⟨hpc2, hsp2, ha3_2, hdm2, hlk2⟩ => ?_
        rcases st1 with ⟨⟨d2, pc2⟩, tr2⟩; dsimp only at hpc2 hsp2 ha3_2 hdm2 hlk2
        subst hpc2
        have htl := mainIterPrepTail_pure (iter := iter) (kFe := kFe) (w0 := w0_1) (w4 := 0x110#32)
          (w10 := w10) (w14 := w14) (w18 := 1#32) (S := S1) (T := T)
          (b0 := b0) (b1 := b1) (b2 := b2) (d := d2) (tr := tr2) (R := Rprep) hsp2 ha3_2 (by
            rw [hdm2]; dsimp only [Rprep, RroDbl] at hdm1 ⊢; unfold ecdhRodataAt
            exact sep_of_ac (by ac_rfl) hdm1)
        exact eventually_trans _ _ _ _ htl fun st ⟨hp, hl⟩ => .done _ ⟨hp, by
          rw [hl, hlk2]; simp only [List.nil_append]⟩)
    (ecdhPureLeakOk_mainIterPrep iter) (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hPrepRun.conseq fun ks2 sh2 ⟨⟨hpc2, hsp2, qy', s8', b2', hqy', hb2', hdm2⟩, hff2⟩ =>
    ⟨hpc2, hsp2, by rw [hff2, hf01], by rw [hff2, hf11], by rw [hff2, hf21], by rw [hff2, hf31],
      r0_1, r1_1, r2_1,
      (fun i => match i.val with | 3 => scanRes.1 | 4 => qy' | 8 => s8' | _ => S1 i), b2',
      hrep1, rfl, hqy', hb2', by
        unfold ecdhHdrAt; dsimp only [Rprep, isMag0Mask, isZMask, sign, mag, raw] at hdm2 ⊢
        exact sep_of_ac (by ac_rfl) hdm2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
