/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Tier0
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0BoxWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64CoreWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64AddMulWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64ArithWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Tier -1 / Tier 0 (`BRep/Proofs/Tier0Module.lean`)

Closes the remaining pure-GPR dual-arch function (`brep_fb64_implicit_disjoint_wp`, fn 17) and
bundles all `18` functions of `brepTier0Mod` (`BRep/Src/Tier0.lean`) into:
* `brep_fb64_implicit_disjoint_wp` (fn 17)
* `brepTier0SegCert : SegCert [] brepTier0_fns brepTier0Specs`
* `brepTier0Mod_ok : ModuleOk brepTier0Env brepTier0Mod` (`18` functions, `0` externs, `0` exits,
  acyclic, `<= std3`, `0 sorry`)
* `brepTier0Unit : QbeUnit` (ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.jnzGrindPrune true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Address, Memory, Surface-Proxy, & Ball Helpers -/

private theorem bv64_add_eq {a b c : BitVec 64} (h : b = c) : a + b = a + c :=
  congrArg (a + ·) h

private theorem bv64_add2_eq {a b c d : BitVec 64} (h : b + c = d) : a + b + c = a + d := by
  rw [BitVec.add_assoc, h]

private theorem bv64_add2_eq_symm {a b c d : BitVec 64} (h : b + c = d) : a + d = a + b + c :=
  (bv64_add2_eq h).symm

private theorem wp_load_of_loadVal {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (.var a) k) m :=
  ⟨v, h, hk⟩

private theorem wp_load_of_loadVal_eq {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (hab : a = b) (h : loadVal m t b = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (.var a) k) m :=
  ⟨v, hab ▸ h, hk⟩

private theorem fb64WordAt_to_slot {p : BitVec 64} {w : Fb64Word} {m : Mem 64}
    (h : Fb64WordAt p w m) : Fb64Slot p m :=
  ⟨w.mid_m, w.rad_m, w.exp, h⟩

private theorem fb64WordAt_reads {p : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : w.Wf) (h : (Fb64WordAt p w ⋆ R) m) : Fb64Reads m p w := by
  unfold Fb64WordAt at h
  have h1 : (cell64 p w.mid_m ⋆
      (cell (t := i32) (p + 8#64) w.rad_m ⋆ cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by
    fperm h
  have h2 : (cell (t := i32) (p + 8#64) w.rad_m ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) w.exp ⋆ R)) m := by
    fperm h
  have h3 : (cell (t := i32) (p + 12#64) w.exp ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R)) m := by
    fperm h
  exact ⟨loadVal_cell64 h1, loadVal_cell (by decide) h2, loadVal_cell (by decide) h3, hwf⟩

private theorem fb64Reads_congr {m : Mem 64} {a b : BitVec 64} {w : Fb64Word}
    (hab : a = b) (h : Fb64Reads m a w) : Fb64Reads m b w := hab ▸ h

private theorem reads_of_sep3_0 {p : BitVec 64} {w : Fb64Word} {B C D : Mem 64 → Prop} {m : Mem 64}
    (hwf : w.Wf) (h : (Fb64WordAt p w ⋆ (B ⋆ C ⋆ D)) m) : Fb64Reads m p w :=
  fb64WordAt_reads hwf h

private theorem reads_of_sep3_1 {p : BitVec 64} {w : Fb64Word} {A C D : Mem 64 → Prop} {m : Mem 64}
    (hwf : w.Wf) (h : (A ⋆ (Fb64WordAt p w ⋆ C ⋆ D)) m) : Fb64Reads m p w :=
  fb64WordAt_reads hwf (show (Fb64WordAt p w ⋆ (A ⋆ C ⋆ D)) m by fperm h)

private theorem reads_of_flat4_0 {p : BitVec 64} {w : Fb64Word} {B C D : Mem 64 → Prop} {m : Mem 64}
    (hwf : w.Wf) (h : (Fb64WordAt p w ⋆ B ⋆ C ⋆ D) m) : Fb64Reads m p w :=
  fb64WordAt_reads hwf (show (Fb64WordAt p w ⋆ (B ⋆ C ⋆ D)) m by fperm h)

private theorem slot_of_sep3_0 {p : BitVec 64} {w : Fb64Word} {B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64WordAt p w ⋆ (B ⋆ C ⋆ D)) m) : (Fb64Slot p ⋆ (B ⋆ C ⋆ D)) m :=
  sep_mono (fun _ hx => fb64WordAt_to_slot hx) h

private theorem slot_of_sep3_1 {p : BitVec 64} {w : Fb64Word} {A C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (Fb64WordAt p w ⋆ C ⋆ D)) m) : (Fb64Slot p ⋆ (A ⋆ C ⋆ D)) m :=
  sep_mono (fun _ hx => fb64WordAt_to_slot hx) (show (Fb64WordAt p w ⋆ (A ⋆ C ⋆ D)) m by fperm h)

private theorem slot_of_sep3_2 {p : BitVec 64} {w : Fb64Word} {A B D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ Fb64WordAt p w ⋆ D)) m) : (Fb64Slot p ⋆ (A ⋆ B ⋆ D)) m :=
  sep_mono (fun _ hx => fb64WordAt_to_slot hx) (show (Fb64WordAt p w ⋆ (A ⋆ B ⋆ D)) m by fperm h)

private theorem slot_of_flat4_0 {p : BitVec 64} {w : Fb64Word} {B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64WordAt p w ⋆ B ⋆ C ⋆ D) m) : (Fb64Slot p ⋆ (B ⋆ C ⋆ D)) m :=
  sep_mono (fun _ hx => fb64WordAt_to_slot hx) (show (Fb64WordAt p w ⋆ (B ⋆ C ⋆ D)) m by fperm h)

private theorem fb64_zero_word_eq_zero {w : Fb64Word} {c : CReal}
    (henc : w.Encloses c) (hm0 : w.mid_m = 0#64) (hr0 : w.rad_m = 0#32) :
    c = (0 : CReal) := by
  have hfin : w.rad_m ≠ fb64IndetRad := by rw [hr0]; decide
  have hb := henc.resolve_left hfin
  rw [hm0, hr0] at hb
  have hmI : (0#64 : BitVec 64).toInt = 0 := rfl
  have hrN : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [hmI, hrN] at hb
  have h0 : dyadicVal (0 - Int.ofNat 0) w.exp.toInt = 0 := by
    change dyadicVal 0 w.exp.toInt = 0; exact dyadicVal_zero _
  have h1 : dyadicVal (0 + Int.ofNat 0) w.exp.toInt = 0 := by
    change dyadicVal 0 w.exp.toInt = 0; exact dyadicVal_zero _
  rw [h0, h1] at hb
  exact CReal.le_antisymm hb.2 hb.1

private theorem fb64At_unpack {p : BitVec 64} {x : CReal} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64At p x ⋆ R) m) :
    ∃ w : Fb64Word, w.Wf ∧ w.Encloses x ∧ (Fb64WordAt p w ⋆ R) m := by
  obtain ⟨m1, ⟨w, hwf, henc, hw⟩, hEq⟩ := sep_extract_eq2 h
  exact ⟨w, hwf, henc, sep_eq_subst hw hEq⟩

private theorem fb64WordAt_to_at {p : BitVec 64} {w : Fb64Word} {x : CReal} {m : Mem 64}
    (hwf : w.Wf) (henc : w.Encloses x) (h : Fb64WordAt p w m) : Fb64At p x m :=
  ⟨w, hwf, henc, h⟩

private def SurfWordsAt (p kind flags : BitVec 64)
    (wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word) : Mem 64 → Prop :=
  cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
  Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
  Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
  Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
  Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
  Fb64WordAt (p + 208#64) wc9

private inductive SurfUnpacked (p : BitVec 64) (F : Pt3 → CReal)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop
  | mk (kind flags : BitVec 64)
      (cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : CReal)
      (hPlane : kind = 1#64 → ∀ pt, F pt = evalCenteredPlane cx cy cz c0 c1 c2 c3 pt)
      (hQuad : kind = 2#64 →
        ∀ pt, F pt = evalCenteredQuadric cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 pt)
      (wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word)
      (hwfCx : wcx.Wf) (hwfCy : wcy.Wf) (hwfCz : wcz.Wf)
      (hwfC0 : wc0.Wf) (hwfC1 : wc1.Wf) (hwfC2 : wc2.Wf) (hwfC3 : wc3.Wf) (hwfC4 : wc4.Wf)
      (hwfC5 : wc5.Wf) (hwfC6 : wc6.Wf) (hwfC7 : wc7.Wf) (hwfC8 : wc8.Wf) (hwfC9 : wc9.Wf)
      (hencCx : wcx.Encloses cx) (hencCy : wcy.Encloses cy) (hencCz : wcz.Encloses cz)
      (hencC0 : wc0.Encloses c0) (hencC1 : wc1.Encloses c1) (hencC2 : wc2.Encloses c2)
      (hencC3 : wc3.Encloses c3) (hencC4 : wc4.Encloses c4) (hencC5 : wc5.Encloses c5)
      (hencC6 : wc6.Encloses c6) (hencC7 : wc7.Encloses c7) (hencC8 : wc8.Encloses c8)
      (hencC9 : wc9.Encloses c9)
      (hMem :
        (SurfWordsAt p kind flags wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 ⋆ R) m) :
      SurfUnpacked p F R m

private structure BoxLoads (m : Mem 64) (p : BitVec 64) (b : IvBox3Keys) : Prop where
  wf : b.Wf
  xmin : loadVal m i64 p = some b.xmin_k
  xmax : loadVal m i64 (p + 8#64) = some b.xmax_k
  ymin : loadVal m i64 (p + 16#64) = some b.ymin_k
  ymax : loadVal m i64 (p + 24#64) = some b.ymax_k
  zmin : loadVal m i64 (p + 32#64) = some b.zmin_k
  zmax : loadVal m i64 (p + 40#64) = some b.zmax_k

private structure SurfReads (m : Mem 64) (p kind : BitVec 64)
    (wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word) : Prop where
  ldKind : loadVal m i64 p = some kind
  cx : Fb64Reads m (p + 16#64) wcx
  cy : Fb64Reads m (p + 32#64) wcy
  cz : Fb64Reads m (p + 48#64) wcz
  c0 : Fb64Reads m (p + 64#64) wc0
  c1 : Fb64Reads m (p + 80#64) wc1
  c2 : Fb64Reads m (p + 96#64) wc2
  c3 : Fb64Reads m (p + 112#64) wc3
  c4 : Fb64Reads m (p + 128#64) wc4
  c5 : Fb64Reads m (p + 144#64) wc5
  c6 : Fb64Reads m (p + 160#64) wc6
  c7 : Fb64Reads m (p + 176#64) wc7
  c8 : Fb64Reads m (p + 192#64) wc8
  c9 : Fb64Reads m (p + 208#64) wc9

private structure FixReads (m : Mem 64) (scrPtr surfPtr : BitVec 64)
    (wdx wdy wdz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word) : Prop where
  dx : Fb64Reads m scrPtr wdx
  dy : Fb64Reads m (scrPtr + 16#64) wdy
  dz : Fb64Reads m (scrPtr + 32#64) wdz
  c0 : Fb64Reads m (surfPtr + 64#64) wc0
  c1 : Fb64Reads m (surfPtr + 80#64) wc1
  c2 : Fb64Reads m (surfPtr + 96#64) wc2
  c3 : Fb64Reads m (surfPtr + 112#64) wc3
  c4 : Fb64Reads m (surfPtr + 128#64) wc4
  c5 : Fb64Reads m (surfPtr + 144#64) wc5
  c6 : Fb64Reads m (surfPtr + 160#64) wc6
  c7 : Fb64Reads m (surfPtr + 176#64) wc7
  c8 : Fb64Reads m (surfPtr + 192#64) wc8
  c9 : Fb64Reads m (surfPtr + 208#64) wc9

private theorem surfProxy_unpack {p : BitVec 64} {F : Pt3 → CReal} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (SurfProxyAt p F ⋆ R) m) : SurfUnpacked p F R m := by
  obtain ⟨mS, ⟨kind, flags, cx, cy, cz, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    hPlane, hQuad, hmS⟩, hEq⟩ := sep_extract_eq2 h
  have h0 : (Fb64At (p + 16#64) cx ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm hmS
  obtain ⟨wcx, hwfCx, hencCx, h0⟩ := fb64At_unpack h0
  have h1 : (Fb64At (p + 32#64) cy ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h0
  obtain ⟨wcy, hwfCy, hencCy, h1⟩ := fb64At_unpack h1
  have h2 : (Fb64At (p + 48#64) cz ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h1
  obtain ⟨wcz, hwfCz, hencCz, h2⟩ := fb64At_unpack h2
  have h3 : (Fb64At (p + 64#64) c0 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h2
  obtain ⟨wc0, hwfC0, hencC0, h3⟩ := fb64At_unpack h3
  have h4 : (Fb64At (p + 80#64) c1 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h3
  obtain ⟨wc1, hwfC1, hencC1, h4⟩ := fb64At_unpack h4
  have h5 : (Fb64At (p + 96#64) c2 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h4
  obtain ⟨wc2, hwfC2, hencC2, h5⟩ := fb64At_unpack h5
  have h6 : (Fb64At (p + 112#64) c3 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h5
  obtain ⟨wc3, hwfC3, hencC3, h6⟩ := fb64At_unpack h6
  have h7 : (Fb64At (p + 128#64) c4 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h6
  obtain ⟨wc4, hwfC4, hencC4, h7⟩ := fb64At_unpack h7
  have h8 : (Fb64At (p + 144#64) c5 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h7
  obtain ⟨wc5, hwfC5, hencC5, h8⟩ := fb64At_unpack h8
  have h9 : (Fb64At (p + 160#64) c6 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h8
  obtain ⟨wc6, hwfC6, hencC6, h9⟩ := fb64At_unpack h9
  have h10 : (Fb64At (p + 176#64) c7 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64At (p + 192#64) c8 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h9
  obtain ⟨wc7, hwfC7, hencC7, h10⟩ := fb64At_unpack h10
  have h11 : (Fb64At (p + 192#64) c8 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆
      Fb64At (p + 208#64) c9)) mS := by fperm h10
  obtain ⟨wc8, hwfC8, hencC8, h11⟩ := fb64At_unpack h11
  have h12 : (Fb64At (p + 208#64) c9 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆
      Fb64WordAt (p + 192#64) wc8)) mS := by
    fperm h11
  obtain ⟨wc9, hwfC9, hencC9, h12⟩ := fb64At_unpack h12
  have hWords :
      SurfWordsAt p kind flags wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 mS := by
    unfold SurfWordsAt; fperm h12
  exact .mk kind flags cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 hPlane hQuad
    wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9
    hwfCx hwfCy hwfCz hwfC0 hwfC1 hwfC2 hwfC3 hwfC4 hwfC5 hwfC6 hwfC7 hwfC8 hwfC9
    hencCx hencCy hencCz hencC0 hencC1 hencC2 hencC3 hencC4 hencC5 hencC6 hencC7 hencC8 hencC9
    (sep_eq_subst hWords hEq)

private theorem surfWordsAt_reads {p kind flags : BitVec 64}
    {wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word}
    (hwfCx : wcx.Wf) (hwfCy : wcy.Wf) (hwfCz : wcz.Wf)
    (hwfC0 : wc0.Wf) (hwfC1 : wc1.Wf) (hwfC2 : wc2.Wf) (hwfC3 : wc3.Wf) (hwfC4 : wc4.Wf)
    (hwfC5 : wc5.Wf) (hwfC6 : wc6.Wf) (hwfC7 : wc7.Wf) (hwfC8 : wc8.Wf) (hwfC9 : wc9.Wf)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (SurfWordsAt p kind flags wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 ⋆ R) m) :
    SurfReads m p kind wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 := by
  unfold SurfWordsAt at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact loadVal_cell64 (show (cell64 p kind ⋆ (cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfCx (show (Fb64WordAt (p + 16#64) wcx ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfCy (show (Fb64WordAt (p + 32#64) wcy ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfCz (show (Fb64WordAt (p + 48#64) wcz ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC0 (show (Fb64WordAt (p + 64#64) wc0 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC1 (show (Fb64WordAt (p + 80#64) wc1 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC2 (show (Fb64WordAt (p + 96#64) wc2 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC3 (show (Fb64WordAt (p + 112#64) wc3 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC4 (show (Fb64WordAt (p + 128#64) wc4 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC5 (show (Fb64WordAt (p + 144#64) wc5 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC6 (show (Fb64WordAt (p + 160#64) wc6 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC7 (show (Fb64WordAt (p + 176#64) wc7 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC8 (show (Fb64WordAt (p + 192#64) wc8 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆
      Fb64WordAt (p + 208#64) wc9 ⋆ R)) m by fperm h)
  · exact fb64WordAt_reads hwfC9 (show (Fb64WordAt (p + 208#64) wc9 ⋆
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 16#64) wcx ⋆ Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆
      Fb64WordAt (p + 192#64) wc8 ⋆ R)) m by fperm h)

private theorem surfWordsAt_to_proxy {p kind flags : BitVec 64} {F : Pt3 → CReal}
    {cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : CReal}
    {wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word}
    (hPlane : kind = 1#64 → ∀ pt, F pt = evalCenteredPlane cx cy cz c0 c1 c2 c3 pt)
    (hQuad : kind = 2#64 →
      ∀ pt, F pt = evalCenteredQuadric cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 pt)
    (hwfCx : wcx.Wf) (hwfCy : wcy.Wf) (hwfCz : wcz.Wf)
    (hwfC0 : wc0.Wf) (hwfC1 : wc1.Wf) (hwfC2 : wc2.Wf) (hwfC3 : wc3.Wf) (hwfC4 : wc4.Wf)
    (hwfC5 : wc5.Wf) (hwfC6 : wc6.Wf) (hwfC7 : wc7.Wf) (hwfC8 : wc8.Wf) (hwfC9 : wc9.Wf)
    (hencCx : wcx.Encloses cx) (hencCy : wcy.Encloses cy) (hencCz : wcz.Encloses cz)
    (hencC0 : wc0.Encloses c0) (hencC1 : wc1.Encloses c1) (hencC2 : wc2.Encloses c2)
    (hencC3 : wc3.Encloses c3) (hencC4 : wc4.Encloses c4) (hencC5 : wc5.Encloses c5)
    (hencC6 : wc6.Encloses c6) (hencC7 : wc7.Encloses c7) (hencC8 : wc8.Encloses c8)
    (hencC9 : wc9.Encloses c9)
    {m : Mem 64}
    (h : SurfWordsAt p kind flags wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 m) :
    SurfProxyAt p F m := by
  unfold SurfWordsAt at h
  have h0' : (Fb64WordAt (p + 16#64) wcx ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64WordAt (p + 32#64) wcy ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h
  have h0 := sep_mono (fun _ hx => fb64WordAt_to_at hwfCx hencCx hx) h0'
  have h1' : (Fb64WordAt (p + 32#64) wcy ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64WordAt (p + 48#64) wcz ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h0
  have h1 := sep_mono (fun _ hx => fb64WordAt_to_at hwfCy hencCy hx) h1'
  have h2' : (Fb64WordAt (p + 48#64) wcz ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆
      Fb64WordAt (p + 64#64) wc0 ⋆ Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h1
  have h2 := sep_mono (fun _ hx => fb64WordAt_to_at hwfCz hencCz hx) h2'
  have h3' : (Fb64WordAt (p + 64#64) wc0 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64WordAt (p + 80#64) wc1 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h2
  have h3 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC0 hencC0 hx) h3'
  have h4' : (Fb64WordAt (p + 80#64) wc1 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64WordAt (p + 96#64) wc2 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h3
  have h4 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC1 hencC1 hx) h4'
  have h5' : (Fb64WordAt (p + 96#64) wc2 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆
      Fb64WordAt (p + 112#64) wc3 ⋆ Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h4
  have h5 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC2 hencC2 hx) h5'
  have h6' : (Fb64WordAt (p + 112#64) wc3 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64WordAt (p + 128#64) wc4 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h5
  have h6 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC3 hencC3 hx) h6'
  have h7' : (Fb64WordAt (p + 128#64) wc4 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64WordAt (p + 144#64) wc5 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h6
  have h7 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC4 hencC4 hx) h7'
  have h8' : (Fb64WordAt (p + 144#64) wc5 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆
      Fb64WordAt (p + 160#64) wc6 ⋆ Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h7
  have h8 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC5 hencC5 hx) h8'
  have h9' : (Fb64WordAt (p + 160#64) wc6 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64WordAt (p + 176#64) wc7 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h8
  have h9 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC6 hencC6 hx) h9'
  have h10' : (Fb64WordAt (p + 176#64) wc7 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64WordAt (p + 192#64) wc8 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h9
  have h10 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC7 hencC7 hx) h10'
  have h11' : (Fb64WordAt (p + 192#64) wc8 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆
      Fb64WordAt (p + 208#64) wc9)) m := by fperm h10
  have h11 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC8 hencC8 hx) h11'
  have h12' : (Fb64WordAt (p + 208#64) wc9 ⋆ (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
      Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
      Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
      Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
      Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8)) m := by
    fperm h11
  have h12 := sep_mono (fun _ hx => fb64WordAt_to_at hwfC9 hencC9 hx) h12'
  exact ⟨kind, flags, cx, cy, cz, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hPlane, hQuad,
    by fperm h12⟩

private theorem ivBox3At_loads {p : BitVec 64} {b : IvBox3Keys} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (IvBox3At p b ⋆ R) m) : BoxLoads m p b := by
  obtain ⟨m1, ⟨hwf, harr⟩, hEq⟩ := sep_extract_eq2 h
  have ha : (array64 p [b.xmin_k, b.xmax_k, b.ymin_k, b.ymax_k, b.zmin_k, b.zmax_k] ⋆ R) m :=
    sep_eq_subst harr hEq
  have h0 : loadVal m i64 p = some b.xmin_k := by
    have := loadVal_array64 (i := 0) (by simp) ha; simpa using this
  have h1 : loadVal m i64 (p + 8#64) = some b.xmax_k := by
    have := loadVal_array64 (i := 1) (by simp) ha; simpa using this
  have h2 : loadVal m i64 (p + 16#64) = some b.ymin_k := by
    have := loadVal_array64 (i := 2) (by simp) ha; simpa using this
  have h3 : loadVal m i64 (p + 24#64) = some b.ymax_k := by
    have := loadVal_array64 (i := 3) (by simp) ha; simpa using this
  have h4 : loadVal m i64 (p + 32#64) = some b.zmin_k := by
    have := loadVal_array64 (i := 4) (by simp) ha; simpa using this
  have h5 : loadVal m i64 (p + 40#64) = some b.zmax_k := by
    have := loadVal_array64 (i := 5) (by simp) ha; simpa using this
  exact ⟨hwf, h0, h1, h2, h3, h4, h5⟩

private theorem fb64ArraySlot10_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64ArraySlot p 10 ⋆ R) m) :
    (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆ Fb64Slot (p + 32#64) ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R) m := by
  have h32 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 16#64 + 16#64 + 16#64 = p + 48#64 := by bv_omega
  have h64 : p + 16#64 + 16#64 + 16#64 + 16#64 = p + 64#64 := by bv_omega
  have h80 : p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = p + 80#64 := by bv_omega
  have h96 : p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = p + 96#64 := by bv_omega
  unfold Fb64ArraySlot at h
  unfold Fb64ArraySlot at h
  unfold Fb64ArraySlot at h
  unfold Fb64ArraySlot at h
  unfold Fb64ArraySlot at h
  unfold Fb64ArraySlot at h
  rw [h96, h80, h64, h48, h32] at h
  fperm h

private theorem fb64ArraySlot10_repack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆ Fb64Slot (p + 32#64) ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R) m) :
    (Fb64ArraySlot p 10 ⋆ R) m := by
  have h32 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have h48 : p + 16#64 + 16#64 + 16#64 = p + 48#64 := by bv_omega
  have h64 : p + 16#64 + 16#64 + 16#64 + 16#64 = p + 64#64 := by bv_omega
  have h80 : p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = p + 80#64 := by bv_omega
  have h96 : p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = p + 96#64 := by bv_omega
  change ((Fb64Slot p ⋆ (Fb64Slot (p + 16#64) ⋆ (Fb64Slot (p + 16#64 + 16#64) ⋆
    (Fb64Slot (p + 16#64 + 16#64 + 16#64) ⋆ (Fb64Slot (p + 16#64 + 16#64 + 16#64 + 16#64) ⋆
    (Fb64Slot (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) ⋆
      Fb64ArraySlot (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 4)))))) ⋆ R) m
  rw [h96, h80, h64, h48, h32]
  fperm h

private theorem fb64Words3_to_slot10 {p : BitVec 64} {w0 w1 w2 : Fb64Word}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Fb64WordAt p w0 ⋆ Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R) m) :
    (Fb64ArraySlot p 10 ⋆ R) m := by
  have h0' : (Fb64WordAt p w0 ⋆ (Fb64WordAt (p + 16#64) w1 ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R)) m := by fperm h
  have h0 := sep_mono (fun _ hx => fb64WordAt_to_slot hx) h0'
  have h1' : (Fb64WordAt (p + 16#64) w1 ⋆ (Fb64Slot p ⋆ Fb64WordAt (p + 32#64) w2 ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R)) m := by fperm h0
  have h1 := sep_mono (fun _ hx => fb64WordAt_to_slot hx) h1'
  have h2' : (Fb64WordAt (p + 32#64) w2 ⋆ (Fb64Slot p ⋆ Fb64Slot (p + 16#64) ⋆
      Fb64Slot (p + 48#64) ⋆ Fb64Slot (p + 64#64) ⋆ Fb64Slot (p + 80#64) ⋆
      Fb64ArraySlot (p + 96#64) 4 ⋆ R)) m := by fperm h1
  have h2 := sep_mono (fun _ hx => fb64WordAt_to_slot hx) h2'
  exact fb64ArraySlot10_repack (by fperm h2)

private def FixFrame (scrPtr : BitVec 64) (wdx wdy wdz : Fb64Word) (HStatic : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Fb64WordAt scrPtr wdx ⋆ Fb64WordAt (scrPtr + 16#64) wdy ⋆ Fb64WordAt (scrPtr + 32#64) wdz ⋆
  Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ HStatic

private theorem fixFrame_reads {scrPtr surfPtr kind : BitVec 64}
    {wdx wdy wdz wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 : Fb64Word}
    {HStatic R' : Mem 64 → Prop} {m' : Mem 64}
    (hwfDx : wdx.Wf) (hwfDy : wdy.Wf) (hwfDz : wdz.Wf)
    (hSurfReads : ∀ {R'' : Mem 64 → Prop} {m'' : Mem 64}, (HStatic ⋆ R'') m'' →
      SurfReads m'' surfPtr kind wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9)
    (hm' : (FixFrame scrPtr wdx wdy wdz HStatic ⋆ R') m') :
    FixReads m' scrPtr surfPtr wdx wdy wdz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 := by
  unfold FixFrame at hm'
  have hS := hSurfReads (show (HStatic ⋆ (Fb64WordAt scrPtr wdx ⋆
      Fb64WordAt (scrPtr + 16#64) wdy ⋆ Fb64WordAt (scrPtr + 32#64) wdz ⋆
      Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ R')) m' by fperm hm')
  refine ⟨?_, ?_, ?_, hS.c0, hS.c1, hS.c2, hS.c3, hS.c4, hS.c5, hS.c6, hS.c7, hS.c8, hS.c9⟩
  · exact fb64WordAt_reads hwfDx (show (Fb64WordAt scrPtr wdx ⋆
      (Fb64WordAt (scrPtr + 16#64) wdy ⋆ Fb64WordAt (scrPtr + 32#64) wdz ⋆
      Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ HStatic ⋆ R')) m' by fperm hm')
  · exact fb64WordAt_reads hwfDy (show (Fb64WordAt (scrPtr + 16#64) wdy ⋆
      (Fb64WordAt scrPtr wdx ⋆ Fb64WordAt (scrPtr + 32#64) wdz ⋆
      Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ HStatic ⋆ R')) m' by fperm hm')
  · exact fb64WordAt_reads hwfDz (show (Fb64WordAt (scrPtr + 32#64) wdz ⋆
      (Fb64WordAt scrPtr wdx ⋆ Fb64WordAt (scrPtr + 16#64) wdy ⋆
      Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ HStatic ⋆ R')) m' by fperm hm')

private theorem fixFrame_repack {scrPtr : BitVec 64} {wdx wdy wdz : Fb64Word}
    {HStatic : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆
      Fb64Slot (scrPtr + 80#64) ⋆ FixFrame scrPtr wdx wdy wdz HStatic) m') :
    (Fb64ArraySlot scrPtr 10 ⋆ HStatic) m' := by
  unfold FixFrame at hm'
  exact fb64Words3_to_slot10 (w0 := wdx) (w1 := wdy) (w2 := wdz) (by fperm hm')

private structure QuadAccPost (scrPtr : BitVec 64) (box : IvBox3Keys) (HFix : Mem 64 → Prop)
    (accFn : Pt3 → CReal) (wacc : Fb64Word) (m' : Mem 64) : Prop where
  hwf : wacc.Wf
  henc : ∀ p : Pt3, InBox3 p box.toBox3Rat → wacc.Encloses (accFn p)
  hmem : (Fb64WordAt (scrPtr + 48#64) wacc ⋆ Fb64Slot (scrPtr + 64#64) ⋆
      Fb64Slot (scrPtr + 80#64) ⋆ HFix) m'

/-! ### Concise Single-Step WP Combinators for `brep_fb64_implicit_disjoint_wp` -/

private theorem wp_call_from_key {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst dst' loK hiK scr4 scr4' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hFromKey : Γ.Has "brep_fb64_from_key_interval" brepFb64FromKeyIntervalSpec)
    (hlo : keyIsFinite loK = true) (hhi : keyIsFinite hiK = true) (hle : loK ≤ hiK)
    (hm : (Fb64Slot dst ⋆ Fb64ArraySlot scr4 4 ⋆ R) m)
    (hdst : dst' = dst) (hscr : scr4' = scr4)
    (hk : ∀ w m', w.Wf →
      (∀ x : CReal, CReal.ofRat (keyToRat loK) ≤ x → x ≤ CReal.ofRat (keyToRat hiK) →
        w.Encloses x) →
      (Fb64WordAt dst w ⋆ Fb64ArraySlot scr4 4 ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "brep_fb64_from_key_interval" (as := [i64, i64, i64, i64]) (bs := [])
      (.var dst', .var loK, .var hiK, .var scr4', ()) k) m := by
  subst hdst; subst hscr
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact hFromKey _ m _ X ⟨R, hlo, hhi, hle, hm, hk⟩

private theorem wp_call_fb64_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst dst' pa pb : BitVec 64} {wa wb : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hRa : Fb64Reads m pa wa) (hRb : Fb64Reads m pb wb)
    (hm : (Fb64Slot dst ⋆ R) m) (hdst : dst' = dst)
    (hk : ∀ w m', w.Wf →
      (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x - y)) →
      (Fb64WordAt dst w ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "brep_fb64_sub" (as := [i64, i64, i64]) (bs := [])
      (.var dst', .var pa, .var pb, ()) k) m := by
  subst hdst; apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact hSub _ m _ X ⟨wa, wb, R, hRa, hRb, hm, hk⟩

private theorem wp_call_fb64_mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst dst' pa pb : BitVec 64} {wa wb : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hRa : Fb64Reads m pa wa) (hRb : Fb64Reads m pb wb)
    (hm : (Fb64Slot dst ⋆ R) m) (hdst : dst' = dst)
    (hk : ∀ w m', w.Wf →
      (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x * y)) →
      (Fb64WordAt dst w ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "brep_fb64_mul" (as := [i64, i64, i64]) (bs := [])
      (.var dst', .var pa, .var pb, ()) k) m := by
  subst hdst; apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact hMul _ m _ X ⟨wa, wb, R, hRa, hRb, hm, hk⟩

private theorem wp_call_fb64_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst dst' pa pb : BitVec 64} {wa wb : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hRa : Fb64Reads m pa wa) (hRb : Fb64Reads m pb wb)
    (hm : (Fb64Slot dst ⋆ R) m) (hdst : dst' = dst)
    (hk : ∀ w m', w.Wf →
      (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) →
      (Fb64WordAt dst w ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "brep_fb64_add" (as := [i64, i64, i64]) (bs := [])
      (.var dst', .var pa, .var pb, ()) k) m := by
  subst hdst; apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact hAdd _ m _ X ⟨wa, wb, R, hRa, hRb, hm, hk⟩

private theorem wp_call_fb64_sqr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst dst' pa : BitVec 64} {wa : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hRa : Fb64Reads m pa wa) (hm : (Fb64Slot dst ⋆ R) m) (hdst : dst' = dst)
    (hk : ∀ w m', w.Wf →
      (∀ x : CReal, wa.Encloses x → w.Encloses (x * x)) →
      (Fb64WordAt dst w ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "brep_fb64_sqr" (as := [i64, i64]) (bs := [])
      (.var dst', .var pa, ()) k) m := by
  subst hdst; apply wp_call_of_spec; dsimp only [vals, Arg.val]
  exact hSqr _ m _ X ⟨wa, R, hRa, hm, hk⟩

private theorem wp_quad_opt_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {scrPtr surfPtr pArg : BitVec 64} {box : IvBox3Keys} {HFix : Mem 64 → Prop}
    {fPrev fArg : Pt3 → CReal} {c : CReal} {wq wc wArg : Fb64Word}
    {m : Mem 64} {Jq : Cont []} {k : BitVec 32}
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hJq : ∀ w' m', QuadAccPost scrPtr box HFix (fun p => fPrev p + c * fArg p) w' m' →
      Jq () m')
    (hwfQ : wq.Wf) (hencQ : ∀ p : Pt3, InBox3 p box.toBox3Rat → wq.Encloses (fPrev p))
    (hencC : wc.Encloses c) (hencArg : ∀ p : Pt3, InBox3 p box.toBox3Rat → wArg.Encloses (fArg p))
    (hRc : Fb64Reads m (surfPtr + 64#64 + BitVec.signExtend 64 k * 16#64) wc)
    (hRarg : Fb64Reads m pArg wArg)
    (hm : (Fb64Slot (scrPtr + 80#64) ⋆
      (Fb64WordAt (scrPtr + 48#64) wq ⋆ Fb64Slot (scrPtr + 64#64) ⋆ HFix)) m) :
    wp Γ Q X
      (.call "brep_fb64_mul" (as := [i64, i64, i64]) (bs := [])
        (.var (scrPtr + 80#64),
         .var (surfPtr + 64#64 + BitVec.signExtend 64 k * 16#64),
         .var pArg, ()) fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 3, ()) } fun p1 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p1.1, .imm 16, ()) }
          fun p2 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p2.1, ()) }
          fun p3 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 3, ()) } fun p4 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p4.1, .imm 16, ()) }
          fun p5 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p5.1, ()) }
          fun p6 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 5, ()) } fun p7 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p7.1, .imm 16, ()) }
          fun p8 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p8.1, ()) }
          fun p9 =>
        .call "brep_fb64_add" (as := [i64, i64, i64]) (bs := [])
          (.var p3.1, .var p6.1, .var p9.1, ()) fun _ => .jump Jq ()) m := by
  refine wp_call_fb64_mul hMul hRc hRarg hm rfl fun wt mb hwfT hencT hmb => ?_
  have hRd3 := reads_of_sep3_1 hwfQ hmb
  have hRd5 := reads_of_sep3_0 hwfT hmb
  have hmbs := slot_of_sep3_1 hmb
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_fb64_add hAdd (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
        (fb64Reads_congr (bv64_add_eq (by decide)) hRd5) hmbs (bv64_add_eq (by decide))
        fun wq' mc hwfQ' hencQ' hmc => ?_
      have hmcs := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt (scrPtr + 80#64) wt ⋆
          (Fb64WordAt (scrPtr + 48#64) wq' ⋆ Fb64Slot (scrPtr + 64#64) ⋆ HFix)) mc by fperm hmc)
    fsteps_nogrp
    tactic =>
      exact hJq wq' mc ⟨hwfQ', fun p hp =>
        hencQ' _ _ (hencQ p hp) (hencT _ _ hencC (hencArg p hp)), by fperm hmcs⟩

private theorem wp_quad_opt_bilin_tail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {scrPtr surfPtr : BitVec 64} {box : IvBox3Keys} {HFix : Mem 64 → Prop}
    {fPrev fArg : Pt3 → CReal} {c : CReal} {wq wc wxy : Fb64Word}
    {m : Mem 64} {Jq : Cont []} {k : BitVec 32}
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hJq : ∀ w' m', QuadAccPost scrPtr box HFix (fun p => fPrev p + c * fArg p) w' m' →
      Jq () m')
    (hwfQ : wq.Wf) (hwfXY : wxy.Wf)
    (hencQ : ∀ p : Pt3, InBox3 p box.toBox3Rat → wq.Encloses (fPrev p))
    (hencC : wc.Encloses c) (hencXY : ∀ p : Pt3, InBox3 p box.toBox3Rat → wxy.Encloses (fArg p))
    (hRc : Fb64Reads m (surfPtr + 64#64 + BitVec.signExtend 64 k * 16#64) wc)
    (hm : (Fb64WordAt (scrPtr + 64#64) wxy ⋆
      (Fb64WordAt (scrPtr + 48#64) wq ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)) m) :
    wp Γ Q X
      (.call "brep_fb64_mul" (as := [i64, i64, i64]) (bs := [])
        (.var (scrPtr + 80#64),
         .var (surfPtr + 64#64 + BitVec.signExtend 64 k * 16#64),
         .var (scrPtr + 64#64), ()) fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 3, ()) } fun p1 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p1.1, .imm 16, ()) }
          fun p2 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p2.1, ()) }
          fun p3 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 3, ()) } fun p4 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p4.1, .imm 16, ()) }
          fun p5 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p5.1, ()) }
          fun p6 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 5, ()) } fun p7 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p7.1, .imm 16, ()) }
          fun p8 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var scrPtr, .var p8.1, ()) }
          fun p9 =>
        .call "brep_fb64_add" (as := [i64, i64, i64]) (bs := [])
          (.var p3.1, .var p6.1, .var p9.1, ()) fun _ => .jump Jq ()) m := by
  have hRd4 := reads_of_sep3_0 hwfXY hm
  refine wp_call_fb64_mul hMul hRc hRd4 (by fperm hm) rfl fun wt mb hwfT hencT hmb => ?_
  have hRd3 := fb64WordAt_reads hwfQ
    (show (Fb64WordAt (scrPtr + 48#64) wq ⋆
      (Fb64WordAt (scrPtr + 80#64) wt ⋆ Fb64WordAt (scrPtr + 64#64) wxy ⋆ HFix)) mb by fperm hmb)
  have hRd5 := fb64WordAt_reads hwfT
    (show (Fb64WordAt (scrPtr + 80#64) wt ⋆
      (Fb64WordAt (scrPtr + 64#64) wxy ⋆ Fb64WordAt (scrPtr + 48#64) wq ⋆ HFix)) mb by fperm hmb)
  have hmbs := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
    (show (Fb64WordAt (scrPtr + 48#64) wq ⋆
      (Fb64WordAt (scrPtr + 80#64) wt ⋆ Fb64WordAt (scrPtr + 64#64) wxy ⋆ HFix)) mb by fperm hmb)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_fb64_add hAdd (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
        (fb64Reads_congr (bv64_add_eq (by decide)) hRd5) hmbs (bv64_add_eq (by decide))
        fun wq' mc hwfQ' hencQ' hmc => ?_
      have hmcs0 := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt (scrPtr + 64#64) wxy ⋆
          (Fb64WordAt (scrPtr + 48#64) wq' ⋆ Fb64WordAt (scrPtr + 80#64) wt ⋆ HFix)) mc by
            fperm hmc)
      have hmcs1 := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt (scrPtr + 80#64) wt ⋆
          (Fb64WordAt (scrPtr + 48#64) wq' ⋆ Fb64Slot (scrPtr + 64#64) ⋆ HFix)) mc by
            fperm hmcs0)
    fsteps_nogrp
    tactic =>
      exact hJq wq' mc ⟨hwfQ', fun p hp =>
        hencQ' _ _ (hencQ p hp) (hencT _ _ hencC (hencXY p hp)), by fperm hmcs1⟩

private theorem wp_quad_opt_guard {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {scrPtr surfPtr : BitVec 64} {box : IvBox3Keys} {HFix : Mem 64 → Prop}
    {fPrev fArg : Pt3 → CReal} {c : CReal} {wq wc : Fb64Word}
    {m : Mem 64} {Jq Jth : Cont []} {k : BitVec 32} {off : BitVec 64}
    (hoff : 64#64 + BitVec.signExtend 64 k * 16#64 = off)
    (hJth : True → Jth () m)
    (hJq : ∀ w' m', QuadAccPost scrPtr box HFix (fun p => fPrev p + c * fArg p) w' m' →
      Jq () m')
    (hwfQ : wq.Wf) (hencQ : ∀ p : Pt3, InBox3 p box.toBox3Rat → wq.Encloses (fPrev p))
    (hencC : wc.Encloses c)
    (hRc : Fb64Reads m (surfPtr + off) wc)
    (hm : (Fb64WordAt (scrPtr + 48#64) wq ⋆ Fb64Slot (scrPtr + 64#64) ⋆
      Fb64Slot (scrPtr + 80#64) ⋆ HFix) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var surfPtr, .imm 64, ()) }
        fun p1 =>
      .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm k.toNat, ()) } fun p2 =>
      .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p2.1, .imm 16, ()) }
        fun p3 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var p1.1, .var p3.1, ()) }
        fun p4 =>
      .load i64 (.var p4.1) fun ldM =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (.var ldM, .imm 0, ()) } fun p5 =>
      .jnz (.var p5.1) (.jump Jth ())
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var surfPtr, .imm 64, ()) }
          fun p6 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm k.toNat, ()) } fun p7 =>
        .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var p7.1, .imm 16, ()) }
          fun p8 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var p6.1, .var p8.1, ()) }
          fun p9 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (.var p9.1, .imm 8, ()) }
          fun p10 =>
        .load i32 (.var p10.1) fun ldR =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (.var ldR, .imm 0, ()) } fun p11 =>
        .jnz (.var p11.1) (.jump Jth ()) (.jump Jq ()))) m := by
  obtain ⟨hldM, hldR, _, _⟩ := hRc
  have hkEq : BitVec.ofNat 32 k.toNat = k := by
    rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq k
  have hOff' : (64 : BitVec 64) + BitVec.signExtend 64 (BitVec.ofNat 32 k.toNat) * 16 = off := by
    rw [hkEq]; exact hoff
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal_eq (bv64_add2_eq hOff') hldM ?_
    fsteps_nogrp
    · tactic => exact trivial
    ftactic => have hm0 : wc.mid_m = 0#64 := hc
    fsteps_nogrp
    ftactic =>
      refine wp_load_of_loadVal_eq (congrArg (· + 8#64) (bv64_add2_eq hOff')) hldR ?_
    fsteps_nogrp
    · tactic => exact trivial
    tactic =>
      have hr0 : wc.rad_m = 0#32 := hc
      have hc0 : c = (0 : CReal) := fb64_zero_word_eq_zero hencC hm0 hr0
      exact hJq wq m ⟨hwfQ, fun p hp => by
        have hEq : fPrev p + c * fArg p = fPrev p := by rw [hc0]; grind
        rw [hEq]; exact hencQ p hp, hm⟩

private theorem wp_call_sgn_disjoint {Γ : Env} {Q : Post [i64]} {X : XPost}
    {scrPtr : BitVec 64} {F : Pt3 → CReal} {box : IvBox3Keys} {wfin : Fb64Word}
    {HFinal : Mem 64 → Prop} {m : Mem 64}
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hRd : Fb64Reads m (scrPtr + 48#64) wfin)
    (henc : ∀ pt : Pt3, InBox3 pt box.toBox3Rat → wfin.Encloses (F pt))
    (hmFinal : HFinal m)
    (hQ : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ pt : Pt3, InBox3 pt box.toBox3Rat → F pt ≠ (0 : CReal)) →
      HFinal m' → Q (rc, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun r => .ret (.var r.1, ())) Blocks.nil)
        fun Js =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 3, ()) } fun p1 =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (.var p1.1, .imm 16, ()) } fun p2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var scrPtr, .var p2.1, ()) } fun p3 =>
          .call "brep_fb64_sgn" (as := [i64]) (bs := [i64]) (.var p3.1, ()) fun r =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (.imm 0, ()) } fun p4 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (.var r.1, .var p4.1, ()) } fun p5 =>
          .jnz (.var p5.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) m := by
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSgn _ m _ X ⟨wfin, fun _ => True,
        fb64Reads_congr (bv64_add_eq (by decide)) hRd, trivial,
        fun sgn hsgnCases hsgnPos hsgnNeg => ?_⟩
      sym =>
        fsteps
        · tactic => exact Or.inr rfl
        · tactic =>
            intro _ pt hp
            have hencF := henc pt hp
            rcases hsgnCases with h0 | h1 | hm1
            · exact False.elim (hc h0)
            · exact (hsgnPos h1 (F pt) hencF).2.symm
            · exact (hsgnNeg hm1 (F pt) hencF).2
        · tactic => exact Or.inl rfl
        · tactic => intro h; cases h

/-! ## 2. `brep_fb64_implicit_disjoint_wp` (fn 17) -/

set_option maxHeartbeats 800000 in
public theorem brep_fb64_implicit_disjoint_wp (Γ : Env)
    (hFromKey : Γ.Has "brep_fb64_from_key_interval" brepFb64FromKeyIntervalSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, brepFb64ImplicitDisjointSpec xs m Q X →
      Func.wp Γ brep_fb64_implicit_disjoint.body xs m Q X := by
  dsimp [brep_fb64_implicit_disjoint]
  rintro ⟨surfPtr, boxPtr, scrPtr, ⟨⟩⟩ m Q X ⟨F, box, R, hmInit, hQ⟩
  have hSurfU := surfProxy_unpack
    (show (SurfProxyAt surfPtr F ⋆
      (IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R)) m by fperm hmInit)
  obtain ⟨kind, flags, cx, cy, cz, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hPlane, hQuad,
    wcx, wcy, wcz, wc0, wc1, wc2, wc3, wc4, wc5, wc6, wc7, wc8, wc9,
    hwfCx, hwfCy, hwfCz, hwfC0, hwfC1, hwfC2, hwfC3, hwfC4, hwfC5, hwfC6, hwfC7, hwfC8, hwfC9,
    hencCx, hencCy, hencCz, hencC0, hencC1, hencC2, hencC3, hencC4, hencC5, hencC6, hencC7, hencC8,
    hencC9, hmSurf⟩ := hSurfU
  let HSurf : Mem 64 → Prop :=
    SurfWordsAt surfPtr kind flags wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9
  let HStatic : Mem 64 → Prop := HSurf ⋆ IvBox3At boxPtr box ⋆ R
  have hSurfToProxy : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (HSurf ⋆ R') m' → (SurfProxyAt surfPtr F ⋆ R') m' := fun hm' =>
    sep_mono (fun _ hx => surfWordsAt_to_proxy hPlane hQuad
      hwfCx hwfCy hwfCz hwfC0 hwfC1 hwfC2 hwfC3 hwfC4 hwfC5 hwfC6 hwfC7 hwfC8 hwfC9
      hencCx hencCy hencCz hencC0 hencC1 hencC2 hencC3 hencC4 hencC5 hencC6 hencC7 hencC8 hencC9
      hx) hm'
  have hStaticFinish : ∀ {m' : Mem 64},
      (Fb64ArraySlot scrPtr 10 ⋆ HStatic) m' →
      (SurfProxyAt surfPtr F ⋆ IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m' := by
    intro m' hm'
    have h1 : (HSurf ⋆ (IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R)) m' := by
      dsimp only [HStatic] at hm'; fperm hm'
    have h2 := hSurfToProxy h1; fperm h2
  have hBoxLoads : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (HStatic ⋆ R') m' → BoxLoads m' boxPtr box := by
    intro R' m' hm'
    exact ivBox3At_loads (show (IvBox3At boxPtr box ⋆ (HSurf ⋆ R ⋆ R')) m' by
      dsimp only [HStatic] at hm'; fperm hm')
  have hSurfReads : ∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (HStatic ⋆ R') m' →
      SurfReads m' surfPtr kind wcx wcy wcz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 := by
    intro R' m' hm'
    exact surfWordsAt_reads hwfCx hwfCy hwfCz
      hwfC0 hwfC1 hwfC2 hwfC3 hwfC4 hwfC5 hwfC6 hwfC7 hwfC8 hwfC9
      (show (HSurf ⋆ (IvBox3At boxPtr box ⋆ R ⋆ R')) m' by dsimp only [HStatic] at hm'; fperm hm')
  have hmSt : (HStatic ⋆ Fb64ArraySlot scrPtr 10) m := by dsimp only [HStatic, HSurf]; fperm hmSurf
  have hldKind : loadVal m i64 surfPtr = some kind := (hSurfReads hmSt).ldKind
  have hB0 : BoxLoads m boxPtr box := hBoxLoads hmSt
  obtain ⟨hbx0F, hbx1F, hby0F, hby1F, hbz0F, hbz1F, hbxLe, hbyLe, hbzLe⟩ := hB0.wf
  have hmScr0 : (Fb64Slot scrPtr ⋆ Fb64Slot (scrPtr + 16#64) ⋆ Fb64Slot (scrPtr + 32#64) ⋆
      Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆
      Fb64ArraySlot (scrPtr + 96#64) 4 ⋆ HStatic) m :=
    fb64ArraySlot10_unpack (by fperm hmSt)
  unfold Func.wp brep_fb64_implicit_disjoint_body
  sym =>
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hldKind ?_
    fsteps_nogrp
    · tactic => exact Or.inl rfl
    · tactic => intro h; cases h
    · tactic => exact hmInit
    -- Shift box axes: `scr[0..2] = (bx - cx, by - cy, bz - cz)`
    ftactic => refine wp_load_of_loadVal hB0.xmin ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hB0.xmax ?_
    fsteps_nogrp
    ftactic =>
      refine wp_call_from_key hFromKey hbx0F hbx1F hbxLe
        (dst := scrPtr) (scr4 := scrPtr + 96#64)
        (R := Fb64Slot (scrPtr + 16#64) ⋆ Fb64Slot (scrPtr + 32#64) ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆
          HStatic)
        (by fperm hmScr0) rfl (bv64_add_eq (by decide)) fun wx0 m1 hwfx0 hencx0 hm1 => ?_
      have hSr1 := hSurfReads (show (HStatic ⋆ _) m1 by fperm hm1)
      have hRdX0 := fb64WordAt_reads hwfx0 (show (Fb64WordAt scrPtr wx0 ⋆ _) m1 by fperm hm1)
      have hm1s := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt scrPtr wx0 ⋆ _) m1 by fperm hm1)
    fsteps_nogrp
    ftactic =>
      refine wp_call_fb64_sub hSub hRdX0 hSr1.cx hm1s rfl
        fun wdx m2 hwfDx hencDxSub hm2 => ?_
      have hencDx : ∀ p : Pt3, InBox3 p box.toBox3Rat → wdx.Encloses (p.1 - cx) := fun p hp =>
        hencDxSub p.1 cx (hencx0 p.1 hp.1 hp.2.1) hencCx
      have hB2 := hBoxLoads (show (HStatic ⋆ _) m2 by fperm hm2)
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hB2.ymin ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hB2.ymax ?_
    fsteps_nogrp
    ftactic =>
      refine wp_call_from_key hFromKey hby0F hby1F hbyLe
        (dst := scrPtr + 16#64) (scr4 := scrPtr + 96#64)
        (R := Fb64WordAt scrPtr wdx ⋆ Fb64Slot (scrPtr + 32#64) ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆
          HStatic)
        (by fperm hm2) (bv64_add_eq (by decide)) (bv64_add_eq (by decide))
        fun wy0 m3 hwfy0 hency0 hm3 => ?_
      have hSr3 := hSurfReads (show (HStatic ⋆ _) m3 by fperm hm3)
      have hRdY0 := fb64WordAt_reads hwfy0
        (show (Fb64WordAt (scrPtr + 16#64) wy0 ⋆ _) m3 by fperm hm3)
      have hm3s := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt (scrPtr + 16#64) wy0 ⋆ _) m3 by fperm hm3)
    fsteps_nogrp
    ftactic =>
      refine wp_call_fb64_sub hSub
        (fb64Reads_congr (bv64_add_eq (by decide)) hRdY0)
        (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hSr3.cy) hm3s (bv64_add_eq (by decide))
        fun wdy m4 hwfDy hencDySub hm4 => ?_
      have hencDy : ∀ p : Pt3, InBox3 p box.toBox3Rat → wdy.Encloses (p.2.1 - cy) := fun p hp =>
        hencDySub p.2.1 cy (hency0 p.2.1 hp.2.2.1 hp.2.2.2.1) hencCy
      have hB4 := hBoxLoads (show (HStatic ⋆ _) m4 by fperm hm4)
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hB4.zmin ?_
    fsteps_nogrp
    ftactic => refine wp_load_of_loadVal hB4.zmax ?_
    fsteps_nogrp
    ftactic =>
      refine wp_call_from_key hFromKey hbz0F hbz1F hbzLe
        (dst := scrPtr + 32#64) (scr4 := scrPtr + 96#64)
        (R := Fb64WordAt scrPtr wdx ⋆ Fb64WordAt (scrPtr + 16#64) wdy ⋆
          Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆
          HStatic)
        (by fperm hm4) (bv64_add_eq (by decide)) (bv64_add_eq (by decide))
        fun wz0 m5 hwfz0 hencz0 hm5 => ?_
      have hSr5 := hSurfReads (show (HStatic ⋆ _) m5 by fperm hm5)
      have hRdZ0 := fb64WordAt_reads hwfz0
        (show (Fb64WordAt (scrPtr + 32#64) wz0 ⋆ _) m5 by fperm hm5)
      have hm5s := sep_mono (fun _ hx => fb64WordAt_to_slot hx)
        (show (Fb64WordAt (scrPtr + 32#64) wz0 ⋆ _) m5 by fperm hm5)
    fsteps_nogrp
    ftactic =>
      refine wp_call_fb64_sub hSub
        (fb64Reads_congr (bv64_add_eq (by decide)) hRdZ0)
        (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hSr5.cz) hm5s (bv64_add_eq (by decide))
        fun wdz m6 hwfDz hencDzSub hm6 => ?_
      have hencDz : ∀ p : Pt3, InBox3 p box.toBox3Rat → wdz.Encloses (p.2.2 - cz) := fun p hp =>
        hencDzSub p.2.2 cz (hencz0 p.2.2 hp.2.2.2.2.1 hp.2.2.2.2.2) hencCz
      let HFix : Mem 64 → Prop := FixFrame scrPtr wdx wdy wdz HStatic
      have hm6Fix : (Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆
          Fb64Slot (scrPtr + 80#64) ⋆ HFix) m6 := by dsimp only [HFix, FixFrame]; fperm hm6
      have hFixReads : ∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (HFix ⋆ R') m' →
          FixReads m' scrPtr surfPtr wdx wdy wdz wc0 wc1 wc2 wc3 wc4 wc5 wc6 wc7 wc8 wc9 :=
        fun hm' => fixFrame_reads hwfDx hwfDy hwfDz hSurfReads hm'
      have hRepackFix : ∀ {m' : Mem 64},
          (Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 64#64) ⋆
            Fb64Slot (scrPtr + 80#64) ⋆ HFix) m' →
          (SurfProxyAt surfPtr F ⋆ IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m' :=
        fun hm' => hStaticFinish (fixFrame_repack hm')
    fsteps_nogrp
    · -- Branch `kind == 1` (`BREP_PROXY_PLANE`)
      ftactic =>
        have hKind1 : kind = 1#64 := hc
        have hR6 := hFixReads (show (HFix ⋆ _) m6 by fperm hm6Fix)
        refine wp_call_fb64_mul hMul hR6.c0 hR6.dx (dst := scrPtr + 48#64)
          (R := Fb64Slot (scrPtr + 64#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
          (by fperm hm6Fix) (bv64_add_eq (by decide)) fun wt0 m7 hwfT0 hencT0 hm7 => ?_
        have hR7 := hFixReads (show (HFix ⋆ _) m7 by fperm hm7)
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_mul hMul
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR7.c1)
          (fb64Reads_congr (bv64_add_eq (by decide)) hR7.dy) (dst := scrPtr + 64#64)
          (R := Fb64WordAt (scrPtr + 48#64) wt0 ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
          (by fperm hm7) (bv64_add_eq (by decide)) fun wt1 m8 hwfT1 hencT1 hm8 => ?_
        have hRd3 := reads_of_sep3_1 hwfT0 hm8
        have hRd4 := reads_of_sep3_0 hwfT1 hm8
        have hm8s := slot_of_sep3_1 hm8
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd4) hm8s (bv64_add_eq (by decide))
          fun ws1 m9 hwfS1 hencS1 hm9 => ?_
        have hR9 := hFixReads (show (HFix ⋆ _) m9 by fperm hm9)
        have hm9s := slot_of_sep3_1 hm9
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_mul hMul
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR9.c2)
          (fb64Reads_congr (bv64_add_eq (by decide)) hR9.dz) hm9s (bv64_add_eq (by decide))
          fun wt2 m10 hwfT2 hencT2 hm10 => ?_
        have hRd3 := reads_of_sep3_1 hwfS1 hm10
        have hRd4 := reads_of_sep3_0 hwfT2 hm10
        have hm10s := slot_of_sep3_1 hm10
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd4) hm10s (bv64_add_eq (by decide))
          fun ws2 m11 hwfS2 hencS2 hm11 => ?_
        have hR11 := hFixReads (show (HFix ⋆ _) m11 by fperm hm11)
        have hRd3 := reads_of_sep3_0 hwfS2 hm11
        have hm11s := slot_of_sep3_0 hm11
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR11.c3) hm11s (bv64_add_eq (by decide))
          fun wfin m12 hwfFin hencFin hm12 => ?_
        have hRdFin := reads_of_sep3_0 hwfFin hm12
        have hm12Final := hRepackFix (by fperm (slot_of_sep3_1 (slot_of_sep3_0 hm12)))
      tactic =>
        exact wp_call_sgn_disjoint hSgn hRdFin
          (fun p hp => by
            rw [hPlane hKind1 p]; unfold evalCenteredPlane
            exact hencFin _ _ (hencS2 _ _ (hencS1 _ _ (hencT0 _ _ hencC0 (hencDx p hp))
              (hencT1 _ _ hencC1 (hencDy p hp))) (hencT2 _ _ hencC2 (hencDz p hp))) hencC3)
          hm12Final hQ
    · -- Branch `kind == 2` (`BREP_PROXY_QUADRIC`)
      ftactic =>
        have hKind2 : kind = 2#64 := hc
        have hR6 := hFixReads (show (HFix ⋆ _) m6 by fperm hm6Fix)
        refine wp_call_fb64_sqr hSqr hR6.dx (dst := scrPtr + 64#64)
          (R := Fb64Slot (scrPtr + 48#64) ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
          (by fperm hm6Fix) (bv64_add_eq (by decide)) fun wdx2 m7 hwfDx2 hencDx2 hm7 => ?_
        have hR7 := hFixReads (show (HFix ⋆ _) m7 by fperm hm7)
        have hRdDx2 := reads_of_sep3_0 hwfDx2 hm7
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_mul hMul hR7.c0
          (fb64Reads_congr (bv64_add_eq (by decide)) hRdDx2) (dst := scrPtr + 48#64)
          (R := Fb64WordAt (scrPtr + 64#64) wdx2 ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
          (by fperm hm7) (bv64_add_eq (by decide)) fun wa0 m8 hwfA0 hencA0 hm8 => ?_
        have hR8 := hFixReads (show (HFix ⋆ _) m8 by fperm hm8)
        have hm8s := slot_of_sep3_1 hm8
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_sqr hSqr
          (fb64Reads_congr (bv64_add_eq (by decide)) hR8.dy) hm8s (bv64_add_eq (by decide))
          fun wdy2 m9 hwfDy2 hencDy2 hm9 => ?_
        have hR9 := hFixReads (show (HFix ⋆ _) m9 by fperm hm9)
        have hRdDy2 := reads_of_sep3_0 hwfDy2 hm9
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_mul hMul
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR9.c1)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRdDy2) (dst := scrPtr + 80#64)
          (R := Fb64WordAt (scrPtr + 48#64) wa0 ⋆ Fb64WordAt (scrPtr + 64#64) wdy2 ⋆ HFix)
          (by fperm hm9) (bv64_add_eq (by decide)) fun wt1 m10 hwfT1 hencT1 hm10 => ?_
        have hRd3 := reads_of_sep3_1 hwfA0 hm10
        have hRd5 := reads_of_sep3_0 hwfT1 hm10
        have hm10s := slot_of_sep3_1 hm10
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd5) hm10s (bv64_add_eq (by decide))
          fun wa1 m11 hwfA1 hencA1 hm11 => ?_
        have hR11 := hFixReads (show (HFix ⋆ _) m11 by fperm hm11)
        have hm11s := slot_of_sep3_2 hm11
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_sqr hSqr
          (fb64Reads_congr (bv64_add_eq (by decide)) hR11.dz) hm11s (bv64_add_eq (by decide))
          fun wdz2 m12 hwfDz2 hencDz2 hm12 => ?_
        have hR12 := hFixReads (show (HFix ⋆ _) m12 by fperm hm12)
        have hRdDz2 := reads_of_sep3_0 hwfDz2 hm12
        have hm12s := slot_of_sep3_2 hm12
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_mul hMul
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR12.c2)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRdDz2) hm12s (bv64_add_eq (by decide))
          fun wt2 m13 hwfT2 hencT2 hm13 => ?_
        have hRd3 := fb64WordAt_reads hwfA1
          (show (Fb64WordAt (scrPtr + 48#64) wa1 ⋆ _) m13 by fperm hm13)
        have hRd5 := reads_of_sep3_0 hwfT2 hm13
        have hm13s := slot_of_sep3_2 hm13
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd5) hm13s (bv64_add_eq (by decide))
          fun wq2 m14 hwfQ2 hencQ2Add hm14 => ?_
        have hm14Base : (Fb64WordAt (scrPtr + 48#64) wq2 ⋆ Fb64Slot (scrPtr + 64#64) ⋆
            Fb64Slot (scrPtr + 80#64) ⋆ HFix) m14 := by
          fperm (slot_of_sep3_2 (slot_of_sep3_1 hm14))
        let f2 : Pt3 → CReal := fun p =>
          c0 * ((p.1 - cx) * (p.1 - cx)) + c1 * ((p.2.1 - cy) * (p.2.1 - cy)) +
          c2 * ((p.2.2 - cz) * (p.2.2 - cz))
        let f3 : Pt3 → CReal := fun p => f2 p + c3 * ((p.1 - cx) * (p.2.1 - cy))
        let f4 : Pt3 → CReal := fun p => f3 p + c4 * ((p.1 - cx) * (p.2.2 - cz))
        let f5 : Pt3 → CReal := fun p => f4 p + c5 * ((p.2.1 - cy) * (p.2.2 - cz))
        let f6 : Pt3 → CReal := fun p => f5 p + c6 * (p.1 - cx)
        let f7 : Pt3 → CReal := fun p => f6 p + c7 * (p.2.1 - cy)
        let f8 : Pt3 → CReal := fun p => f7 p + c8 * (p.2.2 - cz)
        have hencQ2 : ∀ p : Pt3, InBox3 p box.toBox3Rat → wq2.Encloses (f2 p) := fun p hp =>
          hencQ2Add _ _ (hencA1 _ _ (hencA0 _ _ hencC0 (hencDx2 _ (hencDx p hp)))
            (hencT1 _ _ hencC1 (hencDy2 _ (hencDy p hp))))
            (hencT2 _ _ hencC2 (hencDz2 _ (hencDz p hp)))
        -- Term 3: optional `+ c3 * dx * dy`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f3) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq3 hJq3
          have hR14 := hFixReads (show (HFix ⋆ _) m14 by fperm hm14Base)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_fb64_mul hMul hR14.dx
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR14.dy) (dst := scrPtr + 64#64)
                  (R := Fb64WordAt (scrPtr + 48#64) wq2 ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
                  (by fperm hm14Base) (bv64_add_eq (by decide))
                  fun wxy ma hwfXY hencXY hma => ?_
                have hRa := hFixReads (show (HFix ⋆ _) ma by fperm hma)
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_bilin_tail (k := 3#32) hMul hAdd hJq3 hwfQ2 hwfXY hencQ2 hencC3
                  (fun p hp => hencXY _ _ (hencDx p hp) (hencDy p hp))
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hRa.c3) hma
          · intro Jth3 hJth3
            exact wp_quad_opt_guard (k := 3#32) (by decide) hJth3 hJq3 hwfQ2 hencQ2 hencC3
              hR14.c3 hm14Base
      ftactic =>
        intro _ wq3 m15 ⟨hwfQ3, hencQ3, hm15⟩
        -- Term 4: optional `+ c4 * dx * dz`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f4) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq4 hJq4
          have hR15 := hFixReads (show (HFix ⋆ _) m15 by fperm hm15)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_fb64_mul hMul hR15.dx
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR15.dz) (dst := scrPtr + 64#64)
                  (R := Fb64WordAt (scrPtr + 48#64) wq3 ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
                  (by fperm hm15) (bv64_add_eq (by decide))
                  fun wxz ma hwfXZ hencXZ hma => ?_
                have hRa := hFixReads (show (HFix ⋆ _) ma by fperm hma)
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_bilin_tail (k := 4#32) hMul hAdd hJq4 hwfQ3 hwfXZ hencQ3 hencC4
                  (fun p hp => hencXZ _ _ (hencDx p hp) (hencDz p hp))
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hRa.c4) hma
          · intro Jth4 hJth4
            exact wp_quad_opt_guard (k := 4#32) (by decide) hJth4 hJq4 hwfQ3 hencQ3 hencC4
              hR15.c4 hm15
      ftactic =>
        intro _ wq4 m16 ⟨hwfQ4, hencQ4, hm16⟩
        -- Term 5: optional `+ c5 * dy * dz`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f5) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq5 hJq5
          have hR16 := hFixReads (show (HFix ⋆ _) m16 by fperm hm16)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_fb64_mul hMul
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR16.dy)
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR16.dz) (dst := scrPtr + 64#64)
                  (R := Fb64WordAt (scrPtr + 48#64) wq4 ⋆ Fb64Slot (scrPtr + 80#64) ⋆ HFix)
                  (by fperm hm16) (bv64_add_eq (by decide))
                  fun wyz ma hwfYZ hencYZ hma => ?_
                have hRa := hFixReads (show (HFix ⋆ _) ma by fperm hma)
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_bilin_tail (k := 5#32) hMul hAdd hJq5 hwfQ4 hwfYZ hencQ4 hencC5
                  (fun p hp => hencYZ _ _ (hencDy p hp) (hencDz p hp))
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hRa.c5) hma
          · intro Jth5 hJth5
            exact wp_quad_opt_guard (k := 5#32) (by decide) hJth5 hJq5 hwfQ4 hencQ4 hencC5
              hR16.c5 hm16
      ftactic =>
        intro _ wq5 m17 ⟨hwfQ5, hencQ5, hm17⟩
        -- Term 6: optional `+ c6 * dx`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f6) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq6 hJq6
          have hR17 := hFixReads (show (HFix ⋆ _) m17 by fperm hm17)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_step (k := 6#32) hMul hAdd hJq6 hwfQ5 hencQ5 hencC6 hencDx
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR17.c6) hR17.dx (by fperm hm17)
          · intro Jth6 hJth6
            exact wp_quad_opt_guard (k := 6#32) (by decide) hJth6 hJq6 hwfQ5 hencQ5 hencC6
              hR17.c6 hm17
      ftactic =>
        intro _ wq6 m18 ⟨hwfQ6, hencQ6, hm18⟩
        -- Term 7: optional `+ c7 * dy`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f7) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq7 hJq7
          have hR18 := hFixReads (show (HFix ⋆ _) m18 by fperm hm18)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_step (k := 7#32) hMul hAdd hJq7 hwfQ6 hencQ6 hencC7 hencDy
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR18.c7)
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR18.dy) (by fperm hm18)
          · intro Jth7 hJth7
            exact wp_quad_opt_guard (k := 7#32) (by decide) hJth7 hJq7 hwfQ6 hencQ6 hencC7
              hR18.c7 hm18
      ftactic =>
        intro _ wq7 m19 ⟨hwfQ7, hencQ7, hm19⟩
        -- Term 8: optional `+ c8 * dz`
        refine wp_join_state0 (α := Fb64Word) (QuadAccPost scrPtr box HFix f8) ?_ ?_; rotate_left
      · ftactic =>
          intro Jq8 hJq8
          have hR19 := hFixReads (show (HFix ⋆ _) m19 by fperm hm19)
          refine FC.Ext.wp_join0_same True ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              tactic =>
                exact wp_quad_opt_step (k := 8#32) hMul hAdd hJq8 hwfQ7 hencQ7 hencC8 hencDz
                  (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR19.c8)
                  (fb64Reads_congr (bv64_add_eq (by decide)) hR19.dz) (by fperm hm19)
          · intro Jth8 hJth8
            exact wp_quad_opt_guard (k := 8#32) (by decide) hJth8 hJq8 hwfQ7 hencQ7 hencC8
              hR19.c8 hm19
      ftactic =>
        intro _ wq8 m20 ⟨hwfQ8, hencQ8, hm20⟩
        have hR20 := hFixReads (show (HFix ⋆ _) m20 by fperm hm20)
        have hRd3 := reads_of_flat4_0 hwfQ8 hm20
        have hm20s := slot_of_flat4_0 hm20
      fsteps_nogrp
      ftactic =>
        refine wp_call_fb64_add hAdd
          (fb64Reads_congr (bv64_add_eq (by decide)) hRd3)
          (fb64Reads_congr (bv64_add2_eq_symm (by decide)) hR20.c9) hm20s (bv64_add_eq (by decide))
          fun wfin m21 hwfFin hencFin hm21 => ?_
        have hRdFin := reads_of_sep3_0 hwfFin hm21
        have hm21Final := hRepackFix (by fperm (slot_of_sep3_0 hm21))
      tactic =>
        exact wp_call_sgn_disjoint hSgn hRdFin
          (fun p hp => by
            rw [hQuad hKind2 p]; unfold evalCenteredQuadric
            exact hencFin _ _ (hencQ8 p hp) hencC9)
          hm21Final hQ
    · tactic => exact Or.inl rfl
    · tactic => intro h; cases h
    · tactic => exact hRepackFix hm6Fix

/-! ## 3. Closed Whole-Module Certificate (`brepTier0Mod_ok`, `18` Fns) & `brepTier0Unit` -/

public theorem brepTier0Mod_checkAcyclic : brepTier0Mod.checkAcyclic = true := by
  decide +kernel

public theorem brepTier0_allFns_wf : AllFns Fn.Wf brepTier0Mod.fns := by
  simp only [AllFns, brepTier0Mod, brepTier0_fns]
  exact ⟨brep_f64_bits_to_key_wf, brep_key_to_f64_bits_wf, brep_ivbox3_overlaps_wf,
    brep_ivbox3_union_wf, brep_dop14_overlaps_wf, brep_fb64_set_indet_wf,
    brep_fb64_pack_wf, brep_fb64_from_i64_wf, brep_fb64_from_f64_bits_wf,
    brep_fb64_neg_wf, brep_fb64_sgn_wf, brep_fb64_add_wf, brep_fb64_sub_wf,
    brep_fb64_mul_wf, brep_fb64_sqr_wf, brep_fb64_from_key_interval_wf,
    brep_fb64_implicit_disjoint_wf, brep_orient2d_i128_wf, trivial⟩

public theorem brepTier0Specs_sigs :
    brepTier0Specs.map SpecEntry.sig = brepTier0Mod.fns.map Fn.sig := by
  rfl

/-- Compositional `SegCert` closing all `18` pure-GPR Tier -1 / Tier 0 functions (`<= std3`). -/
public theorem brepTier0SegCert :
    SegCert [] brepTier0_fns brepTier0Specs := by
  intro Γ _ hOwn
  have hKeyToF64 : Γ.Has "brep_key_to_f64_bits" brepKeyToF64BitsSpec :=
    hOwn.has (e := ⟨"brep_key_to_f64_bits", [i64], [i64], brepKeyToF64BitsSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec :=
    hOwn.has (e := ⟨"brep_fb64_set_indet", [i64], [], brepFb64SetIndetSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec :=
    hOwn.has (e := ⟨"brep_fb64_pack", [i64, i64, i64, i64, i64], [], brepFb64PackSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec :=
    hOwn.has (e := ⟨"brep_fb64_from_f64_bits", [i64, i64], [], brepFb64FromF64BitsSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec :=
    hOwn.has (e := ⟨"brep_fb64_sgn", [i64], [i64], brepFb64SgnSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec :=
    hOwn.has (e := ⟨"brep_fb64_add", [i64, i64, i64], [], brepFb64AddSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec :=
    hOwn.has (e := ⟨"brep_fb64_sub", [i64, i64, i64], [], brepFb64SubSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec :=
    hOwn.has (e := ⟨"brep_fb64_mul", [i64, i64, i64], [], brepFb64MulSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec :=
    hOwn.has (e := ⟨"brep_fb64_sqr", [i64, i64], [], brepFb64SqrSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hFromKey : Γ.Has "brep_fb64_from_key_interval" brepFb64FromKeyIntervalSpec :=
    hOwn.has (e := ⟨"brep_fb64_from_key_interval", [i64, i64, i64, i64], [],
      brepFb64FromKeyIntervalSpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_f64_bits_to_key_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_key_to_f64_bits_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_ivbox3_overlaps_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_ivbox3_union_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_dop14_overlaps_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_set_indet_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_pack_wp Γ hIndet⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_from_i64_wp Γ hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_from_f64_bits_wp Γ hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_neg_wp Γ hIndet⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_sgn_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_add_wp Γ hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_sub_wp Γ hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_mul_wp Γ hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_sqr_wp Γ hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩,
           brep_fb64_from_key_interval_wp Γ hKeyToF64 hFromF64 hAdd hSub hIndet hPack⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_fb64_implicit_disjoint_wp Γ hFromKey hAdd hSub hMul hSqr hSgn⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_orient2d_i128_wp Γ⟩,
         trivial⟩

/-- Unconditional closed `18`-function `ModuleOk` for `brepTier0Mod` (`<= std3`, `0 sorry`). -/
public theorem brepTier0Mod_ok : ModuleOk brepTier0Env brepTier0Mod :=
  ModuleOk.ofCanonicalSigs brepTier0Mod_checkAcyclic brepTier0_allFns_wf
    brepTier0Specs_sigs fun Γ hSat => brepTier0SegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepTier0Unit : QbeUnit :=
  ⟨brepTier0Mod, brepTier0Env, brepTier0Mod_ok⟩

#assert_std3 brep_fb64_implicit_disjoint_wp
#assert_std3 brepTier0Mod_checkAcyclic
#assert_std3 brepTier0_allFns_wf
#assert_std3 brepTier0Specs_sigs
#assert_std3 brepTier0SegCert
#assert_std3 brepTier0Mod_ok
#assert_std3 brepTier0Unit

end LeanQbe.T.Examples.BRep.Proofs
