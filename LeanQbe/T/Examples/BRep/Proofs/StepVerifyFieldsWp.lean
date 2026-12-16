/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs — Tier C Typed Field Extractors (`StepVerifyFieldsWp.lean`)

Verifies functions `20`–`22` of `BRep/Src/StepVerify.lean` (`<= std3`, `0` `sorry`,
`100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
* Shared `StepVStateAt` descriptor & slot WP helpers reused by `StepVerifyPass1Wp`,
  `StepVerifyLoopWp`, and `StepVerifyWp`.
* `brep_stepv_parse_geom_fields_wp` (`20`)
* `brep_stepv_parse_topo_fields_wp` (`21`)
* `brep_stepv_parse_root_fields_wp` (`22`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepVerify
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `StepVStateAt` Descriptor & Slot WP Helpers -/

private theorem bv64_add1_f {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by c0_grind

private theorem bv64_maxLen_lt_f : stepVMaxLen + 1024 < 2 ^ 64 := by
  unfold stepVMaxLen; omega

private theorem bv64_maxSlots_lt_f : stepVMaxSlots + 1024 < 2 ^ 64 := by
  unfold stepVMaxSlots; omega

public theorem bv64_eq_zext32_toNat {x : BitVec 64} {k : Nat} (hk : k < 2 ^ 32)
    (h : x = BitVec.setWidth 64 (BitVec.ofNat 32 k)) : x.toNat = k := by
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (by omega)]

public theorem bv64_ne_zext32_toNat {x : BitVec 64} {k : Nat} (hk : k < 2 ^ 32)
    (h : x ≠ BitVec.setWidth 64 (BitVec.ofNat 32 k)) : x.toNat ≠ k := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (by omega)]; exact heq

public theorem stepv_state_props {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    raw.length ≤ stepVMaxLen ∧ ms ≤ stepVMaxSlots ∧ ws.length = 8 * ms ∧
      flags < 2 ^ 64 ∧ errCode < 2 ^ 64 := by
  obtain ⟨_, ⟨h1, h2, h3, h4, h5, _⟩, _⟩ := sep_extract_eq2 hm
  exact ⟨h1, h2, h3, h4, h5⟩

public theorem stepv_state_as_buf {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    ∃ R', (StepVBufAt bufPtr raw ⋆ R') m := by
  obtain ⟨m1, m2, hdisj, hunion, ⟨_, _, _, _, _, hsep⟩, hm2⟩ := sep_iff.mp hm
  have hsep' : (StepVBufAt bufPtr raw ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       array (t := i32) slotsPtr ws)) m1 := by fperm hsep
  have h1 : ((StepVBufAt bufPtr raw ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       array (t := i32) slotsPtr ws)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep', hm2⟩
  refine ⟨(cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       array (t := i32) slotsPtr ws) ⋆ R, ?_⟩
  fperm h1

public theorem wp_load_desc_buf {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : wp Γ Q X (k bufPtr) m) :
    wp Γ Q X (Expr.load i64 (Arg.var descPtr) k) m :=
  ⟨bufPtr, (stepv_load_desc_fields hm).1, hk⟩

public theorem wp_load_desc_len {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 raw.length)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (descPtr + (8 : BitVec 64))) k) m :=
  ⟨BitVec.ofNat 64 raw.length, (stepv_load_desc_fields hm).2.1, hk⟩

public theorem wp_load_desc_slots {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : wp Γ Q X (k slotsPtr) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (descPtr + (16 : BitVec 64))) k) m :=
  ⟨slotsPtr, (stepv_load_desc_fields hm).2.2.1, hk⟩

public theorem wp_load_desc_ms {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 ms)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (descPtr + (24 : BitVec 64))) k) m :=
  ⟨BitVec.ofNat 64 ms, (stepv_load_desc_fields hm).2.2.2.1, hk⟩

public theorem wp_load_desc_flags {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 flags)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (descPtr + (32 : BitVec 64))) k) m :=
  ⟨BitVec.ofNat 64 flags, (stepv_load_desc_fields hm).2.2.2.2.1, hk⟩

public theorem wp_store_err_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 64} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags v.toNat ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) v) →
      wp Γ Q X k (storeMem m i64 (descPtr + 40#64) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var (descPtr + (40 : BitVec 64))) k) m := by
  have h := stepv_store_desc_err v.toNat v.isLt hm
  have hv : BitVec.ofNat 64 v.toNat = v :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])
  rw [hv] at h
  exact ⟨h.1, hk h.2⟩

public theorem wp_store_err_var {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 64} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags v.toNat ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) v) →
      wp Γ Q X k (storeMem m i64 (descPtr + 40#64) v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (descPtr + (40 : BitVec 64))) k) m := by
  have h := stepv_store_desc_err v.toNat v.isLt hm
  have hv : BitVec.ofNat 64 v.toNat = v :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt])
  rw [hv] at h
  exact ⟨h.1, hk h.2⟩

public theorem wp_load_slot0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms)
    (hk : wp Γ Q X (k (ws.getD (8 * id.toNat) 0#32)) m) :
    wp Γ Q X (Expr.load i32 (Arg.var (slotsPtr + id * (32 : BitVec 64))) k) m := by
  have h := stepv_load_slot_f id 0 hid (by decide) hm
  simp only [Nat.mul_zero, Nat.add_zero] at h
  have h0 : slotsPtr + id * 32#64 + 0#64 = slotsPtr + id * 32#64 := BitVec.add_zero _
  rw [h0] at h
  exact ⟨ws.getD (8 * id.toNat) 0#32, h, hk⟩

public theorem wp_load_slot {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode f : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hf : f < 8)
    (hk : wp Γ Q X (k (ws.getD (8 * id.toNat + f) 0#32)) m) :
    wp Γ Q X (Expr.load i32
      (Arg.var (slotsPtr + id * (32 : BitVec 64) + BitVec.ofNat 64 (4 * f))) k) m :=
  ⟨ws.getD (8 * id.toNat + f) 0#32, stepv_load_slot_f id f hid hf hm, hk⟩

public theorem wp_store_slot0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * id.toNat) v) ⋆ R) (storeMem m i32 (slotsPtr + id * 32#64) v) →
      wp Γ Q X k (storeMem m i32 (slotsPtr + id * 32#64) v)) :
    wp Γ Q X (Expr.store (t :=
      i32) (Arg.var v) (Arg.var (slotsPtr + id * (32 : BitVec 64))) k) m := by
  have h := stepv_store_slot_f id 0 v hid (by decide) hm
  simp only [Nat.mul_zero, Nat.add_zero] at h
  have h0 : slotsPtr + id * 32#64 + 0#64 = slotsPtr + id * 32#64 := BitVec.add_zero _
  rw [h0] at h
  exact ⟨h.1, hk h.2⟩

public theorem wp_store_slot0_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * id.toNat) v) ⋆ R) (storeMem m i32 (slotsPtr + id * 32#64) v) →
      wp Γ Q X k (storeMem m i32 (slotsPtr + id * 32#64) v)) :
    wp Γ Q X (Expr.store (t :=
      i32) (Arg.imm v) (Arg.var (slotsPtr + id * (32 : BitVec 64))) k) m := by
  have h := stepv_store_slot_f id 0 v hid (by decide) hm
  simp only [Nat.mul_zero, Nat.add_zero] at h
  have h0 : slotsPtr + id * 32#64 + 0#64 = slotsPtr + id * 32#64 := BitVec.add_zero _
  rw [h0] at h
  exact ⟨h.1, hk h.2⟩

public theorem wp_store_slot {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode f : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hf : f < 8)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * id.toNat + f) v) ⋆ R)
        (storeMem m i32 (slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)) v) →
      wp Γ Q X k (storeMem m i32 (slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)) v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v)
      (Arg.var (slotsPtr + id * (32 : BitVec 64) + BitVec.ofNat 64 (4 * f))) k) m :=
  let h := stepv_store_slot_f id f v hid hf hm
  ⟨h.1, hk h.2⟩

public theorem wp_store_slot_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {raw : List UInt8}
    {ms flags errCode f : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hf : f < 8)
    (hk : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * id.toNat + f) v) ⋆ R)
        (storeMem m i32 (slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)) v) →
      wp Γ Q X k (storeMem m i32 (slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)) v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.imm v)
      (Arg.var (slotsPtr + id * (32 : BitVec 64) + BitVec.ofNat 64 (4 * f))) k) m :=
  let h := stepv_store_slot_f id f v hid hf hm
  ⟨h.1, hk h.2⟩

/-! ## 2. Call-Site Helper Lemmas for Field Extractors (`20`–`22`) -/

public theorem wp_call_stepv_parse_geom_fields {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr idBv kindBv argStBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_parse_geom_fields" brepStepvParseGeomFieldsSpec)
    (hid : idBv.toNat < ms) (hArg : argStBv.toNat < raw.length)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → ws'.length = 8 * ms →
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
      slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat →
      slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat →
      (r = 1#64 →
        let kd := kindBv.toNat
        (kd = stepKCp → slotA0 ws' idBv.toNat = 2 ∨ slotA0 ws' idBv.toNat = 3) ∧
        ((kd = stepKVec ∨ kd = stepKAx2 ∨ kd = stepKSurfPos1 ∨ kd = stepKCrvPos1 ∨
          kd = stepKSurfPos2 ∨ kd = stepKCrvPos2 ∨ kd = stepKSurfCone) →
          slotA0 ws' idBv.toNat < ms)) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_geom_fields"
      (Arg.var descPtr, Arg.var idBv, Arg.var kindBv, Arg.var argStBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧ ws'.length = 8 * ms ∧
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) ∧
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) ∧
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat ∧
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat ∧
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat ∧
      slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
      slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat ∧
      (res.1 = 1#64 →
        let kd := kindBv.toNat
        (kd = stepKCp → slotA0 ws' idBv.toNat = 2 ∨ slotA0 ws' idBv.toNat = 3) ∧
        ((kd = stepKVec ∨ kd = stepKAx2 ∨ kd = stepKSurfPos1 ∨ kd = stepKCrvPos1 ∨
          kd = stepKSurfPos2 ∨ kd = stepKCrvPos2 ∨ kd = stepKSurfCone) →
          slotA0 ws' idBv.toNat < ms)) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, ?_⟩
    intro r ws' m' hr hl haux hoth h1 h2 h3 h4 h5 hcp hm'
    exact ⟨ws', hr, hl, haux, hoth, h1, h2, h3, h4, h5, hcp, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨ws', hr, hl, haux, hoth, h1, h2, h3, h4, h5, hcp, hm'⟩
    exact hk r ws' m' hr hl haux hoth h1 h2 h3 h4 h5 hcp hm'

public theorem wp_call_stepv_parse_topo_fields {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr idBv kindBv argStBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_parse_topo_fields" brepStepvParseTopoFieldsSpec)
    (hid : idBv.toNat < ms) (hArg : argStBv.toNat < raw.length)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → ws'.length = 8 * ms →
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
      (r = 1#64 →
        let kd := kindBv.toNat
        ((kd = stepKVp ∨ kd = stepKVl ∨ kd = stepKMsb ∨ kd = stepKSurfPlane ∨
          kd = stepKBwv ∨ kd = stepKOcs ∨ kd = stepKFob ∨ kd = stepKFb ∨
          kd = stepKOe ∨ kd = stepKEc) →
          slotA0 ws' idBv.toNat < ms) ∧
        (kd = stepKEc → slotA1 ws' idBv.toNat < ms ∧ slotA2 ws' idBv.toNat < ms) ∧
        ((kd = stepKBwv ∨ kd = stepKCs ∨ kd = stepKEl) →
          slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
        ((kd = stepKOcs ∨ kd = stepKFob ∨ kd = stepKFb ∨ kd = stepKOe) →
          slotA1 ws' idBv.toNat ≤ 1) ∧
        (¬ (kd = stepKVp ∨ kd = stepKVl ∨ kd = stepKMsb ∨ kd = stepKSurfPlane ∨
            kd = stepKBwv ∨ kd = stepKCs ∨ kd = stepKEl ∨ kd = stepKOcs ∨
            kd = stepKFob ∨ kd = stepKFb ∨ kd = stepKOe ∨ kd = stepKEc) →
          slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
          slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
          slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_topo_fields"
      (Arg.var descPtr, Arg.var idBv, Arg.var kindBv, Arg.var argStBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧ ws'.length = 8 * ms ∧
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) ∧
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) ∧
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat ∧
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat ∧
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat ∧
      (res.1 = 1#64 →
        let kd := kindBv.toNat
        ((kd = stepKVp ∨ kd = stepKVl ∨ kd = stepKMsb ∨ kd = stepKSurfPlane ∨
          kd = stepKBwv ∨ kd = stepKOcs ∨ kd = stepKFob ∨ kd = stepKFb ∨
          kd = stepKOe ∨ kd = stepKEc) →
          slotA0 ws' idBv.toNat < ms) ∧
        (kd = stepKEc → slotA1 ws' idBv.toNat < ms ∧ slotA2 ws' idBv.toNat < ms) ∧
        ((kd = stepKBwv ∨ kd = stepKCs ∨ kd = stepKEl) →
          slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
        ((kd = stepKOcs ∨ kd = stepKFob ∨ kd = stepKFb ∨ kd = stepKOe) →
          slotA1 ws' idBv.toNat ≤ 1) ∧
        (¬ (kd = stepKVp ∨ kd = stepKVl ∨ kd = stepKMsb ∨ kd = stepKSurfPlane ∨
            kd = stepKBwv ∨ kd = stepKCs ∨ kd = stepKEl ∨ kd = stepKOcs ∨
            kd = stepKFob ∨ kd = stepKFb ∨ kd = stepKOe ∨ kd = stepKEc) →
          slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
          slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
          slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, ?_⟩
    intro r ws' m' hr hl haux hoth h1 h2 h3 hok hm'
    exact ⟨ws', hr, hl, haux, hoth, h1, h2, h3, hok, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨ws', hr, hl, haux, hoth, h1, h2, h3, hok, hm'⟩
    exact hk r ws' m' hr hl haux hoth h1 h2 h3 hok hm'

public theorem wp_call_stepv_parse_root_fields {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr idBv kindBv argStBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_parse_root_fields" brepStepvParseRootFieldsSpec)
    (hid : idBv.toNat < ms) (hArg : argStBv.toNat < raw.length)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → ws'.length = 8 * ms →
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) →
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) →
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat →
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat →
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat →
      (r = 1#64 →
        let kd := kindBv.toNat
        ((kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSdr ∨ kd = stepKRepmap ∨
          kd = stepKMapped ∨ kd = stepKCrvLine ∨ kd = stepKSurfCrv ∨ kd = stepKApd) →
          slotA0 ws' idBv.toNat < ms) ∧
        ((kd = stepKSdr ∨ kd = stepKRepmap ∨ kd = stepKMapped ∨ kd = stepKCrvLine) →
          slotA1 ws' idBv.toNat < ms) ∧
        ((kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSurfCrv) →
          slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
        (kd = stepKAf → slotA1 ws' idBv.toNat ≤ 1) ∧
        (¬ (kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSdr ∨ kd = stepKRepmap ∨
            kd = stepKMapped ∨ kd = stepKCrvLine ∨ kd = stepKSurfCrv ∨ kd = stepKApd) →
          slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
          slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
          slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_root_fields"
      (Arg.var descPtr, Arg.var idBv, Arg.var kindBv, Arg.var argStBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧ ws'.length = 8 * ms ∧
      (∀ j, j < ms → slotAux1 ws' j = slotAux1 ws j) ∧
      (∀ j, j < ms → j ≠ idBv.toNat →
        slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
        slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
        slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j) ∧
      slotKind ws' idBv.toNat = slotKind ws idBv.toNat ∧
      slotBodySt ws' idBv.toNat = slotBodySt ws idBv.toNat ∧
      slotBodyEn ws' idBv.toNat = slotBodyEn ws idBv.toNat ∧
      (res.1 = 1#64 →
        let kd := kindBv.toNat
        ((kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSdr ∨ kd = stepKRepmap ∨
          kd = stepKMapped ∨ kd = stepKCrvLine ∨ kd = stepKSurfCrv ∨ kd = stepKApd) →
          slotA0 ws' idBv.toNat < ms) ∧
        ((kd = stepKSdr ∨ kd = stepKRepmap ∨ kd = stepKMapped ∨ kd = stepKCrvLine) →
          slotA1 ws' idBv.toNat < ms) ∧
        ((kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSurfCrv) →
          slotA2 ws' idBv.toNat + 1 ≤ raw.length) ∧
        (kd = stepKAf → slotA1 ws' idBv.toNat ≤ 1) ∧
        (¬ (kd = stepKAf ∨ kd = stepKAbsr ∨ kd = stepKSdr ∨ kd = stepKRepmap ∨
            kd = stepKMapped ∨ kd = stepKCrvLine ∨ kd = stepKSurfCrv ∨ kd = stepKApd) →
          slotA0 ws' idBv.toNat = slotA0 ws idBv.toNat ∧
          slotA1 ws' idBv.toNat = slotA1 ws idBv.toNat ∧
          slotA2 ws' idBv.toNat = slotA2 ws idBv.toNat)) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, ?_⟩
    intro r ws' m' hr hl haux hoth h1 h2 h3 hok hm'
    exact ⟨ws', hr, hl, haux, hoth, h1, h2, h3, hok, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨ws', hr, hl, haux, hoth, h1, h2, h3, hok, hm'⟩
    exact hk r ws' m' hr hl haux hoth h1 h2 h3 hok hm'

/-! ## 3. Compact Slot-Field Update Helpers -/

public theorem stepv_in_of_chunk_f {raw : List UInt8} {p n r : BitVec 64} {pk : Nat}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p ≠ stepVErr ∧ r = BitVec.ofNat 64 (p.toNat + n.toNat) ∧
      stepvChunkMatches raw p.toNat pk n.toNat)) :
    r = stepVErr ∨ r.toNat ≤ raw.length := by
  rcases h with rfl | ⟨_, rfl, hm⟩
  · exact Or.inl rfl
  · right
    have hLt := bv64_maxLen_lt_f
    rw [bv64_ofNat_toNat_sv (by have := hm.2.1; omega)]
    exact hm.2.1

public theorem slot_set_preserves_other {ws : List (BitVec 32)} {id f j : Nat}
    {v : BitVec 32} (hf : f < 8) (hne : j ≠ id) :
    let ws' := ws.set (8 * id + f) v
    slotKind ws' j = slotKind ws j ∧ slotBodySt ws' j = slotBodySt ws j ∧
    slotBodyEn ws' j = slotBodyEn ws j ∧ slotA0 ws' j = slotA0 ws j ∧
    slotA1 ws' j = slotA1 ws j ∧ slotA2 ws' j = slotA2 ws j := by
  simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA1, slotA2]
  exact ⟨by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)],
    by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)],
    by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)]⟩

private theorem slot_set_a0_ok {ws : List (BitVec 32)} {ms id : Nat} {v0 : BitVec 32}
    (hl : ws.length = 8 * ms) (hid : id < ms) :
    let ws1 := ws.set (8 * id + 3) v0
    ws1.length = 8 * ms ∧
    (∀ j, j < ms → j ≠ id →
      slotKind ws1 j = slotKind ws j ∧ slotBodySt ws1 j = slotBodySt ws j ∧
      slotBodyEn ws1 j = slotBodyEn ws j ∧ slotA0 ws1 j = slotA0 ws j ∧
      slotA1 ws1 j = slotA1 ws j ∧ slotA2 ws1 j = slotA2 ws j) ∧
    slotKind ws1 id = slotKind ws id ∧ slotBodySt ws1 id = slotBodySt ws id ∧
    slotBodyEn ws1 id = slotBodyEn ws id ∧ slotA0 ws1 id = v0.toNat ∧
    slotA1 ws1 id = slotA1 ws id ∧ slotA2 ws1 id = slotA2 ws id := by
  refine ⟨by simp [hl], fun j _ hj => slot_set_preserves_other (by decide) hj, ?_⟩
  simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA1, slotA2]
  exact ⟨by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)],
    by rw [getD_set_ne (by omega)], by rw [getD_set_eq (by omega)],
    by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)]⟩

private theorem slot_set_a2_ok {ws : List (BitVec 32)} {ms id : Nat} {v2 : BitVec 32}
    (hl : ws.length = 8 * ms) (hid : id < ms) :
    let ws1 := ws.set (8 * id + 5) v2
    ws1.length = 8 * ms ∧
    (∀ j, j < ms → j ≠ id →
      slotKind ws1 j = slotKind ws j ∧ slotBodySt ws1 j = slotBodySt ws j ∧
      slotBodyEn ws1 j = slotBodyEn ws j ∧ slotA0 ws1 j = slotA0 ws j ∧
      slotA1 ws1 j = slotA1 ws j ∧ slotA2 ws1 j = slotA2 ws j) ∧
    slotKind ws1 id = slotKind ws id ∧ slotBodySt ws1 id = slotBodySt ws id ∧
    slotBodyEn ws1 id = slotBodyEn ws id ∧ slotA2 ws1 id = v2.toNat := by
  refine ⟨by simp [hl], fun j _ hj => slot_set_preserves_other (by decide) hj, ?_⟩
  simp only [slotKind, slotBodySt, slotBodyEn, slotA2]
  exact ⟨by rw [getD_set_ne (by omega)], by rw [getD_set_ne (by omega)],
    by rw [getD_set_ne (by omega)], by rw [getD_set_eq (by omega)]⟩

private theorem slot_set_a0_a1_ok {ws : List (BitVec 32)} {ms id : Nat} {v0 v1 : BitVec 32}
    (hl : ws.length = 8 * ms) (hid : id < ms) :
    let ws2 := (ws.set (8 * id + 3) v0).set (8 * id + 4) v1
    ws2.length = 8 * ms ∧
    (∀ j, j < ms → j ≠ id →
      slotKind ws2 j = slotKind ws j ∧ slotBodySt ws2 j = slotBodySt ws j ∧
      slotBodyEn ws2 j = slotBodyEn ws j ∧ slotA0 ws2 j = slotA0 ws j ∧
      slotA1 ws2 j = slotA1 ws j ∧ slotA2 ws2 j = slotA2 ws j) ∧
    slotKind ws2 id = slotKind ws id ∧ slotBodySt ws2 id = slotBodySt ws id ∧
    slotBodyEn ws2 id = slotBodyEn ws id ∧ slotA0 ws2 id = v0.toNat ∧
    slotA1 ws2 id = v1.toNat := by
  refine ⟨by simp [hl], fun j _ hj => ?_, ?_⟩
  · have o1 := slot_set_preserves_other (ws := ws) (id := id) (f := 3) (v := v0) (by decide) hj
    have o2 := slot_set_preserves_other (ws := ws.set (8 * id + 3) v0) (id := id)
      (f := 4) (v := v1) (by decide) hj
    exact ⟨o2.1.trans o1.1, o2.2.1.trans o1.2.1, o2.2.2.1.trans o1.2.2.1,
      o2.2.2.2.1.trans o1.2.2.2.1, o2.2.2.2.2.1.trans o1.2.2.2.2.1,
      o2.2.2.2.2.2.trans o1.2.2.2.2.2⟩
  · simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA1]
    exact ⟨by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_eq (by omega)],
      by rw [getD_set_eq (by simp [hl]; omega)]⟩

private theorem slot_set_a0_a2_ok {ws : List (BitVec 32)} {ms id : Nat} {v0 v2 : BitVec 32}
    (hl : ws.length = 8 * ms) (hid : id < ms) :
    let ws2 := (ws.set (8 * id + 3) v0).set (8 * id + 5) v2
    ws2.length = 8 * ms ∧
    (∀ j, j < ms → j ≠ id →
      slotKind ws2 j = slotKind ws j ∧ slotBodySt ws2 j = slotBodySt ws j ∧
      slotBodyEn ws2 j = slotBodyEn ws j ∧ slotA0 ws2 j = slotA0 ws j ∧
      slotA1 ws2 j = slotA1 ws j ∧ slotA2 ws2 j = slotA2 ws j) ∧
    slotKind ws2 id = slotKind ws id ∧ slotBodySt ws2 id = slotBodySt ws id ∧
    slotBodyEn ws2 id = slotBodyEn ws id ∧ slotA0 ws2 id = v0.toNat ∧
    slotA2 ws2 id = v2.toNat := by
  refine ⟨by simp [hl], fun j _ hj => ?_, ?_⟩
  · have o1 := slot_set_preserves_other (ws := ws) (id := id) (f := 3) (v := v0) (by decide) hj
    have o2 := slot_set_preserves_other (ws := ws.set (8 * id + 3) v0) (id := id)
      (f := 5) (v := v2) (by decide) hj
    exact ⟨o2.1.trans o1.1, o2.2.1.trans o1.2.1, o2.2.2.1.trans o1.2.2.1,
      o2.2.2.2.1.trans o1.2.2.2.1, o2.2.2.2.2.1.trans o1.2.2.2.2.1,
      o2.2.2.2.2.2.trans o1.2.2.2.2.2⟩
  · simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA2]
    exact ⟨by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_eq (by omega)],
      by rw [getD_set_eq (by simp [hl]; omega)]⟩

private theorem slot_set_a0_a1_a2_ok {ws : List (BitVec 32)} {ms id : Nat}
    {v0 v1 v2 : BitVec 32} (hl : ws.length = 8 * ms) (hid : id < ms) :
    let ws3 := ((ws.set (8 * id + 3) v0).set (8 * id + 4) v1).set (8 * id + 5) v2
    ws3.length = 8 * ms ∧
    (∀ j, j < ms → j ≠ id →
      slotKind ws3 j = slotKind ws j ∧ slotBodySt ws3 j = slotBodySt ws j ∧
      slotBodyEn ws3 j = slotBodyEn ws j ∧ slotA0 ws3 j = slotA0 ws j ∧
      slotA1 ws3 j = slotA1 ws j ∧ slotA2 ws3 j = slotA2 ws j) ∧
    slotKind ws3 id = slotKind ws id ∧ slotBodySt ws3 id = slotBodySt ws id ∧
    slotBodyEn ws3 id = slotBodyEn ws id ∧ slotA0 ws3 id = v0.toNat ∧
    slotA1 ws3 id = v1.toNat ∧ slotA2 ws3 id = v2.toNat := by
  refine ⟨by simp [hl], fun j _ hj => ?_, ?_⟩
  · have o1 := slot_set_preserves_other (ws := ws) (id := id) (f := 3) (v := v0) (by decide) hj
    have o2 := slot_set_preserves_other (ws := ws.set (8 * id + 3) v0) (id := id)
      (f := 4) (v := v1) (by decide) hj
    have o3 := slot_set_preserves_other (ws := (ws.set (8 * id + 3) v0).set (8 * id + 4) v1)
      (id := id) (f := 5) (v := v2) (by decide) hj
    exact ⟨o3.1.trans (o2.1.trans o1.1), o3.2.1.trans (o2.2.1.trans o1.2.1),
      o3.2.2.1.trans (o2.2.2.1.trans o1.2.2.1), o3.2.2.2.1.trans (o2.2.2.2.1.trans o1.2.2.2.1),
      o3.2.2.2.2.1.trans (o2.2.2.2.2.1.trans o1.2.2.2.2.1),
      o3.2.2.2.2.2.trans (o2.2.2.2.2.2.trans o1.2.2.2.2.2)⟩
  · simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA1, slotA2]
    exact ⟨by rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)],
      by rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by omega)],
      by rw [getD_set_ne (by omega), getD_set_eq (by simp [hl]; omega)],
      by rw [getD_set_eq (by simp [hl]; omega)]⟩

private theorem slot_set_preserves_aux1 {ws : List (BitVec 32)} {id f : Nat} {v : BitVec 32}
    (hf : f < 6) : ∀ j, slotAux1 (ws.set (8 * id + f) v) j = slotAux1 ws j := by
  intro j; unfold slotAux1; rw [getD_set_ne (by omega)]

private theorem slot_set2_preserves_aux1 {ws : List (BitVec 32)} {id f1 f2 : Nat}
    {v1 v2 : BitVec 32} (hf1 : f1 < 6) (hf2 : f2 < 6) :
    ∀ j, slotAux1 ((ws.set (8 * id + f1) v1).set (8 * id + f2) v2) j = slotAux1 ws j :=
  fun j => (slot_set_preserves_aux1 hf2 j).trans (slot_set_preserves_aux1 hf1 j)

private theorem slot_set3_preserves_aux1 {ws : List (BitVec 32)} {id f1 f2 f3 : Nat}
    {v1 v2 v3 : BitVec 32} (hf1 : f1 < 6) (hf2 : f2 < 6) (hf3 : f3 < 6) :
    ∀ j, slotAux1 (((ws.set (8 * id + f1) v1).set (8 * id + f2) v2).set (8 * id + f3) v3) j =
      slotAux1 ws j :=
  fun j => (slot_set_preserves_aux1 hf3 j).trans (slot_set2_preserves_aux1 hf1 hf2 j)

private theorem wp_fields_match_close {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {bufPtr lenBv posBv : BitVec 64} {aBuf aLen aPos : Arg Val i64}
    {raw : List UInt8} {R : Mem 64 → Prop} {rest : Expr Val Cont [i64]}
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hOk : wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
        (aBuf, aLen, aPos, Arg.imm 41#64, Arg.imm 1#64, PUnit.unit) fun mc =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
        (Arg.var mc.1, Arg.imm stepVErr, PUnit.unit)) fun cmp =>
      Expr.jnz (Arg.var cmp.1) (Expr.ret (Arg.imm 0#64, PUnit.unit)) rest) m := by
  apply wp_call_stepv_match_chunk hChunk hLen hm hB hL hP (by rfl) (by rfl); intro _ _
  exact ⟨fun _ => hRet0, fun _ => hOk⟩

private theorem wp_fields_close_paren {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {bufPtr lenBv posBv : BitVec 64} {aBuf aLen aPos : Arg Val i64}
    {raw : List UInt8} {R : Mem 64 → Prop} {rest : Expr Val Cont [i64]}
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m) (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hOk : wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (aBuf, aLen, aPos, PUnit.unit) fun p =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
        (aBuf, aLen, Arg.var p.1, Arg.imm 41#64, Arg.imm 1#64, PUnit.unit) fun mc =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
        (Arg.var mc.1, Arg.imm stepVErr, PUnit.unit)) fun cmp =>
      Expr.jnz (Arg.var cmp.1) (Expr.ret (Arg.imm 0#64, PUnit.unit)) rest) m := by
  apply wp_call_stepv_skip_ws hSkipWs hLen hPos hm hB hL hP; intro _ _
  exact wp_fields_match_close hChunk hLen hm hRet0 hB hL (by rfl) hOk

private theorem wp_fields_parens_close {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {bufPtr lenBv posBv : BitVec 64} {aBuf aLen aPos : Arg Val i64}
    {raw : List UInt8} {R : Mem 64 → Prop} {rest : Expr Val Cont [i64]}
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hOk : wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_parens"
        (aBuf, aLen, aPos, PUnit.unit) fun p1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (aBuf, aLen, Arg.var p1.1, PUnit.unit) fun p =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
        (aBuf, aLen, Arg.var p.1, Arg.imm 41#64, Arg.imm 1#64, PUnit.unit) fun mc =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
        (Arg.var mc.1, Arg.imm stepVErr, PUnit.unit)) fun cmp =>
      Expr.jnz (Arg.var cmp.1) (Expr.ret (Arg.imm 0#64, PUnit.unit)) rest) m := by
  apply wp_call_stepv_skip_parens hSkipPar hLen hm hB hL hP; intro p1 hp1
  exact wp_fields_close_paren hSkipWs hChunk hLen (hp1.elim Or.inl fun h => Or.inr h.2)
    hm hRet0 hB hL (by rfl) hOk

private theorem wp_fields_store_a0_ret1 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr idBv rf : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {aId aSlots aRf : Arg Val i64}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : idBv.toNat < ms)
    (hI : aId.val = idBv := by rfl) (hS : aSlots.val = slotsPtr := by rfl)
    (hR : aRf.val = rf := by rfl)
    (hOk : let v := (rf &&& 0xFFFFFFFF#64).truncate 32
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * idBv.toNat + 3) v) ⋆ R)
        (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64) v) →
      Q (1#64, PUnit.unit) (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64) v)) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (aId, Arg.imm 32#64, ())) fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (aSlots, Arg.var p1.1, ())) fun p2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64) (aRf, Arg.imm 0xFFFFFFFF#64, ()))
        fun p3 =>
      Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var p3.1, ())) fun p4 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var p2.1, Arg.imm 12#64, ()))
        fun p5 =>
      Expr.store (t := i32) (Arg.var p4.1) (Arg.var p5.1) (Expr.ret (Arg.imm 1#64, ()))) m := by
  have hst := stepv_store_slot_f idBv 3 ((rf &&& 0xFFFFFFFF#64).truncate 32) hid (by decide) hm
  rw [← hI, ← hS, ← hR] at hst hOk
  exact ⟨hst.1, hOk hst.2⟩

private theorem wp_fields_name_ref_comma_ws {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {bufPtr lenBv posBv msBv : BitVec 64}
    {aBuf aLen aPos aMs : Arg Val i64} {raw : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hNameC : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv.toNat ≤ raw.length)
    (hMs : msBv.toNat ≤ stepVMaxSlots) (hMax : raw.length ≤ stepVMaxLen)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m) (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hM : aMs.val = msBv := by rfl)
    (hOk : ∀ rf p4 : BitVec 64,
      (rf &&& 0xFFFFFFFF#64).toNat < msBv.toNat →
      (p4 = stepVErr ∨ p4.toNat ≤ raw.length) →
      wp Γ Q X (k (rf, PUnit.unit) (p4, PUnit.unit)) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_name_comma"
        (aBuf, aLen, aPos, PUnit.unit) fun p1 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_ref"
        (aBuf, aLen, Arg.var p1.1, aMs, PUnit.unit) fun rf =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
        (Arg.var rf.1, Arg.imm 0#64, PUnit.unit)) fun cmp =>
      Expr.jnz (Arg.var cmp.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
          (Arg.var rf.1, Arg.imm 32#64, PUnit.unit)) fun sh =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
          (aBuf, aLen, Arg.var sh.1, PUnit.unit) fun p2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
          (aBuf, aLen, Arg.var p2.1, Arg.imm 44#64, Arg.imm 1#64, PUnit.unit) fun p3 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
          (aBuf, aLen, Arg.var p3.1, PUnit.unit) fun p4 => k rf p4)) m := by
  apply wp_call_stepv_skip_name_comma hNameC hLen (Or.inr hPos) hm hB hL hP; intro p1 hp1
  apply wp_call_stepv_parse_ref hRef hLen (hp1.elim Or.inl fun h => Or.inr h.2) hMs hm hB hL
    (by rfl) hM; intro rf hrf
  refine ⟨fun _ => hRet0, fun hNe => ?_⟩
  rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
  · exfalso; dsimp only [liftCmp, CmpOp.evalBits] at hNe
    have ht : (rf == 0#64) = true := beq_iff_eq.mpr h0
    exact Bool.noConfusion (ht.symm.trans hNe)
  · apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hLeR) hm hB hL (by rfl); intro p2 _
    apply wp_call_stepv_match_chunk hChunk hLen hm hB hL (by rfl) (by rfl) (by rfl); intro p3 hp3
    apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk_f hMax hp3) hm hB hL (by rfl)
    intro p4 hp4
    exact hOk rf p4 hIdR (hp4.elim Or.inl fun h => Or.inr h.2.1)

private theorem wp_fields_comma_ws_real {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {bufPtr lenBv posBv : BitVec 64} {aBuf aLen aPos aFl : Arg Val i64}
    {raw : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hReal : Γ.Has "brep_stepv_real_info" brepStepvRealInfoSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv.toNat ≤ raw.length)
    (hMax : raw.length ≤ stepVMaxLen) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hOk : ∀ r : BitVec 64, (r = 0#64 ∨ (r >>> 32#64).toNat ≤ raw.length) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (aBuf, aLen, aPos, PUnit.unit) fun p5 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
        (aBuf, aLen, Arg.var p5.1, Arg.imm 44#64, Arg.imm 1#64, PUnit.unit) fun p6 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (aBuf, aLen, Arg.var p6.1, PUnit.unit) fun p7 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_real_info"
        (aBuf, aLen, Arg.var p7.1, aFl, PUnit.unit) k) m := by
  apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hPos) hm hB hL hP; intro p5 _
  apply wp_call_stepv_match_chunk hChunk hLen hm hB hL (by rfl) (by rfl) (by rfl); intro p6 hp6
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk_f hMax hp6) hm hB hL (by rfl)
  intro p7 _
  apply wp_call_stepv_real_info hReal hLen hm hB hL (by rfl)
  intro r hr; exact hOk r (hr.imp id fun h => h.2)

private theorem wp_fields_check_ri {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 : Ty.bool = i64.mask} {op : CmpOp} {ri mask : BitVec 64} {aRi : Arg Val i64}
    {raw : List UInt8} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hri : ri = 0#64 ∨ (ri >>> 32#64).toNat ≤ raw.length) (hRet0 : Q (0#64, PUnit.unit) m)
    (hR : aRi.val = ri := by rfl)
    (hOk : (ri >>> 32#64).toNat ≤ raw.length → wp Γ Q X (k (ri >>> 32#64, PUnit.unit)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (aRi, Arg.imm 0#64, PUnit.unit)) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (aRi, Arg.imm mask, PUnit.unit)) fun a1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp op i64 Ty.bool h2)
          (Arg.var a1.1, Arg.imm 0#64, PUnit.unit)) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
            (aRi, Arg.imm 32#64, PUnit.unit)) k))) m := by
  rw [← hR] at hri hOk
  refine ⟨fun _ => hRet0, fun hNe => ⟨fun _ => hRet0, fun _ => ?_⟩⟩
  rcases hri with h0 | hLe
  · exfalso; dsimp only [liftCmp, CmpOp.evalBits] at hNe
    have ht : (aRi.val == 0#64) = true := beq_iff_eq.mpr h0
    exact Bool.noConfusion (ht.symm.trans hNe)
  · exact hOk hLe

private theorem wp_fields_ax2_opt_arg {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 h3 h4 : Ty.bool = i64.mask} {bufPtr lenBv posBv msBv : BitVec 64}
    {aBuf aLen aPos aMs : Arg Val i64} {raw : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hMs : msBv.toNat ≤ stepVMaxSlots) (_hMax : raw.length ≤ stepVMaxLen)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m) (hBuf : StepVBufAt bufPtr raw m)
    (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hM : aMs.val = msBv := by rfl)
    (hOk : ∀ p' : BitVec 64, p'.toNat ≤ raw.length → wp Γ Q X (k (p', PUnit.unit)) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_ref"
              (aBuf, aLen, aPos, aMs, PUnit.unit) fun r =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
              (Arg.var r.1, Arg.imm 0#64, PUnit.unit)) fun b =>
            Expr.jnz (Arg.var b.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
                (Arg.var r.1, Arg.imm 32#64, PUnit.unit)) fun sh =>
                Expr.jump J.1 (Arg.var sh.1, PUnit.unit))) Blocks.nil)
          fun Je =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h1)
            (aPos, Arg.imm stepVErr, PUnit.unit)) fun c1 =>
          Expr.jnz (Arg.var c1.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ult i64 Ty.bool h2)
              (aPos, aLen, PUnit.unit)) fun c2 =>
            Expr.jnz (Arg.var c2.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (aBuf, aPos, PUnit.unit)) fun bp =>
              Expr.load i8 (Arg.var bp.1) fun ch =>
              Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch, PUnit.unit)) fun cu =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                (Arg.var cu.1, Arg.imm 36#64, PUnit.unit)) fun c3 =>
              Expr.jnz (Arg.var c3.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (aPos, Arg.imm 1#64, PUnit.unit)) fun p1 =>
                  Expr.jump J.1 (Arg.var p1.1, PUnit.unit))
                (Expr.jump Je.1 PUnit.unit))
              (Expr.jump Je.1 PUnit.unit))
            (Expr.jump Je.1 PUnit.unit)) m := by
  intro J ⟨hJ, _⟩ Je ⟨hJe, _⟩
  have hElse : Je.1 PUnit.unit m := by
    apply hJe PUnit.unit m
    apply wp_call_stepv_parse_ref hRef hLen hPos hMs hm hB hL hP hM; intro r hr
    refine ⟨fun _ => hRet0, fun hNe => ?_⟩
    rcases hr with h0 | ⟨_, hLe, _, _⟩
    · exfalso; dsimp only [liftCmp, CmpOp.evalBits] at hNe
      have ht : (r == 0#64) = true := beq_iff_eq.mpr h0
      exact Bool.noConfusion (ht.symm.trans hNe)
    · exact hJ (r >>> 32#64, PUnit.unit) m (hOk (r >>> 32#64) hLe)
  refine ⟨fun _ => ⟨fun hLt => ?_, fun _ => hElse⟩, fun _ => hElse⟩
  have hPLt : posBv.toNat < raw.length := by
    dsimp only [liftCmp, CmpOp.evalBits] at hLt
    rw [hP, hL] at hLt
    have : posBv.toNat < lenBv.toNat := BitVec.lt_def.mp (decide_eq_true_eq.mp hLt)
    omega
  have hLd : loadVal m i8 (aBuf.val + aPos.val) = some (raw[posBv.toNat]'hPLt).toBitVec := by
    rw [hB, hP]
    have hOf : BitVec.ofNat 64 posBv.toNat = posBv :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_sv (by have := posBv.isLt; omega))
    have h2 := hBuf.2 posBv.toNat hPLt
    rw [hOf] at h2; exact h2
  dsimp only [wp, Op.wp]
  refine ⟨(raw[posBv.toNat]'hPLt).toBitVec, hLd, fun _ => ?_, fun _ => hElse⟩
  have hLt64 := bv64_maxLen_lt_f
  have h1 : (posBv + 1#64).toNat = posBv.toNat + 1 := bv64_add1_f (x := posBv) (by omega)
  apply hJ (aPos.val + 1#64, PUnit.unit) m
  rw [hP]; exact hOk (posBv + 1#64) (by omega)

private theorem wp_fields_comma_rparen_step {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 h3 h4 : Ty.bool = i64.mask} {bufPtr lenBv p3Bv dnBv : BitVec 64}
    {aBuf aLen aP3 aDn : Arg Val i64} {raw : List UInt8}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hLen : lenBv.toNat = raw.length)
    (hBuf : StepVBufAt bufPtr raw m) (hRet0 : Q (0#64, PUnit.unit) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aP3.val = p3Bv := by rfl) (hD : aDn.val = dnBv := by rfl)
    (hComma : p3Bv.toNat < raw.length →
      wp Γ Q X (k (p3Bv + 1#64, dnBv, PUnit.unit)) m)
    (hClose : p3Bv.toNat < raw.length →
      wp Γ Q X (k (p3Bv, 1#64, PUnit.unit)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (aP3, Arg.imm stepVErr, PUnit.unit)) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
          (aP3, aLen, PUnit.unit)) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 0#64, PUnit.unit))
          (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (aBuf, aP3, PUnit.unit))
              fun bp1 =>
            Expr.load i8 (Arg.var bp1.1) fun ch1 =>
            Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch1, PUnit.unit)) fun cu1 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
              (Arg.var cu1.1, Arg.imm 44#64, PUnit.unit)) fun b1 =>
            Expr.jnz (Arg.var b1.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (aP3, Arg.imm 1#64, PUnit.unit)) fun p1 =>
                Expr.jump J.1 (Arg.var p1.1, aDn, PUnit.unit))
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (aBuf, aP3, PUnit.unit))
                fun bp2 =>
              Expr.load i8 (Arg.var bp2.1) fun ch2 =>
              Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch2, PUnit.unit))
                fun cu2 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                (Arg.var cu2.1, Arg.imm 41#64, PUnit.unit)) fun b2 =>
              Expr.jnz (Arg.var b2.1) (Expr.jump J.1 (aP3, Arg.imm 1#64, PUnit.unit))
                (Expr.ret (Arg.imm 0#64, PUnit.unit)))))) m := by
  refine ⟨fun _ => hRet0, fun _ => ⟨fun _ => hRet0, fun hNotGe => ?_⟩⟩
  have hLt : p3Bv.toNat < raw.length := by
    dsimp only [liftCmp, CmpOp.evalBits] at hNotGe
    rw [hP, hL] at hNotGe
    have hF : decide (lenBv ≤ p3Bv) = false := hNotGe
    have : ¬ lenBv.toNat ≤ p3Bv.toNat := by
      intro hle; exact Bool.noConfusion ((decide_eq_true (BitVec.le_def.mpr hle)).symm.trans hF)
    omega
  have hLd : loadVal m i8 (aBuf.val + aP3.val) = some (raw[p3Bv.toNat]'hLt).toBitVec := by
    rw [hB, hP]
    have hOf : BitVec.ofNat 64 p3Bv.toNat = p3Bv :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_sv (by have := p3Bv.isLt; omega))
    have h2 := hBuf.2 p3Bv.toNat hLt
    rw [hOf] at h2; exact h2
  intro J ⟨hJ, _⟩
  dsimp only [wp, Op.wp]
  refine ⟨(raw[p3Bv.toNat]'hLt).toBitVec, hLd, fun _ => ?_, fun _ =>
    ⟨(raw[p3Bv.toNat]'hLt).toBitVec, hLd, fun _ => ?_, fun _ => hRet0⟩⟩
  · apply hJ (aP3.val + 1#64, aDn.val, PUnit.unit) m; rw [hP, hD]; exact hComma hLt
  · apply hJ (aP3.val, 1#64, PUnit.unit) m; rw [hP]; exact hClose hLt

private theorem geom_not_ref_kind {k : Nat}
    (h1 : k ≠ stepKVec) (h2 : k ≠ stepKAx2) (h3 : k ≠ stepKSurfPos1) (h4 : k ≠ stepKCrvPos1)
    (h5 : k ≠ stepKSurfPos2) (h6 : k ≠ stepKCrvPos2) (h7 : k ≠ stepKSurfCone) :
    ¬ (k = stepKVec ∨ k = stepKAx2 ∨ k = stepKSurfPos1 ∨ k = stepKCrvPos1 ∨
       k = stepKSurfPos2 ∨ k = stepKCrvPos2 ∨ k = stepKSurfCone) := by
  rintro (h | h | h | h | h | h | h) <;> first
  | exact h1 h | exact h2 h | exact h3 h | exact h4 h
  | exact h5 h | exact h6 h | exact h7 h

/-! ## 4. WP Proofs — Functions `20`–`22` (Linear Top-to-Bottom C0 Order!) -/

/-- 20. `brep_stepv_parse_geom_fields_wp`. -/
public theorem brep_stepv_parse_geom_fields_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hReal : Γ.Has "brep_stepv_real_info" brepStepvRealInfoSpec)
    (hBool : Γ.Has "brep_stepv_bool_info" brepStepvBoolInfoSpec)
    (hNameC : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec) :
    ∀ xs m Q X, brepStepvParseGeomFieldsSpec xs m Q X →
      Func.wp Γ brep_stepv_parse_geom_fields.body xs m Q X := by
  dsimp [brep_stepv_parse_geom_fields]
  rintro ⟨descPtr, idBv, kindBv, argStBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hBuf := stepv_state_buf hm
  obtain ⟨RBuf, hBufR⟩ := stepv_state_as_buf hm
  have hLt64 := bv64_maxLen_lt_f
  have hMsLt64 := bv64_maxSlots_lt_f
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := bv64_ofNat_toNat_sv (by omega)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms := bv64_ofNat_toNat_sv (by omega)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  have hArg1 : (argStBv + (1 : BitVec 64)).toNat = argStBv.toNat + 1 := bv64_add1_f (by omega)
  have hMask32 : ∀ (rf : BitVec 64), (rf &&& 0xFFFFFFFF#64).toNat < ms →
      ((rf &&& 0xFFFFFFFF#64).truncate 32).toNat < ms := by
    intro rf hlt
    rw [bv64_trunc32_toNat_sv (by unfold stepVMaxSlots at hMsMax; omega)]; exact hlt
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 ws m (Or.inl rfl) hWsLen (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl rfl rfl rfl rfl (fun h => by cases h) hm
  have hRet1NoRef : kindBv.toNat ≠ stepKCp →
      ¬ (kindBv.toNat = stepKVec ∨ kindBv.toNat = stepKAx2 ∨ kindBv.toNat = stepKSurfPos1 ∨
         kindBv.toNat = stepKCrvPos1 ∨ kindBv.toNat = stepKSurfPos2 ∨
         kindBv.toNat = stepKCrvPos2 ∨ kindBv.toNat = stepKSurfCone) →
      Q (1#64, ()) m := fun hne hnr =>
    hQ 1#64 ws m (Or.inr rfl) hWsLen (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl rfl rfl rfl rfl (fun _ => ⟨fun hc => absurd hc hne, fun hr => absurd hr hnr⟩) hm
  have hRet1SetRef : ∀ (rf : BitVec 64), kindBv.toNat ≠ stepKCp →
      (rf &&& 0xFFFFFFFF#64).toNat < ms →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * idBv.toNat + 3) ((rf &&& 0xFFFFFFFF#64).truncate 32)) ⋆ R)
        (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64) ((rf &&& 0xFFFFFFFF#64).truncate 32)) →
      Q (1#64, ()) (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64)
        ((rf &&& 0xFFFFFFFF#64).truncate 32)) := by
    intro rf hne hlt hm'
    have hS := slot_set_a0_ok (v0 := (rf &&& 0xFFFFFFFF#64).truncate 32) hWsLen hid
    exact hQ 1#64 _ _ (Or.inr rfl) hS.1 (fun j _ => slot_set_preserves_aux1 (by decide) j)
      hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2
      (fun _ => ⟨fun hc => absurd hc hne, fun _ => by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hlt⟩)
      hm'
  unfold Func.wp brep_stepv_parse_geom_fields_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_flags hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  -- 1. `if (kind == CP || kind == DIR)` -> `J_cp`
  apply wp_join_group (ts := [])
    (P := fun () ml => ml = m ∧ (kindBv.toNat = stepKCp ∨ kindBv.toNat = stepKDir))
  · intro _ _ ml ⟨hml, hKCpD⟩; rw [hml]; try dsimp only [Blocks.get]
    apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
      (Or.inr (by omega)) hBufR; intro p1 hp1
    apply wp_call_stepv_match_chunk (posBv := p1) hChunk hLenEq hBufR; intro p2 hp2
    sym =>
      fsteps_nogrp
      · ftactic => exact hRet0
      · ftactic =>
        have hp2Le : p2.toNat ≤ raw.length :=
          (stepv_in_of_chunk_f hMax hp2).elim (fun h => absurd h (by assumption)) id
        floop_inv
          (inv := fun (p, cnt, _nz, dn, ()) ml =>
            ml = m ∧ p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧ (dn = 1 → p.toNat < raw.length))
          (μ := fun (p, _, _, dn, ()) =>
            (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
        · fjump; exact ⟨rfl, hp2Le, Or.inl rfl, fun h => absurd h (by decide)⟩
        · rename_i hM hpLe hDn hDnLt
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hdn0 : dn = 0 := by assumption
              apply wp_call_stepv_skip_ws (posBv := p) hSkipWs hLenEq (Or.inr hpLe) hBufR
              intro p3 hp3
              apply wp_call_stepv_real_info (posBv := p3) hReal hLenEq hBufR; intro ri hri
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0
                · ftactic =>
                  rcases hri with h0 | ⟨hGtR, hLeR⟩
                  · exact absurd h0 (by assumption)
                  · have hp3Ge : p.toNat ≤ p3.toNat := by
                      rcases hp3 with rfl | ⟨hGe, _, _⟩
                      · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                        omega
                      · exact hGe
                    apply wp_join_group (ts := [i64]) (P := fun (_nz', ()) mln => mln = m)
                    · rintro _ ⟨nz', ⟨⟩⟩ mln hmln; rw [hmln]; try dsimp only [Blocks.get]
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_call_stepv_skip_ws (posBv := ri >>> 32#64) hSkipWs hLenEq
                        (Or.inr hLeR) hBufR; intro p4 hp4
                      apply wp_fields_comma_rparen_step (p3Bv := p4) (dnBv := dn) hLenEq hBuf hRet0
                      · intro hp4Lt
                        have hp4Ge : (ri >>> 32#64).toNat ≤ p4.toNat := by
                          rcases hp4 with rfl | ⟨hGe, _, _⟩
                          · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                            omega
                          · exact hGe
                        have h1 : (p4 + 1#64).toNat = p4.toNat + 1 :=
                          bv64_add1_f (x := p4) (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            change (raw.length - (p4 + 1#64).toNat) * 2 + _ < _
                            rw [h1, hdn0]; simp; omega
                          · ftactic =>
                            exact ⟨rfl, by omega, hDn,
                              fun h => by rw [hdn0] at h; exact absurd h (by decide)⟩
                      · intro hp4Lt
                        have hp4Ge : (ri >>> 32#64).toNat ≤ p4.toNat := by
                          rcases hp4 with rfl | ⟨hGe, _, _⟩
                          · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                            omega
                          · exact hGe
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            change (raw.length - p4.toNat) * 2 + _ < _
                            rw [hdn0]; simp; omega
                          · ftactic => exact ⟨rfl, by omega, Or.inr rfl, fun _ => hp4Lt⟩
                    · intro _ _
                      sym => fsteps; all_goals (ftactic => exact rfl)
            · ftactic => exact hRet0
            · ftactic => exact hRet0
            · ftactic =>
              have hpLt : p.toNat < raw.length := hDnLt (hDn.resolve_left (by assumption))
              have hCnt23 : cnt.toNat = 2 ∨ cnt.toNat = 3 := by
                have hGe2 : ¬ cnt.toNat < (2 : BitVec 64).toNat := by assumption
                have hLe3 : ¬ (3 : BitVec 64).toNat < cnt.toNat := by assumption
                have h2 : (2 : BitVec 64).toNat = 2 := rfl
                have h3 : (3 : BitVec 64).toNat = 3 := rfl
                omega
              have hp1 := bv64_add1_f (x := p) (by omega)
              have hCpRet : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
                  (ws.set (8 * idBv.toNat + 3) (cnt.truncate 32)) ⋆ R)
                  (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64) (cnt.truncate 32)) →
                  Q (1#64, ()) (storeMem m i32 (slotsPtr + idBv * 32#64 + 12#64)
                    (cnt.truncate 32)) := by
                intro hm'
                have hS := slot_set_a0_ok (v0 := cnt.truncate 32) hWsLen hid
                have hTr : (cnt.truncate 32).toNat = cnt.toNat := bv64_trunc32_toNat_sv (by omega)
                refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                  (fun j _ => slot_set_preserves_aux1 (by decide) j)
                  hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2
                  (fun _ => ⟨fun _ => by rw [hS.2.2.2.2.2.1, hTr]; exact hCnt23, fun h => ?_⟩) hm'
                rcases hKCpD with h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide))
              sym =>
                fsteps
                all_goals (ftactic =>
                  first
                  | exact hRet0
                  | (apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := p + 1)
                      (Or.inr (by omega)) hBufR hRet0;
                     sym => fsteps_nogrp; ftactic =>
                     apply wp_store_slot (f := 3) hm hid (by decide); intro hm';
                     sym => fsteps_nogrp; ftactic => exact hCpRet hm'))
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKCp) (by decide) (by
          assumption))⟩
      · ftactic => exact ⟨rfl, Or.inr (bv64_eq_zext32_toNat (k := stepKDir) (by decide) (by
          assumption))⟩
      · ftactic =>
        -- `VEC`
        have hNeCp := bv64_ne_zext32_toNat (k := stepKCp) (by decide) (by assumption)
        apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk hLenEq
          (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR _
        apply wp_call_stepv_real_info (posBv := p4) hReal hLenEq hBufR; intro ri hri
        apply wp_fields_check_ri (hri.imp id fun h => h.2) hRet0; intro hLeRi
        apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := ri >>> 32#64)
          (Or.inr hLeRi) hBufR hRet0
        exact wp_fields_store_a0_ret1 hm hid (hOk := hRet1SetRef rf hNeCp (hMsEq ▸ hIdR))
      · ftactic =>
        -- `AX2`
        have hNeCp := bv64_ne_zext32_toNat (k := stepKCp) (by decide) (by assumption)
        apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk hLenEq
          (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR hp4
        apply wp_fields_ax2_opt_arg hRef hLenEq hp4 hMsLe hMax hBufR hBuf hRet0; intro pa hPaLe
        apply wp_call_stepv_skip_ws (posBv := pa) hSkipWs hLenEq (Or.inr hPaLe) hBufR; intro p5 _
        apply wp_call_stepv_match_chunk (posBv := p5) hChunk hLenEq hBufR; intro p6 hp6
        apply wp_call_stepv_skip_ws (posBv := p6) hSkipWs hLenEq (stepv_in_of_chunk_f hMax hp6)
          hBufR; intro p7 hp7
        apply wp_fields_ax2_opt_arg hRef hLenEq (hp7.elim Or.inl fun h => Or.inr h.2.1) hMsLe hMax
          hBufR hBuf hRet0; intro pb hPbLe
        apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := pb) (Or.inr hPbLe)
          hBufR hRet0
        exact wp_fields_store_a0_ret1 hm hid (hOk := hRet1SetRef rf hNeCp (hMsEq ▸ hIdR))
      · ftactic =>
        -- `SURF_POS1 || CRV_POS1`
        have hNeCp := bv64_ne_zext32_toNat (k := stepKCp) (by decide) (by assumption)
        have hNeVec := bv64_ne_zext32_toNat (k := stepKVec) (by decide) (by assumption)
        have hNeAx2 := bv64_ne_zext32_toNat (k := stepKAx2) (by decide) (by assumption)
        apply wp_join_group (ts := []) (P := fun () ml => ml = m)
        · intro _ _ ml hml; rw [hml]; try dsimp only [Blocks.get]
          apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk
            hLenEq (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR _
          apply wp_call_stepv_real_info (posBv := p4) hReal hLenEq hBufR; intro ri hri
          apply wp_fields_check_ri (hri.imp id fun h => h.2) hRet0; intro hLeRi
          apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := ri >>> 32#64)
            (Or.inr hLeRi) hBufR hRet0
          exact wp_fields_store_a0_ret1 hm hid (hOk := hRet1SetRef rf hNeCp (hMsEq ▸ hIdR))
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic => exact rfl
            · ftactic => exact rfl
            · ftactic =>
              -- `SURF_POS2 || CRV_POS2`
              have hNeSP1 := bv64_ne_zext32_toNat (k := stepKSurfPos1) (by decide) (by assumption)
              have hNeCP1 := bv64_ne_zext32_toNat (k := stepKCrvPos1) (by decide) (by assumption)
              apply wp_join_group (ts := []) (P := fun () ml => ml = m)
              · intro _ _ ml hml; rw [hml]; try dsimp only [Blocks.get]
                apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk
                  hLenEq (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR _
                apply wp_call_stepv_real_info (posBv := p4) hReal hLenEq hBufR; intro r1 hr1
                apply wp_fields_check_ri (hr1.imp id fun h => h.2) hRet0; intro hLe1
                apply wp_fields_comma_ws_real (posBv := r1 >>> 32#64) hSkipWs hChunk hReal
                  hLenEq hLe1 hMax hBufR; intro r2 hr2
                apply wp_fields_check_ri hr2 hRet0; intro hLe2
                apply wp_call_stepv_skip_ws (posBv := r2 >>> 32#64) hSkipWs hLenEq
                  (Or.inr hLe2) hBufR; intro p8 _
                apply wp_join_group (ts := [i64]) (P := fun (_p9, ()) ml9 => ml9 = m)
                · rintro _ ⟨p9, ⟨⟩⟩ ml9 hml9; rw [hml9]; try dsimp only [Blocks.get]
                  apply wp_fields_match_close hChunk hLenEq hBufR hRet0
                  exact wp_fields_store_a0_ret1 hm hid
                    (hOk := hRet1SetRef rf hNeCp (hMsEq ▸ hIdR))
                · intro J9 hJ9
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hp8Lt : p8.toNat < raw.length := by omega
                      apply wp_load8_buf hBuf hp8Lt
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have h1 := bv64_add1_f (x := p8) (by omega)
                          apply wp_call_stepv_skip_ws (posBv := p8 + 1) hSkipWs hLenEq
                            (Or.inr (by omega)) hBufR; intro pb _
                          apply wp_call_stepv_bool_info (posBv := pb) hBool hLenEq
                            hBufR; intro bi hbi
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0
                            · ftactic =>
                              rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                              · exact absurd h0 (by assumption)
                              · apply wp_call_stepv_skip_ws (posBv := bi >>> 2#64)
                                  hSkipWs hLenEq (Or.inr (by omega)) hBufR
                                intro p9' _; exact hJ9 (p9', ()) m rfl
                        · ftactic => exact rfl
                    all_goals (ftactic => exact rfl)
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => exact rfl
                  · ftactic => exact rfl
                  · ftactic =>
                    -- `SURF_CONE`
                    apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs
                      hChunk hLenEq (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR _
                    apply wp_call_stepv_real_info (posBv := p4) hReal hLenEq hBufR; intro r0 hr0
                    apply wp_fields_check_ri (hr0.imp id fun h => h.2) hRet0; intro hLe0
                    apply wp_fields_comma_ws_real (posBv := r0 >>> 32#64) hSkipWs hChunk hReal
                      hLenEq hLe0 hMax hBufR; intro ang hang
                    apply wp_fields_check_ri hang hRet0; intro hLeAng
                    apply wp_fields_close_paren hSkipWs hChunk hLenEq
                      (posBv := ang >>> 32#64) (Or.inr hLeAng) hBufR hRet0
                    exact wp_fields_store_a0_ret1 hm hid
                      (hOk := hRet1SetRef rf hNeCp (hMsEq ▸ hIdR))
                  · ftactic =>
                    -- `CRV_POLY`
                    have hNoRef := geom_not_ref_kind hNeVec hNeAx2 hNeSP1 hNeCP1
                      (bv64_ne_zext32_toNat (k := stepKSurfPos2) (by decide) (by assumption))
                      (bv64_ne_zext32_toNat (k := stepKCrvPos2) (by decide) (by assumption))
                      (bv64_ne_zext32_toNat (k := stepKSurfCone) (by decide) (by assumption))
                    clear hRet1SetRef hMask32 hBool hReal hNeVec hNeAx2 hNeSP1 hNeCP1
                    apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                      (Or.inr (by omega)) hBufR; intro p1 hp1
                    apply wp_call_stepv_match_chunk (posBv := p1) hChunk hLenEq hBufR; intro p2 hp2
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0
                      · ftactic =>
                        have hp2Le : p2.toNat ≤ raw.length :=
                          (stepv_in_of_chunk_f hMax hp2).elim (fun h => absurd h (by assumption)) id
                        floop_inv
                          (inv := fun (p, _cnt, dn, ()) ml =>
                            ml = m ∧ p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
                            (dn = 1 → p.toNat < raw.length))
                          (μ := fun (p, _, dn, ()) =>
                            (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
                        · fjump; exact ⟨rfl, hp2Le, Or.inl rfl, fun h => absurd h (by decide)⟩
                        · rename_i hM hpLe hDn hDnLt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hdn0 : dn = 0 := by assumption
                              apply wp_call_stepv_parse_ref (posBv := p) hRef hLenEq (Or.inr hpLe)
                                hMsLe hBufR; intro rf hrf
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hRet0
                                · ftactic =>
                                  rcases hrf with h0 | ⟨hGtR, hLeR, _, _⟩
                                  · exact absurd h0 (by assumption)
                                  · apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs
                                      hLenEq (Or.inr hLeR) hBufR; intro p3 hp3
                                    apply wp_fields_comma_rparen_step (p3Bv := p3) (dnBv := dn)
                                      hLenEq hBuf hRet0
                                    · intro hp3Lt
                                      have hp3Ge : (rf >>> 32#64).toNat ≤ p3.toNat := by
                                        rcases hp3 with rfl | ⟨hGe, _, _⟩
                                        · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                                          omega
                                        · exact hGe
                                      have h1 : (p3 + 1#64).toNat = p3.toNat + 1 :=
                                        bv64_add1_f (x := p3) (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          change (raw.length - (p3 + 1#64).toNat) * 2 + _ < _
                                          rw [h1, hdn0]; simp; omega
                                        · ftactic =>
                                          exact ⟨rfl, by omega, hDn,
                                            fun h => by rw [hdn0] at h; exact absurd h (by decide)⟩
                                    · intro hp3Lt
                                      have hp3Ge : (rf >>> 32#64).toNat ≤ p3.toNat := by
                                        rcases hp3 with rfl | ⟨hGe, _, _⟩
                                        · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                                          omega
                                        · exact hGe
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          change (raw.length - p3.toNat) * 2 + _ < _
                                          rw [hdn0]; simp; omega
                                        · ftactic =>
                                          exact ⟨rfl, by omega, Or.inr rfl, fun _ => hp3Lt⟩
                            · ftactic => exact hRet0
                            · ftactic =>
                              have hpLt : p.toNat < raw.length :=
                                hDnLt (hDn.resolve_left (by assumption))
                              have hp1 := bv64_add1_f (x := p) (by omega)
                              apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := p + 1)
                                (Or.inr (by omega)) hBufR hRet0
                              exact hRet1NoRef hNeCp hNoRef
                  · ftactic =>
                    exact hRet1NoRef hNeCp (geom_not_ref_kind hNeVec hNeAx2 hNeSP1 hNeCP1
                      (bv64_ne_zext32_toNat (k := stepKSurfPos2) (by decide) (by assumption))
                      (bv64_ne_zext32_toNat (k := stepKCrvPos2) (by decide) (by assumption))
                      (bv64_ne_zext32_toNat (k := stepKSurfCone) (by decide) (by assumption)))

/-- 21. `brep_stepv_parse_topo_fields_wp`. -/
public theorem brep_stepv_parse_topo_fields_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hBool : Γ.Has "brep_stepv_bool_info" brepStepvBoolInfoSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hNameC : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec) :
    ∀ xs m Q X, brepStepvParseTopoFieldsSpec xs m Q X →
      Func.wp Γ brep_stepv_parse_topo_fields.body xs m Q X := by
  dsimp [brep_stepv_parse_topo_fields]
  rintro ⟨descPtr, idBv, kindBv, argStBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hBuf := stepv_state_buf hm
  obtain ⟨RBuf, hBufR⟩ := stepv_state_as_buf hm
  have hLt64 := bv64_maxLen_lt_f
  have hMsLt64 := bv64_maxSlots_lt_f
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := bv64_ofNat_toNat_sv (by omega)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms := bv64_ofNat_toNat_sv (by omega)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  have hArg1 : (argStBv + (1 : BitVec 64)).toNat = argStBv.toNat + 1 := bv64_add1_f (by omega)
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 ws m (Or.inl rfl) hWsLen (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl rfl rfl (fun h => by cases h) hm
  have hMask32 : ∀ (rf : BitVec 64), (rf &&& 0xFFFFFFFF#64).toNat < ms →
      ((rf &&& 0xFFFFFFFF#64).truncate 32).toNat < ms := by
    intro rf hlt
    rw [bv64_trunc32_toNat_sv (by unfold stepVMaxSlots at hMsMax; omega)]; exact hlt
  have hBit1 : ∀ (bi : BitVec 64),
      (((bi >>> (1 : BitVec 64)) &&& (1 : BitVec 64)).truncate 32).toNat ≤ 1 := by
    intro bi; c0_grind
  have hRet1Bool : ∀ (rf bi : BitVec 64)
      (hK : kindBv.toNat = stepKOcs ∨ kindBv.toNat = stepKFob ∨
            kindBv.toNat = stepKFb ∨ kindBv.toNat = stepKOe),
      (rf &&& 0xFFFFFFFF#64).toNat < ms →
      let v0 := (rf &&& 0xFFFFFFFF#64).truncate 32
      let v1 := ((bi >>> (1 : BitVec 64)) &&& 1).truncate 32
      ∀ (m2 : Mem 64),
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
          ((ws.set (8 * idBv.toNat + 3) v0).set (8 * idBv.toNat + 4) v1) ⋆ R) m2 →
        Q (1#64, ()) m2 := by
    intro rf bi hK hIdR v0 v1 m2 hm2
    have hS := slot_set_a0_a1_ok (v0 := v0) (v1 := v1) hWsLen hid
    refine hQ 1#64 _ m2 (Or.inr rfl) hS.1
      (fun j _ => slot_set2_preserves_aux1 (by decide) (by decide) j)
      hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 (fun _ => ?_) hm2
    refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hIdR),
      fun h => by rcases hK with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide)),
      fun h => by rcases hK with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide)),
      fun _ => (by rw [hS.2.2.2.2.2.2]; exact hBit1 bi),
      fun h => absurd (by
        rcases hK with h0 | h0 | h0 | h0
        · right; right; right; right; right; right; right; left; exact h0
        · right; right; right; right; right; right; right; right; left; exact h0
        · right; right; right; right; right; right; right; right; right; left; exact h0
        · right; right; right; right; right; right; right; right; right; right; left; exact h0) h⟩
  unfold Func.wp brep_stepv_parse_topo_fields_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  -- 1. `VP || VL || MSB || SURF_PLANE`
  apply wp_join_group (ts := [])
    (P := fun () ml => ml = m ∧
      (kindBv.toNat = stepKVp ∨ kindBv.toNat = stepKVl ∨ kindBv.toNat = stepKMsb ∨
       kindBv.toNat = stepKSurfPlane))
  · intro _ _ ml ⟨hml, hK1⟩; rw [hml]; try dsimp only [Blocks.get]
    apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
      (Or.inr (by omega)) hBufR; intro p1 hp1
    apply wp_call_stepv_parse_ref (posBv := p1) hRef hLenEq
      (hp1.elim Or.inl fun h => Or.inr h.2) hMsLe hBufR; intro rf hrf
    sym =>
      fsteps_nogrp
      · ftactic => exact hRet0
      · ftactic =>
        rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
        · exact absurd h0 (by assumption)
        · apply wp_fields_close_paren hSkipWs hChunk hLenEq (Or.inr hLeR) hBufR hRet0
          sym => fsteps_nogrp; ftactic =>
          apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
          sym => fsteps_nogrp; ftactic =>
          have hS := slot_set_a0_ok (v0 := (rf &&& 0xFFFFFFFF#64).truncate 32) hWsLen hid
          rw [hMsEq] at hIdR
          refine hQ 1#64 _ _ (Or.inr rfl) hS.1
            (fun j _ => slot_set_preserves_aux1 (by decide) j)
            hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm1
          intro _
          refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hIdR),
            fun h => by rcases hK1 with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by
              decide)),
            fun h => by rcases hK1 with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by
              decide)),
            fun h => by rcases hK1 with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by
              decide)),
            fun h => absurd (by
              rcases hK1 with h0 | h0 | h0 | h0
              · left; exact h0
              · right; left; exact h0
              · right; right; left; exact h0
              · right; right; right; left; exact h0) h⟩
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKVp) (by decide) (by
          assumption))⟩
      · ftactic =>
        exact ⟨rfl, Or.inr (Or.inl (bv64_eq_zext32_toNat (k := stepKVl) (by decide) (by
          assumption)))⟩
      · ftactic =>
        exact ⟨rfl, Or.inr (Or.inr (Or.inl (bv64_eq_zext32_toNat (k := stepKMsb) (by decide) (by
          assumption))))⟩
      · ftactic =>
        exact ⟨rfl, Or.inr (Or.inr (Or.inr (bv64_eq_zext32_toNat (k := stepKSurfPlane) (by decide)
          (by assumption))))⟩
      · ftactic =>
        -- `BWV`
        have hKBwv := bv64_eq_zext32_toNat (k := stepKBwv) (by decide) (by assumption)
        apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk hLenEq
          (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR hp4
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0
          · ftactic => exact hRet0
          · ftactic =>
            have hp4Lt : p4.toNat < raw.length := by omega
            apply wp_load8_buf hBuf hp4Lt
            sym =>
              fsteps_nogrp
              · ftactic => exact hRet0
              · ftactic =>
                apply wp_fields_parens_close hSkipPar hSkipWs hChunk hLenEq hBufR hRet0
                sym => fsteps_nogrp; ftactic =>
                apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                sym => fsteps_nogrp; ftactic =>
                apply wp_store_slot (f := 5) hm1 hid (by decide); intro hm2
                sym => fsteps_nogrp; ftactic =>
                have hS := slot_set_a0_a2_ok
                  (v0 := (rf &&& 0xFFFFFFFF#64).truncate 32) (v2 := p4.truncate 32) hWsLen hid
                have hTr : (p4.truncate 32).toNat = p4.toNat :=
                  bv64_trunc32_toNat_sv (by unfold stepVMaxLen at hMax; omega)
                rw [hMsEq] at hIdR
                refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                  (fun j _ => slot_set2_preserves_aux1 (by decide) (by decide) j)
                  hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm2
                intro _
                refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hIdR),
                  fun h => (by rw [hKBwv] at h; exact absurd h (by decide)),
                  fun _ => (by rw [hS.2.2.2.2.2.2, hTr]; omega),
                  fun h => (by rw [hKBwv] at h; exact absurd h (by decide)),
                  fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKBwv))))) h⟩
      · ftactic =>
        -- `CS || EL`
        have hNeVp := bv64_ne_zext32_toNat (k := stepKVp) (by decide) (by assumption)
        have hNeVl := bv64_ne_zext32_toNat (k := stepKVl) (by decide) (by assumption)
        have hNeMsb := bv64_ne_zext32_toNat (k := stepKMsb) (by decide) (by assumption)
        have hNePl := bv64_ne_zext32_toNat (k := stepKSurfPlane) (by decide) (by assumption)
        have hNeBwv := bv64_ne_zext32_toNat (k := stepKBwv) (by decide) (by assumption)
        apply wp_join_group (ts := [])
          (P := fun () ml => ml = m ∧ (kindBv.toNat = stepKCs ∨ kindBv.toNat = stepKEl))
        · intro _ _ ml ⟨hml, hKCs⟩; rw [hml]; try dsimp only [Blocks.get]
          apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
            (Or.inr (by omega)) hBufR; intro p1 hp1
          sym =>
            fsteps_nogrp
            · ftactic => exact hRet0
            · ftactic => exact hRet0
            · ftactic =>
              rcases hp1 with hE | ⟨_, hLe1⟩
              · exact absurd hE (by assumption)
              · have hp1Lt : p1.toNat < raw.length := by omega
                apply wp_load8_buf hBuf hp1Lt
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet0
                  · ftactic =>
                    apply wp_fields_parens_close hSkipPar hSkipWs hChunk hLenEq hBufR hRet0
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_store_slot (f := 5) hm hid (by decide); intro hm1
                    sym => fsteps_nogrp; ftactic =>
                    have hS := slot_set_a2_ok (v2 := p1.truncate 32) hWsLen hid
                    have hTr : (p1.truncate 32).toNat = p1.toNat :=
                      bv64_trunc32_toNat_sv (by unfold stepVMaxLen at hMax; omega)
                    refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                      (fun j _ => slot_set_preserves_aux1 (by decide) j)
                      hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm1
                    intro _
                    refine ⟨fun h => (by
                      rcases hKCs with h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide))),
                      fun h => (by rcases hKCs with h0 | h0 <;> (rw [h0] at h; exact absurd h (by
                        decide))),
                      fun _ => (by rw [hS.2.2.2.2.2, hTr]; omega),
                      fun h => (by rcases hKCs with h0 | h0 <;> (rw [h0] at h; exact absurd h (by
                        decide))),
                      fun h => absurd (by
                        rcases hKCs with h0 | h0
                        · right; right; right; right; right; left; exact h0
                        · right; right; right; right; right; right; left; exact h0) h⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKCs) (by decide) (by assumption))⟩
            · ftactic =>
              exact ⟨rfl, Or.inr (bv64_eq_zext32_toNat (k := stepKEl) (by decide) (by assumption))⟩
            · ftactic =>
              -- `OCS`
              have hKOcs := bv64_eq_zext32_toNat (k := stepKOcs) (by decide) (by assumption)
              apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                (Or.inr (by omega)) hBufR; intro p1 hp1
              apply wp_call_stepv_match_chunk (posBv := p1) hChunk hLenEq hBufR; intro p2 hp2
              apply wp_call_stepv_skip_ws (posBv := p2) hSkipWs hLenEq
                (stepv_in_of_chunk_f hMax hp2) hBufR; intro p3 hp3
              apply wp_call_stepv_match_chunk (posBv := p3) hChunk hLenEq hBufR; intro p4 hp4
              apply wp_call_stepv_parse_ref (posBv := p4) hRef hLenEq
                (stepv_in_of_chunk_f hMax hp4) hMsLe hBufR; intro rf hrf
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0
                · ftactic =>
                  rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
                  · exact absurd h0 (by assumption)
                  · apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs hLenEq
                      (Or.inr hLeR) hBufR; intro p5 hp5
                    apply wp_call_stepv_match_chunk (posBv := p5) hChunk hLenEq hBufR
                    intro p6 hp6
                    apply wp_call_stepv_skip_ws (posBv := p6) hSkipWs hLenEq
                      (stepv_in_of_chunk_f hMax hp6) hBufR; intro p7 hp7
                    apply wp_call_stepv_bool_info (posBv := p7) hBool hLenEq hBufR; intro bi hbi
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0
                      · ftactic =>
                        rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                        · exact absurd h0 (by assumption)
                        · apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := bi >>> 2#64)
                            (Or.inr (by omega)) hBufR hRet0
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                          sym => fsteps_nogrp; ftactic =>
                            exact hRet1Bool rf bi (Or.inl hKOcs) (hMsEq ▸ hIdR) _ hm2
            · ftactic =>
              -- `FOB || FB`
              have hNeCs := bv64_ne_zext32_toNat (k := stepKCs) (by decide) (by assumption)
              have hNeEl := bv64_ne_zext32_toNat (k := stepKEl) (by decide) (by assumption)
              have hNeOcs := bv64_ne_zext32_toNat (k := stepKOcs) (by decide) (by assumption)
              apply wp_join_group (ts := [])
                (P := fun () ml => ml = m ∧ (kindBv.toNat = stepKFob ∨ kindBv.toNat = stepKFb))
              · intro _ _ ml ⟨hml, hKFb⟩; rw [hml]; try dsimp only [Blocks.get]
                apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs hChunk
                  hLenEq (by omega) hMsLe hMax hBufR hRet0; intro rf p4 hIdR _
                apply wp_call_stepv_bool_info (posBv := p4) hBool hLenEq hBufR; intro bi hbi
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet0
                  · ftactic =>
                    rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                    · exact absurd h0 (by assumption)
                    · apply wp_fields_close_paren hSkipWs hChunk hLenEq (posBv := bi >>> 2#64)
                        (Or.inr (by omega)) hBufR hRet0
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                      sym => fsteps_nogrp; ftactic =>
                        exact hRet1Bool rf bi (hKFb.elim (fun h => Or.inr (Or.inl h))
                          (fun h => Or.inr (Or.inr (Or.inl h)))) (hMsEq ▸ hIdR) _ hm2
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKFob) (by decide) (by
                      assumption))⟩
                  · ftactic =>
                    exact ⟨rfl, Or.inr (bv64_eq_zext32_toNat (k := stepKFb) (by decide) (by
                      assumption))⟩
                  · ftactic =>
                    -- `OE`
                    have hKOe := bv64_eq_zext32_toNat (k := stepKOe) (by decide) (by assumption)
                    apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                      (Or.inr (by omega)) hBufR; intro p1 hp1
                    apply wp_call_stepv_match_chunk (posBv := p1) hChunk hLenEq hBufR; intro p2 hp2
                    apply wp_call_stepv_skip_ws (posBv := p2) hSkipWs hLenEq
                      (stepv_in_of_chunk_f hMax hp2) hBufR; intro p3 hp3
                    apply wp_call_stepv_match_chunk (posBv := p3) hChunk hLenEq hBufR; intro p4 hp4
                    apply wp_call_stepv_skip_ws (posBv := p4) hSkipWs hLenEq
                      (stepv_in_of_chunk_f hMax hp4) hBufR; intro p5 hp5
                    apply wp_call_stepv_match_chunk (posBv := p5) hChunk hLenEq hBufR; intro p6 hp6
                    apply wp_call_stepv_skip_ws (posBv := p6) hSkipWs hLenEq
                      (stepv_in_of_chunk_f hMax hp6) hBufR; intro p7 hp7
                    apply wp_call_stepv_match_chunk (posBv := p7) hChunk hLenEq hBufR; intro p8 hp8
                    apply wp_call_stepv_parse_ref (posBv := p8) hRef hLenEq
                      (stepv_in_of_chunk_f hMax hp8) hMsLe hBufR; intro rf hrf
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0
                      · ftactic =>
                        rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
                        · exact absurd h0 (by assumption)
                        · apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs hLenEq
                            (Or.inr hLeR) hBufR; intro p9 hp9
                          apply wp_call_stepv_match_chunk (posBv := p9) hChunk hLenEq hBufR
                          intro p10 hp10
                          apply wp_call_stepv_skip_ws (posBv := p10) hSkipWs hLenEq
                            (stepv_in_of_chunk_f hMax hp10) hBufR; intro p11 hp11
                          apply wp_call_stepv_bool_info (posBv := p11) hBool hLenEq hBufR
                          intro bi hbi
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0
                            · ftactic =>
                              rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                              · exact absurd h0 (by assumption)
                              · apply wp_fields_close_paren hSkipWs hChunk hLenEq
                                  (posBv := bi >>> 2#64) (Or.inr (by omega)) hBufR hRet0
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                                sym => fsteps_nogrp; ftactic =>
                                  exact hRet1Bool rf bi (Or.inr (Or.inr (Or.inr hKOe)))
                                    (hMsEq ▸ hIdR) _ hm2
                  · ftactic =>
                    -- `EC`
                    have hKEc := bv64_eq_zext32_toNat (k := stepKEc) (by decide) (by assumption)
                    apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                      (Or.inr (by omega)) hBufR; intro p1 hp1
                    apply wp_call_stepv_parse_ref (posBv := p1) hRef hLenEq
                      (hp1.elim Or.inl fun h => Or.inr h.2) hMsLe hBufR; intro r1 hr1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0
                      · ftactic =>
                        rcases hr1 with h0 | ⟨_, hLe1, _, hId1⟩
                        · exact absurd h0 (by assumption)
                        · apply wp_call_stepv_skip_ws (posBv := r1 >>> 32#64) hSkipWs hLenEq
                            (Or.inr hLe1) hBufR; intro p2 hp2
                          apply wp_call_stepv_match_chunk (posBv := p2) hChunk hLenEq hBufR
                          intro p3 hp3
                          apply wp_call_stepv_parse_ref (posBv := p3) hRef hLenEq
                            (stepv_in_of_chunk_f hMax hp3) hMsLe hBufR; intro r2 hr2
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0
                            · ftactic =>
                              rcases hr2 with h0 | ⟨_, hLe2, _, hId2⟩
                              · exact absurd h0 (by assumption)
                              · apply wp_call_stepv_skip_ws (posBv := r2 >>> 32#64) hSkipWs
                                  hLenEq (Or.inr hLe2) hBufR; intro p4 hp4
                                apply wp_call_stepv_match_chunk (posBv := p4) hChunk hLenEq
                                  hBufR; intro p5 hp5
                                apply wp_call_stepv_parse_ref (posBv := p5) hRef hLenEq
                                  (stepv_in_of_chunk_f hMax hp5) hMsLe hBufR; intro r3 hr3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hRet0
                                  · ftactic =>
                                    rcases hr3 with h0 | ⟨_, hLe3, _, hId3⟩
                                    · exact absurd h0 (by assumption)
                                    · apply wp_call_stepv_skip_ws (posBv := r3 >>> 32#64)
                                        hSkipWs hLenEq (Or.inr hLe3) hBufR; intro p6 hp6
                                      apply wp_call_stepv_match_chunk (posBv := p6) hChunk
                                        hLenEq hBufR; intro p7 hp7
                                      apply wp_call_stepv_skip_ws (posBv := p7) hSkipWs
                                        hLenEq (stepv_in_of_chunk_f hMax hp7) hBufR
                                      intro p8 hp8
                                      apply wp_call_stepv_bool_info (posBv := p8) hBool
                                        hLenEq hBufR; intro bi hbi
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hRet0
                                        · ftactic =>
                                          rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                                          · exact absurd h0 (by assumption)
                                          · apply wp_fields_close_paren hSkipWs hChunk hLenEq
                                              (posBv := bi >>> 2#64) (Or.inr (by omega)) hBufR hRet0
                                            sym => fsteps_nogrp; ftactic =>
                                            apply wp_store_slot (f := 3) hm hid (by decide)
                                            intro hm1; sym => fsteps_nogrp; ftactic =>
                                            apply wp_store_slot (f := 4) hm1 hid (by decide)
                                            intro hm2; sym => fsteps_nogrp; ftactic =>
                                            apply wp_store_slot (f := 5) hm2 hid (by decide)
                                            intro hm3; sym => fsteps_nogrp; ftactic =>
                                            have hS := slot_set_a0_a1_a2_ok
                                              (v0 := (r1 &&& 0xFFFFFFFF#64).truncate 32)
                                              (v1 := (r2 &&& 0xFFFFFFFF#64).truncate 32)
                                              (v2 := (r3 &&& 0xFFFFFFFF#64).truncate 32)
                                              hWsLen hid
                                            rw [hMsEq] at hId1 hId2 hId3
                                            refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                                              (fun j _ => slot_set3_preserves_aux1 (by decide)
                                                (by decide) (by decide) j)
                                              hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm3
                                            intro _
                                            refine ⟨fun _ => (by
                                                rw [hS.2.2.2.2.2.1]; exact hMask32 r1 hId1),
                                              fun _ => ⟨(by
                                                  rw [hS.2.2.2.2.2.2.1]
                                                  exact hMask32 r2 hId2),
                                                (by
                                                  rw [hS.2.2.2.2.2.2.2]
                                                  exact hMask32 r3 hId3)⟩,
                                              fun h => (by rw [hKEc] at h; exact absurd h (by
                                                decide)),
                                              fun h => (by rw [hKEc] at h; exact absurd h (by
                                                decide)),
                                              fun h => absurd
                                                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                                  (Or.inr (Or.inr (Or.inr (Or.inr
                                                    (Or.inr (Or.inr hKEc))))))))))) h⟩
                  · ftactic =>
                    -- fallthrough `return 1`
                    have hNeFob := bv64_ne_zext32_toNat (k := stepKFob) (by decide) (by assumption)
                    have hNeFb := bv64_ne_zext32_toNat (k := stepKFb) (by decide) (by assumption)
                    have hNeOe := bv64_ne_zext32_toNat (k := stepKOe) (by decide) (by assumption)
                    have hNeEc := bv64_ne_zext32_toNat (k := stepKEc) (by decide) (by assumption)
                    refine hQ 1#64 ws m (Or.inr rfl) hWsLen (fun _ _ => rfl)
                      (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl ?_ hm
                    intro _
                    refine ⟨fun h => ?_, fun h => absurd h hNeEc, fun h => ?_, fun h => ?_,
                      fun _ => ⟨rfl, rfl, rfl⟩⟩
                    · rcases h with h | h | h | h | h | h | h | h | h | h <;> first
                      | exact absurd h hNeVp | exact absurd h hNeVl | exact absurd h hNeMsb
                      | exact absurd h hNePl | exact absurd h hNeBwv | exact absurd h hNeOcs
                      | exact absurd h hNeFob | exact absurd h hNeFb | exact absurd h hNeOe
                      | exact absurd h hNeEc
                    · rcases h with h | h | h <;> first
                      | exact absurd h hNeBwv | exact absurd h hNeCs | exact absurd h hNeEl
                    · rcases h with h | h | h | h <;> first
                      | exact absurd h hNeOcs | exact absurd h hNeFob
                      | exact absurd h hNeFb | exact absurd h hNeOe

/-- 22. `brep_stepv_parse_root_fields_wp`. -/
public theorem brep_stepv_parse_root_fields_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hU64End : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hBool : Γ.Has "brep_stepv_bool_info" brepStepvBoolInfoSpec)
    (hKwEnd : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hNameC : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec) :
    ∀ xs m Q X, brepStepvParseRootFieldsSpec xs m Q X →
      Func.wp Γ brep_stepv_parse_root_fields.body xs m Q X := by
  dsimp [brep_stepv_parse_root_fields]
  rintro ⟨descPtr, idBv, kindBv, argStBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hid, hArg, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hBuf := stepv_state_buf hm
  obtain ⟨RBuf, hBufR⟩ := stepv_state_as_buf hm
  have hLt64 := bv64_maxLen_lt_f
  have hMsLt64 := bv64_maxSlots_lt_f
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := bv64_ofNat_toNat_sv (by omega)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms := bv64_ofNat_toNat_sv (by omega)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  have hArg1 : (argStBv + (1 : BitVec 64)).toNat = argStBv.toNat + 1 := bv64_add1_f (by omega)
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 ws m (Or.inl rfl) hWsLen (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rfl rfl rfl (fun h => by cases h) hm
  have hMask32 : ∀ (rf : BitVec 64), (rf &&& 0xFFFFFFFF#64).toNat < ms →
      ((rf &&& 0xFFFFFFFF#64).truncate 32).toNat < ms := by
    intro rf hlt
    rw [bv64_trunc32_toNat_sv (by unfold stepVMaxSlots at hMsMax; omega)]; exact hlt
  have hBit1 : ∀ (bi : BitVec 64),
      (((bi >>> (1 : BitVec 64)) &&& (1 : BitVec 64)).truncate 32).toNat ≤ 1 := by
    intro bi; c0_grind
  have hRet1Pair : ∀ (r1 r2 : BitVec 64)
      (hK : kindBv.toNat = stepKSdr ∨ kindBv.toNat = stepKRepmap ∨
            kindBv.toNat = stepKMapped ∨ kindBv.toNat = stepKCrvLine),
      (r1 &&& 0xFFFFFFFF#64).toNat < ms → (r2 &&& 0xFFFFFFFF#64).toNat < ms →
      let v0 := (r1 &&& 0xFFFFFFFF#64).truncate 32
      let v1 := (r2 &&& 0xFFFFFFFF#64).truncate 32
      ∀ (m2 : Mem 64),
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
          ((ws.set (8 * idBv.toNat + 3) v0).set (8 * idBv.toNat + 4) v1) ⋆ R) m2 →
        Q (1#64, ()) m2 := by
    intro r1 r2 hK hId1 hId2 v0 v1 m2 hm2
    have hS := slot_set_a0_a1_ok (v0 := v0) (v1 := v1) hWsLen hid
    refine hQ 1#64 _ m2 (Or.inr rfl) hS.1
      (fun j _ => slot_set2_preserves_aux1 (by decide) (by decide) j)
      hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 (fun _ => ?_) hm2
    refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 r1 hId1),
      fun _ => (by rw [hS.2.2.2.2.2.2]; exact hMask32 r2 hId2),
      fun h => by rcases hK with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide)),
      fun h => by rcases hK with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide)),
      fun h => absurd (by
        rcases hK with h0 | h0 | h0 | h0
        · right; right; left; exact h0
        · right; right; right; left; exact h0
        · right; right; right; right; left; exact h0
        · right; right; right; right; right; left; exact h0) h⟩
  unfold Func.wp brep_stepv_parse_root_fields_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      -- 1. `AF`
      have hKAf := bv64_eq_zext32_toNat (k := stepKAf) (by decide) (by assumption)
      apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
        (Or.inr (by omega)) hBufR; intro p1 hp1
      sym =>
        fsteps_nogrp
        · ftactic => exact hRet0
        · ftactic => exact hRet0
        · ftactic =>
          rcases hp1 with hE | ⟨_, hLe1⟩
          · exact absurd hE (by assumption)
          · have hp1Lt : p1.toNat < raw.length := by omega
            apply wp_load8_buf hBuf hp1Lt
            sym =>
              fsteps_nogrp
              · ftactic => exact hRet0
              · ftactic =>
                apply wp_call_stepv_skip_parens (posBv := p1) hSkipPar hLenEq hBufR
                intro p2 hp2
                apply wp_call_stepv_skip_ws (posBv := p2) hSkipWs hLenEq
                  (hp2.elim Or.inl fun h => Or.inr h.2) hBufR; intro p3 hp3
                apply wp_call_stepv_match_chunk (posBv := p3) hChunk hLenEq hBufR; intro p4 hp4
                apply wp_call_stepv_parse_ref (posBv := p4) hRef hLenEq
                  (stepv_in_of_chunk_f hMax hp4) hMsLe hBufR; intro rf hrf
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet0
                  · ftactic =>
                    rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
                    · exact absurd h0 (by assumption)
                    · apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs hLenEq
                        (Or.inr hLeR) hBufR; intro p5 hp5
                      apply wp_call_stepv_match_chunk (posBv := p5) hChunk hLenEq hBufR
                      intro p6 hp6
                      apply wp_call_stepv_skip_ws (posBv := p6) hSkipWs hLenEq
                        (stepv_in_of_chunk_f hMax hp6) hBufR; intro p7 hp7
                      apply wp_call_stepv_bool_info (posBv := p7) hBool hLenEq hBufR
                      intro bi hbi
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hRet0
                        · ftactic =>
                          rcases hbi with h0 | ⟨hBLe, hBSh, _⟩
                          · exact absurd h0 (by assumption)
                          · apply wp_fields_close_paren hSkipWs hChunk hLenEq
                              (posBv := bi >>> 2#64) (Or.inr (by omega)) hBufR hRet0
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_store_slot (f := 5) hm2 hid (by decide); intro hm3
                            sym => fsteps_nogrp; ftactic =>
                            have hS := slot_set_a0_a1_a2_ok
                              (v0 := (rf &&& 0xFFFFFFFF#64).truncate 32)
                              (v1 := ((bi >>> (1 : BitVec 64)) &&& 1).truncate 32)
                              (v2 := p1.truncate 32) hWsLen hid
                            have hTr : (p1.truncate 32).toNat = p1.toNat :=
                              bv64_trunc32_toNat_sv (by unfold stepVMaxLen at hMax; omega)
                            rw [hMsEq] at hIdR
                            refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                              (fun j _ => slot_set3_preserves_aux1 (by decide) (by decide)
                                (by decide) j)
                              hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm3
                            intro _
                            refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hIdR),
                              fun h => (by rw [hKAf] at h; exact absurd h (by decide)),
                              fun _ => (by rw [hS.2.2.2.2.2.2.2, hTr]; omega),
                              fun _ => (by rw [hS.2.2.2.2.2.2.1]; exact hBit1 bi),
                              fun h => absurd (Or.inl hKAf) h⟩
    · ftactic =>
      -- 2. `ABSR`
      have hKAb := bv64_eq_zext32_toNat (k := stepKAbsr) (by decide) (by assumption)
      apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
        (Or.inr (by omega)) hBufR; intro p1 hp1
      sym =>
        fsteps_nogrp
        · ftactic => exact hRet0
        · ftactic => exact hRet0
        · ftactic =>
          rcases hp1 with hE | ⟨_, hLe1⟩
          · exact absurd hE (by assumption)
          · have hp1Lt : p1.toNat < raw.length := by omega
            apply wp_load8_buf hBuf hp1Lt
            sym =>
              fsteps_nogrp
              · ftactic => exact hRet0
              · ftactic =>
                apply wp_call_stepv_skip_parens (posBv := p1) hSkipPar hLenEq hBufR
                intro p2 hp2
                apply wp_call_stepv_skip_ws (posBv := p2) hSkipWs hLenEq
                  (hp2.elim Or.inl fun h => Or.inr h.2) hBufR; intro p3 hp3
                apply wp_call_stepv_match_chunk (posBv := p3) hChunk hLenEq hBufR
                intro p4 hp4
                apply wp_call_stepv_parse_ref (posBv := p4) hRef hLenEq
                  (stepv_in_of_chunk_f hMax hp4) hMsLe hBufR; intro rf hrf
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet0
                  · ftactic =>
                    rcases hrf with h0 | ⟨_, hLeR, _, hIdR⟩
                    · exact absurd h0 (by assumption)
                    · apply wp_fields_close_paren hSkipWs hChunk hLenEq (Or.inr hLeR) hBufR hRet0
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_store_slot (f := 5) hm1 hid (by decide); intro hm2
                      sym => fsteps_nogrp; ftactic =>
                      have hS := slot_set_a0_a2_ok
                        (v0 := (rf &&& 0xFFFFFFFF#64).truncate 32)
                        (v2 := p1.truncate 32) hWsLen hid
                      have hTr : (p1.truncate 32).toNat = p1.toNat :=
                        bv64_trunc32_toNat_sv (by unfold stepVMaxLen at hMax; omega)
                      rw [hMsEq] at hIdR
                      refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                        (fun j _ => slot_set2_preserves_aux1 (by decide) (by decide) j)
                        hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm2
                      intro _
                      refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 rf hIdR),
                        fun h => (by rw [hKAb] at h; exact absurd h (by decide)),
                        fun _ => (by rw [hS.2.2.2.2.2.2, hTr]; omega),
                        fun h => (by rw [hKAb] at h; exact absurd h (by decide)),
                        fun h => absurd (Or.inr (Or.inl hKAb)) h⟩
    · ftactic =>
      -- 3. `SDR || REPMAP`, `MAPPED || CRV_LINE`, `SURF_CRV`, `APD`, `return 1`
      have hNeAf := bv64_ne_zext32_toNat (k := stepKAf) (by decide) (by assumption)
      have hNeAbsr := bv64_ne_zext32_toNat (k := stepKAbsr) (by decide) (by assumption)
      apply wp_join_group (ts := [])
        (P := fun () ml => ml = m ∧ (kindBv.toNat = stepKSdr ∨ kindBv.toNat = stepKRepmap))
      · intro _ _ ml ⟨hml, hKSr⟩; rw [hml]; try dsimp only [Blocks.get]
        apply wp_call_stepv_parse_ref (posBv := argStBv + 1) hRef hLenEq (Or.inr (by omega))
          hMsLe hBufR; intro r1 hr1
        sym =>
          fsteps_nogrp
          · ftactic => exact hRet0
          · ftactic =>
            rcases hr1 with h0 | ⟨_, hLe1, _, hId1⟩
            · exact absurd h0 (by assumption)
            · apply wp_call_stepv_skip_ws (posBv := r1 >>> 32#64) hSkipWs hLenEq
                (Or.inr hLe1) hBufR; intro p2 hp2
              apply wp_call_stepv_match_chunk (posBv := p2) hChunk hLenEq hBufR; intro p3 hp3
              apply wp_call_stepv_parse_ref (posBv := p3) hRef hLenEq
                (stepv_in_of_chunk_f hMax hp3) hMsLe hBufR; intro r2 hr2
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0
                · ftactic =>
                  rcases hr2 with h0 | ⟨_, hLe2, _, hId2⟩
                  · exact absurd h0 (by assumption)
                  · apply wp_fields_close_paren hSkipWs hChunk hLenEq (Or.inr hLe2) hBufR hRet0
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                    sym => fsteps_nogrp; ftactic =>
                      exact hRet1Pair r1 r2 (hKSr.elim Or.inl fun h => Or.inr (Or.inl h))
                        (hMsEq ▸ hId1) (hMsEq ▸ hId2) _ hm2
      · intro _ _
        sym =>
          fsteps_nogrp
          · ftactic =>
            exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKSdr) (by decide) (by assumption))⟩
          · ftactic =>
            exact ⟨rfl, Or.inr (bv64_eq_zext32_toNat (k := stepKRepmap) (by decide) (by
              assumption))⟩
          · ftactic =>
            -- `MAPPED || CRV_LINE`
            have hNeSdr := bv64_ne_zext32_toNat (k := stepKSdr) (by decide) (by assumption)
            have hNeRm := bv64_ne_zext32_toNat (k := stepKRepmap) (by decide) (by assumption)
            apply wp_join_group (ts := [])
              (P := fun () ml => ml = m ∧
                (kindBv.toNat = stepKMapped ∨ kindBv.toNat = stepKCrvLine))
            · intro _ _ ml ⟨hml, hKMl⟩; rw [hml]; try dsimp only [Blocks.get]
              apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                (Or.inr (by omega)) hBufR; intro p1 hp1
              apply wp_call_stepv_parse_ref (posBv := p1) hRef hLenEq
                (hp1.elim Or.inl fun h => Or.inr h.2) hMsLe hBufR; intro r1 hr1
              sym =>
                fsteps_nogrp
                · ftactic => exact hRet0
                · ftactic =>
                  rcases hr1 with h0 | ⟨_, hLe1, _, hId1⟩
                  · exact absurd h0 (by assumption)
                  · apply wp_call_stepv_skip_ws (posBv := r1 >>> 32#64) hSkipWs hLenEq
                      (Or.inr hLe1) hBufR; intro p2 hp2
                    apply wp_call_stepv_match_chunk (posBv := p2) hChunk hLenEq hBufR; intro p3 hp3
                    apply wp_call_stepv_parse_ref (posBv := p3) hRef hLenEq
                      (stepv_in_of_chunk_f hMax hp3) hMsLe hBufR; intro r2 hr2
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet0
                      · ftactic =>
                        rcases hr2 with h0 | ⟨_, hLe2, _, hId2⟩
                        · exact absurd h0 (by assumption)
                        · apply wp_fields_close_paren hSkipWs hChunk hLenEq (Or.inr hLe2) hBufR
                            hRet0
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_store_slot (f := 4) hm1 hid (by decide); intro hm2
                          sym => fsteps_nogrp; ftactic =>
                            exact hRet1Pair r1 r2
                              (hKMl.elim (fun h => Or.inr (Or.inr (Or.inl h)))
                                (fun h => Or.inr (Or.inr (Or.inr h))))
                              (hMsEq ▸ hId1) (hMsEq ▸ hId2) _ hm2
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact ⟨rfl, Or.inl (bv64_eq_zext32_toNat (k := stepKMapped) (by decide)
                    (by assumption))⟩
                · ftactic =>
                  exact ⟨rfl, Or.inr (bv64_eq_zext32_toNat (k := stepKCrvLine) (by decide)
                    (by assumption))⟩
                · ftactic =>
                  -- `SURF_CRV`
                  have hKSc := bv64_eq_zext32_toNat (k := stepKSurfCrv) (by decide) (by assumption)
                  apply wp_fields_name_ref_comma_ws (posBv := argStBv + 1) hNameC hRef hSkipWs
                    hChunk hLenEq (by omega) hMsLe hMax hBufR hRet0; intro r1 p4 hId1 hp4
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hRet0
                    · ftactic => exact hRet0
                    · ftactic =>
                      have hp4Lt : p4.toNat < raw.length := by omega
                      apply wp_load8_buf hBuf hp4Lt
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hRet0
                        · ftactic =>
                          apply wp_call_stepv_skip_parens (posBv := p4) hSkipPar hLenEq hBufR
                          intro p5 hp5
                          apply wp_call_stepv_skip_ws (posBv := p5) hSkipWs hLenEq
                            (hp5.elim Or.inl fun h => Or.inr h.2) hBufR; intro p6 _
                          apply wp_call_stepv_match_chunk (posBv := p6) hChunk hLenEq hBufR
                          intro p7 hp7
                          apply wp_call_stepv_skip_ws (posBv := p7) hSkipWs hLenEq
                            (stepv_in_of_chunk_f hMax hp7) hBufR; intro p8 _
                          apply wp_call_stepv_match_chunk (posBv := p8) hChunk hLenEq hBufR
                          intro p9 _
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0
                            · ftactic =>
                              apply wp_call_stepv_kw_end (posBv := p9) hKwEnd hLenEq hBufR
                              intro p10 _
                              apply wp_call_stepv_match_chunk (posBv := p10) hChunk hLenEq hBufR
                              intro p11 hp11
                              apply wp_fields_close_paren hSkipWs hChunk hLenEq
                                (stepv_in_of_chunk_f hMax hp11) hBufR hRet0
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_store_slot (f := 5) hm1 hid (by decide); intro hm2
                              sym => fsteps_nogrp; ftactic =>
                              have hS := slot_set_a0_a2_ok
                                (v0 := (r1 &&& 0xFFFFFFFF#64).truncate 32)
                                (v2 := p4.truncate 32) hWsLen hid
                              have hTr : (p4.truncate 32).toNat = p4.toNat :=
                                bv64_trunc32_toNat_sv (by unfold stepVMaxLen at hMax; omega)
                              rw [hMsEq] at hId1
                              refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                                (fun j _ => slot_set2_preserves_aux1 (by decide) (by decide) j)
                                hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm2
                              intro _
                              refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 r1 hId1),
                                fun h => (by rw [hKSc] at h; exact absurd h (by decide)),
                                fun _ => (by rw [hS.2.2.2.2.2.2, hTr]; omega),
                                fun h => (by rw [hKSc] at h; exact absurd h (by decide)),
                                fun h => absurd
                                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                    (Or.inr (Or.inl hKSc))))))) h⟩
                · ftactic =>
                  -- `APD`
                  have hKApd := bv64_eq_zext32_toNat (k := stepKApd) (by decide) (by assumption)
                  apply wp_call_stepv_skip_name_comma (posBv := argStBv + 1) hNameC hLenEq
                    (Or.inr (by omega)) hBufR; intro p1 hp1
                  apply wp_call_stepv_skip_name_comma (posBv := p1) hNameC hLenEq
                    (hp1.elim Or.inl fun h => Or.inr h.2) hBufR; intro p2 hp2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hRet0
                    · ftactic =>
                      apply wp_call_stepv_u64_end (posBv := p2) hU64End hLenEq hBufR; intro p3 hp3
                      apply wp_call_stepv_skip_ws (posBv := p3) hSkipWs hLenEq
                        (hp3.elim Or.inl fun h => Or.inr h.2.1) hBufR; intro p4 _
                      apply wp_call_stepv_match_chunk (posBv := p4) hChunk hLenEq hBufR
                      intro p5 hp5
                      apply wp_call_stepv_parse_ref (posBv := p5) hRef hLenEq
                        (stepv_in_of_chunk_f hMax hp5) hMsLe hBufR; intro r1 hr1
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hRet0
                        · ftactic =>
                          rcases hr1 with h0 | ⟨_, hLe1, _, hId1⟩
                          · exact absurd h0 (by assumption)
                          · apply wp_fields_close_paren hSkipWs hChunk hLenEq (Or.inr hLe1) hBufR
                              hRet0
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_store_slot (f := 3) hm hid (by decide); intro hm1
                            sym => fsteps_nogrp; ftactic =>
                            have hS := slot_set_a0_ok
                              (v0 := (r1 &&& 0xFFFFFFFF#64).truncate 32) hWsLen hid
                            rw [hMsEq] at hId1
                            refine hQ 1#64 _ _ (Or.inr rfl) hS.1
                              (fun j _ => slot_set_preserves_aux1 (by decide) j)
                              hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 ?_ hm1
                            intro _
                            refine ⟨fun _ => (by rw [hS.2.2.2.2.2.1]; exact hMask32 r1 hId1),
                              fun h => (by rw [hKApd] at h; exact absurd h (by decide)),
                              fun h => (by rw [hKApd] at h; exact absurd h (by decide)),
                              fun h => (by rw [hKApd] at h; exact absurd h (by decide)),
                              fun h => absurd
                                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                  (Or.inr (Or.inr hKApd))))))) h⟩
                · ftactic =>
                  -- fallthrough `return 1`
                  have hNeMp := bv64_ne_zext32_toNat (k := stepKMapped) (by decide) (by assumption)
                  have hNeLn := bv64_ne_zext32_toNat (k := stepKCrvLine) (by decide) (by assumption)
                  have hNeSc := bv64_ne_zext32_toNat (k := stepKSurfCrv) (by decide) (by assumption)
                  have hNeAp := bv64_ne_zext32_toNat (k := stepKApd) (by decide) (by assumption)
                  refine hQ 1#64 ws m (Or.inr rfl) hWsLen (fun _ _ => rfl)
                    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl ?_ hm
                  intro _
                  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => absurd h hNeAf,
                    fun _ => ⟨rfl, rfl, rfl⟩⟩
                  · rcases h with h | h | h | h | h | h | h | h <;> first
                    | exact absurd h hNeAf | exact absurd h hNeAbsr | exact absurd h hNeSdr
                    | exact absurd h hNeRm | exact absurd h hNeMp | exact absurd h hNeLn
                    | exact absurd h hNeSc | exact absurd h hNeAp
                  · rcases h with h | h | h | h <;> first
                    | exact absurd h hNeSdr | exact absurd h hNeRm
                    | exact absurd h hNeMp | exact absurd h hNeLn
                  · rcases h with h | h | h <;> first
                    | exact absurd h hNeAf | exact absurd h hNeAbsr | exact absurd h hNeSc

#assert_std3 bv64_eq_zext32_toNat
#assert_std3 bv64_ne_zext32_toNat
#assert_std3 stepv_state_props
#assert_std3 stepv_state_as_buf
#assert_std3 wp_load_desc_buf
#assert_std3 wp_load_desc_len
#assert_std3 wp_load_desc_slots
#assert_std3 wp_load_desc_ms
#assert_std3 wp_load_desc_flags
#assert_std3 wp_store_err_imm
#assert_std3 wp_store_err_var
#assert_std3 wp_load_slot0
#assert_std3 wp_load_slot
#assert_std3 wp_store_slot0
#assert_std3 wp_store_slot0_imm
#assert_std3 wp_store_slot
#assert_std3 wp_store_slot_imm
#assert_std3 wp_call_stepv_parse_geom_fields
#assert_std3 wp_call_stepv_parse_topo_fields
#assert_std3 wp_call_stepv_parse_root_fields
#assert_std3 stepv_in_of_chunk_f
#assert_std3 slot_set_preserves_other
#assert_std3 brep_stepv_parse_geom_fields_wp
#assert_std3 brep_stepv_parse_topo_fields_wp
#assert_std3 brep_stepv_parse_root_fields_wp

end LeanQbe.T.Examples.BRep.Proofs
