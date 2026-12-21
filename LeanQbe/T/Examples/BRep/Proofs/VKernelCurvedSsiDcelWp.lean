/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 DCEL Producer WP Proofs (`VKernelCurvedSsiDcelWp`, `4` Fns)

Proves WP specifications for the first four Stage V3 2D algebraic DCEL producer functions
and exports O(1) indexed DCEL buffer/record WP steppers reused by `VKernelCurvedSsiDcel2Wp`:
- `brep_vkssi_dcel_init_twins_wp` (fn 20a)
- `brep_vkssi_dcel_build_twins_stars_wp` (fn 20b)
- `brep_vkssi_dcel_sort_wire_stars_wp` (fn 21)
- `brep_vkssi_dcel_cycle_is_ccw_wp` (fn 22a)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. O(1) Bitwise & Indexed DCEL Buffer/Record WP Steppers -/

public theorem vkSsi_wp_and64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.and i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_or32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_and32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (a, b, ()) } k) m := hk

public theorem vkSsi_dcel_outEU_open
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64}
    {heCap cycCap faceCap : Nat} {euWs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap euWs ⋆ F) m) :
    heCap ≤ vkAlgMaxCount ∧ cycCap ≤ vkAlgMaxCount ∧ faceCap ≤ vkAlgMaxCount ∧ euWs.length = 8 ∧
    (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
       BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆
     array64 euPtr euWs ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
     VkSsiU32Slots facPtr (8 * faceCap) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, h3, h4, ha⟩, hF⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, h4, fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)⟩

public theorem vkSsi_dcel_outEU_close
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64}
    {heCap cycCap faceCap : Nat} {euWs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : heCap ≤ vkAlgMaxCount) (h2 : cycCap ≤ vkAlgMaxCount) (h3 : faceCap ≤ vkAlgMaxCount)
    (h4 : euWs.length = 8)
    (hm : (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
       BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆
     array64 euPtr euWs ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
     VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
     VkSsiU32Slots facPtr (8 * faceCap) ⋆ F) m) :
    (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap euWs ⋆ F) m := by
  have hA : ((array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆
    array64 euPtr euWs ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
    VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
    VkSsiU32Slots facPtr (8 * faceCap)) ⋆ F) m := fperm% hm
  obtain ⟨m1, m2, hu, hdj, ha, hF⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨h1, h2, h3, h4, ha⟩, hF⟩

public theorem vkSsi_dcel_scrPtrs_open
    {scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {vCap hCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ F) m) :
    vCap ≤ vkAlgMaxCount ∧ hCap ≤ vkAlgMaxCount ∧
    (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
       BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
     VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆
     VkSsiWordSlots hcPtr hCap ⋆ VkSsiWordSlots ufPtr vCap ⋆
     VkSsiWordSlots cmPtr vCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, ha⟩, hF⟩ := sep_iff.mp hm
  exact ⟨h1, h2, fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)⟩

public theorem vkSsi_dcel_scrPtrs_close
    {scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {vCap hCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : vCap ≤ vkAlgMaxCount) (h2 : hCap ≤ vkAlgMaxCount)
    (hm : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
       BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
     VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆
     VkSsiWordSlots hcPtr hCap ⋆ VkSsiWordSlots ufPtr vCap ⋆
     VkSsiWordSlots cmPtr vCap ⋆ F) m) :
    (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ F) m := by
  have hA : ((array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
      BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
    VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆
    VkSsiWordSlots hcPtr hCap ⋆ VkSsiWordSlots ufPtr vCap ⋆
    VkSsiWordSlots cmPtr vCap) ⋆ F) m := fperm% hm
  obtain ⟨m1, m2, hu, hdj, ha, hF⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨h1, h2, ha⟩, hF⟩

/-- Unfolded combined `ArrangeOutEU` + `ArrangeScrPtrs` heap state for O(1) `fperm%`. -/
@[expose] public def VkSsiDcelOpen
    (outPtr euPtr hesPtr cycPtr starsPtr facPtr
     scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64)
    (heCap cycCap faceCap vCap hCap : Nat) (euWs : List (BitVec 64)) : Mem 64 → Prop :=
  array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
    BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆
  array64 euPtr euWs ⋆ VkSsiU32Slots hesPtr (8 * heCap) ⋆
  VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
  VkSsiU32Slots facPtr (8 * faceCap) ⋆
  array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
    BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
  VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆
  VkSsiWordSlots hcPtr hCap ⋆ VkSsiWordSlots ufPtr vCap ⋆
  VkSsiWordSlots cmPtr vCap

public theorem vkSsi_dcel_arr8_load {p : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < ws.length)
    (hm : (array64 p ws ⋆ F) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) :=
  loadVal_array64 hi hm

public theorem vkSsi_dcel_open_loads
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr
     scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {heCap cycCap faceCap vCap hCap : Nat} {euWs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
      scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆ F) m) :
    loadVal m i64 scrPtr = some degPtr ∧
    loadVal m i64 (scrPtr + (8 : BitVec 64)) = some offPtr ∧
    loadVal m i64 (scrPtr + (16 : BitVec 64)) = some hcPtr ∧
    loadVal m i64 (scrPtr + (24 : BitVec 64)) = some ufPtr ∧
    loadVal m i64 (scrPtr + (32 : BitVec 64)) = some cmPtr ∧
    loadVal m i64 (scrPtr + (56 : BitVec 64)) = some surfBv ∧
    loadVal m i64 outPtr = some euPtr ∧
    loadVal m i64 (outPtr + (8 : BitVec 64)) = some hesPtr ∧
    loadVal m i64 (outPtr + (16 : BitVec 64)) = some cycPtr ∧
    loadVal m i64 (outPtr + (24 : BitVec 64)) = some starsPtr ∧
    loadVal m i64 (outPtr + (32 : BitVec 64)) = some facPtr ∧
    loadVal m i64 (outPtr + (48 : BitVec 64)) = some (BitVec.ofNat 64 cycCap) := by
  have hS : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
      BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆ _) m :=
    fperm% [VkSsiDcelOpen] hm
  have hO : (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆ _) m :=
    fperm% [VkSsiDcelOpen] hm
  exact ⟨by simpa using vkSsi_dcel_arr8_load (i := 0) (by simp) hS,
    vkSsi_dcel_arr8_load (i := 1) (by simp) hS, vkSsi_dcel_arr8_load (i := 2) (by simp) hS,
    vkSsi_dcel_arr8_load (i := 3) (by simp) hS, vkSsi_dcel_arr8_load (i := 4) (by simp) hS,
    vkSsi_dcel_arr8_load (i := 7) (by simp) hS,
    by simpa using vkSsi_dcel_arr8_load (i := 0) (by simp) hO,
    vkSsi_dcel_arr8_load (i := 1) (by simp) hO, vkSsi_dcel_arr8_load (i := 2) (by simp) hO,
    vkSsi_dcel_arr8_load (i := 3) (by simp) hO, vkSsi_dcel_arr8_load (i := 4) (by simp) hO,
    vkSsi_dcel_arr8_load (i := 6) (by simp) hO⟩

public theorem vkSsi_wp_load_ro64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base stride iBv : BitVec 64}
    {recW n : Nat} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hstr : stride = BitVec.ofNat 64 (8 * recW)) (hrec : 1 ≤ recW)
    (hi : iBv.toNat < n) (hbnd : 8 * (recW * n) < 2 ^ 64)
    (hRo : VkSsiRoWordsAt base (recW * n) mR) (hEq : (Eq mR ⋆ F) m)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm stride, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  subst hstr
  have hlt : recW * iBv.toNat < recW * n := Nat.mul_lt_mul_of_pos_left hi (by omega)
  have hRn : recW ≤ recW * n := Nat.le_mul_of_pos_right recW (by omega)
  obtain ⟨v, hv⟩ := hRo.2 (recW * iBv.toNat) hlt
  have hmul : iBv.toNat * (8 * recW) = 8 * (recW * iBv.toNat) := by
    rw [Nat.mul_comm, ← Nat.mul_assoc]
  have haddr : base + iBv * BitVec.ofNat 64 (8 * recW) =
      base + BitVec.ofNat 64 (8 * (recW * iBv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * recW < 2 ^ 64), hmul,
      Nat.mod_eq_of_lt (by omega : 8 * (recW * iBv.toNat) < 2 ^ 64)]
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]
  exact vkSsi_wp_load64 (loadVal_frame hEq hv) (hk v)

public theorem vkSsi_wp_load_ro64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base stride off iBv : BitVec 64}
    {recW n fld : Nat} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hstr : stride = BitVec.ofNat 64 (8 * recW)) (hoff : off = BitVec.ofNat 64 (8 * fld))
    (hfld : fld < recW) (hi : iBv.toNat < n) (hbnd : 8 * (recW * n) < 2 ^ 64)
    (hRo : VkSsiRoWordsAt base (recW * n) mR) (hEq : (Eq mR ⋆ F) m)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm stride, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  subst hstr; subst hoff
  have hRn : recW ≤ recW * n := Nat.le_mul_of_pos_right recW (by omega)
  have hlt : recW * iBv.toNat + fld < recW * n := by
    have h1 : recW * (iBv.toNat + 1) ≤ recW * n := Nat.mul_le_mul_left recW hi
    rw [Nat.mul_succ] at h1; omega
  obtain ⟨v, hv⟩ := hRo.2 (recW * iBv.toNat + fld) hlt
  have hmul : iBv.toNat * (8 * recW) = 8 * (recW * iBv.toNat) := by
    rw [Nat.mul_comm, ← Nat.mul_assoc]
  have haddr : base + iBv * BitVec.ofNat 64 (8 * recW) + BitVec.ofNat 64 (8 * fld) =
      base + BitVec.ofNat 64 (8 * (recW * iBv.toNat + fld)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * recW < 2 ^ 64), hmul,
      Nat.mod_eq_of_lt (by omega : 8 * (recW * iBv.toNat) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * fld < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [haddr]
  exact vkSsi_wp_load64 (loadVal_frame hEq hv) (hk v)

public theorem vkSsi_wp_addr_slot64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * iBv.toNat), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * iBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_store_slot64_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {i cap : Nat} {vArg : Arg Val i64}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < cap) (hm : (VkSsiWordSlots base cap ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base cap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (8 * i))) k) m := by
  obtain ⟨ok, hm'⟩ := vkSsiWordSlots_store vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_load_slot64_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base cap ⋆ F) m)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_addr_slot64 hi hcap
  obtain ⟨v, hv⟩ := vkSsiWordSlots_load hi hm
  exact vkSsi_wp_load64 hv (hk v)

public theorem vkSsi_wp_store_slot64_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {vArg : Arg Val i64} {cap : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base cap ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base cap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store vArg (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_addr_slot64 hi hcap
  exact vkSsi_wp_store_slot64_at base hi hm hk

public theorem vkSsi_wp_addr_rec64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * (8 * iBv.toNat)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (64 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (8 * iBv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_addr_rec64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base off iBv : BitVec 64} {cap fld : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * (8 * iBv.toNat + fld)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } k) m := by
  subst hoff
  have haddr : base + iBv * (64 : BitVec 64) + BitVec.ofNat 64 (8 * fld) =
      base + BitVec.ofNat 64 (8 * (8 * iBv.toNat + fld)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega : iBv.toNat * 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * fld < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_load_rec64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {cap fld : Nat}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base (8 * cap) ⋆ F) m)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_addr_rec64 hoff hfld hi hcap
  obtain ⟨v, hv⟩ := vkSsiWordSlots_load (i := 8 * iBv.toNat + fld) (by omega) hm
  exact vkSsi_wp_load64 hv (hk v)

public theorem vkSsi_wp_store_rec64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {vArg : Arg Val i64} {cap : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base (8 * cap) ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base (8 * cap) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store vArg (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_addr_rec64_0 hi hcap
  exact vkSsi_wp_store_slot64_at base (i := 8 * iBv.toNat) (by omega) hm hk

public theorem vkSsi_wp_store_rec64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {vArg : Arg Val i64} {cap fld : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base (8 * cap) ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base (8 * cap) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_addr_rec64 hoff hfld hi hcap
  exact vkSsi_wp_store_slot64_at base (i := 8 * iBv.toNat + fld) (by omega) hm hk

public theorem vkSsi_wp_addr_rec32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * (8 * iBv.toNat)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (32 : BitVec 64) =
      base + BitVec.ofNat 64 (4 * (8 * iBv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_addr_rec32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base off iBv : BitVec 64} {cap fld : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * (8 * iBv.toNat + fld)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } k) m := by
  subst hoff
  have haddr : base + iBv * (32 : BitVec 64) + BitVec.ofNat 64 (4 * fld) =
      base + BitVec.ofNat 64 (4 * (8 * iBv.toNat + fld)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : iBv.toNat * 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * fld < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_store_u32_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {i cap : Nat} {vArg : Arg Val i32}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < cap) (hm : (VkSsiU32Slots base cap ⋆ F) m)
    (hk : ∀ m', (VkSsiU32Slots base cap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (4 * i))) k) m := by
  obtain ⟨ok, hm'⟩ := vkSsiU32Slots_store vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_load_rec32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * cap) ⋆ F) m)
    (hk : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i32 (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_addr_rec32_0 hi hcap
  obtain ⟨v, hv⟩ := vkSsiU32Slots_load (i := 8 * iBv.toNat) (by omega) hm
  exact vkSsi_wp_load32 hv (hk v)

public theorem vkSsi_wp_load_rec32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {cap fld : Nat}
    {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * cap) ⋆ F) m)
    (hk : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_addr_rec32 hoff hfld hi hcap
  obtain ⟨v, hv⟩ := vkSsiU32Slots_load (i := 8 * iBv.toNat + fld) (by omega) hm
  exact vkSsi_wp_load32 hv (hk v)

public theorem vkSsi_wp_store_rec32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {vArg : Arg Val i32}
    {cap fld : Nat} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * cap) ⋆ F) m)
    (hk : ∀ m', (VkSsiU32Slots base (8 * cap) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_addr_rec32 hoff hfld hi hcap
  exact vkSsi_wp_store_u32_at base (i := 8 * iBv.toNat + fld) (by omega) hm hk

public theorem vkSsi_wp_store_rec64_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx cap fld : Nat} {vArg : Arg Val i64}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : idx < cap) (_hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base (8 * cap) ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base (8 * cap) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (8 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 8 * (8 * idx) + 8 * fld = 8 * (8 * idx + fld) by omega]
  exact vkSsi_wp_store_slot64_at base (i := 8 * idx + fld) (by omega) hm hk

public theorem vkSsi_wp_store_rec32_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx cap fld : Nat} {vArg : Arg Val i32}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : idx < cap) (_hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * cap) ⋆ F) m)
    (hk : ∀ m', (VkSsiU32Slots base (8 * cap) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 4 * (8 * idx) + 4 * fld = 4 * (8 * idx + fld) by omega]
  exact vkSsi_wp_store_u32_at base (i := 8 * idx + fld) (by omega) hm hk

public theorem vkSsi_wp_store_arr_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (p : BitVec 64) {off : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)}
    {i : Nat} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i))
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + off)) k) m := by
  subst hoff
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_arr_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (p : BitVec 64) {vArg : Arg Val i64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h0 : 0 < ws.length) (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set 0 vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var p) k) m := by
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := 0) h0 hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok hm'
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_call_uf_find {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (ufPtr : BitVec 64) {xArg : Arg Val i64} {nvBv : BitVec 64} {vCap : Nat}
    {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec)
    (hnvPos : 0 < nvBv.toNat) (hnvHi : nvBv.toNat ≤ vkSsiMaxVerts)
    (hnvLe : nvBv.toNat ≤ vCap) (hm : (VkSsiWordSlots ufPtr vCap ⋆ F) m)
    (hk : ∀ rBv : BitVec 64, rBv.toNat < nvBv.toNat → wp Γ Q X (k (rBv, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkssi_uf_find"
        (Arg.var ufPtr, xArg, Arg.var nvBv, ()) k) m := by
  have hm' : (VkSsiWordSlots ufPtr (nvBv.toNat + (vCap - nvBv.toNat)) ⋆ F) m := by
    rwa [Nat.add_sub_of_le hnvLe]
  have hSp := vkSsiWordSlots_split_sep hm'
  apply wp_call_of_spec; apply hUf
  dsimp only [vals, Arg.val, brepVkSsiUfFindSpec]
  exact ⟨_, hnvPos, hnvHi, fperm% hSp, fun r hr => hk r hr⟩

public theorem vkSsi_wp_call_angle_lt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a1 a2 a3 a4 a5 a6 : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec)
    (hk : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = 1#64) → wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_angle_lt"
        (a1, a2, a3, a4, a5, a6, ()) k) m := by
  apply wp_call_of_spec; apply hAng
  dsimp only [vals, Arg.val, brepVkSsiAngleLtSpec]
  exact fun r hr _ => hk r hr

public theorem vkSsi_wp_call_right_angle_lt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a1 a2 a3 a4 a5 a6 : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRAng : Γ.Has "brep_vkssi_right_angle_lt" brepVkSsiRightAngleLtSpec)
    (hk : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = 1#64) → wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_right_angle_lt"
        (a1, a2, a3, a4, a5, a6, ()) k) m := by
  apply wp_call_of_spec; apply hRAng
  dsimp only [vals, Arg.val, brepVkSsiRightAngleLtSpec]
  exact fun r hr _ => hk r hr

public theorem vkSsi_wp_call_rat_lt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hk : ∀ ret : BitVec 64, wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
        (a1, a2, a3, a4, ()) k) m := by
  apply wp_call_of_spec; apply hRat
  dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]
  exact fun _ => hk _

public theorem vkSsi_dcel_mul2_toNat {a : BitVec 64} (ha : a.toNat < vkSsiMaxArcs) :
    (a * (2 : BitVec 64)).toNat = 2 * a.toNat ∧
    (a * (2 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * a.toNat + 1 := by
  unfold vkSsiMaxArcs at *
  have h1 : (a * (2 : BitVec 64)).toNat = 2 * a.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨h1, ?_⟩
  rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. `brep_vkssi_dcel_init_twins` WP Proof (fn 20a) -/

/-- 20a. [Tier 2] `brep_vkssi_dcel_init_twins` twin half-edge & union-find init WP. -/
public theorem brep_vkssi_dcel_init_twins_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec) :
    ∀ xs m Q X, brepVkSsiDcelInitTwinsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_init_twins.body xs m Q X := by
  dsimp [brep_vkssi_dcel_init_twins]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     heCap, cycCap, faceCap, vCap, hCap, euWs, R,
     hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hHLe, hVLe, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap euWs ⋆
      (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hHeCap, hCycCap, hFacCap, hEuLen, hmO⟩ := vkSsi_dcel_outEU_open hmEq
  obtain ⟨hVCap, hHCap, hmS⟩ := vkSsi_dcel_scrPtrs_open
    (fperm% hmO : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      _) m)
  obtain ⟨hRoV, hRoA⟩ := hRoR mR hRm
  have hDone : ∀ rc ml, (rc = 1#64 ∨ rc = 3#64) →
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml → Q (rc, ()) ml := by
    intro rc ml hrc hI
    have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap
      (fperm% [VkSsiDcelOpen] hI)
    have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) (euWs := euWs)
      hHeCap hCycCap hFacCap hEuLen (fperm% hC1)
    exact hQ rc ml hrc (vkSsi_sep_eq_to_pred hRm (fperm% hC2))
  have hBndV : 8 * (8 * nvBv.toNat) < 2 ^ 64 := by unfold vkSsiMaxVerts at *; omega
  have hBndA : 8 * (16 * naBv.toNat) < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
  unfold Func.wp brep_vkssi_dcel_init_twins_body
  -- Loop 1: v = 0 .. n_verts - 1
  floop_inv
    (inv := fun (vBv, ()) ml =>
      vBv.toNat ≤ nvBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (vBv, ()) => nvBv.toNat - vBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, fperm% [VkSsiDcelOpen] hmS⟩
  rename_i vBv mlV ihV hvLe hInvV
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvLt; exact vkSsi_ult_true hvLt
    have hvV : vBv.toNat < vCap := by omega
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkSsiMaxVerts at *; omega)
    have hEqV : (Eq mR ⋆ _) mlV := fperm% hInvV
    apply vkSsi_wp_load_ro64_0 (recW := 8) rfl (by decide) hv hBndV hRoV hEqV; intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 4) rfl rfl (by decide) hv hBndV hRoV hEqV
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlV (Or.inr rfl) hInvV
    intro _
    apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInvV).1
    apply vkSsi_wp_store_slot64_idx degPtr hvV hVCap (fperm% [VkSsiDcelOpen] hInvV); intro m1 h1
    apply vkSsi_wp_add64
    apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h1)).2.2.2.1
    apply vkSsi_wp_store_slot64_idx ufPtr hvV hVCap (fperm% h1); intro m2 h2
    apply vkSsi_wp_add64
    apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h2)).2.2.2.2.1
    apply vkSsi_wp_store_slot64_idx cmPtr hvV hVCap (fperm% h2); intro m3 h3
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ihV (vBv + 1#64, ()) m3 (by dsimp only; omega)
      ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h3⟩
  -- Exit loop 1 -> Loop 2: a = 0 .. n_arcs - 1
  intro _
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInvV).2.2.2.2.2.2.2.1
  floop_inv
    (inv := fun (aBv, ()) ml =>
      aBv.toNat ≤ naBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (aBv, ()) => naBv.toNat - aBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, hInvV⟩
  rename_i aBv mlA ihA haLe hInvA
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro haLt
    have ha : aBv.toNat < naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
    have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
    have hEqA : (Eq mR ⋆ _) mlA := fperm% hInvA
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 4) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro vloBv
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 5) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro vhiBv
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro hvloGe
    have hvloLt : vloBv.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvloGe
      have := of_decide_eq_false hvloGe; omega
    have hvloV : vloBv.toNat < vCap := by omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro hvhiGe
    have hvhiLt : vhiBv.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvhiGe
      have := of_decide_eq_false hvhiGe; omega
    have hvhiV : vhiBv.toNat < vCap := by omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 1) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 1) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqA
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
    intro _
    apply wp_join_group (ts := []) (P := fun () ml => ml = mlA)
    · rintro _ ⟨⟩ mlA rfl; apply vkSsi_wp_blk
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 7) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 8) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 9) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 10) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 11) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 12) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_or64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _; apply vkSsi_wp_or64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
      intro _
      obtain ⟨hHf, hHb⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv.toNat < vkSsiMaxArcs)
      have hHfCap : (aBv * (2 : BitVec 64)).toNat < heCap := by omega
      have hHbCap : (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat < heCap := by omega
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply wp_join_group (ts := [i32]) (P := fun _ ml => ml = mlA)
      · rintro _ ⟨hflBv, ⟨⟩⟩ mlA rfl; apply vkSsi_wp_blk
        -- hes[hf]: 8 u32 stores (struct base -> RHS -> +fldOff -> store)
        apply vkSsi_wp_addr_rec32_0 hHfCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_u32_at hesPtr (by omega) (fperm% [VkSsiDcelOpen] hInvA); intro m1 h1
        apply vkSsi_wp_addr_rec32_0 hHfCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 1) rfl (by decide) hHfCap hHeCap h1
        intro m2 h2
        apply vkSsi_wp_addr_rec32_0 hHfCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 2) rfl (by decide) hHfCap hHeCap h2
        intro m3 h3
        apply vkSsi_wp_store_rec32 hesPtr (fld := 3) rfl (by decide) hHfCap hHeCap h3; intro m4 h4
        apply vkSsi_wp_store_rec32 hesPtr (fld := 4) rfl (by decide) hHfCap hHeCap h4; intro m5 h5
        apply vkSsi_wp_store_rec32 hesPtr (fld := 5) rfl (by decide) hHfCap hHeCap h5; intro m6 h6
        apply vkSsi_wp_addr_rec32_0 hHfCap hHeCap
        apply vkSsi_wp_load_ro64_0 (recW := 16) rfl (by decide) ha hBndA hRoA (fperm% h6); intro _
        apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 6) rfl (by decide) hHfCap hHeCap h6
        intro m7 h7
        apply vkSsi_wp_store_rec32 hesPtr (fld := 7) rfl (by decide) hHfCap hHeCap h7; intro m8 h8
        -- hes[hb]: 8 u32 stores
        apply vkSsi_wp_addr_rec32_0 hHbCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_u32_at hesPtr (by omega) h8; intro m9 h9
        apply vkSsi_wp_addr_rec32_0 hHbCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 1) rfl (by decide) hHbCap hHeCap h9
        intro m10 h10
        apply vkSsi_wp_addr_rec32_0 hHbCap hHeCap; apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 2) rfl (by decide) hHbCap hHeCap h10
        intro m11 h11
        apply vkSsi_wp_store_rec32 hesPtr (fld := 3) rfl (by decide) hHbCap hHeCap h11
        intro m12 h12
        apply vkSsi_wp_store_rec32 hesPtr (fld := 4) rfl (by decide) hHbCap hHeCap h12
        intro m13 h13
        apply vkSsi_wp_store_rec32 hesPtr (fld := 5) rfl (by decide) hHbCap hHeCap h13
        intro m14 h14
        apply vkSsi_wp_addr_rec32_0 hHbCap hHeCap
        apply vkSsi_wp_load_ro64_0 (recW := 16) rfl (by decide) ha hBndA hRoA (fperm% h14); intro _
        apply vkSsi_wp_trunc64
        apply vkSsi_wp_store_rec32_fld hesPtr (fld := 6) rfl (by decide) hHbCap hHeCap h14
        intro m15 h15
        apply vkSsi_wp_store_rec32 hesPtr (fld := 7) rfl (by decide) hHbCap hHeCap h15
        intro m16 h16
        -- vert_deg[vlo] = vert_deg[vlo] + 1; vert_deg[vhi] = vert_deg[vhi] + 1
        have hLd16 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h16)
        apply vkSsi_wp_load64 hLd16.1; apply vkSsi_wp_addr_slot64 hvloV hVCap
        apply vkSsi_wp_load64 hLd16.1
        apply vkSsi_wp_load_slot64_idx degPtr hvloV hVCap (fperm% h16); intro _
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_slot64_at degPtr hvloV (fperm% h16); intro m17 h17
        have hLd17 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h17)
        apply vkSsi_wp_load64 hLd17.1; apply vkSsi_wp_addr_slot64 hvhiV hVCap
        apply vkSsi_wp_load64 hLd17.1
        apply vkSsi_wp_load_slot64_idx degPtr hvhiV hVCap h17; intro _
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_slot64_at degPtr hvhiV h17; intro m18 h18
        -- r1 = uf_find(uf_parent, vlo, nv); r2 = uf_find(uf_parent, vhi, nv)
        have hLd18 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h18)
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd18.2.2.2.1
        apply vkSsi_wp_call_uf_find ufPtr hUf (by omega) hnvHi hVLe (fperm% h18); intro r1Bv hr1Lt
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd18.2.2.2.1
        apply vkSsi_wp_call_uf_find ufPtr hUf (by omega) hnvHi hVLe (fperm% h18); intro r2Bv hr2Lt
        have hr1V : r1Bv.toNat < vCap := by omega
        have hr2V : r2Bv.toNat < vCap := by omega
        apply wp_join_group (ts := []) (P := fun () ml =>
          (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
            scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
            Eq mR) ml)
        · rintro _ ⟨⟩ m19 h19; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ihA (aBv + 1#64, ()) m19 (by dsimp only; omega) ⟨by dsimp only; omega, h19⟩
        · intro Ju hJu
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply wp_join_group (ts := []) (P := fun () ml =>
              (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
                scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
                Eq mR) ml)
            · rintro _ ⟨⟩ m19 h19; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJu () m19 h19
            · intro Ju2 hJu2
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _
                apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd18.2.2.2.1
                apply vkSsi_wp_store_slot64_idx ufPtr hr2V hVCap (fperm% h18); intro m19 h19
                apply vkSsi_wp_jump; exact hJu2 () m19 (fperm% [VkSsiDcelOpen] h19)
              · intro _
                apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd18.2.2.2.1
                apply vkSsi_wp_store_slot64_idx ufPtr hr1V hVCap (fperm% h18); intro m19 h19
                apply vkSsi_wp_jump; exact hJu2 () m19 (fperm% [VkSsiDcelOpen] h19)
          · intro _; apply vkSsi_wp_jump; exact hJu () m18 (fperm% [VkSsiDcelOpen] h18)
      · intro Jhfl hJhfl
        apply vkSsi_wp_load_ro64 (recW := 16) (fld := 15) rfl rfl (by decide) ha hBndA hRoA hEqA
        intro _; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_or32; apply vkSsi_wp_jump; exact hJhfl _ mlA rfl
        · intro _; apply vkSsi_wp_jump; exact hJhfl _ mlA rfl
    · intro Jlo hJlo
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqA
      intro _
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_call_rat_lt hRat; intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
        intro _
        apply wp_join_group (ts := []) (P := fun () ml => ml = mlA)
        · rintro _ ⟨⟩ mlA rfl; apply vkSsi_wp_blk
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA hRoA hEqA
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
          intro _
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA hRoA hEqA
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
          intro _
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA hRoA hEqA
          intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
          intro _; apply vkSsi_wp_jump; exact hJlo () mlA rfl
        · intro JOr hJOr
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 6) rfl rfl (by decide) ha hBndA hRoA hEqA
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqA
            intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqA
            intro _; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
            · intro _; apply vkSsi_wp_jump; exact hJOr () mlA rfl
          · intro _; apply vkSsi_wp_jump; exact hJOr () mlA rfl
      · intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _; apply vkSsi_wp_mul64
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _; apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 4) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _; apply vkSsi_wp_mul64
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 4) rfl rfl (by decide) hvhiLt hBndV hRoV hEqA
        intro _
        apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hvloLt hBndV hRoV hEqA
        intro _; apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hDone 3#64 mlA (Or.inr rfl) hInvA
        intro _; apply vkSsi_wp_jump; exact hJlo () mlA rfl
  intro _; apply vkSsi_wp_ret1; exact hDone 1#64 mlA (Or.inl rfl) hInvA

/-! ## 3. `brep_vkssi_dcel_build_twins_stars` WP Proof (fn 20b) -/

/-- 20b. [Tier 2] `brep_vkssi_dcel_build_twins_stars` twins, components, and stars builder WP. -/
public theorem brep_vkssi_dcel_build_twins_stars_wp (Γ : Env)
    (hInit : Γ.Has "brep_vkssi_dcel_init_twins" brepVkSsiDcelInitTwinsSpec)
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec) :
    ∀ xs m Q X, brepVkSsiDcelBuildTwinsStarsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_build_twins_stars.body xs m Q X := by
  dsimp [brep_vkssi_dcel_build_twins_stars]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     heCap, cycCap, faceCap, vCap, hCap, euWs, R,
     hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hHLe, hVLe, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkssi_dcel_build_twins_stars_body
  apply wp_call_of_spec; apply hInit
  dsimp only [vals, Arg.val, brepVkSsiDcelInitTwinsSpec]
  refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
    heCap, cycCap, faceCap, vCap, hCap, euWs, R,
    hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hHLe, hVLe, hm0, hRoR, fun rc0 m0 hrc0 hm0' => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc0 with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1
      exact hQ 3#64 euWs m0 (Or.inr (Or.inl rfl)) (fun hc => by cases hc) hm0'
  intro _
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0'
  have hmEq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap euWs ⋆
      (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ Eq mR)) m0 :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m0)
  obtain ⟨hHeCap, hCycCap, hFacCap, hEuLen, hmO⟩ := vkSsi_dcel_outEU_open hmEq
  obtain ⟨hVCap, hHCap, hmS⟩ := vkSsi_dcel_scrPtrs_open
    (fperm% hmO : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      _) m0)
  obtain ⟨_, hRoA⟩ := hRoR mR hRm
  have hFail3 : ∀ ml,
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml → Q (3#64, ()) ml := by
    intro ml hI
    have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap
      (fperm% [VkSsiDcelOpen] hI)
    have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) (euWs := euWs)
      hHeCap hCycCap hFacCap hEuLen (fperm% hC1)
    exact hQ 3#64 euWs ml (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
      (vkSsi_sep_eq_to_pred hRm (fperm% hC2))
  have hNheEq : naBv * (2 : BitVec 64) = BitVec.ofNat 64 (2 * naBv.toNat) := by
    apply BitVec.eq_of_toNat_eq; unfold vkSsiMaxArcs at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hBndA : 8 * (16 * naBv.toNat) < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
  apply vkSsi_wp_mul64
  -- Loop 1: prefix-sum vert_off and dense comp_map
  floop_inv
    (inv := fun (_offBv, _ncBv, vBv, ()) ml =>
      vBv.toNat ≤ nvBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (_, _, vBv, ()) => nvBv.toNat - vBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, fperm% [VkSsiDcelOpen] hmS⟩
  rename_i offBv ncBv vBv ml1 ih1 hvLe hInv1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvLt; exact vkSsi_ult_true hvLt
    have hvV : vBv.toNat < vCap := by omega
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkSsiMaxVerts at *; omega)
    have hLd1 := vkSsi_dcel_open_loads hInv1
    apply vkSsi_wp_load64 hLd1.1
    apply vkSsi_wp_load_slot64_idx degPtr hvV hVCap (fperm% [VkSsiDcelOpen] hInv1); intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml1 hInv1
    intro _
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1.2.1
    apply vkSsi_wp_store_slot64_idx offPtr hvV hVCap (fperm% [VkSsiDcelOpen] hInv1); intro m1 h1
    have hLd1' := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h1)
    apply vkSsi_wp_load64 hLd1'.1
    apply vkSsi_wp_load_slot64_idx degPtr hvV hVCap (fperm% h1); intro _
    apply vkSsi_wp_add64
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1'.2.2.2.1
    apply vkSsi_wp_call_uf_find ufPtr hUf (by omega) hnvHi hVLe (fperm% h1); intro rBv hrLt
    have hrV : rBv.toNat < vCap := by omega
    apply wp_join_group (ts := [i64]) (P := fun _ ml =>
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    · rintro _ ⟨ncBv', ⟨⟩⟩ m2 h2; apply vkSsi_wp_blk
      have hLd2 := vkSsi_dcel_open_loads h2
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd2.2.2.2.2.1
      apply vkSsi_wp_addr_slot64 hvV hVCap
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd2.2.2.2.2.1
      apply vkSsi_wp_load_slot64_idx cmPtr hrV hVCap (fperm% [VkSsiDcelOpen] h2); intro _
      apply vkSsi_wp_store_slot64_at cmPtr hvV (fperm% [VkSsiDcelOpen] h2); intro m3 h3
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ih1 (_, ncBv', vBv + 1#64, ()) m3 (by dsimp only; omega)
        ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h3⟩
    · intro Jcm hJcm
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1'.2.2.2.2.1
      apply vkSsi_wp_load_slot64_idx cmPtr hrV hVCap (fperm% h1); intro _
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1'.2.2.2.2.1
        apply vkSsi_wp_store_slot64_idx cmPtr hrV hVCap (fperm% h1); intro m2 h2
        apply vkSsi_wp_add64; apply vkSsi_wp_jump; exact hJcm _ m2 (fperm% [VkSsiDcelOpen] h2)
      · intro _; apply vkSsi_wp_jump; exact hJcm _ m1 (fperm% [VkSsiDcelOpen] h1)
  intro _
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml1 hInv1
  intro _
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml1 hInv1
  intro _
  -- Loop 2: uf_parent[v] = vert_off[v]
  floop_inv
    (inv := fun (vBv2, ()) ml =>
      vBv2.toNat ≤ nvBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (vBv2, ()) => nvBv.toNat - vBv2.toNat)
  · fjump; exact ⟨Nat.zero_le _, hInv1⟩
  rename_i vBv2 ml2 ih2 hvLe2 hInv2
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv2.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvLt; exact vkSsi_ult_true hvLt
    have hvV : vBv2.toNat < vCap := by omega
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv2) (by unfold vkSsiMaxVerts at *; omega)
    have hLd2 := vkSsi_dcel_open_loads hInv2
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd2.2.2.2.1
    apply vkSsi_wp_addr_slot64 hvV hVCap
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd2.2.1
    apply vkSsi_wp_load_slot64_idx offPtr hvV hVCap (fperm% [VkSsiDcelOpen] hInv2); intro _
    apply vkSsi_wp_store_slot64_at ufPtr hvV (fperm% [VkSsiDcelOpen] hInv2); intro m1 h1
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ih2 (vBv2 + 1#64, ()) m1 (by dsimp only; omega)
      ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h1⟩
  intro _
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInv2).2.2.2.2.2.2.2.2.2.1
  -- Loop 3: populate stars[pf] and stars[pb]
  floop_inv
    (inv := fun (aBv, ()) ml =>
      aBv.toNat ≤ naBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (aBv, ()) => naBv.toNat - aBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, hInv2⟩
  rename_i aBv ml3 ih3 haLe hInv3
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro haLt
    have ha : aBv.toNat < naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
    have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
    have hEq3 : (Eq mR ⋆ _) ml3 := fperm% hInv3
    have hLd3 := vkSsi_dcel_open_loads hInv3
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 4) rfl rfl (by decide) ha hBndA hRoA hEq3
    intro vloBv
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 5) rfl rfl (by decide) ha hBndA hRoA hEq3
    intro vhiBv
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml3 hInv3
    intro hvloGe
    have hvloV : vloBv.toNat < vCap := by
      simp only [CmpOp.evalBits, Arg.val] at hvloGe; have := of_decide_eq_false hvloGe; omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml3 hInv3
    intro hvhiGe
    have hvhiV : vhiBv.toNat < vCap := by
      simp only [CmpOp.evalBits, Arg.val] at hvhiGe; have := of_decide_eq_false hvhiGe; omega
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd3.2.2.2.1
    apply vkSsi_wp_load_slot64_idx ufPtr hvloV hVCap (fperm% [VkSsiDcelOpen] hInv3); intro pfBv
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 ml3 hInv3
    intro hpfGe
    have hpfLt : pfBv.toNat < heCap := by
      simp only [CmpOp.evalBits, Arg.val] at hpfGe
      have := of_decide_eq_false hpfGe
      rw [hNheEq, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)] at this; omega
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd3.2.2.2.1
    apply vkSsi_wp_addr_slot64 hvloV hVCap; apply vkSsi_wp_add64
    apply vkSsi_wp_store_slot64_at ufPtr hvloV (fperm% [VkSsiDcelOpen] hInv3); intro m1 h1
    apply vkSsi_wp_store_rec64_0 starsPtr hpfLt hHeCap (fperm% h1); intro m2 h2
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap; apply vkSsi_wp_mul64
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 1) rfl (by decide) hpfLt hHeCap h2; intro m3 h3
    have hLd3' := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h3)
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd3'.2.1
    apply vkSsi_wp_load_slot64_idx offPtr hvloV hVCap (fperm% h3); intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 2) rfl (by decide) hpfLt hHeCap h3; intro m4 h4
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap
    apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h4)).1
    apply vkSsi_wp_load_slot64_idx degPtr hvloV hVCap (fperm% h4); intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 3) rfl (by decide) hpfLt hHeCap h4; intro m5 h5
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 7) rfl rfl (by decide) ha hBndA hRoA (fperm% h5)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 4) rfl (by decide) hpfLt hHeCap h5; intro m6 h6
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 8) rfl rfl (by decide) ha hBndA hRoA (fperm% h6)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 5) rfl (by decide) hpfLt hHeCap h6; intro m7 h7
    apply vkSsi_wp_addr_rec64_0 hpfLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 9) rfl rfl (by decide) ha hBndA hRoA (fperm% h7)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 6) rfl (by decide) hpfLt hHeCap h7; intro m8 h8
    apply vkSsi_wp_store_rec64 starsPtr (fld := 7) rfl (by decide) hpfLt hHeCap h8; intro m9 h9
    -- Backward star entry stars[pb]
    have hLd9 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h9)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd9.2.2.2.1
    apply vkSsi_wp_load_slot64_idx ufPtr hvhiV hVCap (fperm% h9); intro pbBv
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail3 m9 (fperm% [VkSsiDcelOpen] h9)
    intro hpbGe
    have hpbLt : pbBv.toNat < heCap := by
      simp only [CmpOp.evalBits, Arg.val] at hpbGe
      have := of_decide_eq_false hpbGe
      rw [hNheEq, vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)] at this; omega
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd9.2.2.2.1
    apply vkSsi_wp_addr_slot64 hvhiV hVCap; apply vkSsi_wp_add64
    apply vkSsi_wp_store_slot64_at ufPtr hvhiV (fperm% h9); intro m10 h10
    apply vkSsi_wp_store_rec64_0 starsPtr hpbLt hHeCap (fperm% h10); intro m11 h11
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 1) rfl (by decide) hpbLt hHeCap h11
    intro m12 h12
    have hLd12 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h12)
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd12.2.1
    apply vkSsi_wp_load_slot64_idx offPtr hvhiV hVCap (fperm% h12); intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 2) rfl (by decide) hpbLt hHeCap h12
    intro m13 h13
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap
    apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h13)).1
    apply vkSsi_wp_load_slot64_idx degPtr hvhiV hVCap (fperm% h13); intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 3) rfl (by decide) hpbLt hHeCap h13
    intro m14 h14
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 10) rfl rfl (by decide) ha hBndA hRoA (fperm% h14)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 4) rfl (by decide) hpbLt hHeCap h14
    intro m15 h15
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 11) rfl rfl (by decide) ha hBndA hRoA (fperm% h15)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 5) rfl (by decide) hpbLt hHeCap h15
    intro m16 h16
    apply vkSsi_wp_addr_rec64_0 hpbLt hHeCap
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 12) rfl rfl (by decide) ha hBndA hRoA (fperm% h16)
    intro _
    apply vkSsi_wp_store_rec64_fld starsPtr (fld := 6) rfl (by decide) hpbLt hHeCap h16
    intro m17 h17
    apply vkSsi_wp_store_rec64 starsPtr (fld := 7) rfl (by decide) hpbLt hHeCap h17; intro m18 h18
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ih3 (aBv + 1#64, ()) m18 (by dsimp only; omega)
      ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h18⟩
  -- Exit loop 3: write out->eu->{n_verts, n_he, n_components, pad0, pad1, pad2}
  intro _
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInv3).2.2.2.2.2.2.1
  apply vkSsi_wp_store_arr_0 euPtr (by omega) (fperm% [VkSsiDcelOpen] hInv3); intro m1 h1
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h1)).2.2.2.2.2.2.1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 1) (off := 8#64) (by simp [hEuLen]) (by decide) h1
  intro m2 h2
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h2)).2.2.2.2.2.2.1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 4) (off := 32#64) (by simp [hEuLen]) (by decide) h2
  intro m3 h3
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h3)).2.2.2.2.2.2.1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 5) (off := 40#64) (by simp [hEuLen]) (by decide) h3
  intro m4 h4
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h4)).2.2.2.2.2.2.1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 6) (off := 48#64) (by simp [hEuLen]) (by decide) h4
  intro m5 h5
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h5)).2.2.2.2.2.2.1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 7) (off := 56#64) (by simp [hEuLen]) (by decide) h5
  intro m6 h6
  dsimp only [Arg.val] at h6
  have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
    (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap (fperm% h6)
  have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
    (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) hHeCap hCycCap hFacCap
    (by simp [hEuLen]) (fperm% hC1)
  apply vkSsi_wp_ret1
  refine hQ 1#64 _ m6 (Or.inl rfl) (fun _ => ⟨?_, ?_⟩) (vkSsi_sep_eq_to_pred hRm (fperm% hC2))
  · match euWs, hEuLen with | [_, _, _, _, _, _, _, _], _ => rfl
  · match euWs, hEuLen with | [_, _, _, _, _, _, _, _], _ => exact hNheEq

/-! ## 4. `brep_vkssi_dcel_sort_wire_stars` WP Proof (fn 21) -/

/-- 21. [Tier 2] `brep_vkssi_dcel_sort_wire_stars` strict CCW star sort & next/prev wire WP. -/
public theorem brep_vkssi_dcel_sort_wire_stars_wp (Γ : Env)
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec) :
    ∀ xs m Q X, brepVkSsiDcelSortWireStarsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_sort_wire_stars.body xs m Q X := by
  dsimp [brep_vkssi_dcel_sort_wire_stars]
  rintro ⟨nvBv, nheBv, hesPtr, starsPtr, offPtr, degPtr, ⟨⟩⟩ m Q X
    ⟨heCap, vCap, R, hnvLo, hnvLe, hVCap, hnheLo, hnheLe, hHeCap, hm0, hQ⟩
  have hFail3 : ∀ ml,
      (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml → Q (3#64, ()) ml :=
    fun ml hI => hQ 3#64 ml (Or.inr (Or.inl rfl)) hI
  unfold Func.wp brep_vkssi_dcel_sort_wire_stars_body
  floop_inv
    (inv := fun (vBv, ()) ml =>
      vBv.toNat ≤ nvBv.toNat ∧
      (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
       VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
    (μ := fun (vBv, ()) => nvBv.toNat - vBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, hm0⟩
  rename_i vBv mlV ihV hvLe hInvV
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hvLt; exact vkSsi_ult_true hvLt
    have hvV : vBv.toNat < vCap := by omega
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkAlgMaxCount at *; omega)
    apply vkSsi_wp_load_slot64_idx offPtr hvV hVCap (fperm% hInvV); intro posBv
    apply vkSsi_wp_load_slot64_idx degPtr hvV hVCap (fperm% hInvV); intro degBv
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 mlV hInvV
    intro hdeg0
    have hdegPos : 1 ≤ degBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hdeg0
      have hne := of_decide_eq_false hdeg0
      cases hd : degBv.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hd) hne
      | succ _ => omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3 mlV hInvV
    intro hposHi
    have hposLe : posBv.toNat ≤ nheBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hposHi; exact vkSsi_ugt_false hposHi
    apply vkSsi_wp_sub64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail3 mlV hInvV
    intro hdegHi
    have hPosDeg : posBv.toNat + degBv.toNat ≤ heCap := by
      simp only [CmpOp.evalBits, Arg.val] at hdegHi
      have h := vkSsi_ugt_false hdegHi
      rw [BitVec.toNat_sub] at h; unfold vkAlgMaxCount at *; omega
    -- Insertion sort loop: i = 1 .. deg - 1
    floop_inv
      (inv := fun (iBv, ()) ml =>
        iBv.toNat ≤ degBv.toNat ∧
        (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
         VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
      (μ := fun (iBv, ()) => degBv.toNat - iBv.toNat)
    · fjump; exact ⟨by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega, hInvV⟩
    rename_i iBv mlI ihI hiLe hInvI
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hiLt
      have hi : iBv.toNat < degBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hiLt; exact vkSsi_ult_true hiLt
      have hI1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxCount at *; omega)
      have hPI : (posBv + iBv).toNat < heCap := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]; omega
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_rec64 starsPtr (fld := 1) rfl (by decide) hPI hHeCap (fperm% hInvI)
      intro _
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_rec64 starsPtr (fld := 4) rfl (by decide) hPI hHeCap (fperm% hInvI)
      intro _
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_rec64 starsPtr (fld := 5) rfl (by decide) hPI hHeCap (fperm% hInvI)
      intro _
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_rec64 starsPtr (fld := 6) rfl (by decide) hPI hHeCap (fperm% hInvI)
      intro _
      -- Inner j loop: while (j > 0 && moving == 1)
      floop_inv
        (inv := fun (jBv, mvBv, ()) ml =>
          jBv.toNat ≤ iBv.toNat ∧
          (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
           VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
        (μ := fun (jBv, mvBv, ()) => jBv.toNat + if mvBv = 1#64 then 1 else 0)
      · fjump; exact ⟨Nat.le_refl _, hInvI⟩
      rename_i jBv mvBv mlJ ihJ hjLe hInvJ
      apply wp_join_group (ts := []) (P := fun () ml =>
        (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
         VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
      · rintro _ ⟨⟩ mlJ' hInvJ'; apply vkSsi_wp_blk
        have hPJ : (posBv + jBv).toNat < heCap := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]; omega
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_rec64 starsPtr (fld := 1) rfl (by decide) hPJ hHeCap (fperm% hInvJ')
        intro m1 h1
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_rec64 starsPtr (fld := 4) rfl (by decide) hPJ hHeCap h1; intro m2 h2
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_rec64 starsPtr (fld := 5) rfl (by decide) hPJ hHeCap h2; intro m3 h3
        apply vkSsi_wp_add64
        apply vkSsi_wp_store_rec64 starsPtr (fld := 6) rfl (by decide) hPJ hHeCap h3; intro m4 h4
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ihI (iBv + 1#64, ()) m4 (by dsimp only; omega) ⟨by dsimp only; omega, fperm% h4⟩
      · intro Jexit hJexit
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hjGt
          have hjPos : 1 ≤ jBv.toNat := by
            simp only [CmpOp.evalBits, Arg.val] at hjGt
            have h := vkSsi_ult_true hjGt; rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hmv1
            have hmvEq : mvBv = 1#64 := by
              simp only [CmpOp.evalBits, Arg.val] at hmv1; exact of_decide_eq_true hmv1
            have hPJ : (posBv + jBv).toNat = posBv.toNat + jBv.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]
            have hP : (posBv + jBv - (1 : BitVec 64)).toNat = posBv.toNat + jBv.toNat - 1 := by
              rw [BitVec.toNat_sub, hPJ, show (1 : BitVec 64).toNat = 1 from rfl]
              unfold vkAlgMaxCount at *; omega
            have hPLt : (posBv + jBv - (1 : BitVec 64)).toNat < heCap := by omega
            have hP1Lt : (posBv + jBv - (1 : BitVec 64) + (1 : BitVec 64)).toNat < heCap := by
              rw [BitVec.toNat_add, hP, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]; omega
            have hJSub : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1 := by
              rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
            apply vkSsi_wp_add64; apply vkSsi_wp_sub64
            apply wp_join_group (ts := [i64, i64])
              (P := fun (j', mv', ()) ml =>
                (j'.toNat + if mv' = 1#64 then 1 else 0) <
                  jBv.toNat + (if mvBv = 1#64 then 1 else 0) ∧
                j'.toNat ≤ iBv.toNat ∧
                (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
                 VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
            · rintro _ ⟨j', mv', ⟨⟩⟩ ml' ⟨hdec, hjLe', hInv'⟩; apply vkSsi_wp_blk
              apply vkSsi_wp_jump; exact ihJ (j', mv', ()) ml' hdec ⟨hjLe', hInv'⟩
            · intro Jstep hJstep
              apply vkSsi_wp_load_rec64 starsPtr (fld := 4) rfl (by decide) hPLt hHeCap
                (fperm% hInvJ)
              intro _
              apply vkSsi_wp_load_rec64 starsPtr (fld := 5) rfl (by decide) hPLt hHeCap
                (fperm% hInvJ)
              intro _
              apply vkSsi_wp_load_rec64 starsPtr (fld := 6) rfl (by decide) hPLt hHeCap
                (fperm% hInvJ)
              intro _
              apply vkSsi_wp_call_angle_lt hAng; intro _ _
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _
                apply vkSsi_wp_add64; apply vkSsi_wp_addr_rec64_0 hP1Lt hHeCap
                apply vkSsi_wp_load_rec64 starsPtr (fld := 1) rfl (by decide) hPLt hHeCap
                  (fperm% hInvJ)
                intro _
                apply vkSsi_wp_store_rec64_fld starsPtr (fld := 1) rfl (by decide) hP1Lt hHeCap
                  (fperm% hInvJ)
                intro m1 h1
                apply vkSsi_wp_add64; apply vkSsi_wp_addr_rec64_0 hP1Lt hHeCap
                apply vkSsi_wp_load_rec64 starsPtr (fld := 4) rfl (by decide) hPLt hHeCap h1
                intro _
                apply vkSsi_wp_store_rec64_fld starsPtr (fld := 4) rfl (by decide) hP1Lt hHeCap h1
                intro m2 h2
                apply vkSsi_wp_add64; apply vkSsi_wp_addr_rec64_0 hP1Lt hHeCap
                apply vkSsi_wp_load_rec64 starsPtr (fld := 5) rfl (by decide) hPLt hHeCap h2
                intro _
                apply vkSsi_wp_store_rec64_fld starsPtr (fld := 5) rfl (by decide) hP1Lt hHeCap h2
                intro m3 h3
                apply vkSsi_wp_add64; apply vkSsi_wp_addr_rec64_0 hP1Lt hHeCap
                apply vkSsi_wp_load_rec64 starsPtr (fld := 6) rfl (by decide) hPLt hHeCap h3
                intro _
                apply vkSsi_wp_store_rec64_fld starsPtr (fld := 6) rfl (by decide) hP1Lt hHeCap h3
                intro m4 h4
                apply vkSsi_wp_sub64; apply vkSsi_wp_jump
                exact hJstep (jBv - (1 : BitVec 64), mvBv, ()) m4
                  ⟨by rw [hmvEq]; simp; omega, by omega, fperm% h4⟩
              · intro _; apply vkSsi_wp_jump
                exact hJstep (jBv, 0#64, ()) mlJ ⟨by rw [hmvEq]; simp, hjLe, hInvJ⟩
          · intro _; apply vkSsi_wp_jump; exact hJexit () mlJ hInvJ
        · intro _; apply vkSsi_wp_jump; exact hJexit () mlJ hInvJ
    -- Exit i loop -> Verification & wiring loop: k = 0 .. deg - 1
    intro _
    floop_inv
      (inv := fun (kBv, ()) ml =>
        kBv.toNat ≤ degBv.toNat ∧
        (VkSsiU32Slots hesPtr (8 * heCap) ⋆ VkSsiWordSlots starsPtr (8 * heCap) ⋆
         VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots degPtr vCap ⋆ R) ml)
      (μ := fun (kBv, ()) => degBv.toNat - kBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, hInvI⟩
    rename_i kBv mlK ihK hkLe hInvK
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hkLt
      have hk : kBv.toNat < degBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hkLt; exact vkSsi_ult_true hkLt
      have hK1 := vkSsi_bv64_add1_toNat (x := kBv) (by unfold vkAlgMaxCount at *; omega)
      have hIdx : (posBv + kBv).toNat = posBv.toNat + kBv.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]
      have hIdxLt : (posBv + kBv).toNat < heCap := by omega
      have hPosLt : posBv.toNat < heCap := by omega
      apply vkSsi_wp_add64
      apply wp_join_group (ts := []) (P := fun () ml => ml = mlK)
      · rintro _ ⟨⟩ mlK rfl; apply vkSsi_wp_blk
        apply vkSsi_wp_load_rec64 starsPtr (fld := 1) rfl (by decide) hIdxLt hHeCap (fperm% hInvK)
        intro heBv
        apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = mlK)
        · rintro _ ⟨nxtHeBv, ⟨⟩⟩ mlK rfl; apply vkSsi_wp_blk
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail3 mlK hInvK
          intro hheGe
          have hheLt : heBv.toNat < heCap := by
            simp only [CmpOp.evalBits, Arg.val] at hheGe; have := of_decide_eq_false hheGe; omega
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail3 mlK hInvK
          intro hnxtGe
          have hnxtLt : nxtHeBv.toNat < heCap := by
            simp only [CmpOp.evalBits, Arg.val] at hnxtGe; have := of_decide_eq_false hnxtGe; omega
          apply vkSsi_wp_load_rec32 hesPtr (fld := 2) rfl (by decide) hnxtLt hHeCap (fperm% hInvK)
          intro twU32; apply vkSsi_wp_zext32
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail3 mlK hInvK
          intro htwGe
          have htwLt : (BitVec.setWidth 64 twU32).toNat < heCap := by
            simp only [CmpOp.evalBits, Arg.val] at htwGe; have := of_decide_eq_false htwGe; omega
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail3 mlK hInvK
          intro _
          apply vkSsi_wp_addr_rec32_0 hheLt hHeCap; apply vkSsi_wp_trunc64
          apply vkSsi_wp_store_rec32_fld hesPtr (fld := 4) rfl (by decide) hheLt hHeCap
            (fperm% hInvK)
          intro m1 h1
          apply vkSsi_wp_addr_rec32_0 htwLt hHeCap; apply vkSsi_wp_trunc64
          apply vkSsi_wp_store_rec32_fld hesPtr (fld := 3) rfl (by decide) htwLt hHeCap h1
          intro m2 h2
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ihK (kBv + 1#64, ()) m2 (by dsimp only; omega) ⟨by dsimp only; omega, fperm% h2⟩
        · intro Jn hJn
          apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hK1Lt
            have hk1Lt : kBv.toNat + 1 < degBv.toNat := by
              simp only [CmpOp.evalBits, Arg.val] at hK1Lt
              have h := vkSsi_ult_true hK1Lt
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)] at h; omega
            have hIdx1 : (posBv + kBv + (1 : BitVec 64)).toNat < heCap := by
              rw [BitVec.toNat_add, hIdx, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold vkAlgMaxCount at *; omega)]; omega
            apply vkSsi_wp_add64
            apply vkSsi_wp_load_rec64 starsPtr (fld := 1) rfl (by decide) hIdx1 hHeCap
              (fperm% hInvK)
            intro _; apply vkSsi_wp_jump; exact hJn _ mlK rfl
          · intro _
            apply vkSsi_wp_load_rec64 starsPtr (fld := 1) rfl (by decide) hPosLt hHeCap
              (fperm% hInvK)
            intro _; apply vkSsi_wp_jump; exact hJn _ mlK rfl
      · intro Jchk hJchk
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hkGt
          have hkPos : 1 ≤ kBv.toNat := by
            simp only [CmpOp.evalBits, Arg.val] at hkGt
            have h := vkSsi_ult_true hkGt; rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
          have hIdxM : (posBv + kBv - (1 : BitVec 64)).toNat < heCap := by
            rw [BitVec.toNat_sub, hIdx, show (1 : BitVec 64).toNat = 1 from rfl]
            unfold vkAlgMaxCount at *; omega
          apply vkSsi_wp_sub64
          apply vkSsi_wp_load_rec64 starsPtr (fld := 4) rfl (by decide) hIdxM hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_sub64
          apply vkSsi_wp_load_rec64 starsPtr (fld := 5) rfl (by decide) hIdxM hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_sub64
          apply vkSsi_wp_load_rec64 starsPtr (fld := 6) rfl (by decide) hIdxM hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_load_rec64 starsPtr (fld := 4) rfl (by decide) hIdxLt hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_load_rec64 starsPtr (fld := 5) rfl (by decide) hIdxLt hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_load_rec64 starsPtr (fld := 6) rfl (by decide) hIdxLt hHeCap (fperm% hInvK)
          intro _
          apply vkSsi_wp_call_angle_lt hAng; intro _ _
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail3 mlK hInvK
          · intro _; apply vkSsi_wp_jump; exact hJchk () mlK rfl
        · intro _; apply vkSsi_wp_jump; exact hJchk () mlK rfl
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ihV (vBv + 1#64, ()) mlK (by dsimp only; omega) ⟨by dsimp only; omega, hInvK⟩
  intro _; apply vkSsi_wp_ret1; exact hQ 1#64 mlV (Or.inl rfl) hInvV

/-! ## 5. `brep_vkssi_dcel_cycle_is_ccw` WP Proof (fn 22a) -/

/-- 22a. [Tier 2] `brep_vkssi_dcel_cycle_is_ccw` exact extreme-vertex CCW/CW orientation WP. -/
public theorem brep_vkssi_dcel_cycle_is_ccw_wp (Γ : Env)
    (hRAng : Γ.Has "brep_vkssi_right_angle_lt" brepVkSsiRightAngleLtSpec) :
    ∀ xs m Q X, brepVkSsiDcelCycleIsCcwSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_cycle_is_ccw.body xs m Q X := by
  dsimp [brep_vkssi_dcel_cycle_is_ccw]
  rintro ⟨hesPtr, aPtr, startBv, clenBv, vminBv, nheBv, ⟨⟩⟩ m Q X
    ⟨na, heCap, R, hnaLo, hnaHi, hnheEq, h2naLe, hHeCap, hm0, hRoR, hQ⟩
  obtain ⟨mH, mR, hu, hdj, hH, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiU32Slots hesPtr (8 * heCap) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hu, hdj, hH, rfl⟩
  have hRoA := hRoR mR hRm
  have hBndA : 8 * (16 * na) < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
  unfold Func.wp brep_vkssi_dcel_cycle_is_ccw_body
  floop_inv
    (inv := fun (ccwBv, curBv, s2Bv, ()) ml =>
      ml = m ∧ (ccwBv = 0#64 ∨ ccwBv = 1#64) ∧ s2Bv.toNat ≤ clenBv.toNat)
    (μ := fun (_, _, s2Bv, ()) => clenBv.toNat - s2Bv.toNat)
  · fjump; exact ⟨rfl, Or.inr rfl, Nat.zero_le _⟩
  rename_i ihS hCcw hs2Le
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hs2Lt
    have hs2 : s2Bv.toNat < clenBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hs2Lt; exact vkSsi_ult_true hs2Lt
    have hS1 := vkSsi_bv64_add1_toNat (x := s2Bv) (by have := clenBv.isLt; omega)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hQ 2#64 (Or.inr (Or.inr rfl))
    intro hcurGe
    have hcurLt : curBv.toNat < 2 * na := by
      simp only [CmpOp.evalBits, Arg.val] at hcurGe; have := of_decide_eq_false hcurGe; omega
    have hcurCap : curBv.toNat < heCap := by omega
    apply wp_join_group (ts := [i64]) (P := fun (cBv, ()) ml =>
      ml = m ∧ (cBv = 0#64 ∨ cBv = 1#64))
    · rintro _ ⟨cBv, ⟨⟩⟩ m ⟨rfl, hCcw'⟩; apply vkSsi_wp_blk
      apply vkSsi_wp_load_rec32 hesPtr (fld := 3) rfl (by decide) hcurCap hHeCap hmEq; intro _
      apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihS (cBv, _, s2Bv + 1#64, ()) m (by dsimp only; omega)
        ⟨rfl, hCcw', by dsimp only; omega⟩
    · intro Jccw hJccw
      apply vkSsi_wp_load_rec32_0 hesPtr hcurCap hHeCap hmEq; intro _
      apply vkSsi_wp_zext32; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _
        apply vkSsi_wp_load_rec32 hesPtr (fld := 4) rfl (by decide) hcurCap hHeCap hmEq; intro pr32
        apply vkSsi_wp_zext32; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hQ 2#64 (Or.inr (Or.inr rfl))
        intro hprGe
        have hprLt : (BitVec.setWidth 64 pr32).toNat < 2 * na := by
          simp only [CmpOp.evalBits, Arg.val] at hprGe; have := of_decide_eq_false hprGe; omega
        have hprCap : (BitVec.setWidth 64 pr32).toNat < heCap := by omega
        apply vkSsi_wp_load_rec32 hesPtr (fld := 2) rfl (by decide) hprCap hHeCap hmEq; intro twp32
        apply vkSsi_wp_zext32; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hQ 2#64 (Or.inr (Or.inr rfl))
        intro htwpGe
        have htwpLt : (BitVec.setWidth 64 twp32).toNat < 2 * na := by
          simp only [CmpOp.evalBits, Arg.val] at htwpGe; have := of_decide_eq_false htwpGe; omega
        have hAout : (curBv >>> ((1 : BitVec 64).toNat % 64)).toNat < na := by
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
        have hAin : ((BitVec.setWidth 64 twp32) >>> ((1 : BitVec 64).toNat % 64)).toNat < na := by
          rw [BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
            Nat.shiftRight_eq_div_pow]; omega
        apply vkSsi_wp_lshr64
        apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
        · rintro _ ⟨txo, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
          apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
          · rintro _ ⟨tyo, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
            apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
            · rintro _ ⟨kpo, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
              apply vkSsi_wp_lshr64
              apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
              · rintro _ ⟨txi, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
                · rintro _ ⟨tyi, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
                  · rintro _ ⟨kpi, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                    apply wp_join_group (ts := [i64]) (P := fun (cBv, ()) ml =>
                      ml = m ∧ (cBv = 0#64 ∨ cBv = 1#64))
                    · rintro _ ⟨cBv, ⟨⟩⟩ m ⟨rfl, hc⟩; apply vkSsi_wp_blk
                      apply vkSsi_wp_jump; exact hJccw (cBv, ()) m ⟨rfl, hc⟩
                    · intro Jra hJra
                      apply vkSsi_wp_call_right_angle_lt hRAng; intro _ _
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _; apply vkSsi_wp_jump; exact hJra (0#64, ()) m ⟨rfl, Or.inl rfl⟩
                      · intro _; apply vkSsi_wp_jump; exact hJra (ccwBv, ()) m ⟨rfl, hCcw⟩
                  · intro J6 hJ6; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 9) rfl rfl (by decide)
                        hAin hBndA hRoA (fperm% hmEq); intro _
                      apply vkSsi_wp_jump; exact hJ6 _ m rfl
                    · intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 12) rfl rfl (by decide)
                        hAin hBndA hRoA (fperm% hmEq); intro _
                      apply vkSsi_wp_jump; exact hJ6 _ m rfl
                · intro J5 hJ5; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 8) rfl rfl (by decide)
                      hAin hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ5 _ m rfl
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 11) rfl rfl (by decide)
                      hAin hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ5 _ m rfl
              · intro J4 hJ4; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 7) rfl rfl (by decide)
                    hAin hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ4 _ m rfl
                · intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 10) rfl rfl (by decide)
                    hAin hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ4 _ m rfl
            · intro J3 hJ3; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _
                apply vkSsi_wp_load_ro64 (recW := 16) (fld := 9) rfl rfl (by decide)
                  hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ3 _ m rfl
              · intro _
                apply vkSsi_wp_load_ro64 (recW := 16) (fld := 12) rfl rfl (by decide)
                  hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ3 _ m rfl
          · intro J2 hJ2; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply vkSsi_wp_load_ro64 (recW := 16) (fld := 8) rfl rfl (by decide)
                hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ2 _ m rfl
            · intro _
              apply vkSsi_wp_load_ro64 (recW := 16) (fld := 11) rfl rfl (by decide)
                hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ2 _ m rfl
        · intro J1 hJ1; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 7) rfl rfl (by decide)
              hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ1 _ m rfl
          · intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 10) rfl rfl (by decide)
              hAout hBndA hRoA (fperm% hmEq); intro _; apply vkSsi_wp_jump; exact hJ1 _ m rfl
      · intro _; apply vkSsi_wp_jump; exact hJccw (ccwBv, ()) m ⟨rfl, hCcw⟩
  intro _; apply vkSsi_wp_ret1
  rcases hCcw with rfl | rfl
  · exact hQ 0#64 (Or.inl rfl)
  · exact hQ 1#64 (Or.inr (Or.inl rfl))

#assert_std3 vkSsi_wp_and64
#assert_std3 vkSsi_wp_or32
#assert_std3 vkSsi_wp_and32
#assert_std3 vkSsi_dcel_outEU_open
#assert_std3 vkSsi_dcel_outEU_close
#assert_std3 vkSsi_dcel_scrPtrs_open
#assert_std3 vkSsi_dcel_scrPtrs_close
#assert_std3 VkSsiDcelOpen
#assert_std3 vkSsi_dcel_arr8_load
#assert_std3 vkSsi_dcel_open_loads
#assert_std3 vkSsi_wp_load_ro64_0
#assert_std3 vkSsi_wp_load_ro64
#assert_std3 vkSsi_wp_addr_slot64
#assert_std3 vkSsi_wp_store_slot64_at
#assert_std3 vkSsi_wp_load_slot64_idx
#assert_std3 vkSsi_wp_store_slot64_idx
#assert_std3 vkSsi_wp_addr_rec64_0
#assert_std3 vkSsi_wp_addr_rec64
#assert_std3 vkSsi_wp_load_rec64
#assert_std3 vkSsi_wp_store_rec64_0
#assert_std3 vkSsi_wp_store_rec64
#assert_std3 vkSsi_wp_addr_rec32_0
#assert_std3 vkSsi_wp_addr_rec32
#assert_std3 vkSsi_wp_store_u32_at
#assert_std3 vkSsi_wp_load_rec32_0
#assert_std3 vkSsi_wp_load_rec32
#assert_std3 vkSsi_wp_store_rec32
#assert_std3 vkSsi_wp_store_rec64_fld
#assert_std3 vkSsi_wp_store_rec32_fld
#assert_std3 vkSsi_wp_store_arr_idx
#assert_std3 vkSsi_wp_store_arr_0
#assert_std3 vkSsi_wp_call_uf_find
#assert_std3 vkSsi_wp_call_angle_lt
#assert_std3 vkSsi_wp_call_right_angle_lt
#assert_std3 vkSsi_dcel_mul2_toNat
#assert_std3 brep_vkssi_dcel_init_twins_wp
#assert_std3 brep_vkssi_dcel_build_twins_stars_wp
#assert_std3 brep_vkssi_dcel_sort_wire_stars_wp
#assert_std3 brep_vkssi_dcel_cycle_is_ccw_wp

end LeanQbe.T.Examples.BRep.Proofs
