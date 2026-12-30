/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCallSpecs
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free `QbeCallSpec`, `NativeSpec`, & Concrete Curved Witness for `NativeBRepVKernelCurvedBool`
  (`BRep/Proofs/VKernelCurvedBoolCallSpecs.lean`)

Provides arch-free contracts lifted by both `Amd64` and `Arm64`
`NativeBRepVKernelCurvedBoolSoundness` (`<= std3`, `0 sorry`, `100% #assert_std3`):
1. `vkcbCheckSurf_callSpec`: flat-buffer `QbeCallSpec` for `brep_vkcb_check_surf`
2. `vkcbPlaneQuadricConic_nativeSpec`: full pointer-graph `NativeSpec` for Layer 1
   `brep_vkcb_plane_quadric_conic`
3. `vkcbVerifyCurvedStitch_nativeSpec`: full pointer-graph `NativeSpec` for Layer 3
   `brep_vkcb_verify_curved_stitch`
4. `witVkcbTiltPlaneCylPayload` (`384` B) & `witVkcbPlaneQuadricConic_nativeSpec_ok`:
   concrete position-independent tilted `(3, 4, 5)` `Plane ∩ Cylinder(R = 10)` ellipse witness
   returning `rc = 1#64`, `kind = vkcbConicEllipse`, and the exact `CReal` algebraic conic identity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

@[expose] public section

def vkcbCheckSurfNativeArgs : List NativeArg :=
  [.imm 0]

def vkcbPlaneQuadricConicNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0]

def vkcbEvalSurfValQNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkcbEvalSurfSignQNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkcbCertifyCurveOnPairNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkcbClassifyCsgQNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkcbLiftUvAndClassifyCellsNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

def vkcbSelectBoolFacesNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0]

def vkcbVerifyCurvedStitchNativeArgs : List NativeArg :=
  [.imm 0, .imm 0, .imm 0, .imm 0, .imm 0]

/-- Concrete tilted `(3, 4, 5)` plane (`frameScale = 5`, `U = (4, 0, -3)`, `V = (0, 5, 0)`,
`W = (3, 0, 4)`) for the dual-arch `ByteSteps` ellipse witness. -/
def witVkcbTiltPlane : VkabSurfModel :=
  { surfId := 0, kind := vkabSurfPlane, frameScale := 5
    cx := 0, cy := 0, cz := 0
    ux := 4, uy := 0, uz := -3
    vx := 0, vy := 5, vz := 0
    wx := 3, wy := 0, wz := 4
    r1 := 0, r2 := 0 }

/-- Concrete vertical cylinder `x² + y² = 10²` for the dual-arch `ByteSteps` ellipse witness. -/
def witVkcbCylR10 : VkabSurfModel :=
  { surfId := 1, kind := vkabSurfCylinder, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0
    vx := 0, vy := 1, vz := 0
    wx := 0, wy := 0, wz := 1
    r1 := 10, r2 := 0 }

/-- 15 `i64`/`u64` tail words (`bytes [8..128)`) of a `BrepVkabSurf`. -/
def vkcbSurfTailWords (s : VkabSurfModel) : List (BitVec 64) :=
  [ BitVec.ofNat 64 s.frameScale
  , BitVec.ofInt 64 s.cx, BitVec.ofInt 64 s.cy, BitVec.ofInt 64 s.cz
  , BitVec.ofInt 64 s.ux, BitVec.ofInt 64 s.uy, BitVec.ofInt 64 s.uz
  , BitVec.ofInt 64 s.vx, BitVec.ofInt 64 s.vy, BitVec.ofInt 64 s.vz
  , BitVec.ofInt 64 s.wx, BitVec.ofInt 64 s.wy, BitVec.ofInt 64 s.wz
  , BitVec.ofInt 64 s.r1, BitVec.ofInt 64 s.r2 ]

/-- Exact 128-byte LP64 encoding of a `BrepVkabSurf`. -/
def vkcbEncSurf (s : VkabSurfModel) : List UInt8 :=
  vkEncU32 (BitVec.ofNat 32 s.surfId) ++ vkEncU32 (BitVec.ofNat 32 s.kind) ++
    (vkcbSurfTailWords s).flatMap vkEncU64

/-- Position-independent 384-byte payload (`witVkcbTiltPlane` at `[0..128)`,
`witVkcbCylR10` at `[128..256)`, zeroed `BrepVkcbConic2D` slot at `[256..384)`). -/
def witVkcbTiltPlaneCylPayload : List UInt8 :=
  vkcbEncSurf witVkcbTiltPlane ++ vkcbEncSurf witVkcbCylR10 ++
    (List.replicate 16 (0#64)).flatMap vkEncU64

end

/-! ## 1. Internal Byte-Slice & Env Helpers -/

private theorem vkcb_specs_nodup : (vkcbSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkcbSpecs.map SpecEntry.name = brepVKernelCurvedBoolMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelCurvedBoolSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelCurvedBoolMod_ok.nodup).1

private theorem vkcb_env_has {e : SpecEntry} (hmem : e ∈ vkcbSpecs)
    (hnoex : e.noExit = false) : brepVKernelCurvedBoolEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkcb_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkcb_fn_wp {f : Fn} (hf : f ∈ brepVKernelCurvedBoolMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelCurvedBoolEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelCurvedBoolEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelCurvedBoolMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

private theorem vkcb_encU32_len (v : BitVec 32) : (vkEncU32 v).length = 4 := by
  simp [vkEncU32, Int.toBytes_length]

private theorem vkcb_encU64_len (v : BitVec 64) : (vkEncU64 v).length = 8 := by
  simp [vkEncU64, Int.toBytes_length]

private theorem vkcb_flatMap_encU64_len (ws : List (BitVec 64)) :
    (ws.flatMap vkEncU64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, vkcb_encU64_len, ih, List.length_cons]
    omega

private theorem vkcb_encSurf_len (s : VkabSurfModel) : (vkcbEncSurf s).length = 128 := by
  rw [vkcbEncSurf, List.length_append, List.length_append, vkcb_encU32_len, vkcb_encU32_len,
    vkcb_flatMap_encU64_len]
  rfl

private theorem vkcb_encU64_list_at (ptr : BitVec 64) (ws : List (BitVec 64))
    (hLen : 8 * ws.length ≤ 2 ^ 64) :
    Eq ((ws.flatMap vkEncU64).At ptr) = array64 ptr ws := by
  induction ws generalizing ptr with
  | nil =>
    funext m; apply propext
    rw [array64_nil, emp_iff, List.flatMap_nil, list_At_nil_eq_empty]; exact eq_comm
  | cons w rest ih =>
    simp only [List.flatMap_cons, array64]
    have hL : (vkEncU64 w).length + (rest.flatMap vkEncU64).length ≤ 2 ^ 64 := by
      rw [vkcb_encU64_len, vkcb_flatMap_encU64_len]; simp at hLen; omega
    rw [Mem.At_append_sep (vkEncU64 w) (rest.flatMap vkEncU64) ptr hL, vkcb_encU64_len,
      show Eq ((vkEncU64 w).At ptr) = cell64 ptr w from rfl,
      show ptr + BitVec.ofNat 64 8 = ptr + 8#64 from rfl,
      ih (ptr + 8#64) (by simp at hLen; omega)]
    rfl

private theorem vkcb_array64_load_i {ptr : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    loadVal m i64 (ptr + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  induction ws generalizing ptr i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array64] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell64 (fperm% hm : (cell64 ptr w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : ptr + 8#64 + BitVec.ofNat 64 (8 * j) = ptr + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [hA] using ih hj (fperm% hm : (array64 (ptr + 8#64) rest ⋆ _) m)

private theorem vkcb_array64_to_word64Slots {ptr : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 ptr ws ⋆ R) m) :
    (VkcbWord64Slots ptr ws.length ⋆ R) m := by
  induction ws generalizing ptr R m with
  | nil => simpa [array64, VkcbWord64Slots] using hm
  | cons w rest ih =>
    simp only [array64, List.length_cons, VkcbWord64Slots] at hm ⊢
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ :=
      sep_iff.mp (fperm% hm : (cell64 ptr w ⋆ (array64 (ptr + 8#64) rest ⋆ R)) m)
    have hSub := ih (ptr := ptr + 8#64) (R := R) hRest
    have hEx : ((fun mx => ∃ v : BitVec 64, cell64 ptr v mx) ⋆
        (VkcbWord64Slots (ptr + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hC⟩, hSub⟩
    fperm hEx

private theorem vkcb_toBytes_ofInt32_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := by decide
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 32 x).msb <;> simp

private theorem vkcb_toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 64 x).msb <;> simp

private theorem vkcb_eq_At_4_eq_cell32 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 4) :
    Eq (bs.At p) = cell (t := i32) p (vkDecW32 bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 4 ((vkDecW32 bs).setWidth 32).toInt).At p)
  simp only [BitVec.setWidth_eq]; unfold vkDecW32
  rw [vkcb_toBytes_ofInt32_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem vkcb_eq_At_8_eq_cell64 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 8) :
    Eq (bs.At p) = cell64 p (vkDecW64 bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 8 (vkDecW64 bs).toInt).At p)
  unfold vkDecW64; rw [vkcb_toBytes_ofInt64_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem vkcb_at_load64 {bs : List UInt8} {p : BitVec 64} {k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : bs.length ≤ 2 ^ 64) (hk : 8 * k + 8 ≤ bs.length)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * k)) = some (vkDecU64At bs (8 * k)) := by
  let off := 8 * k
  let b1 := bs.take off; let b2 := (bs.drop off).take 8; let b3 := bs.drop (off + 8)
  have hl1 : b1.length = off := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hl2 : b2.length = 8 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hl3 : b3.length = bs.length - (off + 8) := List.length_drop
  have h23 : b2.length + b3.length = bs.length - off := by omega
  have h123 : b1.length + (b2 ++ b3).length = bs.length := by rw [List.length_append]; omega
  have hdrop : bs.drop off = b2 ++ b3 := by
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using (List.take_append_drop 8 (bs.drop off)).symm
  have hcat : bs = b1 ++ (b2 ++ b3) := by rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (h123.symm ▸ hl)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off)
    (h23.symm ▸ Nat.le_trans (Nat.sub_le _ _) hl)
  rw [← hcat, hl1, hsep2, vkcb_eq_At_8_eq_cell64 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  exact loadVal_cell64 (fperm% hm : (cell64 (p + BitVec.ofNat 64 off) (vkDecW64 b2) ⋆ _) m)

private theorem vkcb_at_load32 {bs : List UInt8} {p : BitVec 64} {k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : bs.length ≤ 2 ^ 64) (hk : 4 * k + 4 ≤ bs.length)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i32 (p + BitVec.ofNat 64 (4 * k)) =
      some (BitVec.ofNat 32 (vkDecU32At bs (4 * k))) := by
  let off := 4 * k
  let b1 := bs.take off; let b2 := (bs.drop off).take 4; let b3 := bs.drop (off + 4)
  have hl1 : b1.length = off := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hl2 : b2.length = 4 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hl3 : b3.length = bs.length - (off + 4) := List.length_drop
  have h23 : b2.length + b3.length = bs.length - off := by omega
  have h123 : b1.length + (b2 ++ b3).length = bs.length := by rw [List.length_append]; omega
  have hdrop : bs.drop off = b2 ++ b3 := by
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using (List.take_append_drop 4 (bs.drop off)).symm
  have hcat : bs = b1 ++ (b2 ++ b3) := by rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (h123.symm ▸ hl)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off)
    (h23.symm ▸ Nat.le_trans (Nat.sub_le _ _) hl)
  rw [← hcat, hl1, hsep2, vkcb_eq_At_4_eq_cell32 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  have hOf : BitVec.ofNat 32 (vkDecU32At bs off) = vkDecW32 b2 := by
    unfold vkDecU32At; apply BitVec.eq_of_toNat_eq; simp [b2]
  rw [hOf]
  exact loadVal_cell (t := i32) (by decide)
    (fperm% hm : (cell (t := i32) (p + BitVec.ofNat 64 off) (vkDecW32 b2) ⋆ _) m)

private theorem vkcb_bv64_toInt_inI64 (x : BitVec 64) : vkabInI64 x.toInt := by
  unfold vkabInI64; exact ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem vkcb_decodeVkabSurf_roAt {bs : List UInt8} {s : VkabSurfModel} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdec : decodeVkabSurf? bs = some s) (hm : (Eq (bs.At p) ⋆ R) m) :
    VkabSurfRoAt p s m := by
  unfold decodeVkabSurf? at hdec
  by_cases hl : bs.length = 128
  · simp only [hl, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
    have hbl : bs.length ≤ 2 ^ 64 := by omega
    have l0 := vkcb_at_load32 (k := 0) hbl (by omega) hm
    have l1 := vkcb_at_load32 (k := 1) hbl (by omega) hm
    have l2 := vkcb_at_load64 (k := 1) hbl (by omega) hm
    have l3 := vkcb_at_load64 (k := 2) hbl (by omega) hm
    have l4 := vkcb_at_load64 (k := 3) hbl (by omega) hm
    have l5 := vkcb_at_load64 (k := 4) hbl (by omega) hm
    have l6 := vkcb_at_load64 (k := 5) hbl (by omega) hm
    have l7 := vkcb_at_load64 (k := 6) hbl (by omega) hm
    have l8 := vkcb_at_load64 (k := 7) hbl (by omega) hm
    have l9 := vkcb_at_load64 (k := 8) hbl (by omega) hm
    have l10 := vkcb_at_load64 (k := 9) hbl (by omega) hm
    have l11 := vkcb_at_load64 (k := 10) hbl (by omega) hm
    have l12 := vkcb_at_load64 (k := 11) hbl (by omega) hm
    have l13 := vkcb_at_load64 (k := 12) hbl (by omega) hm
    have l14 := vkcb_at_load64 (k := 13) hbl (by omega) hm
    have l15 := vkcb_at_load64 (k := 14) hbl (by omega) hm
    have l16 := vkcb_at_load64 (k := 15) hbl (by omega) hm
    have hNat : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x =>
      BitVec.eq_of_toNat_eq (by simp)
    refine ⟨⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _,
        vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _,
        vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _,
        vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _,
        vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _,
        vkcb_bv64_toInt_inI64 _, vkcb_bv64_toInt_inI64 _⟩,
      by simpa using l0, by simpa using l1, by simpa [hNat] using l2,
      by simpa [BitVec.ofInt_toInt] using l3, by simpa [BitVec.ofInt_toInt] using l4,
      by simpa [BitVec.ofInt_toInt] using l5, by simpa [BitVec.ofInt_toInt] using l6,
      by simpa [BitVec.ofInt_toInt] using l7, by simpa [BitVec.ofInt_toInt] using l8,
      by simpa [BitVec.ofInt_toInt] using l9, by simpa [BitVec.ofInt_toInt] using l10,
      by simpa [BitVec.ofInt_toInt] using l11, by simpa [BitVec.ofInt_toInt] using l12,
      by simpa [BitVec.ofInt_toInt] using l13, by simpa [BitVec.ofInt_toInt] using l14,
      by simpa [BitVec.ofInt_toInt] using l15, by simpa [BitVec.ofInt_toInt] using l16⟩
  · have hbf : (bs.length == 128) = false := beq_false_of_ne hl
    simp [hbf] at hdec

private theorem vkcb_arena_one_ro {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (hLen : 0 < ins.size) (hin : ArenaMatchesInputs inBufs ins)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 rest, inBufs = (p0, ins[0]) :: rest ∧
      (Eq (ins[0].At p0) ⋆ (arenaMem rest ⋆ arenaMem scrBufs)) m := by
  rcases hin with ⟨hIL, hIE⟩
  rcases inBufs with _ | ⟨⟨p0, b0⟩, rest⟩
  · simp at hIL; omega
  · have hb0 : b0 = ins[0] := hIE 0 hLen
    subst hb0
    dsimp only [arenaMem] at hm
    exact ⟨p0, rest, rfl, by fperm hm⟩

private theorem vkcb_encSurf_roAt {s : VkabSurfModel} {ptr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdec : decodeVkabSurf? (vkcbEncSurf s) = some s)
    (hm : (Eq ((vkcbEncSurf s).At ptr) ⋆ R) m) :
    VkabSurfRoAt ptr s m :=
  vkcb_decodeVkabSurf_roAt hdec hm

/-! ## 2. Public `QbeCallSpec`, `NativeSpec`, & Concrete Ellipse Witness -/

public section

/-- 1a. Arch-free `QbeCallSpec` for `brep_vkcb_check_surf` (`NativeBRepVKernelCurvedBool`;
fail-closed soundness for `Real.lift` over any `ArenaNoWrap` buffer including `p0 = 0#64`;
see `vkcbCheckSurf_nativeSpec` for the non-NULL biconditional `rc = 1#64 ↔ VkabSurfValid s`). -/
theorem vkcbCheckSurf_callSpec :
    QbeCallSpec brepVKernelCurvedBoolUnit "brep_vkcb_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfDom vkAbCheckSurfPost := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_vkcb_check_surf, by
        simp [brepVKernelCurvedBoolUnit, brepVKernelCurvedBoolMod,
          brepVKernelCurvedBool_fns], rfl⟩,
     rfl, fun ins hdom =>
       (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin _ _ _ m hm
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, rest, rfl, hAt⟩ := vkcb_arena_one_ro h0lt hin hm
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex.2
  have hDec0 : decodeVkabSurf? ins[0] = some s := by
    simpa [Array.getElem?_eq_getElem h0lt] using hs
  have hRo := vkcb_decodeVkabSurf_roAt hDec0 hAt
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_check_surf", [i64], [i64], vkcbCheckSurfSpec, false⟩)
      (by simp [vkcbSpecs]) rfl
  simp only [nativeArgs, vkAbCheckSurfAbi, vkOneRoPtrAbi, NativeAbi.ofBufArgs, ofBufArgsList,
    NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  by_cases hp0 : p0 = 0#64
  · exact hHas (p0, ()) m _ _ (Or.inl ⟨hp0, ⟨#[], ArenaReadsOuts.empty, s, hs, Or.inr rfl,
      fun h => by cases h⟩⟩)
  · exact hHas (p0, ()) m _ _ (Or.inr ⟨hp0, s, hRo, fun rc hRng hIff =>
      ⟨#[], ArenaReadsOuts.empty, s, hs, hRng, hIff.mp⟩⟩)

/-- 1b. Full biconditional `NativeSpec` for `brep_vkcb_check_surf`. -/
theorem vkcbCheckSurf_nativeSpec
    {sPtr : BitVec 64} {s : VkabSurfModel} {m : Mem 64} {X : XPost}
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr s m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_check_surf"
      vkcbCheckSurfNativeArgs (sPtr, ()) m
      (fun rets m' =>
        m' = m ∧
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrDegenerate) ∧
        (rets.1 = 1#64 ↔ VkabSurfValid s)) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_check_surf", [i64], [i64], vkcbCheckSurfSpec, false⟩)
      (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_check_surf ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_check_surf.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (sPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hSNe, s, hSRo, fun _ hRng hIff => ⟨rfl, hRng, hIff⟩⟩))

/-- 2. Full pointer-graph `NativeSpec` for Layer 1 `brep_vkcb_plane_quadric_conic`. -/
theorem vkcbPlaneQuadricConic_nativeSpec
    {plPtr qPtr outPtr : BitVec 64} {pl q : VkabSurfModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hPlNe : plPtr ≠ 0#64) (hQNe : qPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hRmR : R mR) (hPlRo : VkabSurfRoAt plPtr pl mR) (hQRo : VkabSurfRoAt qPtr q mR)
    (hMem : (VkcbConic2DSlot outPtr ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_plane_quadric_conic"
      vkcbPlaneQuadricConicNativeArgs (plPtr, qPtr, outPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrDegenerate) ∧
        (rets.1 = 1#64 ↔ VkcbPlaneQuadricValid pl q) ∧
        (rets.1 = 1#64 → (VkcbConic2DAt outPtr (vkcbPlaneQuadricConic pl q) ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_plane_quadric_conic"
      vkcbPlaneQuadricConicSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_plane_quadric_conic", [i64, i64, i64], [i64],
      vkcbPlaneQuadricConicSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_plane_quadric_conic ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_plane_quadric_conic.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (plPtr, qPtr, outPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hPlNe, hQNe, hOutNe, pl, q, R, mR, hRmR, hPlRo, hQRo, hMem,
      fun _ _ hRng hIff hOut => ⟨hRng, hIff, fun h1 => by
        dsimp only at h1; simp only [h1, ↓reduceIte] at hOut; exact hOut⟩⟩))

/-- 3. Full biconditional `NativeSpec` for Layer 2 `brep_vkcb_eval_surf_val_q`. -/
theorem vkcbEvalSurfValQ_nativeSpec
    {sPtr px py pz qBv outPtr : BitVec 64} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hRmR : R mR) (hSRo : VkcbSurfRoAt sPtr s mR)
    (hMem : (VkcbEvalOutSlot outPtr ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_eval_surf_val_q"
      vkcbEvalSurfValQNativeArgs (sPtr, px, py, pz, qBv, outPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrDegenerate) ∧
        (rets.1 = 1#64 ↔ VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat) ∧
        (rets.1 = 1#64 →
          (VkcbEvalOutAt outPtr
            (vkcbSurfEvalOutQ s px.toInt py.toInt pz.toInt qBv.toNat) ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_eval_surf_val_q" vkcbEvalSurfValQSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_eval_surf_val_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbEvalSurfValQSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_eval_surf_val_q ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_eval_surf_val_q.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (sPtr, px, py, pz, qBv, outPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hSNe, hONe, s, R, mR, hRmR, hSRo, hMem,
      fun _ _ hRng hIff hOut => ⟨hRng, hIff, fun h1 => by
        dsimp only at h1; simp only [h1, ↓reduceIte] at hOut; exact hOut⟩⟩))

/-- 4. Full exact `NativeSpec` for Layer 2 `brep_vkcb_eval_surf_sign_q`. -/
theorem vkcbEvalSurfSignQ_nativeSpec
    {sPtr px py pz qBv inwBv : BitVec 64} {s : VkabSurfModel} {m : Mem 64} {X : XPost}
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr s m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_eval_surf_sign_q"
      vkcbEvalSurfSignQNativeArgs (sPtr, px, py, pz, qBv, inwBv, ()) m
      (fun rets m' =>
        m' = m ∧
        (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1 →
          rets.1 = BitVec.ofInt 64
            (vkcbSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) ∧
        (¬ (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1) →
          rets.1 = BitVec.ofInt 64 vkcbEvalErr)) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_eval_surf_sign_q" vkcbEvalSurfSignQSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_eval_surf_sign_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbEvalSurfSignQSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_eval_surf_sign_q ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_eval_surf_sign_q.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (sPtr, px, py, pz, qBv, inwBv, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hSNe, s, hSRo, fun _ hOk hErr => ⟨rfl, hOk, hErr⟩⟩))

/-- 5. Full biconditional `NativeSpec` for Layer 2 `brep_vkcb_certify_curve_on_pair`. -/
theorem vkcbCertifyCurveOnPair_nativeSpec
    {saPtr sbPtr ptsPtr nPtsBv tolNumBv tolDenBv : BitVec 64}
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel} {m : Mem 64} {X : XPost}
    (hSaNe : saPtr ≠ 0#64) (hSbNe : sbPtr ≠ 0#64) (hPtsNe : ptsPtr ≠ 0#64)
    (hSaRo : VkcbSurfRoAt saPtr sa m) (hSbRo : VkcbSurfRoAt sbPtr sb m)
    (hnPts : nPtsBv.toNat = pts.length) (hLen58 : pts.length < 2 ^ 58)
    (hPtsRo : ∀ (k : Nat) (hk : k < pts.length),
      VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_certify_curve_on_pair"
      vkcbCertifyCurveOnPairNativeArgs (saPtr, sbPtr, ptsPtr, nPtsBv, tolNumBv, tolDenBv, ()) m
      (fun rets m' =>
        m' = m ∧
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrCertFail) ∧
        (rets.1 = 1#64 ↔
          VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat)) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_certify_curve_on_pair"
      vkcbCertifyCurveOnPairSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_certify_curve_on_pair", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbCertifyCurveOnPairSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_certify_curve_on_pair ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_certify_curve_on_pair.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (saPtr, sbPtr, ptsPtr, nPtsBv, tolNumBv, tolDenBv, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hSaNe, hSbNe, hPtsNe, sa, sb, pts, hSaRo, hSbRo, hnPts, hLen58, hPtsRo,
      fun _ hRng hIff => ⟨rfl, hRng, hIff⟩⟩))

/-- 6. Full exact 3-way `NativeSpec` for Layer 3 `brep_vkcb_classify_csg_q`. -/
theorem vkcbClassifyCsgQ_nativeSpec
    {solPtr px py pz qBv scrPtr bufPtr : BitVec 64}
    {sol : VkabSolidDescModel} {cap : Nat} {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hSolNe : solPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R mR) (hSolRo : VkcbSolidDescRoAt solPtr sol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hMem : (VkcbWord64Slots bufPtr cap ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_classify_csg_q"
      vkcbClassifyCsgQNativeArgs (solPtr, px, py, pz, qBv, scrPtr, ()) m
      (fun rets m' =>
        (VkcbWord64Slots bufPtr cap ⋆ R) m' ∧
        let validBase :=
          1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧
          vkcbInScaledQ qBv.toNat px.toInt ∧ vkcbInScaledQ qBv.toNat py.toInt ∧
          vkcbInScaledQ qBv.toNat pz.toInt ∧ VkcbSolidDescValidForQ sol qBv.toNat
        (validBase ∧ sol.nodes.length ≤ cap →
          rets.1 = BitVec.ofInt 64 (vkcbClassifyCsgQ sol px.toInt py.toInt pz.toInt qBv.toNat)) ∧
        (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
         0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length →
          rets.1 = BitVec.ofInt 64 vkcbCapErr) ∧
        (¬ validBase ∧ ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
         0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
          rets.1 = BitVec.ofInt 64 vkcbEvalErr)) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_classify_csg_q" vkcbClassifyCsgQSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_classify_csg_q", [i64, i64, i64, i64, i64, i64], [i64],
      vkcbClassifyCsgQSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_classify_csg_q ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_classify_csg_q.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (solPtr, px, py, pz, qBv, scrPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hSolNe, hScrNe, sol, bufPtr, cap, R, mR, hBufNe, hRmR, hSolRo, hScrRo, hMem,
      fun _ _ hPost => hPost⟩))

/-- 7. Full biconditional `NativeSpec` for Layer 3 `brep_vkcb_lift_uv_and_classify_cells`. -/
theorem vkcbLiftUvAndClassifyCells_nativeSpec
    {fsPtr solPtr cellsPtr nCellsBv outPtr scrPtr bufPtr : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {cap : Nat} {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hFsNe : fsPtr ≠ 0#64) (hSolNe : solPtr ≠ 0#64) (hCNe : cellsPtr ≠ 0#64)
    (hONe : outPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R mR) (hnCells : nCellsBv.toNat = cells.length) (hLen58 : cells.length < 2 ^ 58)
    (hFsRo : VkcbSurfRoAt fsPtr faceSurf mR) (hSolRo : VkcbSolidDescRoAt solPtr otherSol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hCellsRo : ∀ (k : Nat) (hk : k < cells.length),
      VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR)
    (hMem : (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_lift_uv_and_classify_cells"
      vkcbLiftUvAndClassifyCellsNativeArgs
      (fsPtr, solPtr, cellsPtr, nCellsBv, outPtr, scrPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrDegenerate ∨
          rets.1 = BitVec.ofNat 64 vkcbErrCapacity) ∧
        (rets.1 = 1#64 ↔
          VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) ∧
        (rets.1 = 1#64 →
          (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells) ⋆
            VkcbWord64Slots bufPtr cap ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_lift_uv_and_classify_cells"
      vkcbLiftUvAndClassifyCellsSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_lift_uv_and_classify_cells",
      [i64, i64, i64, i64, i64, i64], [i64], vkcbLiftUvAndClassifyCellsSpec, false⟩)
      (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_lift_uv_and_classify_cells ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_lift_uv_and_classify_cells.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (fsPtr, solPtr, cellsPtr, nCellsBv, outPtr, scrPtr, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hFsNe, hSolNe, hCNe, hONe, hScrNe, faceSurf, otherSol, cells, bufPtr, cap, R, mR,
      hBufNe, hRmR, hnCells, hLen58, hFsRo, hSolRo, hScrRo, hCellsRo, hMem,
      fun _ _ hRng hIff hOut => ⟨hRng, hIff, fun h1 => by
        dsimp only at h1; simp only [h1, ↓reduceIte] at hOut; exact hOut⟩⟩))

/-- 8. Full biconditional `NativeSpec` for Layer 3 `brep_vkcb_select_bool_faces`. -/
theorem vkcbSelectBoolFaces_nativeSpec
    {opBv sideAPtr sideBPtr outAPtr outBPtr : BitVec 64}
    {cellsA cellsB : List VkcbCellClassModel} {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hANe : sideAPtr ≠ 0#64) (hBNe : sideBPtr ≠ 0#64)
    (hRmR : R mR)
    (hARo : VkcbSideBufRoAt sideAPtr outAPtr cellsA mR)
    (hBRo : VkcbSideBufRoAt sideBPtr outBPtr cellsB mR)
    (hMem : (VkcbWord64Slots outAPtr cellsA.length ⋆
      VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_select_bool_faces"
      vkcbSelectBoolFacesNativeArgs (opBv, sideAPtr, sideBPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrDegenerate) ∧
        (rets.1 = 1#64 ↔
          opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB) ∧
        (rets.1 = 1#64 →
          (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
            VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_select_bool_faces" vkcbSelectBoolFacesSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_select_bool_faces", [i64, i64, i64], [i64],
      vkcbSelectBoolFacesSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_select_bool_faces ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_select_bool_faces.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (opBv, sideAPtr, sideBPtr, ()) m _ (fun _ _ _ _ => False)
    (Or.inr ⟨hANe, hBNe, outAPtr, outBPtr, cellsA, cellsB, R, mR, hRmR, hARo, hBRo, hMem,
      fun _ _ hRng hIff hOut => ⟨hRng, hIff, fun h1 => by
        dsimp only at h1; simp only [h1, ↓reduceIte] at hOut; exact hOut⟩⟩))

/-- 9. Full pointer-graph `NativeSpec` for Layer 3 `brep_vkcb_verify_curved_stitch`. -/
theorem vkcbVerifyCurvedStitch_nativeSpec
    {hdrPtr hesPtr outShellPtr qPtr outNPtr : BitVec 64}
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {X : XPost}
    (hHdrNe : hdrPtr ≠ 0#64) (hHesNe : hesPtr ≠ 0#64) (hOutNe : outShellPtr ≠ 0#64)
    (hQNe : qPtr ≠ 0#64) (hNNe : outNPtr ≠ 0#64)
    (hRmR : R mR) (hHdrRo : VkcbStitchHdrRoAt hdrPtr hdr mR)
    (hLen : hes.length = hdr.nHes) (hLen57 : hes.length < 2 ^ 57)
    (hHesRo : ∀ (h : Nat) (hh : h < hes.length),
      VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR)
    (hMem : (VkcbWord64Slots outShellPtr hdr.nFaces ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
      (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR) m) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_verify_curved_stitch"
      vkcbVerifyCurvedStitchNativeArgs (hdrPtr, hesPtr, outShellPtr, qPtr, outNPtr, ()) m
      (fun rets m' =>
        (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkcbErrCapacity ∨
          rets.1 = BitVec.ofNat 64 vkcbErrCertFail) ∧
        (rets.1 = 1#64 ↔ VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) ∧
        (rets.1 = 1#64 →
          let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
          (VkcbWord64ArrayAt outShellPtr shells ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
            cell64 outNPtr (BitVec.ofNat 64 nShells) ⋆ R) m')) X := by
  have hHas : brepVKernelCurvedBoolEnv.Has "brep_vkcb_verify_curved_stitch"
      vkcbVerifyCurvedStitchSpec :=
    vkcb_env_has (e := ⟨"brep_vkcb_verify_curved_stitch", [i64, i64, i64, i64, i64], [i64],
      vkcbVerifyCurvedStitchSpec, false⟩) (by simp [vkcbSpecs]) rfl
  have hMemFn : brep_vkcb_verify_curved_stitch ∈ brepVKernelCurvedBoolMod.fns := by
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  refine ⟨brep_vkcb_verify_curved_stitch.body, hMemFn, ?_⟩
  exact vkcb_fn_wp hMemFn (hHas (hdrPtr, hesPtr, outShellPtr, qPtr, outNPtr, ()) m _
    (fun _ _ _ _ => False)
    (Or.inr ⟨hHdrNe, hHesNe, hOutNe, hQNe, hNNe, hdr, hes, R, mR, hRmR, hHdrRo, hLen, hLen57,
      hHesRo, hMem, fun _ _ hRng hIff hOut => ⟨hRng, hIff, fun h1 => by
        dsimp only at h1; simp only [h1, ↓reduceIte] at hOut; exact hOut⟩⟩))

/-- Length of the concrete tilted `Plane ∩ Cylinder(R = 10)` ellipse witness payload (`384` B). -/
theorem witVkcbTiltPlaneCylPayload_length : witVkcbTiltPlaneCylPayload.length = 384 := by
  simp [witVkcbTiltPlaneCylPayload, vkcb_encSurf_len, vkcb_encU64_len]

/-- Concrete position-independent 384-byte payload `witVkcbTiltPlaneCylPayload` satisfies
`brepVKernelCurvedBoolUnit.nativeSpec` for `brep_vkcb_plane_quadric_conic`, returning
`rc = 1#64`, `kind = vkcbConicEllipse`, `discSgn = -1`, `flags = 1`, AND the exact `CReal`
algebraic conic identity! -/
theorem witVkcbPlaneQuadricConic_nativeSpec_ok (base : BitVec 64)
    (hNe : base ≠ 0#64 ∧ base + 128#64 ≠ 0#64 ∧ base + 256#64 ≠ 0#64) :
    brepVKernelCurvedBoolUnit.nativeSpec "brep_vkcb_plane_quadric_conic"
      vkcbPlaneQuadricConicNativeArgs
      (base, base + 128#64, base + 256#64, ())
      (witVkcbTiltPlaneCylPayload.At base)
      (fun rets _ =>
        let c := vkcbPlaneQuadricConic witVkcbTiltPlane witVkcbCylR10
        rets.1 = 1#64 ∧
        c.kind = vkcbConicEllipse ∧ c.discSgn = -1 ∧ c.flags = 1 ∧
        ∀ u v : CReal,
          vkcbEvalConicReal c u v = (0 : CReal) ↔
            vkabSurfEvalReal witVkcbCylR10 (vkcbPlanePointReal witVkcbTiltPlane u v) = (0 : CReal))
      (fun _ _ _ _ => False) := by
  let bPl := vkcbEncSurf witVkcbTiltPlane
  let bCyl := vkcbEncSurf witVkcbCylR10
  let bOut := (List.replicate 16 (0#64)).flatMap vkEncU64
  have hLenPl : bPl.length = 128 := vkcb_encSurf_len witVkcbTiltPlane
  have hLenCyl : bCyl.length = 128 := vkcb_encSurf_len witVkcbCylR10
  have hLenOut : bOut.length = 128 := by simp [bOut, vkcb_encU64_len]
  have hSep12 : ((Eq (bPl.At base) ⋆ Eq (bCyl.At (base + 128#64))) ⋆
      Eq (bOut.At (base + 256#64))) (witVkcbTiltPlaneCylPayload.At base) := by
    have h0 : Eq (witVkcbTiltPlaneCylPayload.At base) (witVkcbTiltPlaneCylPayload.At base) := rfl
    have hA := Mem.At_append_sep (bPl ++ bCyl) bOut base
      (by simp only [List.length_append, hLenPl, hLenCyl, hLenOut]; decide)
    have hB := Mem.At_append_sep bPl bCyl base
      (by simp only [hLenPl, hLenCyl]; decide)
    simp only [List.length_append, hLenPl, hLenCyl] at hA hB
    rw [show (witVkcbTiltPlaneCylPayload.At base) = ((bPl ++ bCyl ++ bOut).At base) from rfl] at h0
    rw [hA, hB] at h0; exact h0
  obtain ⟨mRo, mOut, hu, hdj, hRoM, hOutM⟩ := sep_iff.mp hSep12
  have hDecPl : decodeVkabSurf? bPl = some witVkcbTiltPlane := by decide +kernel
  have hDecCyl : decodeVkabSurf? bCyl = some witVkcbCylR10 := by decide +kernel
  have hPlRo : VkabSurfRoAt base witVkcbTiltPlane mRo := vkcb_encSurf_roAt hDecPl hRoM
  have hCylRo : VkabSurfRoAt (base + 128#64) witVkcbCylR10 mRo :=
    vkcb_encSurf_roAt hDecCyl (fperm% hRoM)
  have hOutSlots : (VkcbConic2DSlot (base + 256#64) ⋆ Eq mRo)
      (witVkcbTiltPlaneCylPayload.At base) := by
    have hArr : (array64 (base + 256#64) (List.replicate 16 (0#64)) ⋆ Eq mRo)
        (witVkcbTiltPlaneCylPayload.At base) := by
      have hE := vkcb_encU64_list_at (base + 256#64) (List.replicate 16 (0#64)) (by decide)
      have hS0 : (Eq mRo ⋆ Eq (bOut.At (base + 256#64))) (witVkcbTiltPlaneCylPayload.At base) :=
        sep_iff.mpr ⟨mRo, mOut, hu, hdj, rfl, hOutM⟩
      have hS : (Eq (bOut.At (base + 256#64)) ⋆ Eq mRo) (witVkcbTiltPlaneCylPayload.At base) :=
        by fperm hS0
      rw [show bOut = (List.replicate 16 (0#64)).flatMap vkEncU64 from rfl, hE] at hS
      exact hS
    have hSl := vkcb_array64_to_word64Slots hArr
    change (VkcbWord64Slots (base + 256#64) 16 ⋆ Eq mRo) _
    simpa only [List.length_replicate] using hSl
  obtain ⟨hValid, hKind, hDisc, hFlags⟩ := vkcb_witness_tilted_plane_cyl_ellipse
  obtain ⟨body, hMem, hWp⟩ := vkcbPlaneQuadricConic_nativeSpec (R := fun _ => True)
    (X := fun _ _ _ _ => False) hNe.1 hNe.2.1 hNe.2.2 trivial hPlRo hCylRo hOutSlots
  refine ⟨body, hMem, wp_mono (fun rets _ h => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  exact ⟨h.2.1.mpr hValid, hKind, hDisc, hFlags,
    fun u v => vkcb_plane_quadric_conic_exact hValid u v⟩

#assert_std3 vkcbCheckSurf_callSpec
#assert_std3 vkcbCheckSurf_nativeSpec
#assert_std3 vkcbPlaneQuadricConic_nativeSpec
#assert_std3 vkcbEvalSurfValQ_nativeSpec
#assert_std3 vkcbEvalSurfSignQ_nativeSpec
#assert_std3 vkcbCertifyCurveOnPair_nativeSpec
#assert_std3 vkcbClassifyCsgQ_nativeSpec
#assert_std3 vkcbLiftUvAndClassifyCells_nativeSpec
#assert_std3 vkcbSelectBoolFaces_nativeSpec
#assert_std3 vkcbVerifyCurvedStitch_nativeSpec
#assert_std3 witVkcbTiltPlaneCylPayload_length
#assert_std3 witVkcbPlaneQuadricConic_nativeSpec_ok

end

end LeanQbe.T.Examples.BRep.Proofs
