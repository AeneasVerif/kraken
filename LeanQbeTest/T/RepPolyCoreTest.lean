/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.Logic.Rep.Tup
import LeanQbe.T.Logic.Rep.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Representation-Polymorphic Core Suite (`RepPolyCoreTest`)

Leaf verification test (`rdeps == 0`, M6 private imports only, `<= std3`) covering `REP-POLY-1`:
1. Architecture-isolation & zero-meta import closure audit for `Rep/{Core,Tup,Array}`.
2. `Tup` append/split/cast/membership algebra, including definitional reduction on opaque tuple
   variables.
3. `Rep` and `BytesRep` definitional laws (`BytesRep.scalar` `atPtr := cell (t := t)` by `rfl`,
   cast-free `retPred`/`retPost`/`refPred`, `pureSep`, `aligned`, `Rep.prod`, `RepPack`,
   `atPtr_to_region`, `of_region`).
4. `arrayBy`, `bytes_c0Arr_eq_arrayBy` on `C0Arr Box__t1_Tu32 8` and 2D `C0Arr`, stride/alignment
   and `Rep.Fits` helpers, plus end-to-end C0 `Func.wp` load/store proofs with `framecalc.check`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.RepPolyCoreTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC LeanQbe.T.Rep

/-! ## 1. Architecture-Isolation & Zero-Meta `Rep/*` Closure Guard -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from do
  checkEnvNoArmOrVll "RepPolyCoreTest"
  checkEnvNoX64OrVll "RepPolyCoreTest"
  let env ← getEnv
  for modName in [`LeanQbe.T.Logic.Rep.Tup, `LeanQbe.T.Logic.Rep.Core,
                  `LeanQbe.T.Logic.Rep.Array] do
    let some idx := env.header.moduleNames.idxOf? modName
      | throwError "missing module {modName} in import header"
    let mdata := env.header.moduleData[idx]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.toString.startsWith "Lean." then
        throwError "{modName} unexpectedly imports Lean meta module {imp.module}"

end

/-! ## 2. `Tup` Append / Split / Cast / Membership Algebra -/

theorem tup_append_defeq_var (xs : Tup Val [i64, i32]) (ys : Tup Val [.bool, i8]) :
    xs.append ys = (xs.1, xs.2.1, ys) :=
  rfl

theorem tup_split_defeq_var (zs : Tup Val [i64, i32, .bool, i8]) :
    Tup.split (as := [i64, i32]) (bs := [.bool, i8]) zs =
      ((zs.1, zs.2.1, ()), zs.2.2) :=
  rfl

theorem tup_algebra_roundtrip (xs : Tup (Arg Val) [i64, i32]) (ys : Tup (Arg Val) [.bool]) :
    vals (xs.append ys) = (vals xs).append (vals ys) ∧
      tupVars (xs.append ys) = tupVars xs ++ tupVars ys ∧
      ((vals xs).append (vals ys)).split = (vals xs, vals ys) ∧
      (Tup.split (as := [i64, i32]) (vals (xs.append ys))).1.append
        (Tup.split (as := [i64, i32]) (vals (xs.append ys))).2 = vals (xs.append ys) := by
  refine ⟨Tup.vals_append xs ys, Tup.tupVars_append xs ys, Tup.split_append _ _, ?_⟩
  exact Tup.append_split _

theorem tup_split_iff_and_map (zs : Tup Val ([i64, i32] ++ [.bool]))
    (xs : Tup Val [i64, i32]) (ys : Tup Val [.bool]) :
    (Tup.split zs = (xs, ys) ↔ zs = xs.append ys) ∧
      Tup.split (as := [i64, i32]) (zs.map (fun _ v => v)) =
        ((Tup.split zs).1.map (fun _ v => v), (Tup.split zs).2.map (fun _ v => v)) ∧
      (xs.append ys).map (fun _ v => v) =
        (xs.map (fun _ v => v)).append (ys.map (fun _ v => v)) :=
  ⟨Tup.split_eq_iff, Tup.map_split _ zs, Tup.map_append _ xs ys⟩

theorem tup_get_units_levels_zip_cast (xs : Tup Val [i64, i32]) (ys : Tup Val [Ty.bool]) :
    (xs.append ys).get (Member.here.appendLeft (bs := [Ty.bool])) = xs.1 ∧
      (xs.append ys).get (Member.here.appendRight (as := [i64, i32])) = ys.1 ∧
      Tup.units ([i64, i32] ++ [Ty.bool]) =
        (Tup.units [i64, i32]).append (Tup.units [Ty.bool]) ∧
      Tup.levels ([i64, i32] ++ [Ty.bool]) 3 =
        (Tup.levels [i64, i32] 3).append (Tup.levels [Ty.bool] 5) ∧
      (xs.append ys).zip (xs.append ys) = xs.zip xs ++ ys.zip ys ∧
      (xs.append ()).cast (List.append_nil [i64, i32]) = xs ∧
      (xs.cast rfl).cast rfl = xs := by
  refine ⟨rfl, rfl, Tup.units_append _ _, Tup.levels_append [i64, i32] [Ty.bool] 3,
    Tup.zip_append xs ys xs ys, Tup.append_nil_cast xs, ?_⟩
  rw [Tup.cast_trans, Tup.cast_rfl]

theorem tup_trel_append_split {xs₁ ys₁ : Tup Val [i64, i32]} {xs₂ ys₂ : Tup Val [.bool]}
    (h₁ : TRel (fun _ x y => x = y) xs₁ ys₁) (h₂ : TRel (fun _ x y => x = y) xs₂ ys₂) :
    TRel (fun _ x y => x = y) xs₁ ys₁ ∧ TRel (fun _ x y => x = y) xs₂ ys₂ := by
  have happ := h₁.append h₂
  have ⟨s₁, s₂⟩ := happ.split (as := [i64, i32])
  simpa using And.intro s₁ s₂

/-! ## 3. Go/No-Go #1: Definitional Scalar `atPtr := cell`, ABI Predicates & `BytesRep` -/

theorem scalar_atPtr_defeq_cell (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes) :
    (BytesRep.scalar t h hpos).atPtr = cell (t := t) :=
  rfl

theorem named_scalars_atPtr_defeq :
    Rep.u8.atPtr = cell (t := i8) ∧
      Rep.u16.atPtr = cell (t := i16) ∧
      Rep.u32.atPtr = cell (t := i32) ∧
      Rep.u64.atPtr = cell64 ∧
      Rep.ptr.atPtr = cell64 ∧
      Rep.f32.atPtr = cell (t := f32) ∧
      Rep.f64.atPtr = cell (t := f64) ∧
      Rep.bool.atPtr = cell (t := .bool) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abi_predicates_defeq (outPtr p : BitVec 64) (v : BitVec 32)
    (P : BitVec 32 → Mem 64 → Prop) :
    Rep.u32.retPred (by decide) (v, ()) v = pureSep (v = v) ∧
      Rep.u32.retPost outPtr P (v, ()) = (fun m => ∃ a, (pureSep (v = a) ⋆ P a) m) ∧
      Rep.u32.refPred true false (v, ()) v = pureSep (v = v) ∧
      Rep.u32.refPred true true (p, ()) v = cell (t := i32) p v ∧
      Rep.u32.refPred false false (p, ()) v = cell (t := i32) p v :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pureSep_and_align_laws (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (ha8 : aligned p 8) :
    ((pureSep (p ≠ 0#64) ⋆ R) m ↔ p ≠ 0#64 ∧ R m) ∧
      ((R ⋆ pureSep (p ≠ 0#64)) m ↔ p ≠ 0#64 ∧ R m) ∧
      pureSep True = emp ∧
      pureSep False = (fun _ => False) ∧
      pureSep (p ≠ 0#64 ∧ aligned p 4) = (pureSep (p ≠ 0#64) ⋆ pureSep (aligned p 4)) ∧
      (pureSep (p = p) ∅) ∧
      aligned p 4 ∧
      aligned p 1 ∧
      aligned 0#64 16 ∧
      Rep.u64.stackAllocOk := by
  refine ⟨pureSep_sep_l, pureSep_sep_r, pureSep_true, pureSep_false, pureSep_and,
    pureSep_iff.mpr ⟨rfl, rfl⟩, aligned_of_dvd ⟨2, rfl⟩ ha8, aligned_one p, aligned_zero_ptr 16,
    ⟨by decide, ⟨2, rfl⟩, by decide⟩⟩

theorem prod_and_reppack_laws (v64 : BitVec 64) (v32 : BitVec 32) (b : Bool) :
    (Rep.u64.prod Rep.u32).size = 16 ∧
      (Rep.u32.prod Rep.u64).size = 16 ∧
      (Rep.u32.prod Rep.u32).size = 8 ∧
      (Rep.u64.prod Rep.u32).IsPureVal ∧
      Rep.unit.IsPureVal ∧
      Rep.bool.IsPureVal ∧
      (Rep.u64.prod Rep.u32).argPred (v64, v32, ()) (v64, v32) =
        (Rep.u64.argPred (v64, ()) v64 ⋆ Rep.u32.argPred (v32, ()) v32) ∧
      (RepPack.cons Rep.u64 (RepPack.cons Rep.u32 (RepPack.cons Rep.bool .nil))).argPred
          (v64, v32, b, ()) (v64, (v32, (b, ()))) =
        (Rep.u64.argPred (v64, ()) v64 ⋆
          (Rep.u32.argPred (v32, ()) v32 ⋆ (Rep.bool.argPred (b, ()) b ⋆ emp))) := by
  refine ⟨rfl, rfl, rfl,
    Rep.prod_isPureVal (BytesRep.scalar_isPureVal i64 rfl (by decide))
      (BytesRep.scalar_isPureVal i32 rfl (by decide)),
    BytesRep.unit_isPureVal, BytesRep.bool_isPureVal,
    Rep.prod_argPred_append Rep.u64 Rep.u32 (v64, ()) (v32, ()) v64 v32, rfl⟩

theorem bytesRep_region_roundtrip (p : BitVec 64) (v : BitVec 32) (F : Mem 64 → Prop)
    (m : Mem 64) (hm : (BytesRep.u32.atPtr p v ⋆ F) m) :
    (∃ bs, bs.length = 4 ∧ BytesRep.u32.fromBytes bs = v) ∧
      ∃ v' : BitVec 32, (BytesRep.u32.atPtr p v' ⋆ F) m := by
  have hreg : (region p 4 ⋆ F) m := BytesRep.u32.atPtr_to_region_frame hm
  refine ⟨⟨BytesRep.u32.toBytes v, BytesRep.u32.toBytes_length v,
    BytesRep.u32.fromBytes_toBytes v⟩, ?_⟩
  exact BytesRep.u32.of_region_frame hreg

/-! ## 4. Go/No-Go #2: `Box__t1_Tu32`, `C0Arr Box__t1_Tu32 8` & End-to-End `Func.wp` -/

c0_decl_and_record_bytes! rep_poly_box_mod "
typedef struct {
  u32 val;
} Box__t1_Tu32;

typedef struct {
  u64 key;
  u32 tag;
} PairSroa;

typedef struct {
  Box__t1_Tu32 data[8];
  u64 len;
} FixedBufBox8;

u32 box_arr_get(u64 base_addr, u64 idx) {
  Box__t1_Tu32 *arr = (Box__t1_Tu32 *)base_addr;
  return arr[idx].val;
}

void box_arr_set(u64 base_addr, u64 idx, u32 v) {
  Box__t1_Tu32 *arr = (Box__t1_Tu32 *)base_addr;
  arr[idx].val = v;
}
"

noncomputable def boxU32BytesRep : BytesRep Box__t1_Tu32 :=
  BytesRep.mkRegHandle 4 4 i32 Box__t1_Tu32.val
    Box__t1_Tu32.toBytes Box__t1_Tu32.fromBytes
    (by decide) (by decide) (Nat.dvd_refl 4)
    Box__t1_Tu32.toBytes_length Box__t1_Tu32.fromBytes_toBytes
    true (fun _ => Box__t1_Tu32.toBytes_fromBytes)

noncomputable abbrev boxU32Rep : Rep Box__t1_Tu32 := boxU32BytesRep.toRep

noncomputable def pairSroaBytesRep : BytesRep PairSroa :=
  BytesRep.mkSroa 16 8 [i64, i32] (fun s => (s.key, s.tag, ()))
    PairSroa.toBytes PairSroa.fromBytes
    (by decide) (by decide) ⟨2, rfl⟩
    PairSroa.toBytes_length PairSroa.fromBytes_toBytes
    true (fun _ => PairSroa.toBytes_fromBytes)

noncomputable def fixedBufBox8BytesRep : BytesRep FixedBufBox8 :=
  BytesRep.mkMemOnly 40 8
    FixedBufBox8.toBytes FixedBufBox8.fromBytes
    (by decide) (by decide) ⟨5, rfl⟩
    FixedBufBox8.toBytes_length FixedBufBox8.fromBytes_toBytes
    true (fun _ => FixedBufBox8.toBytes_fromBytes)

/-- `atPtr` for all 3 record ABI classes is definitionally `Eq (s.At p)` (`rfl`). -/
theorem record_atPtr_defeq (p : BitVec 64) (b : Box__t1_Tu32) (pr : PairSroa)
    (fb : FixedBufBox8) :
    boxU32Rep.atPtr p b = Eq (b.At p) ∧
      pairSroaBytesRep.atPtr p pr = Eq (pr.At p) ∧
      fixedBufBox8BytesRep.atPtr p fb = Eq (fb.At p) ∧
      fixedBufBox8BytesRep.argPred (p, ()) fb = Eq (fb.At p) ∧
      fixedBufBox8BytesRep.toRep.retPost p (fun _ => emp) () =
        (fun m => ∃ a : FixedBufBox8, (Eq (a.At p) ⋆ emp) m) :=
  ⟨rfl, rfl, rfl, fixedBufBox8BytesRep.memOnly_argPred rfl (p, ()) fb, rfl⟩

theorem record_toBytes_inj_and_len {b₁ b₂ : Box__t1_Tu32} (p : BitVec 64) (m : Mem 64)
    (heq : boxU32BytesRep.toBytes b₁ = boxU32BytesRep.toBytes b₂)
    (hm : boxU32BytesRep.atPtr p b₁ m) :
    b₁ = b₂ ∧ (∃ bs, bs.length = 4 ∧ bytes p bs m ∧ boxU32BytesRep.fromBytes bs = b₁) ∧
      region p 4 m ∧ ∃ b', boxU32BytesRep.atPtr p b' m :=
  ⟨boxU32BytesRep.toBytes_inj heq,
    boxU32BytesRep.atPtr_to_bytes_len p b₁ hm,
    boxU32BytesRep.atPtr_to_region hm,
    boxU32BytesRep.of_region (boxU32BytesRep.atPtr_to_region hm)⟩

/-- Go/No-Go checkpoint: `bytes_c0Arr_eq_arrayBy` bridges `C0Arr Box__t1_Tu32 8` with zero
`whnf` blowup. -/
theorem bytes_c0Arr_box_u32_8_eq_arrayBy (a : BitVec 64) (xs : C0Arr Box__t1_Tu32 8) :
    bytes a (c0ArrToBytes Box__t1_Tu32.toBytes xs) = arrayBy boxU32Rep a xs.toList :=
  bytes_c0Arr_eq_arrayBy boxU32BytesRep a xs (by decide)

/-- Multidimensional `C0Arr (C0Arr Box__t1_Tu32 4) 2` bridge via composed `BytesRep.c0Arr`. -/
theorem bytes_c0Arr_2d_box_eq_arrayBy (a : BitVec 64)
    (grid : C0Arr (C0Arr Box__t1_Tu32 4) 2) :
    ((boxU32BytesRep.c0Arr 4 (by decide)).c0Arr 2 (by decide)).atPtr a grid =
      arrayBy (boxU32BytesRep.c0Arr 4 (by decide)).toRep a grid.toList :=
  (boxU32BytesRep.c0Arr 4 (by decide)).c0Arr_atPtr_eq_arrayBy (by decide) a grid (by decide)

/-- Whole `FixedBufBox8` (`struct { Box<u32> data[8]; u64 len; }`) decomposes into
`arrayBy boxU32Rep p fb.data.toList ⋆ cell64 (p + 32) fb.len`. -/
theorem fixedBufBox8_decompose (p : BitVec 64) (fb : FixedBufBox8) :
    Eq (fb.At p) = (arrayBy boxU32Rep p fb.data.toList ⋆ cell64 (p + 32#64) fb.len) := by
  have hlen : (c0ArrToBytes Box__t1_Tu32.toBytes fb.data).length +
      (Int.toBytes 8 fb.len.toInt).length ≤ 2 ^ 64 := by
    rw [c0ArrToBytes_length 4 8 Box__t1_Tu32.toBytes Box__t1_Tu32.toBytes_length fb.data,
      Int.toBytes_length]
    decide
  change Eq ((c0ArrToBytes Box__t1_Tu32.toBytes fb.data ++ Int.toBytes 8 fb.len.toInt).At p) = _
  rw [Mem.At_append_sep _ _ p hlen,
    c0ArrToBytes_length 4 8 Box__t1_Tu32.toBytes Box__t1_Tu32.toBytes_length fb.data]
  change (bytes p (c0ArrToBytes Box__t1_Tu32.toBytes fb.data) ⋆ cell64 (p + 32#64) fb.len) = _
  rw [bytes_c0Arr_box_u32_8_eq_arrayBy]

theorem arrayBy_algebra_and_bridges (a : BitVec 64) (b : Box__t1_Tu32)
    (xs ys : List Box__t1_Tu32) (u8s : List (BitVec 8)) (u16s : List (BitVec 16))
    (u32s : List (BitVec 32)) (u64s : List (BitVec 64)) (f32s : List (BitVec 32))
    (f64s : List (BitVec 64)) (bs : List Bool) :
    arrayBy boxU32Rep a [b] = boxU32Rep.atPtr a b ∧
      arrayBy boxU32Rep a (xs ++ [b]) =
        (arrayBy boxU32Rep a xs ⋆
          boxU32Rep.atPtr (a + BitVec.ofNat 64 (4 * xs.length)) b) ∧
      arrayBy boxU32Rep a (xs ++ ys) =
        (arrayBy boxU32Rep a xs ⋆
          arrayBy boxU32Rep (a + BitVec.ofNat 64 (4 * xs.length)) ys) ∧
      arrayBy Rep.u8 a u8s = array (t := i8) a u8s ∧
      arrayBy Rep.u16 a u16s = array (t := i16) a u16s ∧
      arrayBy Rep.u32 a u32s = array (t := i32) a u32s ∧
      arrayBy Rep.u64 a u64s = array64 a u64s ∧
      arrayBy Rep.ptr a u64s = array64 a u64s ∧
      arrayBy Rep.f32 a f32s = array (t := f32) a f32s ∧
      arrayBy Rep.f64 a f64s = array (t := f64) a f64s ∧
      arrayBy Rep.bool a bs = array (t := .bool) a bs :=
  ⟨arrayBy_singleton boxU32Rep a b,
    arrayBy_append_singleton boxU32Rep a xs b,
    arrayBy_append boxU32Rep a xs ys,
    arrayBy_u8_eq a u8s,
    arrayBy_u16_eq a u16s,
    arrayBy_u32_eq a u32s,
    arrayBy_u64_eq_array64 a u64s,
    arrayBy_ptr_eq_array64 a u64s,
    arrayBy_f32_eq a f32s,
    arrayBy_f64_eq a f64s,
    arrayBy_bool_eq a bs⟩

theorem arrayBy_slice_and_region_roundtrip (a : BitVec 64) (xs : List Box__t1_Tu32)
    (F : Mem 64 → Prop) (m : Mem 64) (hlen : xs.length = 8)
    (hm : (arrayBy boxU32Rep a xs ⋆ F) m) :
    arrayBy boxU32Rep a xs =
      (arrayBy boxU32Rep (a + BitVec.ofNat 64 (4 * 2)) ((xs.drop 2).take 3) ⋆
        (arrayBy boxU32Rep a (xs.take 2) ⋆
          arrayBy boxU32Rep (a + BitVec.ofNat 64 (4 * 5)) (xs.drop 5))) ∧
      (region a 32 ⋆ F) m ∧
      ∃ xs' : List Box__t1_Tu32, xs'.length = 8 ∧ (arrayBy boxU32Rep a xs' ⋆ F) m := by
  have hfit : boxU32BytesRep.size * xs.length ≤ 2 ^ 64 := by
    change 4 * xs.length ≤ 2 ^ 64; omega
  have hreg : (region a (boxU32BytesRep.size * xs.length) ⋆ F) m :=
    arrayBy_to_region_frame boxU32BytesRep hfit hm
  have hreg32 : (region a 32 ⋆ F) m := by
    have h32 : boxU32BytesRep.size * xs.length = 32 := by change 4 * xs.length = 32; omega
    rwa [h32] at hreg
  refine ⟨arrayBy_slice boxU32Rep a xs 2 3 (by omega), hreg32, ?_⟩
  exact region_to_arrayBy_frame boxU32BytesRep 8 (by decide) hreg32

theorem stride_and_fits_laws (base idx : BitVec 64) (n : Nat)
    (hfit : boxU32Rep.Fits base n) (hal : boxU32Rep.alignedPtr base) (hi : idx.toNat < n) :
    (idx * 4#64).toNat = idx.toNat * 4 ∧
      (4#64 * idx).toNat = 4 * idx.toNat ∧
      (idx * 4#64).toNat / 4 = idx.toNat ∧
      (idx * 4#64).toNat % 4 = 0 ∧
      base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) ∧
      aligned (base + BitVec.ofNat 64 (4 * idx.toNat)) 4 ∧
      boxU32Rep.Fits base idx.toNat ∧
      boxU32Rep.Fits (base + BitVec.ofNat 64 (4 * idx.toNat)) (n - idx.toNat) := by
  have hoff : 4 * idx.toNat < 2 ^ 64 := hfit.elem_off_lt hi
  have hoff' : idx.toNat * 4 < 2 ^ 64 := by omega
  have ⟨_, hno⟩ := hfit.elem_addr_toNat hi
  exact ⟨bv64_mul_stride_toNat hoff',
    bv64_stride_mul_toNat hoff,
    bv64_mul_stride_div (by decide) hoff',
    bv64_mul_stride_mod hoff',
    hfit.ptr_index_eq hi,
    aligned_add_stride (R := boxU32Rep) hal hno,
    hfit.mono_le (Nat.le_of_lt hi),
    hfit.drop (Nat.le_of_lt hi)⟩

/-- End-to-end C0 `Func.wp` read of `Box<u32>` element `idx` inside `FixedBufBox8` using
`fixedBufBox8_decompose` + `arrayBy_focus` + `Rep.Fits.ptr_index_eq`. -/
theorem box_arr_get_wp (Γ : Env) (X : XPost) (pBuf idx : BitVec 64) (fb : FixedBufBox8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : boxU32Rep.Fits pBuf 8) (hi : idx.toNat < 8)
    (hm : (Eq (fb.At pBuf) ⋆ R) m) :
    Func.wp Γ box_arr_get_body (pBuf, idx, ()) m
      (fun r m' =>
        r.1 = (fb.data.get idx.toNat).val ∧ (Eq (fb.At pBuf) ⋆ R) m') X := by
  have hi' : idx.toNat < fb.data.toList.length := by
    rw [fb.data.length_toList]; exact hi
  have hptr : pBuf + idx * 4#64 = pBuf + BitVec.ofNat 64 (4 * idx.toNat) :=
    hfit.ptr_index_eq hi
  have hget : (fb.data.get idx.toNat).val = (fb.data.toList[idx.toNat]'hi').val := by
    rw [C0Arr.get_eq_getElem fb.data hi]
  rw [fixedBufBox8_decompose pBuf fb, arrayBy_focus boxU32Rep pBuf fb.data.toList hi',
    show boxU32Rep.atPtr (pBuf + BitVec.ofNat 64 (boxU32Rep.size * idx.toNat))
      (fb.data.toList[idx.toNat]'hi') =
      bytes (pBuf + idx * 4#64) (Box__t1_Tu32.toBytes (fb.data.toList[idx.toNat]'hi')) by
      rw [hptr]; rfl] at hm
  dsimp only [Func.wp, box_arr_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨hget.symm, ?_⟩
      rw [fixedBufBox8_decompose pBuf fb, arrayBy_focus boxU32Rep pBuf fb.data.toList hi']
      dsimp only [boxU32Rep, boxU32BytesRep, BytesRep.mkRegHandle] at *
      rw [← hptr]
      framecalc

/-- End-to-end C0 `Func.wp` write of `Box<u32>` element `idx` inside `arrayBy boxU32Rep` using
`arrayBy_focus` + `arrayBy_set` + `Rep.Fits.ptr_index_eq`. -/
theorem box_arr_set_wp (Γ : Env) (X : XPost) (base idx : BitVec 64) (v : BitVec 32)
    (xs : List Box__t1_Tu32) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : boxU32Rep.Fits base xs.length) (hi : idx.toNat < xs.length)
    (hm : (arrayBy boxU32Rep base xs ⋆ R) m) :
    Func.wp Γ box_arr_set_body (base, idx, v, ()) m
      (fun _ m' =>
        (arrayBy boxU32Rep base (xs.set idx.toNat { val := v }) ⋆ R) m') X := by
  have hptr : base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) :=
    hfit.ptr_index_eq hi
  rw [arrayBy_focus boxU32Rep base xs hi,
    show boxU32Rep.atPtr (base + BitVec.ofNat 64 (boxU32Rep.size * idx.toNat)) xs[idx.toNat] =
      bytes (base + idx * 4#64) (Box__t1_Tu32.toBytes xs[idx.toNat]) by
      rw [hptr]; rfl] at hm
  dsimp only [Func.wp, box_arr_set_body]
  sym =>
    fsteps
    tactic =>
      rw [arrayBy_set boxU32Rep base xs hi { val := v }]
      dsimp only [boxU32Rep, boxU32BytesRep, BytesRep.mkRegHandle] at *
      framecalc

/-! ## 5. Axiom & `<= std3` Guard Audit -/

/-- Exported headline witness chaining all `REP-POLY-1` leaf proofs for `audit_axioms`
(`level := .exported`) while keeping 100% private imports per M6. -/
public theorem rep_poly_1_core_std3 : True :=
  let _ := @tup_append_defeq_var
  let _ := @tup_split_defeq_var
  let _ := @tup_algebra_roundtrip
  let _ := @tup_split_iff_and_map
  let _ := @tup_get_units_levels_zip_cast
  let _ := @tup_trel_append_split
  let _ := @scalar_atPtr_defeq_cell
  let _ := @named_scalars_atPtr_defeq
  let _ := @abi_predicates_defeq
  let _ := @pureSep_and_align_laws
  let _ := @prod_and_reppack_laws
  let _ := @bytesRep_region_roundtrip
  let _ := @record_atPtr_defeq
  let _ := @record_toBytes_inj_and_len
  let _ := @bytes_c0Arr_box_u32_8_eq_arrayBy
  let _ := @bytes_c0Arr_2d_box_eq_arrayBy
  let _ := @fixedBufBox8_decompose
  let _ := @arrayBy_algebra_and_bridges
  let _ := @arrayBy_slice_and_region_roundtrip
  let _ := @stride_and_fits_laws
  let _ := @box_arr_get_wp
  let _ := @box_arr_set_wp
  trivial

#assert_std3 scalar_atPtr_defeq_cell
#assert_std3 bytes_c0Arr_box_u32_8_eq_arrayBy
#assert_std3 bytes_c0Arr_2d_box_eq_arrayBy
#assert_std3 fixedBufBox8_decompose
#assert_std3 box_arr_get_wp
#assert_std3 box_arr_set_wp
#assert_std3 rep_poly_1_core_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private meta def allRepAndTestTheorems : List Name :=
  [ ``Tup.nil_append
  , ``Tup.cons_append
  , ``Tup.split_nil
  , ``Tup.split_cons
  , ``Tup.split_append
  , ``Tup.append_split
  , ``Tup.split_eq_iff
  , ``Tup.map_append
  , ``Tup.map_split
  , ``Tup.vals_append
  , ``Tup.tupVars_append
  , ``Tup.units_append
  , ``Tup.levels_append
  , ``Tup.zip_append
  , ``Tup.get_append_left
  , ``Tup.get_append_right
  , ``Tup.cast_rfl
  , ``Tup.cast_trans
  , ``Tup.append_nil_cast
  , ``TRel.append
  , ``TRel.split
  , ``pureSep_iff
  , ``pureSep_sep_l
  , ``pureSep_sep_r
  , ``pureSep_true
  , ``pureSep_false
  , ``pureSep_and
  , ``aligned_iff_dvd
  , ``aligned_one
  , ``aligned_zero_ptr
  , ``aligned_of_dvd
  , ``alignUp_dvd
  , ``le_alignUp
  , ``alignUp_pos
  , ``lcm_pos
  , ``BytesRep.toBytes_inj
  , ``BytesRep.atPtr_to_region
  , ``BytesRep.atPtr_to_region_frame
  , ``BytesRep.of_region_of_surj
  , ``BytesRep.of_region
  , ``BytesRep.of_region_frame
  , ``BytesRep.atPtr_to_bytes_len
  , ``scalarToBytes_length
  , ``scalarFromBytes_toBytes
  , ``scalarToBytes_fromBytes
  , ``boolFromBytes_toBytes
  , ``BytesRep.scalar_isPureVal
  , ``BytesRep.bool_isPureVal
  , ``BytesRep.unit_isPureVal
  , ``Rep.prod_isPureVal
  , ``Rep.prod_argPred_append
  , ``RepPack.argPred_cons_append
  , ``arrayBy_nil
  , ``arrayBy_cons
  , ``arrayBy_singleton
  , ``arrayBy_append
  , ``arrayBy_append_singleton
  , ``arrayBy_focus
  , ``arrayBy_set
  , ``arrayBy_slice_replace
  , ``arrayBy_slice
  , ``arrayBy_scalar_eq
  , ``arrayBy_u8_eq
  , ``arrayBy_u16_eq
  , ``arrayBy_u32_eq
  , ``arrayBy_u64_eq_array64
  , ``arrayBy_ptr_eq_array64
  , ``arrayBy_f32_eq
  , ``arrayBy_f64_eq
  , ``arrayBy_bool_eq
  , ``BytesRep.listToBytes_length
  , ``arrayBy_eq_bytes
  , ``bytes_c0Arr_eq_arrayBy
  , ``BytesRep.c0Arr_atPtr_eq_arrayBy
  , ``arrayBy_to_region
  , ``arrayBy_to_region_frame
  , ``region_to_arrayBy_of_surj
  , ``region_to_arrayBy
  , ``region_to_arrayBy_frame
  , ``bv64_mul_stride_toNat
  , ``bv64_stride_mul_toNat
  , ``bv64_mul_stride_eq_ofNat
  , ``bv64_mul_stride_div
  , ``bv64_mul_stride_mod
  , ``aligned_add_stride
  , ``Rep.Fits.mono_le
  , ``Rep.Fits.elem_off_lt
  , ``Rep.Fits.elem_addr_toNat
  , ``Rep.Fits.ptr_index_eq
  , ``Rep.Fits.drop
  , ``tup_append_defeq_var
  , ``tup_split_defeq_var
  , ``tup_algebra_roundtrip
  , ``tup_split_iff_and_map
  , ``tup_get_units_levels_zip_cast
  , ``tup_trel_append_split
  , ``scalar_atPtr_defeq_cell
  , ``named_scalars_atPtr_defeq
  , ``abi_predicates_defeq
  , ``pureSep_and_align_laws
  , ``prod_and_reppack_laws
  , ``bytesRep_region_roundtrip
  , ``record_atPtr_defeq
  , ``record_toBytes_inj_and_len
  , ``bytes_c0Arr_box_u32_8_eq_arrayBy
  , ``bytes_c0Arr_2d_box_eq_arrayBy
  , ``fixedBufBox8_decompose
  , ``arrayBy_algebra_and_bridges
  , ``arrayBy_slice_and_region_roundtrip
  , ``stride_and_fits_laws
  , ``box_arr_get_wp
  , ``box_arr_set_wp
  ]

#eval show MetaM Unit from do
  checkAllowedAxioms allRepAndTestTheorems
  checkDeclsStd3 allRepAndTestTheorems

end

end LeanQbeTest.T.RepPolyCoreTest
