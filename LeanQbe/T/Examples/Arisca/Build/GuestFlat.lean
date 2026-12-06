/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS14
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS21
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.FlatLemmas

/-! # Topological `TFlatFn` Module for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestFlat

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca.Build.GuestWm

/-- All `310` lowered Wasm guest functions in topological order (`TFlatFn`). -/
@[expose] noncomputable def guestTopoFlatFns : List TFlatFn :=
  GuestFlatS00.flats ++ GuestFlatS01.flats ++ GuestFlatS02.flats ++ GuestFlatS03.flats
  ++ GuestFlatS04.flats ++ GuestFlatS05.flats ++ GuestFlatS06.flats ++ GuestFlatS07.flats
  ++ GuestFlatS08.flats ++ GuestFlatS09.flats ++ GuestFlatS10.flats ++ GuestFlatS11.flats
  ++ GuestFlatS12.flats ++ GuestFlatS13.flats ++ GuestFlatS14.flats ++ GuestFlatS15.flats
  ++ GuestFlatS16.flats ++ GuestFlatS17.flats ++ GuestFlatS18.flats ++ GuestFlatS19.flats
  ++ GuestFlatS20.flats ++ GuestFlatS21.flats ++ GuestFlatS22.flats ++ GuestFlatS23.flats
  ++ GuestFlatS24.flats ++ GuestFlatS25.flats

/-- Concatenated `Fn` list (`GuestFlatS00.fns ++ ... ++ GuestFlatS25.fns`). -/
@[expose] noncomputable def guestTopoFns : List Fn :=
  GuestFlatS00.fns ++ GuestFlatS01.fns ++ GuestFlatS02.fns ++ GuestFlatS03.fns
  ++ GuestFlatS04.fns ++ GuestFlatS05.fns ++ GuestFlatS06.fns ++ GuestFlatS07.fns
  ++ GuestFlatS08.fns ++ GuestFlatS09.fns ++ GuestFlatS10.fns ++ GuestFlatS11.fns
  ++ GuestFlatS12.fns ++ GuestFlatS13.fns ++ GuestFlatS14.fns ++ GuestFlatS15.fns
  ++ GuestFlatS16.fns ++ GuestFlatS17.fns ++ GuestFlatS18.fns ++ GuestFlatS19.fns
  ++ GuestFlatS20.fns ++ GuestFlatS21.fns ++ GuestFlatS22.fns ++ GuestFlatS23.fns
  ++ GuestFlatS24.fns ++ GuestFlatS25.fns

/-- Topologically ordered closed `Module` for `arisca_certgen_cpp.wasm`. -/
@[expose] noncomputable def guestTopoFlatMod : Module where
  fns := guestTopoFns
  externs := []
  exits := []

private theorem mem_lower_of_get (i : Nat) (wf : WFunc)
    (h : guestWm.funcs[i]? = some wf) : lowerFn guestWm wf ∈ (lowerModule guestWm).fns :=
  List.mem_map_of_mem (List.mem_of_getElem? h)

private theorem s00_fns_eq :
    GuestFlatS00.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS00.wf_0),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_293),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_295),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_302),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_291),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_290),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_294),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_299),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_300),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_301),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_298),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_303) ] := by
  t_kernel_rfl

private theorem s00_renorm_ok :
    ∀ f ∈ GuestFlatS00.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s00_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS00.wf_0,
      mem_lower_of_get 0 GuestWmS00.wf_0 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_293,
      mem_lower_of_get 293 GuestWmS42.wf_293 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_295,
      mem_lower_of_get 295 GuestWmS43.wf_295 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_302,
      mem_lower_of_get 302 GuestWmS44.wf_302 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_291,
      mem_lower_of_get 291 GuestWmS42.wf_291 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_290,
      mem_lower_of_get 290 GuestWmS42.wf_290 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_294,
      mem_lower_of_get 294 GuestWmS43.wf_294 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_299,
      mem_lower_of_get 299 GuestWmS43.wf_299 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_300,
      mem_lower_of_get 300 GuestWmS43.wf_300 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_301,
      mem_lower_of_get 301 GuestWmS43.wf_301 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_298,
      mem_lower_of_get 298 GuestWmS43.wf_298 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_303,
      mem_lower_of_get 303 GuestWmS44.wf_303 (by t_kernel_rfl), rfl⟩

private theorem s01_fns_eq :
    GuestFlatS01.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS00.wf_1),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_3),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_2),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_289),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_292),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_4),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_6),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_5),
      Fn.renorm (lowerFn guestWm GuestWmS00.wf_7),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_8),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_13),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_23) ] := by
  t_kernel_rfl

private theorem s01_renorm_ok :
    ∀ f ∈ GuestFlatS01.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s01_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS00.wf_1,
      mem_lower_of_get 1 GuestWmS00.wf_1 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_3,
      mem_lower_of_get 3 GuestWmS00.wf_3 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_2,
      mem_lower_of_get 2 GuestWmS00.wf_2 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_289,
      mem_lower_of_get 289 GuestWmS42.wf_289 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_292,
      mem_lower_of_get 292 GuestWmS42.wf_292 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_4,
      mem_lower_of_get 4 GuestWmS00.wf_4 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_6,
      mem_lower_of_get 6 GuestWmS00.wf_6 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_5,
      mem_lower_of_get 5 GuestWmS00.wf_5 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS00.wf_7,
      mem_lower_of_get 7 GuestWmS00.wf_7 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_8,
      mem_lower_of_get 8 GuestWmS01.wf_8 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_13,
      mem_lower_of_get 13 GuestWmS01.wf_13 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_23,
      mem_lower_of_get 23 GuestWmS02.wf_23 (by t_kernel_rfl), rfl⟩

private theorem s02_fns_eq :
    GuestFlatS02.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS01.wf_14),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_22),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_12),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_10),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_11),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_9),
      Fn.renorm (lowerFn guestWm GuestWmS01.wf_15),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_17),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_19),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_62),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_65),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_66) ] := by
  t_kernel_rfl

private theorem s02_renorm_ok :
    ∀ f ∈ GuestFlatS02.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s02_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS01.wf_14,
      mem_lower_of_get 14 GuestWmS01.wf_14 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_22,
      mem_lower_of_get 22 GuestWmS02.wf_22 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_12,
      mem_lower_of_get 12 GuestWmS01.wf_12 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_10,
      mem_lower_of_get 10 GuestWmS01.wf_10 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_11,
      mem_lower_of_get 11 GuestWmS01.wf_11 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_9,
      mem_lower_of_get 9 GuestWmS01.wf_9 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS01.wf_15,
      mem_lower_of_get 15 GuestWmS01.wf_15 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_17,
      mem_lower_of_get 17 GuestWmS02.wf_17 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_19,
      mem_lower_of_get 19 GuestWmS02.wf_19 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_62,
      mem_lower_of_get 62 GuestWmS09.wf_62 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_65,
      mem_lower_of_get 65 GuestWmS09.wf_65 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_66,
      mem_lower_of_get 66 GuestWmS09.wf_66 (by t_kernel_rfl), rfl⟩

private theorem s03_fns_eq :
    GuestFlatS03.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS09.wf_63),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_64),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_61),
      Fn.renorm (lowerFn guestWm GuestWmS03.wf_28),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_44),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_45),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_43),
      Fn.renorm (lowerFn guestWm GuestWmS05.wf_38),
      Fn.renorm (lowerFn guestWm GuestWmS03.wf_27),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_21),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_35),
      Fn.renorm (lowerFn guestWm GuestWmS05.wf_36) ] := by
  t_kernel_rfl

private theorem s03_renorm_ok :
    ∀ f ∈ GuestFlatS03.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s03_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS09.wf_63,
      mem_lower_of_get 63 GuestWmS09.wf_63 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_64,
      mem_lower_of_get 64 GuestWmS09.wf_64 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_61,
      mem_lower_of_get 61 GuestWmS09.wf_61 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS03.wf_28,
      mem_lower_of_get 28 GuestWmS03.wf_28 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_44,
      mem_lower_of_get 44 GuestWmS06.wf_44 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_45,
      mem_lower_of_get 45 GuestWmS06.wf_45 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_43,
      mem_lower_of_get 43 GuestWmS06.wf_43 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS05.wf_38,
      mem_lower_of_get 38 GuestWmS05.wf_38 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS03.wf_27,
      mem_lower_of_get 27 GuestWmS03.wf_27 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_21,
      mem_lower_of_get 21 GuestWmS02.wf_21 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_35,
      mem_lower_of_get 35 GuestWmS04.wf_35 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS05.wf_36,
      mem_lower_of_get 36 GuestWmS05.wf_36 (by t_kernel_rfl), rfl⟩

private theorem s04_fns_eq :
    GuestFlatS04.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS06.wf_46),
      Fn.renorm (lowerFn guestWm GuestWmS08.wf_60),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_50),
      Fn.renorm (lowerFn guestWm GuestWmS08.wf_59),
      Fn.renorm (lowerFn guestWm GuestWmS08.wf_58),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_49),
      Fn.renorm (lowerFn guestWm GuestWmS05.wf_37),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_34),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_33),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_52),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_55),
      Fn.renorm (lowerFn guestWm GuestWmS08.wf_57) ] := by
  t_kernel_rfl

private theorem s04_renorm_ok :
    ∀ f ∈ GuestFlatS04.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s04_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS06.wf_46,
      mem_lower_of_get 46 GuestWmS06.wf_46 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS08.wf_60,
      mem_lower_of_get 60 GuestWmS08.wf_60 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_50,
      mem_lower_of_get 50 GuestWmS07.wf_50 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS08.wf_59,
      mem_lower_of_get 59 GuestWmS08.wf_59 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS08.wf_58,
      mem_lower_of_get 58 GuestWmS08.wf_58 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_49,
      mem_lower_of_get 49 GuestWmS07.wf_49 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS05.wf_37,
      mem_lower_of_get 37 GuestWmS05.wf_37 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_34,
      mem_lower_of_get 34 GuestWmS04.wf_34 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_33,
      mem_lower_of_get 33 GuestWmS04.wf_33 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_52,
      mem_lower_of_get 52 GuestWmS07.wf_52 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_55,
      mem_lower_of_get 55 GuestWmS07.wf_55 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS08.wf_57,
      mem_lower_of_get 57 GuestWmS08.wf_57 (by t_kernel_rfl), rfl⟩

private theorem s05_fns_eq :
    GuestFlatS05.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS07.wf_54),
      Fn.renorm (lowerFn guestWm GuestWmS08.wf_56),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_53),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_51),
      Fn.renorm (lowerFn guestWm GuestWmS07.wf_48),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_32),
      Fn.renorm (lowerFn guestWm GuestWmS03.wf_25),
      Fn.renorm (lowerFn guestWm GuestWmS03.wf_26),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_47),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_42),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_31),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_41) ] := by
  t_kernel_rfl

private theorem s05_renorm_ok :
    ∀ f ∈ GuestFlatS05.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s05_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS07.wf_54,
      mem_lower_of_get 54 GuestWmS07.wf_54 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS08.wf_56,
      mem_lower_of_get 56 GuestWmS08.wf_56 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_53,
      mem_lower_of_get 53 GuestWmS07.wf_53 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_51,
      mem_lower_of_get 51 GuestWmS07.wf_51 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS07.wf_48,
      mem_lower_of_get 48 GuestWmS07.wf_48 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_32,
      mem_lower_of_get 32 GuestWmS04.wf_32 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS03.wf_25,
      mem_lower_of_get 25 GuestWmS03.wf_25 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS03.wf_26,
      mem_lower_of_get 26 GuestWmS03.wf_26 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_47,
      mem_lower_of_get 47 GuestWmS06.wf_47 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_42,
      mem_lower_of_get 42 GuestWmS06.wf_42 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_31,
      mem_lower_of_get 31 GuestWmS04.wf_31 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_41,
      mem_lower_of_get 41 GuestWmS06.wf_41 (by t_kernel_rfl), rfl⟩

private theorem s06_fns_eq :
    GuestFlatS06.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS04.wf_30),
      Fn.renorm (lowerFn guestWm GuestWmS06.wf_40),
      Fn.renorm (lowerFn guestWm GuestWmS05.wf_39),
      Fn.renorm (lowerFn guestWm GuestWmS04.wf_29),
      Fn.renorm (lowerFn guestWm GuestWmS03.wf_24),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_20),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_18),
      Fn.renorm (lowerFn guestWm GuestWmS02.wf_16),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_67),
      Fn.renorm (lowerFn guestWm GuestWmS09.wf_68),
      Fn.renorm (lowerFn guestWm GuestWmS10.wf_69),
      Fn.renorm (lowerFn guestWm GuestWmS10.wf_70) ] := by
  t_kernel_rfl

private theorem s06_renorm_ok :
    ∀ f ∈ GuestFlatS06.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s06_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS04.wf_30,
      mem_lower_of_get 30 GuestWmS04.wf_30 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS06.wf_40,
      mem_lower_of_get 40 GuestWmS06.wf_40 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS05.wf_39,
      mem_lower_of_get 39 GuestWmS05.wf_39 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS04.wf_29,
      mem_lower_of_get 29 GuestWmS04.wf_29 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS03.wf_24,
      mem_lower_of_get 24 GuestWmS03.wf_24 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_20,
      mem_lower_of_get 20 GuestWmS02.wf_20 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_18,
      mem_lower_of_get 18 GuestWmS02.wf_18 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS02.wf_16,
      mem_lower_of_get 16 GuestWmS02.wf_16 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_67,
      mem_lower_of_get 67 GuestWmS09.wf_67 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS09.wf_68,
      mem_lower_of_get 68 GuestWmS09.wf_68 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS10.wf_69,
      mem_lower_of_get 69 GuestWmS10.wf_69 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS10.wf_70,
      mem_lower_of_get 70 GuestWmS10.wf_70 (by t_kernel_rfl), rfl⟩

private theorem s07_fns_eq :
    GuestFlatS07.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS10.wf_71),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_75),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_79),
      Fn.renorm (lowerFn guestWm GuestWmS10.wf_73),
      Fn.renorm (lowerFn guestWm GuestWmS10.wf_74),
      Fn.renorm (lowerFn guestWm GuestWmS10.wf_72),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_76),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_78),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_77),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_80),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_81),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_83) ] := by
  t_kernel_rfl

private theorem s07_renorm_ok :
    ∀ f ∈ GuestFlatS07.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s07_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS10.wf_71,
      mem_lower_of_get 71 GuestWmS10.wf_71 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_75,
      mem_lower_of_get 75 GuestWmS11.wf_75 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_79,
      mem_lower_of_get 79 GuestWmS11.wf_79 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS10.wf_73,
      mem_lower_of_get 73 GuestWmS10.wf_73 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS10.wf_74,
      mem_lower_of_get 74 GuestWmS10.wf_74 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS10.wf_72,
      mem_lower_of_get 72 GuestWmS10.wf_72 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_76,
      mem_lower_of_get 76 GuestWmS11.wf_76 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_78,
      mem_lower_of_get 78 GuestWmS11.wf_78 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_77,
      mem_lower_of_get 77 GuestWmS11.wf_77 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_80,
      mem_lower_of_get 80 GuestWmS11.wf_80 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_81,
      mem_lower_of_get 81 GuestWmS11.wf_81 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_83,
      mem_lower_of_get 83 GuestWmS12.wf_83 (by t_kernel_rfl), rfl⟩

private theorem s08_fns_eq :
    GuestFlatS08.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS13.wf_92),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_95),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_102),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_101),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_85),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_100),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_104),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_94),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_91),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_93),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_103),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_86) ] := by
  t_kernel_rfl

private theorem s08_renorm_ok :
    ∀ f ∈ GuestFlatS08.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s08_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS13.wf_92,
      mem_lower_of_get 92 GuestWmS13.wf_92 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_95,
      mem_lower_of_get 95 GuestWmS13.wf_95 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_102,
      mem_lower_of_get 102 GuestWmS14.wf_102 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_101,
      mem_lower_of_get 101 GuestWmS14.wf_101 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_85,
      mem_lower_of_get 85 GuestWmS12.wf_85 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_100,
      mem_lower_of_get 100 GuestWmS14.wf_100 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_104,
      mem_lower_of_get 104 GuestWmS14.wf_104 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_94,
      mem_lower_of_get 94 GuestWmS13.wf_94 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_91,
      mem_lower_of_get 91 GuestWmS13.wf_91 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_93,
      mem_lower_of_get 93 GuestWmS13.wf_93 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_103,
      mem_lower_of_get 103 GuestWmS14.wf_103 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_86,
      mem_lower_of_get 86 GuestWmS12.wf_86 (by t_kernel_rfl), rfl⟩

private theorem s09_fns_eq :
    GuestFlatS09.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS12.wf_84),
      Fn.renorm (lowerFn guestWm GuestWmS11.wf_82),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_87),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_90),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_89),
      Fn.renorm (lowerFn guestWm GuestWmS12.wf_88),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_97),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_96),
      Fn.renorm (lowerFn guestWm GuestWmS13.wf_98),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_99),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_105),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_108) ] := by
  t_kernel_rfl

private theorem s09_renorm_ok :
    ∀ f ∈ GuestFlatS09.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s09_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS12.wf_84,
      mem_lower_of_get 84 GuestWmS12.wf_84 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS11.wf_82,
      mem_lower_of_get 82 GuestWmS11.wf_82 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_87,
      mem_lower_of_get 87 GuestWmS12.wf_87 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_90,
      mem_lower_of_get 90 GuestWmS12.wf_90 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_89,
      mem_lower_of_get 89 GuestWmS12.wf_89 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS12.wf_88,
      mem_lower_of_get 88 GuestWmS12.wf_88 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_97,
      mem_lower_of_get 97 GuestWmS13.wf_97 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_96,
      mem_lower_of_get 96 GuestWmS13.wf_96 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS13.wf_98,
      mem_lower_of_get 98 GuestWmS13.wf_98 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_99,
      mem_lower_of_get 99 GuestWmS14.wf_99 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_105,
      mem_lower_of_get 105 GuestWmS14.wf_105 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_108,
      mem_lower_of_get 108 GuestWmS15.wf_108 (by t_kernel_rfl), rfl⟩

private theorem s10_fns_eq :
    GuestFlatS10.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS15.wf_107),
      Fn.renorm (lowerFn guestWm GuestWmS14.wf_106),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_109),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_110),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_111),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_113),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_114),
      Fn.renorm (lowerFn guestWm GuestWmS15.wf_112),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_115),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_116),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_118),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_119) ] := by
  t_kernel_rfl

private theorem s10_renorm_ok :
    ∀ f ∈ GuestFlatS10.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s10_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS15.wf_107,
      mem_lower_of_get 107 GuestWmS15.wf_107 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS14.wf_106,
      mem_lower_of_get 106 GuestWmS14.wf_106 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_109,
      mem_lower_of_get 109 GuestWmS15.wf_109 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_110,
      mem_lower_of_get 110 GuestWmS15.wf_110 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_111,
      mem_lower_of_get 111 GuestWmS15.wf_111 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_113,
      mem_lower_of_get 113 GuestWmS15.wf_113 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_114,
      mem_lower_of_get 114 GuestWmS15.wf_114 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS15.wf_112,
      mem_lower_of_get 112 GuestWmS15.wf_112 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_115,
      mem_lower_of_get 115 GuestWmS16.wf_115 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_116,
      mem_lower_of_get 116 GuestWmS16.wf_116 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_118,
      mem_lower_of_get 118 GuestWmS16.wf_118 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_119,
      mem_lower_of_get 119 GuestWmS16.wf_119 (by t_kernel_rfl), rfl⟩

private theorem s11_fns_eq :
    GuestFlatS11.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS16.wf_117),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_120),
      Fn.renorm (lowerFn guestWm GuestWmS16.wf_121),
      Fn.renorm (lowerFn guestWm GuestWmS17.wf_122),
      Fn.renorm (lowerFn guestWm GuestWmS17.wf_124),
      Fn.renorm (lowerFn guestWm GuestWmS17.wf_123),
      Fn.renorm (lowerFn guestWm GuestWmS17.wf_125),
      Fn.renorm (lowerFn guestWm GuestWmS18.wf_126),
      Fn.renorm (lowerFn guestWm GuestWmS18.wf_129),
      Fn.renorm (lowerFn guestWm GuestWmS18.wf_128),
      Fn.renorm (lowerFn guestWm GuestWmS18.wf_127),
      Fn.renorm (lowerFn guestWm GuestWmS18.wf_130) ] := by
  t_kernel_rfl

private theorem s11_renorm_ok :
    ∀ f ∈ GuestFlatS11.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s11_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS16.wf_117,
      mem_lower_of_get 117 GuestWmS16.wf_117 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_120,
      mem_lower_of_get 120 GuestWmS16.wf_120 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS16.wf_121,
      mem_lower_of_get 121 GuestWmS16.wf_121 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS17.wf_122,
      mem_lower_of_get 122 GuestWmS17.wf_122 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS17.wf_124,
      mem_lower_of_get 124 GuestWmS17.wf_124 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS17.wf_123,
      mem_lower_of_get 123 GuestWmS17.wf_123 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS17.wf_125,
      mem_lower_of_get 125 GuestWmS17.wf_125 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS18.wf_126,
      mem_lower_of_get 126 GuestWmS18.wf_126 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS18.wf_129,
      mem_lower_of_get 129 GuestWmS18.wf_129 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS18.wf_128,
      mem_lower_of_get 128 GuestWmS18.wf_128 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS18.wf_127,
      mem_lower_of_get 127 GuestWmS18.wf_127 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS18.wf_130,
      mem_lower_of_get 130 GuestWmS18.wf_130 (by t_kernel_rfl), rfl⟩

private theorem s12_fns_eq :
    GuestFlatS12.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS21.wf_149),
      Fn.renorm (lowerFn guestWm GuestWmS21.wf_148),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_150),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_134),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_156),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_159),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_158),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_155),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_153),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_154),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_152),
      Fn.renorm (lowerFn guestWm GuestWmS22.wf_151) ] := by
  t_kernel_rfl

private theorem s12_renorm_ok :
    ∀ f ∈ GuestFlatS12.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s12_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS21.wf_149,
      mem_lower_of_get 149 GuestWmS21.wf_149 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS21.wf_148,
      mem_lower_of_get 148 GuestWmS21.wf_148 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_150,
      mem_lower_of_get 150 GuestWmS22.wf_150 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_134,
      mem_lower_of_get 134 GuestWmS19.wf_134 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_156,
      mem_lower_of_get 156 GuestWmS23.wf_156 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_159,
      mem_lower_of_get 159 GuestWmS23.wf_159 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_158,
      mem_lower_of_get 158 GuestWmS23.wf_158 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_155,
      mem_lower_of_get 155 GuestWmS22.wf_155 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_153,
      mem_lower_of_get 153 GuestWmS22.wf_153 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_154,
      mem_lower_of_get 154 GuestWmS22.wf_154 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_152,
      mem_lower_of_get 152 GuestWmS22.wf_152 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS22.wf_151,
      mem_lower_of_get 151 GuestWmS22.wf_151 (by t_kernel_rfl), rfl⟩

private theorem s13_fns_eq :
    GuestFlatS13.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS19.wf_136),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_135),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_133),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_132),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_131),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_137),
      Fn.renorm (lowerFn guestWm GuestWmS19.wf_138),
      Fn.renorm (lowerFn guestWm GuestWmS20.wf_139),
      Fn.renorm (lowerFn guestWm GuestWmS20.wf_140),
      Fn.renorm (lowerFn guestWm GuestWmS20.wf_142),
      Fn.renorm (lowerFn guestWm GuestWmS20.wf_141),
      Fn.renorm (lowerFn guestWm GuestWmS20.wf_143) ] := by
  t_kernel_rfl

private theorem s13_renorm_ok :
    ∀ f ∈ GuestFlatS13.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s13_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS19.wf_136,
      mem_lower_of_get 136 GuestWmS19.wf_136 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_135,
      mem_lower_of_get 135 GuestWmS19.wf_135 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_133,
      mem_lower_of_get 133 GuestWmS19.wf_133 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_132,
      mem_lower_of_get 132 GuestWmS19.wf_132 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_131,
      mem_lower_of_get 131 GuestWmS19.wf_131 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_137,
      mem_lower_of_get 137 GuestWmS19.wf_137 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS19.wf_138,
      mem_lower_of_get 138 GuestWmS19.wf_138 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS20.wf_139,
      mem_lower_of_get 139 GuestWmS20.wf_139 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS20.wf_140,
      mem_lower_of_get 140 GuestWmS20.wf_140 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS20.wf_142,
      mem_lower_of_get 142 GuestWmS20.wf_142 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS20.wf_141,
      mem_lower_of_get 141 GuestWmS20.wf_141 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS20.wf_143,
      mem_lower_of_get 143 GuestWmS20.wf_143 (by t_kernel_rfl), rfl⟩

private theorem s14_fns_eq :
    GuestFlatS14.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS23.wf_160),
      Fn.renorm (lowerFn guestWm GuestWmS21.wf_144),
      Fn.renorm (lowerFn guestWm GuestWmS21.wf_145),
      Fn.renorm (lowerFn guestWm GuestWmS21.wf_146),
      Fn.renorm (lowerFn guestWm GuestWmS21.wf_147),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_157),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_297),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_168),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_167),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_194),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_218),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_189) ] := by
  t_kernel_rfl

private theorem s14_renorm_ok :
    ∀ f ∈ GuestFlatS14.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s14_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS23.wf_160,
      mem_lower_of_get 160 GuestWmS23.wf_160 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS21.wf_144,
      mem_lower_of_get 144 GuestWmS21.wf_144 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS21.wf_145,
      mem_lower_of_get 145 GuestWmS21.wf_145 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS21.wf_146,
      mem_lower_of_get 146 GuestWmS21.wf_146 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS21.wf_147,
      mem_lower_of_get 147 GuestWmS21.wf_147 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_157,
      mem_lower_of_get 157 GuestWmS23.wf_157 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_297,
      mem_lower_of_get 297 GuestWmS43.wf_297 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_168,
      mem_lower_of_get 168 GuestWmS24.wf_168 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_167,
      mem_lower_of_get 167 GuestWmS24.wf_167 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_194,
      mem_lower_of_get 194 GuestWmS28.wf_194 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_218,
      mem_lower_of_get 218 GuestWmS32.wf_218 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_189,
      mem_lower_of_get 189 GuestWmS27.wf_189 (by t_kernel_rfl), rfl⟩

private theorem s15_fns_eq :
    GuestFlatS15.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS32.wf_219),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_228),
      Fn.renorm (lowerFn guestWm GuestWmS38.wf_263),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_251),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_241),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_245),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_249),
      Fn.renorm (lowerFn guestWm GuestWmS40.wf_277),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_224),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_234),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_231),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_252) ] := by
  t_kernel_rfl

private theorem s15_renorm_ok :
    ∀ f ∈ GuestFlatS15.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s15_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS32.wf_219,
      mem_lower_of_get 219 GuestWmS32.wf_219 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_228,
      mem_lower_of_get 228 GuestWmS33.wf_228 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS38.wf_263,
      mem_lower_of_get 263 GuestWmS38.wf_263 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_251,
      mem_lower_of_get 251 GuestWmS36.wf_251 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_241,
      mem_lower_of_get 241 GuestWmS35.wf_241 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_245,
      mem_lower_of_get 245 GuestWmS35.wf_245 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_249,
      mem_lower_of_get 249 GuestWmS36.wf_249 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS40.wf_277,
      mem_lower_of_get 277 GuestWmS40.wf_277 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_224,
      mem_lower_of_get 224 GuestWmS33.wf_224 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_234,
      mem_lower_of_get 234 GuestWmS34.wf_234 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_231,
      mem_lower_of_get 231 GuestWmS34.wf_231 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_252,
      mem_lower_of_get 252 GuestWmS36.wf_252 (by t_kernel_rfl), rfl⟩

private theorem s16_fns_eq :
    GuestFlatS16.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS27.wf_186),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_247),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_250),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_244),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_248),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_246),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_243),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_239),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_240),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_236),
      Fn.renorm (lowerFn guestWm GuestWmS35.wf_242),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_238) ] := by
  t_kernel_rfl

private theorem s16_renorm_ok :
    ∀ f ∈ GuestFlatS16.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s16_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS27.wf_186,
      mem_lower_of_get 186 GuestWmS27.wf_186 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_247,
      mem_lower_of_get 247 GuestWmS36.wf_247 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_250,
      mem_lower_of_get 250 GuestWmS36.wf_250 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_244,
      mem_lower_of_get 244 GuestWmS35.wf_244 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_248,
      mem_lower_of_get 248 GuestWmS36.wf_248 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_246,
      mem_lower_of_get 246 GuestWmS35.wf_246 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_243,
      mem_lower_of_get 243 GuestWmS35.wf_243 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_239,
      mem_lower_of_get 239 GuestWmS35.wf_239 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_240,
      mem_lower_of_get 240 GuestWmS35.wf_240 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_236,
      mem_lower_of_get 236 GuestWmS34.wf_236 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS35.wf_242,
      mem_lower_of_get 242 GuestWmS35.wf_242 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_238,
      mem_lower_of_get 238 GuestWmS34.wf_238 (by t_kernel_rfl), rfl⟩

private theorem s17_fns_eq :
    GuestFlatS17.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS34.wf_237),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_235),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_233),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_230),
      Fn.renorm (lowerFn guestWm GuestWmS34.wf_232),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_229),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_223),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_221),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_227),
      Fn.renorm (lowerFn guestWm GuestWmS38.wf_259),
      Fn.renorm (lowerFn guestWm GuestWmS37.wf_256),
      Fn.renorm (lowerFn guestWm GuestWmS37.wf_255) ] := by
  t_kernel_rfl

private theorem s17_renorm_ok :
    ∀ f ∈ GuestFlatS17.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s17_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS34.wf_237,
      mem_lower_of_get 237 GuestWmS34.wf_237 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_235,
      mem_lower_of_get 235 GuestWmS34.wf_235 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_233,
      mem_lower_of_get 233 GuestWmS34.wf_233 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_230,
      mem_lower_of_get 230 GuestWmS33.wf_230 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS34.wf_232,
      mem_lower_of_get 232 GuestWmS34.wf_232 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_229,
      mem_lower_of_get 229 GuestWmS33.wf_229 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_223,
      mem_lower_of_get 223 GuestWmS33.wf_223 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_221,
      mem_lower_of_get 221 GuestWmS32.wf_221 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_227,
      mem_lower_of_get 227 GuestWmS33.wf_227 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS38.wf_259,
      mem_lower_of_get 259 GuestWmS38.wf_259 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS37.wf_256,
      mem_lower_of_get 256 GuestWmS37.wf_256 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS37.wf_255,
      mem_lower_of_get 255 GuestWmS37.wf_255 (by t_kernel_rfl), rfl⟩

private theorem s18_fns_eq :
    GuestFlatS18.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS37.wf_254),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_226),
      Fn.renorm (lowerFn guestWm GuestWmS38.wf_258),
      Fn.renorm (lowerFn guestWm GuestWmS37.wf_257),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_198),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_203),
      Fn.renorm (lowerFn guestWm GuestWmS36.wf_253),
      Fn.renorm (lowerFn guestWm GuestWmS33.wf_225),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_222),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_217),
      Fn.renorm (lowerFn guestWm GuestWmS31.wf_213),
      Fn.renorm (lowerFn guestWm GuestWmS40.wf_276) ] := by
  t_kernel_rfl

private theorem s18_renorm_ok :
    ∀ f ∈ GuestFlatS18.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s18_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS37.wf_254,
      mem_lower_of_get 254 GuestWmS37.wf_254 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_226,
      mem_lower_of_get 226 GuestWmS33.wf_226 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS38.wf_258,
      mem_lower_of_get 258 GuestWmS38.wf_258 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS37.wf_257,
      mem_lower_of_get 257 GuestWmS37.wf_257 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_198,
      mem_lower_of_get 198 GuestWmS28.wf_198 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_203,
      mem_lower_of_get 203 GuestWmS29.wf_203 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS36.wf_253,
      mem_lower_of_get 253 GuestWmS36.wf_253 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS33.wf_225,
      mem_lower_of_get 225 GuestWmS33.wf_225 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_222,
      mem_lower_of_get 222 GuestWmS32.wf_222 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_217,
      mem_lower_of_get 217 GuestWmS32.wf_217 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS31.wf_213,
      mem_lower_of_get 213 GuestWmS31.wf_213 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS40.wf_276,
      mem_lower_of_get 276 GuestWmS40.wf_276 (by t_kernel_rfl), rfl⟩

private theorem s19_fns_eq :
    GuestFlatS19.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS40.wf_275),
      Fn.renorm (lowerFn guestWm GuestWmS40.wf_274),
      Fn.renorm (lowerFn guestWm GuestWmS40.wf_272),
      Fn.renorm (lowerFn guestWm GuestWmS40.wf_273),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_271),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_270),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_266),
      Fn.renorm (lowerFn guestWm GuestWmS38.wf_262),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_269),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_267),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_268),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_265) ] := by
  t_kernel_rfl

private theorem s19_renorm_ok :
    ∀ f ∈ GuestFlatS19.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s19_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS40.wf_275,
      mem_lower_of_get 275 GuestWmS40.wf_275 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS40.wf_274,
      mem_lower_of_get 274 GuestWmS40.wf_274 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS40.wf_272,
      mem_lower_of_get 272 GuestWmS40.wf_272 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS40.wf_273,
      mem_lower_of_get 273 GuestWmS40.wf_273 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_271,
      mem_lower_of_get 271 GuestWmS39.wf_271 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_270,
      mem_lower_of_get 270 GuestWmS39.wf_270 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_266,
      mem_lower_of_get 266 GuestWmS39.wf_266 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS38.wf_262,
      mem_lower_of_get 262 GuestWmS38.wf_262 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_269,
      mem_lower_of_get 269 GuestWmS39.wf_269 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_267,
      mem_lower_of_get 267 GuestWmS39.wf_267 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_268,
      mem_lower_of_get 268 GuestWmS39.wf_268 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_265,
      mem_lower_of_get 265 GuestWmS39.wf_265 (by t_kernel_rfl), rfl⟩

private theorem s20_fns_eq :
    GuestFlatS20.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS38.wf_261),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_173),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_190),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_175),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_197),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_196),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_188),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_195),
      Fn.renorm (lowerFn guestWm GuestWmS26.wf_182),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_220),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_215),
      Fn.renorm (lowerFn guestWm GuestWmS31.wf_214) ] := by
  t_kernel_rfl

private theorem s20_renorm_ok :
    ∀ f ∈ GuestFlatS20.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s20_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS38.wf_261,
      mem_lower_of_get 261 GuestWmS38.wf_261 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_173,
      mem_lower_of_get 173 GuestWmS25.wf_173 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_190,
      mem_lower_of_get 190 GuestWmS27.wf_190 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_175,
      mem_lower_of_get 175 GuestWmS25.wf_175 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_197,
      mem_lower_of_get 197 GuestWmS28.wf_197 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_196,
      mem_lower_of_get 196 GuestWmS28.wf_196 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_188,
      mem_lower_of_get 188 GuestWmS27.wf_188 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_195,
      mem_lower_of_get 195 GuestWmS28.wf_195 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS26.wf_182,
      mem_lower_of_get 182 GuestWmS26.wf_182 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_220,
      mem_lower_of_get 220 GuestWmS32.wf_220 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_215,
      mem_lower_of_get 215 GuestWmS32.wf_215 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS31.wf_214,
      mem_lower_of_get 214 GuestWmS31.wf_214 (by t_kernel_rfl), rfl⟩

private theorem s21_fns_eq :
    GuestFlatS21.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS30.wf_208),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_204),
      Fn.renorm (lowerFn guestWm GuestWmS31.wf_212),
      Fn.renorm (lowerFn guestWm GuestWmS31.wf_211),
      Fn.renorm (lowerFn guestWm GuestWmS31.wf_210),
      Fn.renorm (lowerFn guestWm GuestWmS30.wf_209),
      Fn.renorm (lowerFn guestWm GuestWmS30.wf_207),
      Fn.renorm (lowerFn guestWm GuestWmS30.wf_205),
      Fn.renorm (lowerFn guestWm GuestWmS30.wf_206),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_202),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_201),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_193) ] := by
  t_kernel_rfl

private theorem s21_renorm_ok :
    ∀ f ∈ GuestFlatS21.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s21_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS30.wf_208,
      mem_lower_of_get 208 GuestWmS30.wf_208 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_204,
      mem_lower_of_get 204 GuestWmS29.wf_204 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS31.wf_212,
      mem_lower_of_get 212 GuestWmS31.wf_212 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS31.wf_211,
      mem_lower_of_get 211 GuestWmS31.wf_211 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS31.wf_210,
      mem_lower_of_get 210 GuestWmS31.wf_210 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS30.wf_209,
      mem_lower_of_get 209 GuestWmS30.wf_209 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS30.wf_207,
      mem_lower_of_get 207 GuestWmS30.wf_207 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS30.wf_205,
      mem_lower_of_get 205 GuestWmS30.wf_205 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS30.wf_206,
      mem_lower_of_get 206 GuestWmS30.wf_206 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_202,
      mem_lower_of_get 202 GuestWmS29.wf_202 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_201,
      mem_lower_of_get 201 GuestWmS29.wf_201 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_193,
      mem_lower_of_get 193 GuestWmS28.wf_193 (by t_kernel_rfl), rfl⟩

private theorem s22_fns_eq :
    GuestFlatS22.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS28.wf_192),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_200),
      Fn.renorm (lowerFn guestWm GuestWmS29.wf_199),
      Fn.renorm (lowerFn guestWm GuestWmS28.wf_191),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_187),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_174),
      Fn.renorm (lowerFn guestWm GuestWmS39.wf_264),
      Fn.renorm (lowerFn guestWm GuestWmS38.wf_260),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_176),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_304),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_166),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_165) ] := by
  t_kernel_rfl

private theorem s22_renorm_ok :
    ∀ f ∈ GuestFlatS22.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s22_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS28.wf_192,
      mem_lower_of_get 192 GuestWmS28.wf_192 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_200,
      mem_lower_of_get 200 GuestWmS29.wf_200 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS29.wf_199,
      mem_lower_of_get 199 GuestWmS29.wf_199 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS28.wf_191,
      mem_lower_of_get 191 GuestWmS28.wf_191 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_187,
      mem_lower_of_get 187 GuestWmS27.wf_187 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_174,
      mem_lower_of_get 174 GuestWmS25.wf_174 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS39.wf_264,
      mem_lower_of_get 264 GuestWmS39.wf_264 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS38.wf_260,
      mem_lower_of_get 260 GuestWmS38.wf_260 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_176,
      mem_lower_of_get 176 GuestWmS25.wf_176 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_304,
      mem_lower_of_get 304 GuestWmS44.wf_304 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_166,
      mem_lower_of_get 166 GuestWmS24.wf_166 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_165,
      mem_lower_of_get 165 GuestWmS24.wf_165 (by t_kernel_rfl), rfl⟩

private theorem s23_fns_eq :
    GuestFlatS23.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS26.wf_178),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_171),
      Fn.renorm (lowerFn guestWm GuestWmS26.wf_181),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_184),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_185),
      Fn.renorm (lowerFn guestWm GuestWmS27.wf_183),
      Fn.renorm (lowerFn guestWm GuestWmS26.wf_180),
      Fn.renorm (lowerFn guestWm GuestWmS26.wf_179),
      Fn.renorm (lowerFn guestWm GuestWmS25.wf_172),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_164),
      Fn.renorm (lowerFn guestWm GuestWmS26.wf_177),
      Fn.renorm (lowerFn guestWm GuestWmS24.wf_169) ] := by
  t_kernel_rfl

private theorem s23_renorm_ok :
    ∀ f ∈ GuestFlatS23.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s23_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS26.wf_178,
      mem_lower_of_get 178 GuestWmS26.wf_178 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_171,
      mem_lower_of_get 171 GuestWmS25.wf_171 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS26.wf_181,
      mem_lower_of_get 181 GuestWmS26.wf_181 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_184,
      mem_lower_of_get 184 GuestWmS27.wf_184 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_185,
      mem_lower_of_get 185 GuestWmS27.wf_185 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS27.wf_183,
      mem_lower_of_get 183 GuestWmS27.wf_183 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS26.wf_180,
      mem_lower_of_get 180 GuestWmS26.wf_180 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS26.wf_179,
      mem_lower_of_get 179 GuestWmS26.wf_179 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS25.wf_172,
      mem_lower_of_get 172 GuestWmS25.wf_172 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_164,
      mem_lower_of_get 164 GuestWmS24.wf_164 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS26.wf_177,
      mem_lower_of_get 177 GuestWmS26.wf_177 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS24.wf_169,
      mem_lower_of_get 169 GuestWmS24.wf_169 (by t_kernel_rfl), rfl⟩

private theorem s24_fns_eq :
    GuestFlatS24.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS24.wf_170),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_163),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_162),
      Fn.renorm (lowerFn guestWm GuestWmS23.wf_161),
      Fn.renorm (lowerFn guestWm GuestWmS32.wf_216),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_280),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_281),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_279),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_278),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_283),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_287),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_288) ] := by
  t_kernel_rfl

private theorem s24_renorm_ok :
    ∀ f ∈ GuestFlatS24.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s24_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS24.wf_170,
      mem_lower_of_get 170 GuestWmS24.wf_170 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_163,
      mem_lower_of_get 163 GuestWmS23.wf_163 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_162,
      mem_lower_of_get 162 GuestWmS23.wf_162 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS23.wf_161,
      mem_lower_of_get 161 GuestWmS23.wf_161 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS32.wf_216,
      mem_lower_of_get 216 GuestWmS32.wf_216 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_280,
      mem_lower_of_get 280 GuestWmS41.wf_280 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_281,
      mem_lower_of_get 281 GuestWmS41.wf_281 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_279,
      mem_lower_of_get 279 GuestWmS41.wf_279 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_278,
      mem_lower_of_get 278 GuestWmS41.wf_278 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_283,
      mem_lower_of_get 283 GuestWmS41.wf_283 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_287,
      mem_lower_of_get 287 GuestWmS42.wf_287 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_288,
      mem_lower_of_get 288 GuestWmS42.wf_288 (by t_kernel_rfl), rfl⟩

private theorem s25_fns_eq :
    GuestFlatS25.fns =
    [ Fn.renorm (lowerFn guestWm GuestWmS41.wf_285),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_284),
      Fn.renorm (lowerFn guestWm GuestWmS41.wf_282),
      Fn.renorm (lowerFn guestWm GuestWmS42.wf_286),
      Fn.renorm (lowerFn guestWm GuestWmS43.wf_296),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_305),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_307),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_308),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_309),
      Fn.renorm (lowerFn guestWm GuestWmS44.wf_306) ] := by
  t_kernel_rfl

private theorem s25_renorm_ok :
    ∀ f ∈ GuestFlatS25.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  rw [s25_fns_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lowerFn guestWm GuestWmS41.wf_285,
      mem_lower_of_get 285 GuestWmS41.wf_285 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_284,
      mem_lower_of_get 284 GuestWmS41.wf_284 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS41.wf_282,
      mem_lower_of_get 282 GuestWmS41.wf_282 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS42.wf_286,
      mem_lower_of_get 286 GuestWmS42.wf_286 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS43.wf_296,
      mem_lower_of_get 296 GuestWmS43.wf_296 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_305,
      mem_lower_of_get 305 GuestWmS44.wf_305 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_307,
      mem_lower_of_get 307 GuestWmS44.wf_307 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_308,
      mem_lower_of_get 308 GuestWmS44.wf_308 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_309,
      mem_lower_of_get 309 GuestWmS44.wf_309 (by t_kernel_rfl), rfl⟩
  · exact ⟨lowerFn guestWm GuestWmS44.wf_306,
      mem_lower_of_get 306 GuestWmS44.wf_306 (by t_kernel_rfl), rfl⟩

/-- Every function in `guestTopoFlatMod.fns` is `Fn.renorm` of a `(lowerModule guestWm).fns` fn. -/
theorem guestTopoFlatMod_renorm_ok :
    ∀ f ∈ guestTopoFlatMod.fns, ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g := by
  intro f hf
  dsimp only [guestTopoFlatMod, guestTopoFns] at hf
  simp only [List.mem_append] at hf
  rcases hf with
    (((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    ) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact s00_renorm_ok f h
  · exact s01_renorm_ok f h
  · exact s02_renorm_ok f h
  · exact s03_renorm_ok f h
  · exact s04_renorm_ok f h
  · exact s05_renorm_ok f h
  · exact s06_renorm_ok f h
  · exact s07_renorm_ok f h
  · exact s08_renorm_ok f h
  · exact s09_renorm_ok f h
  · exact s10_renorm_ok f h
  · exact s11_renorm_ok f h
  · exact s12_renorm_ok f h
  · exact s13_renorm_ok f h
  · exact s14_renorm_ok f h
  · exact s15_renorm_ok f h
  · exact s16_renorm_ok f h
  · exact s17_renorm_ok f h
  · exact s18_renorm_ok f h
  · exact s19_renorm_ok f h
  · exact s20_renorm_ok f h
  · exact s21_renorm_ok f h
  · exact s22_renorm_ok f h
  · exact s23_renorm_ok f h
  · exact s24_renorm_ok f h
  · exact s25_renorm_ok f h

/-- `Fn.renorm (lowerFn guestWm guestWmEntryWf)` belongs to `guestTopoFlatMod.fns`. -/
theorem guestTopoFlatMod_entry_mem :
    Fn.renorm (lowerFn guestWm guestWmEntryWf) ∈ guestTopoFlatMod.fns := by
  dsimp only [guestTopoFlatMod, guestTopoFns, guestWmEntryWf]
  refine List.mem_append_right _ ?_
  rw [s25_fns_eq]
  simp only [List.mem_cons, or_true, true_or]

end LeanQbe.T.Examples.Arisca.Build.GuestFlat
