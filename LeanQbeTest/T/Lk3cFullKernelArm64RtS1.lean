/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `1/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS1

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm1 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext1 [] 0
      [lkFkRtArm64Mat.fn.f1] [lkFkRtArm64_h1] =
    .ok (lkFkRtArm64_c1, [(lkFkRtArm64Mat.fn.f1.name, lkFkRtArm64_b1)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext1 [] 0
    lkFkRtArm64Mat.fn.f1 lkFkRtArm64Mat.flat.f1 rfl
    lkFkRtArm64_h1 lkFkRtArm64_c1 lkFkRtArm64_b1 (by t_kernel_rfl)

theorem lkFkRtArm64_cm17 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext17 [] 0
      [lkFkRtArm64Mat.fn.f17] [lkFkRtArm64_h17] =
    .ok (lkFkRtArm64_c17, [(lkFkRtArm64Mat.fn.f17.name, lkFkRtArm64_b17)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext17 [] 0
    lkFkRtArm64Mat.fn.f17 lkFkRtArm64Mat.flat.f17 rfl
    lkFkRtArm64_h17 lkFkRtArm64_c17 lkFkRtArm64_b17 (by t_kernel_rfl)

theorem lkFkRtArm64_cm33 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext33 [] 0
      [lkFkRtArm64Mat.fn.f33] [lkFkRtArm64_h33] =
    .ok (lkFkRtArm64_c33, [(lkFkRtArm64Mat.fn.f33.name, lkFkRtArm64_b33)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext33 [] 0
    lkFkRtArm64Mat.fn.f33 lkFkRtArm64Mat.flat.f33 rfl
    lkFkRtArm64_h33 lkFkRtArm64_c33 lkFkRtArm64_b33 (by t_kernel_rfl)

theorem lkFkRtArm64_cm49 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext49 [] 0
      [lkFkRtArm64Mat.fn.f49] [lkFkRtArm64_h49] =
    .ok (lkFkRtArm64_c49, [(lkFkRtArm64Mat.fn.f49.name, lkFkRtArm64_b49)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext49 [] 0
    lkFkRtArm64Mat.fn.f49 lkFkRtArm64Mat.flat.f49 rfl
    lkFkRtArm64_h49 lkFkRtArm64_c49 lkFkRtArm64_b49 (by t_kernel_rfl)

theorem lkFkRtArm64_cm65 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext65 [] 0
      [lkFkRtArm64Mat.fn.f65] [lkFkRtArm64_h65] =
    .ok (lkFkRtArm64_c65, [(lkFkRtArm64Mat.fn.f65.name, lkFkRtArm64_b65)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext65 [] 0
    lkFkRtArm64Mat.fn.f65 lkFkRtArm64Mat.flat.f65 rfl
    lkFkRtArm64_h65 lkFkRtArm64_c65 lkFkRtArm64_b65 (by t_kernel_rfl)

theorem lkFkRtArm64_cm81 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext81 [] 0
      [lkFkRtArm64Mat.fn.f81] [lkFkRtArm64_h81] =
    .ok (lkFkRtArm64_c81, [(lkFkRtArm64Mat.fn.f81.name, lkFkRtArm64_b81)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext81 [] 0
    lkFkRtArm64Mat.fn.f81 lkFkRtArm64Mat.flat.f81 rfl
    lkFkRtArm64_h81 lkFkRtArm64_c81 lkFkRtArm64_b81 (by t_kernel_rfl)

theorem lkFkRtArm64_cm97 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext97 [] 0
      [lkFkRtArm64Mat.fn.f97] [lkFkRtArm64_h97] =
    .ok (lkFkRtArm64_c97, [(lkFkRtArm64Mat.fn.f97.name, lkFkRtArm64_b97)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext97 [] 0
    lkFkRtArm64Mat.fn.f97 lkFkRtArm64Mat.flat.f97 rfl
    lkFkRtArm64_h97 lkFkRtArm64_c97 lkFkRtArm64_b97 (by t_kernel_rfl)

theorem lkFkRtArm64_cm113 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext113 [] 0
      [lkFkRtArm64Mat.fn.f113] [lkFkRtArm64_h113] =
    .ok (lkFkRtArm64_c113, [(lkFkRtArm64Mat.fn.f113.name, lkFkRtArm64_b113)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext113 [] 0
    lkFkRtArm64Mat.fn.f113 lkFkRtArm64Mat.flat.f113 rfl
    lkFkRtArm64_h113 lkFkRtArm64_c113 lkFkRtArm64_b113 (by t_kernel_rfl)

theorem lkFkRtArm64_cm129 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext129 [] 0
      [lkFkRtArm64Mat.fn.f129] [lkFkRtArm64_h129] =
    .ok (lkFkRtArm64_c129, [(lkFkRtArm64Mat.fn.f129.name, lkFkRtArm64_b129)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext129 [] 0
    lkFkRtArm64Mat.fn.f129 lkFkRtArm64Mat.flat.f129 rfl
    lkFkRtArm64_h129 lkFkRtArm64_c129 lkFkRtArm64_b129 (by t_kernel_rfl)

theorem lkFkRtArm64_cm145 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext145 [] 0
      [lkFkRtArm64Mat.fn.f145] [lkFkRtArm64_h145] =
    .ok (lkFkRtArm64_c145, [(lkFkRtArm64Mat.fn.f145.name, lkFkRtArm64_b145)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext145 [] 0
    lkFkRtArm64Mat.fn.f145 lkFkRtArm64Mat.flat.f145 rfl
    lkFkRtArm64_h145 lkFkRtArm64_c145 lkFkRtArm64_b145 (by t_kernel_rfl)

theorem lkFkRtArm64_cm161 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext161 [] 0
      [lkFkRtArm64Mat.fn.f161] [lkFkRtArm64_h161] =
    .ok (lkFkRtArm64_c161, [(lkFkRtArm64Mat.fn.f161.name, lkFkRtArm64_b161)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext161 [] 0
    lkFkRtArm64Mat.fn.f161 lkFkRtArm64Mat.flat.f161 rfl
    lkFkRtArm64_h161 lkFkRtArm64_c161 lkFkRtArm64_b161 (by t_kernel_rfl)

theorem lkFkRtArm64_cm177 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext177 [] 0
      [lkFkRtArm64Mat.fn.f177] [lkFkRtArm64_h177] =
    .ok (lkFkRtArm64_c177, [(lkFkRtArm64Mat.fn.f177.name, lkFkRtArm64_b177)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext177 [] 0
    lkFkRtArm64Mat.fn.f177 lkFkRtArm64Mat.flat.f177 rfl
    lkFkRtArm64_h177 lkFkRtArm64_c177 lkFkRtArm64_b177 (by t_kernel_rfl)

theorem lkFkRtArm64_cm193 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext193 [] 0
      [lkFkRtArm64Mat.fn.f193] [lkFkRtArm64_h193] =
    .ok (lkFkRtArm64_c193, [(lkFkRtArm64Mat.fn.f193.name, lkFkRtArm64_b193)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext193 [] 0
    lkFkRtArm64Mat.fn.f193 lkFkRtArm64Mat.flat.f193 rfl
    lkFkRtArm64_h193 lkFkRtArm64_c193 lkFkRtArm64_b193 (by t_kernel_rfl)

theorem lkFkRtArm64_cm209 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext209 [] 0
      [lkFkRtArm64Mat.fn.f209] [lkFkRtArm64_h209] =
    .ok (lkFkRtArm64_c209, [(lkFkRtArm64Mat.fn.f209.name, lkFkRtArm64_b209)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext209 [] 0
    lkFkRtArm64Mat.fn.f209 lkFkRtArm64Mat.flat.f209 rfl
    lkFkRtArm64_h209 lkFkRtArm64_c209 lkFkRtArm64_b209 (by t_kernel_rfl)

theorem lkFkRtArm64_cm225 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext225 [] 0
      [lkFkRtArm64Mat.fn.f225] [lkFkRtArm64_h225] =
    .ok (lkFkRtArm64_c225, [(lkFkRtArm64Mat.fn.f225.name, lkFkRtArm64_b225)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext225 [] 0
    lkFkRtArm64Mat.fn.f225 lkFkRtArm64Mat.flat.f225 rfl
    lkFkRtArm64_h225 lkFkRtArm64_c225 lkFkRtArm64_b225 (by t_kernel_rfl)

theorem lkFkRtArm64_cm241 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext241 [] 0
      [lkFkRtArm64Mat.fn.f241] [lkFkRtArm64_h241] =
    .ok (lkFkRtArm64_c241, [(lkFkRtArm64Mat.fn.f241.name, lkFkRtArm64_b241)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext241 [] 0
    lkFkRtArm64Mat.fn.f241 lkFkRtArm64Mat.flat.f241 rfl
    lkFkRtArm64_h241 lkFkRtArm64_c241 lkFkRtArm64_b241 (by t_kernel_rfl)

theorem lkFkRtArm64_cm257 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext257 [] 0
      [lkFkRtArm64Mat.fn.f257] [lkFkRtArm64_h257] =
    .ok (lkFkRtArm64_c257, [(lkFkRtArm64Mat.fn.f257.name, lkFkRtArm64_b257)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext257 [] 0
    lkFkRtArm64Mat.fn.f257 lkFkRtArm64Mat.flat.f257 rfl
    lkFkRtArm64_h257 lkFkRtArm64_c257 lkFkRtArm64_b257 (by t_kernel_rfl)

theorem lkFkRtArm64_cm273 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext273 [] 0
      [lkFkRtArm64Mat.fn.f273] [lkFkRtArm64_h273] =
    .ok (lkFkRtArm64_c273, [(lkFkRtArm64Mat.fn.f273.name, lkFkRtArm64_b273)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext273 [] 0
    lkFkRtArm64Mat.fn.f273 lkFkRtArm64Mat.flat.f273 rfl
    lkFkRtArm64_h273 lkFkRtArm64_c273 lkFkRtArm64_b273 (by t_kernel_rfl)

theorem lkFkRtArm64_cm289 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext289 [] 0
      [lkFkRtArm64Mat.fn.f289] [lkFkRtArm64_h289] =
    .ok (lkFkRtArm64_c289, [(lkFkRtArm64Mat.fn.f289.name, lkFkRtArm64_b289)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext289 [] 0
    lkFkRtArm64Mat.fn.f289 lkFkRtArm64Mat.flat.f289 rfl
    lkFkRtArm64_h289 lkFkRtArm64_c289 lkFkRtArm64_b289 (by t_kernel_rfl)

theorem lkFkRtArm64_cm305 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext305 [] 0
      [lkFkRtArm64Mat.fn.f305] [lkFkRtArm64_h305] =
    .ok (lkFkRtArm64_c305, [(lkFkRtArm64Mat.fn.f305.name, lkFkRtArm64_b305)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext305 [] 0
    lkFkRtArm64Mat.fn.f305 lkFkRtArm64Mat.flat.f305 rfl
    lkFkRtArm64_h305 lkFkRtArm64_c305 lkFkRtArm64_b305 (by t_kernel_rfl)

theorem lkFkRtArm64_cm321 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext321 [] 0
      [lkFkRtArm64Mat.fn.f321] [lkFkRtArm64_h321] =
    .ok (lkFkRtArm64_c321, [(lkFkRtArm64Mat.fn.f321.name, lkFkRtArm64_b321)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext321 [] 0
    lkFkRtArm64Mat.fn.f321 lkFkRtArm64Mat.flat.f321 rfl
    lkFkRtArm64_h321 lkFkRtArm64_c321 lkFkRtArm64_b321 (by t_kernel_rfl)

theorem lkFkRtArm64_cm337 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext337 [] 0
      [lkFkRtArm64Mat.fn.f337] [lkFkRtArm64_h337] =
    .ok (lkFkRtArm64_c337, [(lkFkRtArm64Mat.fn.f337.name, lkFkRtArm64_b337)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext337 [] 0
    lkFkRtArm64Mat.fn.f337 lkFkRtArm64Mat.flat.f337 rfl
    lkFkRtArm64_h337 lkFkRtArm64_c337 lkFkRtArm64_b337 (by t_kernel_rfl)

theorem lkFkRtArm64_cm353 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext353 [] 0
      [lkFkRtArm64Mat.fn.f353] [lkFkRtArm64_h353] =
    .ok (lkFkRtArm64_c353, [(lkFkRtArm64Mat.fn.f353.name, lkFkRtArm64_b353)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext353 [] 0
    lkFkRtArm64Mat.fn.f353 lkFkRtArm64Mat.flat.f353 rfl
    lkFkRtArm64_h353 lkFkRtArm64_c353 lkFkRtArm64_b353 (by t_kernel_rfl)

theorem lkFkRtArm64_cm369 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext369 [] 0
      [lkFkRtArm64Mat.fn.f369] [lkFkRtArm64_h369] =
    .ok (lkFkRtArm64_c369, [(lkFkRtArm64Mat.fn.f369.name, lkFkRtArm64_b369)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext369 [] 0
    lkFkRtArm64Mat.fn.f369 lkFkRtArm64Mat.flat.f369 rfl
    lkFkRtArm64_h369 lkFkRtArm64_c369 lkFkRtArm64_b369 (by t_kernel_rfl)

theorem lkFkRtArm64_cm385 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext385 [] 0
      [lkFkRtArm64Mat.fn.f385] [lkFkRtArm64_h385] =
    .ok (lkFkRtArm64_c385, [(lkFkRtArm64Mat.fn.f385.name, lkFkRtArm64_b385)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext385 [] 0
    lkFkRtArm64Mat.fn.f385 lkFkRtArm64Mat.flat.f385 rfl
    lkFkRtArm64_h385 lkFkRtArm64_c385 lkFkRtArm64_b385 (by t_kernel_rfl)

theorem lkFkRtArm64_cm401 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext401 [] 0
      [lkFkRtArm64Mat.fn.f401] [lkFkRtArm64_h401] =
    .ok (lkFkRtArm64_c401, [(lkFkRtArm64Mat.fn.f401.name, lkFkRtArm64_b401)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext401 [] 0
    lkFkRtArm64Mat.fn.f401 lkFkRtArm64Mat.flat.f401 rfl
    lkFkRtArm64_h401 lkFkRtArm64_c401 lkFkRtArm64_b401 (by t_kernel_rfl)

theorem lkFkRtArm64_cm417 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext417 [] 0
      [lkFkRtArm64Mat.fn.f417] [lkFkRtArm64_h417] =
    .ok (lkFkRtArm64_c417, [(lkFkRtArm64Mat.fn.f417.name, lkFkRtArm64_b417)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext417 [] 0
    lkFkRtArm64Mat.fn.f417 lkFkRtArm64Mat.flat.f417 rfl
    lkFkRtArm64_h417 lkFkRtArm64_c417 lkFkRtArm64_b417 (by t_kernel_rfl)

theorem lkFkRtArm64_cm433 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext433 [] 0
      [lkFkRtArm64Mat.fn.f433] [lkFkRtArm64_h433] =
    .ok (lkFkRtArm64_c433, [(lkFkRtArm64Mat.fn.f433.name, lkFkRtArm64_b433)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext433 [] 0
    lkFkRtArm64Mat.fn.f433 lkFkRtArm64Mat.flat.f433 rfl
    lkFkRtArm64_h433 lkFkRtArm64_c433 lkFkRtArm64_b433 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS1
