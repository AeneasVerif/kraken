/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `1/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm1 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext1 [] 0
      [lkFkRtX64Mat.fn.f1] [lkFkRtX64_h1] =
    .ok (lkFkRtX64_c1, [(lkFkRtX64Mat.fn.f1.name, lkFkRtX64_b1)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext1 [] 0
    lkFkRtX64Mat.fn.f1 lkFkRtX64Mat.flat.f1 rfl
    lkFkRtX64_h1 lkFkRtX64_c1 lkFkRtX64_b1 (by t_kernel_rfl)

theorem lkFkRtX64_cm17 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext17 [] 0
      [lkFkRtX64Mat.fn.f17] [lkFkRtX64_h17] =
    .ok (lkFkRtX64_c17, [(lkFkRtX64Mat.fn.f17.name, lkFkRtX64_b17)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext17 [] 0
    lkFkRtX64Mat.fn.f17 lkFkRtX64Mat.flat.f17 rfl
    lkFkRtX64_h17 lkFkRtX64_c17 lkFkRtX64_b17 (by t_kernel_rfl)

theorem lkFkRtX64_cm33 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext33 [] 0
      [lkFkRtX64Mat.fn.f33] [lkFkRtX64_h33] =
    .ok (lkFkRtX64_c33, [(lkFkRtX64Mat.fn.f33.name, lkFkRtX64_b33)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext33 [] 0
    lkFkRtX64Mat.fn.f33 lkFkRtX64Mat.flat.f33 rfl
    lkFkRtX64_h33 lkFkRtX64_c33 lkFkRtX64_b33 (by t_kernel_rfl)

theorem lkFkRtX64_cm49 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext49 [] 0
      [lkFkRtX64Mat.fn.f49] [lkFkRtX64_h49] =
    .ok (lkFkRtX64_c49, [(lkFkRtX64Mat.fn.f49.name, lkFkRtX64_b49)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext49 [] 0
    lkFkRtX64Mat.fn.f49 lkFkRtX64Mat.flat.f49 rfl
    lkFkRtX64_h49 lkFkRtX64_c49 lkFkRtX64_b49 (by t_kernel_rfl)

theorem lkFkRtX64_cm65 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext65 [] 0
      [lkFkRtX64Mat.fn.f65] [lkFkRtX64_h65] =
    .ok (lkFkRtX64_c65, [(lkFkRtX64Mat.fn.f65.name, lkFkRtX64_b65)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext65 [] 0
    lkFkRtX64Mat.fn.f65 lkFkRtX64Mat.flat.f65 rfl
    lkFkRtX64_h65 lkFkRtX64_c65 lkFkRtX64_b65 (by t_kernel_rfl)

theorem lkFkRtX64_cm81 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext81 [] 0
      [lkFkRtX64Mat.fn.f81] [lkFkRtX64_h81] =
    .ok (lkFkRtX64_c81, [(lkFkRtX64Mat.fn.f81.name, lkFkRtX64_b81)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext81 [] 0
    lkFkRtX64Mat.fn.f81 lkFkRtX64Mat.flat.f81 rfl
    lkFkRtX64_h81 lkFkRtX64_c81 lkFkRtX64_b81 (by t_kernel_rfl)

theorem lkFkRtX64_cm97 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext97 [] 0
      [lkFkRtX64Mat.fn.f97] [lkFkRtX64_h97] =
    .ok (lkFkRtX64_c97, [(lkFkRtX64Mat.fn.f97.name, lkFkRtX64_b97)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext97 [] 0
    lkFkRtX64Mat.fn.f97 lkFkRtX64Mat.flat.f97 rfl
    lkFkRtX64_h97 lkFkRtX64_c97 lkFkRtX64_b97 (by t_kernel_rfl)

theorem lkFkRtX64_cm113 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext113 [] 0
      [lkFkRtX64Mat.fn.f113] [lkFkRtX64_h113] =
    .ok (lkFkRtX64_c113, [(lkFkRtX64Mat.fn.f113.name, lkFkRtX64_b113)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext113 [] 0
    lkFkRtX64Mat.fn.f113 lkFkRtX64Mat.flat.f113 rfl
    lkFkRtX64_h113 lkFkRtX64_c113 lkFkRtX64_b113 (by t_kernel_rfl)

theorem lkFkRtX64_cm129 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext129 [] 0
      [lkFkRtX64Mat.fn.f129] [lkFkRtX64_h129] =
    .ok (lkFkRtX64_c129, [(lkFkRtX64Mat.fn.f129.name, lkFkRtX64_b129)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext129 [] 0
    lkFkRtX64Mat.fn.f129 lkFkRtX64Mat.flat.f129 rfl
    lkFkRtX64_h129 lkFkRtX64_c129 lkFkRtX64_b129 (by t_kernel_rfl)

theorem lkFkRtX64_cm145 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext145 [] 0
      [lkFkRtX64Mat.fn.f145] [lkFkRtX64_h145] =
    .ok (lkFkRtX64_c145, [(lkFkRtX64Mat.fn.f145.name, lkFkRtX64_b145)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext145 [] 0
    lkFkRtX64Mat.fn.f145 lkFkRtX64Mat.flat.f145 rfl
    lkFkRtX64_h145 lkFkRtX64_c145 lkFkRtX64_b145 (by t_kernel_rfl)

theorem lkFkRtX64_cm161 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext161 [] 0
      [lkFkRtX64Mat.fn.f161] [lkFkRtX64_h161] =
    .ok (lkFkRtX64_c161, [(lkFkRtX64Mat.fn.f161.name, lkFkRtX64_b161)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext161 [] 0
    lkFkRtX64Mat.fn.f161 lkFkRtX64Mat.flat.f161 rfl
    lkFkRtX64_h161 lkFkRtX64_c161 lkFkRtX64_b161 (by t_kernel_rfl)

theorem lkFkRtX64_cm177 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext177 [] 0
      [lkFkRtX64Mat.fn.f177] [lkFkRtX64_h177] =
    .ok (lkFkRtX64_c177, [(lkFkRtX64Mat.fn.f177.name, lkFkRtX64_b177)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext177 [] 0
    lkFkRtX64Mat.fn.f177 lkFkRtX64Mat.flat.f177 rfl
    lkFkRtX64_h177 lkFkRtX64_c177 lkFkRtX64_b177 (by t_kernel_rfl)

theorem lkFkRtX64_cm193 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext193 [] 0
      [lkFkRtX64Mat.fn.f193] [lkFkRtX64_h193] =
    .ok (lkFkRtX64_c193, [(lkFkRtX64Mat.fn.f193.name, lkFkRtX64_b193)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext193 [] 0
    lkFkRtX64Mat.fn.f193 lkFkRtX64Mat.flat.f193 rfl
    lkFkRtX64_h193 lkFkRtX64_c193 lkFkRtX64_b193 (by t_kernel_rfl)

theorem lkFkRtX64_cm209 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext209 [] 0
      [lkFkRtX64Mat.fn.f209] [lkFkRtX64_h209] =
    .ok (lkFkRtX64_c209, [(lkFkRtX64Mat.fn.f209.name, lkFkRtX64_b209)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext209 [] 0
    lkFkRtX64Mat.fn.f209 lkFkRtX64Mat.flat.f209 rfl
    lkFkRtX64_h209 lkFkRtX64_c209 lkFkRtX64_b209 (by t_kernel_rfl)

theorem lkFkRtX64_cm225 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext225 [] 0
      [lkFkRtX64Mat.fn.f225] [lkFkRtX64_h225] =
    .ok (lkFkRtX64_c225, [(lkFkRtX64Mat.fn.f225.name, lkFkRtX64_b225)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext225 [] 0
    lkFkRtX64Mat.fn.f225 lkFkRtX64Mat.flat.f225 rfl
    lkFkRtX64_h225 lkFkRtX64_c225 lkFkRtX64_b225 (by t_kernel_rfl)

theorem lkFkRtX64_cm241 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext241 [] 0
      [lkFkRtX64Mat.fn.f241] [lkFkRtX64_h241] =
    .ok (lkFkRtX64_c241, [(lkFkRtX64Mat.fn.f241.name, lkFkRtX64_b241)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext241 [] 0
    lkFkRtX64Mat.fn.f241 lkFkRtX64Mat.flat.f241 rfl
    lkFkRtX64_h241 lkFkRtX64_c241 lkFkRtX64_b241 (by t_kernel_rfl)

theorem lkFkRtX64_cm257 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext257 [] 0
      [lkFkRtX64Mat.fn.f257] [lkFkRtX64_h257] =
    .ok (lkFkRtX64_c257, [(lkFkRtX64Mat.fn.f257.name, lkFkRtX64_b257)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext257 [] 0
    lkFkRtX64Mat.fn.f257 lkFkRtX64Mat.flat.f257 rfl
    lkFkRtX64_h257 lkFkRtX64_c257 lkFkRtX64_b257 (by t_kernel_rfl)

theorem lkFkRtX64_cm273 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext273 [] 0
      [lkFkRtX64Mat.fn.f273] [lkFkRtX64_h273] =
    .ok (lkFkRtX64_c273, [(lkFkRtX64Mat.fn.f273.name, lkFkRtX64_b273)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext273 [] 0
    lkFkRtX64Mat.fn.f273 lkFkRtX64Mat.flat.f273 rfl
    lkFkRtX64_h273 lkFkRtX64_c273 lkFkRtX64_b273 (by t_kernel_rfl)

theorem lkFkRtX64_cm289 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext289 [] 0
      [lkFkRtX64Mat.fn.f289] [lkFkRtX64_h289] =
    .ok (lkFkRtX64_c289, [(lkFkRtX64Mat.fn.f289.name, lkFkRtX64_b289)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext289 [] 0
    lkFkRtX64Mat.fn.f289 lkFkRtX64Mat.flat.f289 rfl
    lkFkRtX64_h289 lkFkRtX64_c289 lkFkRtX64_b289 (by t_kernel_rfl)

theorem lkFkRtX64_cm305 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext305 [] 0
      [lkFkRtX64Mat.fn.f305] [lkFkRtX64_h305] =
    .ok (lkFkRtX64_c305, [(lkFkRtX64Mat.fn.f305.name, lkFkRtX64_b305)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext305 [] 0
    lkFkRtX64Mat.fn.f305 lkFkRtX64Mat.flat.f305 rfl
    lkFkRtX64_h305 lkFkRtX64_c305 lkFkRtX64_b305 (by t_kernel_rfl)

theorem lkFkRtX64_cm321 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext321 [] 0
      [lkFkRtX64Mat.fn.f321] [lkFkRtX64_h321] =
    .ok (lkFkRtX64_c321, [(lkFkRtX64Mat.fn.f321.name, lkFkRtX64_b321)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext321 [] 0
    lkFkRtX64Mat.fn.f321 lkFkRtX64Mat.flat.f321 rfl
    lkFkRtX64_h321 lkFkRtX64_c321 lkFkRtX64_b321 (by t_kernel_rfl)

theorem lkFkRtX64_cm337 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext337 [] 0
      [lkFkRtX64Mat.fn.f337] [lkFkRtX64_h337] =
    .ok (lkFkRtX64_c337, [(lkFkRtX64Mat.fn.f337.name, lkFkRtX64_b337)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext337 [] 0
    lkFkRtX64Mat.fn.f337 lkFkRtX64Mat.flat.f337 rfl
    lkFkRtX64_h337 lkFkRtX64_c337 lkFkRtX64_b337 (by t_kernel_rfl)

theorem lkFkRtX64_cm353 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext353 [] 0
      [lkFkRtX64Mat.fn.f353] [lkFkRtX64_h353] =
    .ok (lkFkRtX64_c353, [(lkFkRtX64Mat.fn.f353.name, lkFkRtX64_b353)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext353 [] 0
    lkFkRtX64Mat.fn.f353 lkFkRtX64Mat.flat.f353 rfl
    lkFkRtX64_h353 lkFkRtX64_c353 lkFkRtX64_b353 (by t_kernel_rfl)

theorem lkFkRtX64_cm369 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext369 [] 0
      [lkFkRtX64Mat.fn.f369] [lkFkRtX64_h369] =
    .ok (lkFkRtX64_c369, [(lkFkRtX64Mat.fn.f369.name, lkFkRtX64_b369)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext369 [] 0
    lkFkRtX64Mat.fn.f369 lkFkRtX64Mat.flat.f369 rfl
    lkFkRtX64_h369 lkFkRtX64_c369 lkFkRtX64_b369 (by t_kernel_rfl)

theorem lkFkRtX64_cm385 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext385 [] 0
      [lkFkRtX64Mat.fn.f385] [lkFkRtX64_h385] =
    .ok (lkFkRtX64_c385, [(lkFkRtX64Mat.fn.f385.name, lkFkRtX64_b385)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext385 [] 0
    lkFkRtX64Mat.fn.f385 lkFkRtX64Mat.flat.f385 rfl
    lkFkRtX64_h385 lkFkRtX64_c385 lkFkRtX64_b385 (by t_kernel_rfl)

theorem lkFkRtX64_cm401 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext401 [] 0
      [lkFkRtX64Mat.fn.f401] [lkFkRtX64_h401] =
    .ok (lkFkRtX64_c401, [(lkFkRtX64Mat.fn.f401.name, lkFkRtX64_b401)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext401 [] 0
    lkFkRtX64Mat.fn.f401 lkFkRtX64Mat.flat.f401 rfl
    lkFkRtX64_h401 lkFkRtX64_c401 lkFkRtX64_b401 (by t_kernel_rfl)

theorem lkFkRtX64_cm417 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext417 [] 0
      [lkFkRtX64Mat.fn.f417] [lkFkRtX64_h417] =
    .ok (lkFkRtX64_c417, [(lkFkRtX64Mat.fn.f417.name, lkFkRtX64_b417)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext417 [] 0
    lkFkRtX64Mat.fn.f417 lkFkRtX64Mat.flat.f417 rfl
    lkFkRtX64_h417 lkFkRtX64_c417 lkFkRtX64_b417 (by t_kernel_rfl)

theorem lkFkRtX64_cm433 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext433 [] 0
      [lkFkRtX64Mat.fn.f433] [lkFkRtX64_h433] =
    .ok (lkFkRtX64_c433, [(lkFkRtX64Mat.fn.f433.name, lkFkRtX64_b433)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext433 [] 0
    lkFkRtX64Mat.fn.f433 lkFkRtX64Mat.flat.f433 rfl
    lkFkRtX64_h433 lkFkRtX64_c433 lkFkRtX64_b433 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS1
