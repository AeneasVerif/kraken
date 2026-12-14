/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `14/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS14

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm14 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext14 [] 0
      [lkFkRtX64Mat.fn.f14] [lkFkRtX64_h14] =
    .ok (lkFkRtX64_c14, [(lkFkRtX64Mat.fn.f14.name, lkFkRtX64_b14)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext14 [] 0
    lkFkRtX64Mat.fn.f14 lkFkRtX64Mat.flat.f14 rfl
    lkFkRtX64_h14 lkFkRtX64_c14 lkFkRtX64_b14 (by t_kernel_rfl)

theorem lkFkRtX64_cm30 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext30 [] 0
      [lkFkRtX64Mat.fn.f30] [lkFkRtX64_h30] =
    .ok (lkFkRtX64_c30, [(lkFkRtX64Mat.fn.f30.name, lkFkRtX64_b30)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext30 [] 0
    lkFkRtX64Mat.fn.f30 lkFkRtX64Mat.flat.f30 rfl
    lkFkRtX64_h30 lkFkRtX64_c30 lkFkRtX64_b30 (by t_kernel_rfl)

theorem lkFkRtX64_cm46 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext46 [] 0
      [lkFkRtX64Mat.fn.f46] [lkFkRtX64_h46] =
    .ok (lkFkRtX64_c46, [(lkFkRtX64Mat.fn.f46.name, lkFkRtX64_b46)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext46 [] 0
    lkFkRtX64Mat.fn.f46 lkFkRtX64Mat.flat.f46 rfl
    lkFkRtX64_h46 lkFkRtX64_c46 lkFkRtX64_b46 (by t_kernel_rfl)

theorem lkFkRtX64_cm62 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext62 [] 0
      [lkFkRtX64Mat.fn.f62] [lkFkRtX64_h62] =
    .ok (lkFkRtX64_c62, [(lkFkRtX64Mat.fn.f62.name, lkFkRtX64_b62)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext62 [] 0
    lkFkRtX64Mat.fn.f62 lkFkRtX64Mat.flat.f62 rfl
    lkFkRtX64_h62 lkFkRtX64_c62 lkFkRtX64_b62 (by t_kernel_rfl)

theorem lkFkRtX64_cm78 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext78 [] 0
      [lkFkRtX64Mat.fn.f78] [lkFkRtX64_h78] =
    .ok (lkFkRtX64_c78, [(lkFkRtX64Mat.fn.f78.name, lkFkRtX64_b78)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext78 [] 0
    lkFkRtX64Mat.fn.f78 lkFkRtX64Mat.flat.f78 rfl
    lkFkRtX64_h78 lkFkRtX64_c78 lkFkRtX64_b78 (by t_kernel_rfl)

theorem lkFkRtX64_cm94 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext94 [] 0
      [lkFkRtX64Mat.fn.f94] [lkFkRtX64_h94] =
    .ok (lkFkRtX64_c94, [(lkFkRtX64Mat.fn.f94.name, lkFkRtX64_b94)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext94 [] 0
    lkFkRtX64Mat.fn.f94 lkFkRtX64Mat.flat.f94 rfl
    lkFkRtX64_h94 lkFkRtX64_c94 lkFkRtX64_b94 (by t_kernel_rfl)

theorem lkFkRtX64_cm110 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext110 [] 0
      [lkFkRtX64Mat.fn.f110] [lkFkRtX64_h110] =
    .ok (lkFkRtX64_c110, [(lkFkRtX64Mat.fn.f110.name, lkFkRtX64_b110)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext110 [] 0
    lkFkRtX64Mat.fn.f110 lkFkRtX64Mat.flat.f110 rfl
    lkFkRtX64_h110 lkFkRtX64_c110 lkFkRtX64_b110 (by t_kernel_rfl)

theorem lkFkRtX64_cm126 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext126 [] 0
      [lkFkRtX64Mat.fn.f126] [lkFkRtX64_h126] =
    .ok (lkFkRtX64_c126, [(lkFkRtX64Mat.fn.f126.name, lkFkRtX64_b126)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext126 [] 0
    lkFkRtX64Mat.fn.f126 lkFkRtX64Mat.flat.f126 rfl
    lkFkRtX64_h126 lkFkRtX64_c126 lkFkRtX64_b126 (by t_kernel_rfl)

theorem lkFkRtX64_cm142 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext142 [] 0
      [lkFkRtX64Mat.fn.f142] [lkFkRtX64_h142] =
    .ok (lkFkRtX64_c142, [(lkFkRtX64Mat.fn.f142.name, lkFkRtX64_b142)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext142 [] 0
    lkFkRtX64Mat.fn.f142 lkFkRtX64Mat.flat.f142 rfl
    lkFkRtX64_h142 lkFkRtX64_c142 lkFkRtX64_b142 (by t_kernel_rfl)

theorem lkFkRtX64_cm158 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext158 [] 0
      [lkFkRtX64Mat.fn.f158] [lkFkRtX64_h158] =
    .ok (lkFkRtX64_c158, [(lkFkRtX64Mat.fn.f158.name, lkFkRtX64_b158)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext158 [] 0
    lkFkRtX64Mat.fn.f158 lkFkRtX64Mat.flat.f158 rfl
    lkFkRtX64_h158 lkFkRtX64_c158 lkFkRtX64_b158 (by t_kernel_rfl)

theorem lkFkRtX64_cm174 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext174 [] 0
      [lkFkRtX64Mat.fn.f174] [lkFkRtX64_h174] =
    .ok (lkFkRtX64_c174, [(lkFkRtX64Mat.fn.f174.name, lkFkRtX64_b174)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext174 [] 0
    lkFkRtX64Mat.fn.f174 lkFkRtX64Mat.flat.f174 rfl
    lkFkRtX64_h174 lkFkRtX64_c174 lkFkRtX64_b174 (by t_kernel_rfl)

theorem lkFkRtX64_cm190 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext190 [] 0
      [lkFkRtX64Mat.fn.f190] [lkFkRtX64_h190] =
    .ok (lkFkRtX64_c190, [(lkFkRtX64Mat.fn.f190.name, lkFkRtX64_b190)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext190 [] 0
    lkFkRtX64Mat.fn.f190 lkFkRtX64Mat.flat.f190 rfl
    lkFkRtX64_h190 lkFkRtX64_c190 lkFkRtX64_b190 (by t_kernel_rfl)

theorem lkFkRtX64_cm206 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext206 [] 0
      [lkFkRtX64Mat.fn.f206] [lkFkRtX64_h206] =
    .ok (lkFkRtX64_c206, [(lkFkRtX64Mat.fn.f206.name, lkFkRtX64_b206)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext206 [] 0
    lkFkRtX64Mat.fn.f206 lkFkRtX64Mat.flat.f206 rfl
    lkFkRtX64_h206 lkFkRtX64_c206 lkFkRtX64_b206 (by t_kernel_rfl)

theorem lkFkRtX64_cm222 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext222 [] 0
      [lkFkRtX64Mat.fn.f222] [lkFkRtX64_h222] =
    .ok (lkFkRtX64_c222, [(lkFkRtX64Mat.fn.f222.name, lkFkRtX64_b222)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext222 [] 0
    lkFkRtX64Mat.fn.f222 lkFkRtX64Mat.flat.f222 rfl
    lkFkRtX64_h222 lkFkRtX64_c222 lkFkRtX64_b222 (by t_kernel_rfl)

theorem lkFkRtX64_cm238 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext238 [] 0
      [lkFkRtX64Mat.fn.f238] [lkFkRtX64_h238] =
    .ok (lkFkRtX64_c238, [(lkFkRtX64Mat.fn.f238.name, lkFkRtX64_b238)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext238 [] 0
    lkFkRtX64Mat.fn.f238 lkFkRtX64Mat.flat.f238 rfl
    lkFkRtX64_h238 lkFkRtX64_c238 lkFkRtX64_b238 (by t_kernel_rfl)

theorem lkFkRtX64_cm254 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext254 [] 0
      [lkFkRtX64Mat.fn.f254] [lkFkRtX64_h254] =
    .ok (lkFkRtX64_c254, [(lkFkRtX64Mat.fn.f254.name, lkFkRtX64_b254)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext254 [] 0
    lkFkRtX64Mat.fn.f254 lkFkRtX64Mat.flat.f254 rfl
    lkFkRtX64_h254 lkFkRtX64_c254 lkFkRtX64_b254 (by t_kernel_rfl)

theorem lkFkRtX64_cm270 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext270 [] 0
      [lkFkRtX64Mat.fn.f270] [lkFkRtX64_h270] =
    .ok (lkFkRtX64_c270, [(lkFkRtX64Mat.fn.f270.name, lkFkRtX64_b270)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext270 [] 0
    lkFkRtX64Mat.fn.f270 lkFkRtX64Mat.flat.f270 rfl
    lkFkRtX64_h270 lkFkRtX64_c270 lkFkRtX64_b270 (by t_kernel_rfl)

theorem lkFkRtX64_cm286 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext286 [] 0
      [lkFkRtX64Mat.fn.f286] [lkFkRtX64_h286] =
    .ok (lkFkRtX64_c286, [(lkFkRtX64Mat.fn.f286.name, lkFkRtX64_b286)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext286 [] 0
    lkFkRtX64Mat.fn.f286 lkFkRtX64Mat.flat.f286 rfl
    lkFkRtX64_h286 lkFkRtX64_c286 lkFkRtX64_b286 (by t_kernel_rfl)

theorem lkFkRtX64_cm302 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext302 [] 0
      [lkFkRtX64Mat.fn.f302] [lkFkRtX64_h302] =
    .ok (lkFkRtX64_c302, [(lkFkRtX64Mat.fn.f302.name, lkFkRtX64_b302)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext302 [] 0
    lkFkRtX64Mat.fn.f302 lkFkRtX64Mat.flat.f302 rfl
    lkFkRtX64_h302 lkFkRtX64_c302 lkFkRtX64_b302 (by t_kernel_rfl)

theorem lkFkRtX64_cm318 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext318 [] 0
      [lkFkRtX64Mat.fn.f318] [lkFkRtX64_h318] =
    .ok (lkFkRtX64_c318, [(lkFkRtX64Mat.fn.f318.name, lkFkRtX64_b318)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext318 [] 0
    lkFkRtX64Mat.fn.f318 lkFkRtX64Mat.flat.f318 rfl
    lkFkRtX64_h318 lkFkRtX64_c318 lkFkRtX64_b318 (by t_kernel_rfl)

theorem lkFkRtX64_cm334 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext334 [] 0
      [lkFkRtX64Mat.fn.f334] [lkFkRtX64_h334] =
    .ok (lkFkRtX64_c334, [(lkFkRtX64Mat.fn.f334.name, lkFkRtX64_b334)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext334 [] 0
    lkFkRtX64Mat.fn.f334 lkFkRtX64Mat.flat.f334 rfl
    lkFkRtX64_h334 lkFkRtX64_c334 lkFkRtX64_b334 (by t_kernel_rfl)

theorem lkFkRtX64_cm350 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext350 [] 0
      [lkFkRtX64Mat.fn.f350] [lkFkRtX64_h350] =
    .ok (lkFkRtX64_c350, [(lkFkRtX64Mat.fn.f350.name, lkFkRtX64_b350)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext350 [] 0
    lkFkRtX64Mat.fn.f350 lkFkRtX64Mat.flat.f350 rfl
    lkFkRtX64_h350 lkFkRtX64_c350 lkFkRtX64_b350 (by t_kernel_rfl)

theorem lkFkRtX64_cm366 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext366 [] 0
      [lkFkRtX64Mat.fn.f366] [lkFkRtX64_h366] =
    .ok (lkFkRtX64_c366, [(lkFkRtX64Mat.fn.f366.name, lkFkRtX64_b366)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext366 [] 0
    lkFkRtX64Mat.fn.f366 lkFkRtX64Mat.flat.f366 rfl
    lkFkRtX64_h366 lkFkRtX64_c366 lkFkRtX64_b366 (by t_kernel_rfl)

theorem lkFkRtX64_cm382 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext382 [] 0
      [lkFkRtX64Mat.fn.f382] [lkFkRtX64_h382] =
    .ok (lkFkRtX64_c382, [(lkFkRtX64Mat.fn.f382.name, lkFkRtX64_b382)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext382 [] 0
    lkFkRtX64Mat.fn.f382 lkFkRtX64Mat.flat.f382 rfl
    lkFkRtX64_h382 lkFkRtX64_c382 lkFkRtX64_b382 (by t_kernel_rfl)

theorem lkFkRtX64_cm398 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext398 [] 0
      [lkFkRtX64Mat.fn.f398] [lkFkRtX64_h398] =
    .ok (lkFkRtX64_c398, [(lkFkRtX64Mat.fn.f398.name, lkFkRtX64_b398)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext398 [] 0
    lkFkRtX64Mat.fn.f398 lkFkRtX64Mat.flat.f398 rfl
    lkFkRtX64_h398 lkFkRtX64_c398 lkFkRtX64_b398 (by t_kernel_rfl)

theorem lkFkRtX64_cm414 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext414 [] 0
      [lkFkRtX64Mat.fn.f414] [lkFkRtX64_h414] =
    .ok (lkFkRtX64_c414, [(lkFkRtX64Mat.fn.f414.name, lkFkRtX64_b414)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext414 [] 0
    lkFkRtX64Mat.fn.f414 lkFkRtX64Mat.flat.f414 rfl
    lkFkRtX64_h414 lkFkRtX64_c414 lkFkRtX64_b414 (by t_kernel_rfl)

theorem lkFkRtX64_cm430 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext430 [] 0
      [lkFkRtX64Mat.fn.f430] [lkFkRtX64_h430] =
    .ok (lkFkRtX64_c430, [(lkFkRtX64Mat.fn.f430.name, lkFkRtX64_b430)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext430 [] 0
    lkFkRtX64Mat.fn.f430 lkFkRtX64Mat.flat.f430 rfl
    lkFkRtX64_h430 lkFkRtX64_c430 lkFkRtX64_b430 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS14
