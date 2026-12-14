/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `14/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS14

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm14 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext14 [] 0
      [lkFkRtArm64Mat.fn.f14] [lkFkRtArm64_h14] =
    .ok (lkFkRtArm64_c14, [(lkFkRtArm64Mat.fn.f14.name, lkFkRtArm64_b14)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext14 [] 0
    lkFkRtArm64Mat.fn.f14 lkFkRtArm64Mat.flat.f14 rfl
    lkFkRtArm64_h14 lkFkRtArm64_c14 lkFkRtArm64_b14 (by t_kernel_rfl)

theorem lkFkRtArm64_cm30 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext30 [] 0
      [lkFkRtArm64Mat.fn.f30] [lkFkRtArm64_h30] =
    .ok (lkFkRtArm64_c30, [(lkFkRtArm64Mat.fn.f30.name, lkFkRtArm64_b30)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext30 [] 0
    lkFkRtArm64Mat.fn.f30 lkFkRtArm64Mat.flat.f30 rfl
    lkFkRtArm64_h30 lkFkRtArm64_c30 lkFkRtArm64_b30 (by t_kernel_rfl)

theorem lkFkRtArm64_cm46 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext46 [] 0
      [lkFkRtArm64Mat.fn.f46] [lkFkRtArm64_h46] =
    .ok (lkFkRtArm64_c46, [(lkFkRtArm64Mat.fn.f46.name, lkFkRtArm64_b46)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext46 [] 0
    lkFkRtArm64Mat.fn.f46 lkFkRtArm64Mat.flat.f46 rfl
    lkFkRtArm64_h46 lkFkRtArm64_c46 lkFkRtArm64_b46 (by t_kernel_rfl)

theorem lkFkRtArm64_cm62 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext62 [] 0
      [lkFkRtArm64Mat.fn.f62] [lkFkRtArm64_h62] =
    .ok (lkFkRtArm64_c62, [(lkFkRtArm64Mat.fn.f62.name, lkFkRtArm64_b62)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext62 [] 0
    lkFkRtArm64Mat.fn.f62 lkFkRtArm64Mat.flat.f62 rfl
    lkFkRtArm64_h62 lkFkRtArm64_c62 lkFkRtArm64_b62 (by t_kernel_rfl)

theorem lkFkRtArm64_cm78 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext78 [] 0
      [lkFkRtArm64Mat.fn.f78] [lkFkRtArm64_h78] =
    .ok (lkFkRtArm64_c78, [(lkFkRtArm64Mat.fn.f78.name, lkFkRtArm64_b78)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext78 [] 0
    lkFkRtArm64Mat.fn.f78 lkFkRtArm64Mat.flat.f78 rfl
    lkFkRtArm64_h78 lkFkRtArm64_c78 lkFkRtArm64_b78 (by t_kernel_rfl)

theorem lkFkRtArm64_cm94 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext94 [] 0
      [lkFkRtArm64Mat.fn.f94] [lkFkRtArm64_h94] =
    .ok (lkFkRtArm64_c94, [(lkFkRtArm64Mat.fn.f94.name, lkFkRtArm64_b94)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext94 [] 0
    lkFkRtArm64Mat.fn.f94 lkFkRtArm64Mat.flat.f94 rfl
    lkFkRtArm64_h94 lkFkRtArm64_c94 lkFkRtArm64_b94 (by t_kernel_rfl)

theorem lkFkRtArm64_cm110 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext110 [] 0
      [lkFkRtArm64Mat.fn.f110] [lkFkRtArm64_h110] =
    .ok (lkFkRtArm64_c110, [(lkFkRtArm64Mat.fn.f110.name, lkFkRtArm64_b110)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext110 [] 0
    lkFkRtArm64Mat.fn.f110 lkFkRtArm64Mat.flat.f110 rfl
    lkFkRtArm64_h110 lkFkRtArm64_c110 lkFkRtArm64_b110 (by t_kernel_rfl)

theorem lkFkRtArm64_cm126 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext126 [] 0
      [lkFkRtArm64Mat.fn.f126] [lkFkRtArm64_h126] =
    .ok (lkFkRtArm64_c126, [(lkFkRtArm64Mat.fn.f126.name, lkFkRtArm64_b126)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext126 [] 0
    lkFkRtArm64Mat.fn.f126 lkFkRtArm64Mat.flat.f126 rfl
    lkFkRtArm64_h126 lkFkRtArm64_c126 lkFkRtArm64_b126 (by t_kernel_rfl)

theorem lkFkRtArm64_cm142 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext142 [] 0
      [lkFkRtArm64Mat.fn.f142] [lkFkRtArm64_h142] =
    .ok (lkFkRtArm64_c142, [(lkFkRtArm64Mat.fn.f142.name, lkFkRtArm64_b142)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext142 [] 0
    lkFkRtArm64Mat.fn.f142 lkFkRtArm64Mat.flat.f142 rfl
    lkFkRtArm64_h142 lkFkRtArm64_c142 lkFkRtArm64_b142 (by t_kernel_rfl)

theorem lkFkRtArm64_cm158 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext158 [] 0
      [lkFkRtArm64Mat.fn.f158] [lkFkRtArm64_h158] =
    .ok (lkFkRtArm64_c158, [(lkFkRtArm64Mat.fn.f158.name, lkFkRtArm64_b158)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext158 [] 0
    lkFkRtArm64Mat.fn.f158 lkFkRtArm64Mat.flat.f158 rfl
    lkFkRtArm64_h158 lkFkRtArm64_c158 lkFkRtArm64_b158 (by t_kernel_rfl)

theorem lkFkRtArm64_cm174 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext174 [] 0
      [lkFkRtArm64Mat.fn.f174] [lkFkRtArm64_h174] =
    .ok (lkFkRtArm64_c174, [(lkFkRtArm64Mat.fn.f174.name, lkFkRtArm64_b174)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext174 [] 0
    lkFkRtArm64Mat.fn.f174 lkFkRtArm64Mat.flat.f174 rfl
    lkFkRtArm64_h174 lkFkRtArm64_c174 lkFkRtArm64_b174 (by t_kernel_rfl)

theorem lkFkRtArm64_cm190 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext190 [] 0
      [lkFkRtArm64Mat.fn.f190] [lkFkRtArm64_h190] =
    .ok (lkFkRtArm64_c190, [(lkFkRtArm64Mat.fn.f190.name, lkFkRtArm64_b190)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext190 [] 0
    lkFkRtArm64Mat.fn.f190 lkFkRtArm64Mat.flat.f190 rfl
    lkFkRtArm64_h190 lkFkRtArm64_c190 lkFkRtArm64_b190 (by t_kernel_rfl)

theorem lkFkRtArm64_cm206 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext206 [] 0
      [lkFkRtArm64Mat.fn.f206] [lkFkRtArm64_h206] =
    .ok (lkFkRtArm64_c206, [(lkFkRtArm64Mat.fn.f206.name, lkFkRtArm64_b206)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext206 [] 0
    lkFkRtArm64Mat.fn.f206 lkFkRtArm64Mat.flat.f206 rfl
    lkFkRtArm64_h206 lkFkRtArm64_c206 lkFkRtArm64_b206 (by t_kernel_rfl)

theorem lkFkRtArm64_cm222 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext222 [] 0
      [lkFkRtArm64Mat.fn.f222] [lkFkRtArm64_h222] =
    .ok (lkFkRtArm64_c222, [(lkFkRtArm64Mat.fn.f222.name, lkFkRtArm64_b222)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext222 [] 0
    lkFkRtArm64Mat.fn.f222 lkFkRtArm64Mat.flat.f222 rfl
    lkFkRtArm64_h222 lkFkRtArm64_c222 lkFkRtArm64_b222 (by t_kernel_rfl)

theorem lkFkRtArm64_cm238 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext238 [] 0
      [lkFkRtArm64Mat.fn.f238] [lkFkRtArm64_h238] =
    .ok (lkFkRtArm64_c238, [(lkFkRtArm64Mat.fn.f238.name, lkFkRtArm64_b238)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext238 [] 0
    lkFkRtArm64Mat.fn.f238 lkFkRtArm64Mat.flat.f238 rfl
    lkFkRtArm64_h238 lkFkRtArm64_c238 lkFkRtArm64_b238 (by t_kernel_rfl)

theorem lkFkRtArm64_cm254 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext254 [] 0
      [lkFkRtArm64Mat.fn.f254] [lkFkRtArm64_h254] =
    .ok (lkFkRtArm64_c254, [(lkFkRtArm64Mat.fn.f254.name, lkFkRtArm64_b254)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext254 [] 0
    lkFkRtArm64Mat.fn.f254 lkFkRtArm64Mat.flat.f254 rfl
    lkFkRtArm64_h254 lkFkRtArm64_c254 lkFkRtArm64_b254 (by t_kernel_rfl)

theorem lkFkRtArm64_cm270 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext270 [] 0
      [lkFkRtArm64Mat.fn.f270] [lkFkRtArm64_h270] =
    .ok (lkFkRtArm64_c270, [(lkFkRtArm64Mat.fn.f270.name, lkFkRtArm64_b270)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext270 [] 0
    lkFkRtArm64Mat.fn.f270 lkFkRtArm64Mat.flat.f270 rfl
    lkFkRtArm64_h270 lkFkRtArm64_c270 lkFkRtArm64_b270 (by t_kernel_rfl)

theorem lkFkRtArm64_cm286 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext286 [] 0
      [lkFkRtArm64Mat.fn.f286] [lkFkRtArm64_h286] =
    .ok (lkFkRtArm64_c286, [(lkFkRtArm64Mat.fn.f286.name, lkFkRtArm64_b286)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext286 [] 0
    lkFkRtArm64Mat.fn.f286 lkFkRtArm64Mat.flat.f286 rfl
    lkFkRtArm64_h286 lkFkRtArm64_c286 lkFkRtArm64_b286 (by t_kernel_rfl)

theorem lkFkRtArm64_cm302 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext302 [] 0
      [lkFkRtArm64Mat.fn.f302] [lkFkRtArm64_h302] =
    .ok (lkFkRtArm64_c302, [(lkFkRtArm64Mat.fn.f302.name, lkFkRtArm64_b302)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext302 [] 0
    lkFkRtArm64Mat.fn.f302 lkFkRtArm64Mat.flat.f302 rfl
    lkFkRtArm64_h302 lkFkRtArm64_c302 lkFkRtArm64_b302 (by t_kernel_rfl)

theorem lkFkRtArm64_cm318 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext318 [] 0
      [lkFkRtArm64Mat.fn.f318] [lkFkRtArm64_h318] =
    .ok (lkFkRtArm64_c318, [(lkFkRtArm64Mat.fn.f318.name, lkFkRtArm64_b318)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext318 [] 0
    lkFkRtArm64Mat.fn.f318 lkFkRtArm64Mat.flat.f318 rfl
    lkFkRtArm64_h318 lkFkRtArm64_c318 lkFkRtArm64_b318 (by t_kernel_rfl)

theorem lkFkRtArm64_cm334 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext334 [] 0
      [lkFkRtArm64Mat.fn.f334] [lkFkRtArm64_h334] =
    .ok (lkFkRtArm64_c334, [(lkFkRtArm64Mat.fn.f334.name, lkFkRtArm64_b334)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext334 [] 0
    lkFkRtArm64Mat.fn.f334 lkFkRtArm64Mat.flat.f334 rfl
    lkFkRtArm64_h334 lkFkRtArm64_c334 lkFkRtArm64_b334 (by t_kernel_rfl)

theorem lkFkRtArm64_cm350 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext350 [] 0
      [lkFkRtArm64Mat.fn.f350] [lkFkRtArm64_h350] =
    .ok (lkFkRtArm64_c350, [(lkFkRtArm64Mat.fn.f350.name, lkFkRtArm64_b350)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext350 [] 0
    lkFkRtArm64Mat.fn.f350 lkFkRtArm64Mat.flat.f350 rfl
    lkFkRtArm64_h350 lkFkRtArm64_c350 lkFkRtArm64_b350 (by t_kernel_rfl)

theorem lkFkRtArm64_cm366 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext366 [] 0
      [lkFkRtArm64Mat.fn.f366] [lkFkRtArm64_h366] =
    .ok (lkFkRtArm64_c366, [(lkFkRtArm64Mat.fn.f366.name, lkFkRtArm64_b366)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext366 [] 0
    lkFkRtArm64Mat.fn.f366 lkFkRtArm64Mat.flat.f366 rfl
    lkFkRtArm64_h366 lkFkRtArm64_c366 lkFkRtArm64_b366 (by t_kernel_rfl)

theorem lkFkRtArm64_cm382 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext382 [] 0
      [lkFkRtArm64Mat.fn.f382] [lkFkRtArm64_h382] =
    .ok (lkFkRtArm64_c382, [(lkFkRtArm64Mat.fn.f382.name, lkFkRtArm64_b382)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext382 [] 0
    lkFkRtArm64Mat.fn.f382 lkFkRtArm64Mat.flat.f382 rfl
    lkFkRtArm64_h382 lkFkRtArm64_c382 lkFkRtArm64_b382 (by t_kernel_rfl)

theorem lkFkRtArm64_cm398 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext398 [] 0
      [lkFkRtArm64Mat.fn.f398] [lkFkRtArm64_h398] =
    .ok (lkFkRtArm64_c398, [(lkFkRtArm64Mat.fn.f398.name, lkFkRtArm64_b398)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext398 [] 0
    lkFkRtArm64Mat.fn.f398 lkFkRtArm64Mat.flat.f398 rfl
    lkFkRtArm64_h398 lkFkRtArm64_c398 lkFkRtArm64_b398 (by t_kernel_rfl)

theorem lkFkRtArm64_cm414 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext414 [] 0
      [lkFkRtArm64Mat.fn.f414] [lkFkRtArm64_h414] =
    .ok (lkFkRtArm64_c414, [(lkFkRtArm64Mat.fn.f414.name, lkFkRtArm64_b414)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext414 [] 0
    lkFkRtArm64Mat.fn.f414 lkFkRtArm64Mat.flat.f414 rfl
    lkFkRtArm64_h414 lkFkRtArm64_c414 lkFkRtArm64_b414 (by t_kernel_rfl)

theorem lkFkRtArm64_cm430 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext430 [] 0
      [lkFkRtArm64Mat.fn.f430] [lkFkRtArm64_h430] =
    .ok (lkFkRtArm64_c430, [(lkFkRtArm64Mat.fn.f430.name, lkFkRtArm64_b430)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext430 [] 0
    lkFkRtArm64Mat.fn.f430 lkFkRtArm64Mat.flat.f430 rfl
    lkFkRtArm64_h430 lkFkRtArm64_c430 lkFkRtArm64_b430 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS14
