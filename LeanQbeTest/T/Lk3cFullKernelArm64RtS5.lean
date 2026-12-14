/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `5/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm5 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext5 [] 0
      [lkFkRtArm64Mat.fn.f5] [lkFkRtArm64_h5] =
    .ok (lkFkRtArm64_c5, [(lkFkRtArm64Mat.fn.f5.name, lkFkRtArm64_b5)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext5 [] 0
    lkFkRtArm64Mat.fn.f5 lkFkRtArm64Mat.flat.f5 rfl
    lkFkRtArm64_h5 lkFkRtArm64_c5 lkFkRtArm64_b5 (by t_kernel_rfl)

theorem lkFkRtArm64_cm21 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext21 [] 0
      [lkFkRtArm64Mat.fn.f21] [lkFkRtArm64_h21] =
    .ok (lkFkRtArm64_c21, [(lkFkRtArm64Mat.fn.f21.name, lkFkRtArm64_b21)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext21 [] 0
    lkFkRtArm64Mat.fn.f21 lkFkRtArm64Mat.flat.f21 rfl
    lkFkRtArm64_h21 lkFkRtArm64_c21 lkFkRtArm64_b21 (by t_kernel_rfl)

theorem lkFkRtArm64_cm37 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext37 [] 0
      [lkFkRtArm64Mat.fn.f37] [lkFkRtArm64_h37] =
    .ok (lkFkRtArm64_c37, [(lkFkRtArm64Mat.fn.f37.name, lkFkRtArm64_b37)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext37 [] 0
    lkFkRtArm64Mat.fn.f37 lkFkRtArm64Mat.flat.f37 rfl
    lkFkRtArm64_h37 lkFkRtArm64_c37 lkFkRtArm64_b37 (by t_kernel_rfl)

theorem lkFkRtArm64_cm53 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext53 [] 0
      [lkFkRtArm64Mat.fn.f53] [lkFkRtArm64_h53] =
    .ok (lkFkRtArm64_c53, [(lkFkRtArm64Mat.fn.f53.name, lkFkRtArm64_b53)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext53 [] 0
    lkFkRtArm64Mat.fn.f53 lkFkRtArm64Mat.flat.f53 rfl
    lkFkRtArm64_h53 lkFkRtArm64_c53 lkFkRtArm64_b53 (by t_kernel_rfl)

theorem lkFkRtArm64_cm69 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext69 [] 0
      [lkFkRtArm64Mat.fn.f69] [lkFkRtArm64_h69] =
    .ok (lkFkRtArm64_c69, [(lkFkRtArm64Mat.fn.f69.name, lkFkRtArm64_b69)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext69 [] 0
    lkFkRtArm64Mat.fn.f69 lkFkRtArm64Mat.flat.f69 rfl
    lkFkRtArm64_h69 lkFkRtArm64_c69 lkFkRtArm64_b69 (by t_kernel_rfl)

theorem lkFkRtArm64_cm85 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext85 [] 0
      [lkFkRtArm64Mat.fn.f85] [lkFkRtArm64_h85] =
    .ok (lkFkRtArm64_c85, [(lkFkRtArm64Mat.fn.f85.name, lkFkRtArm64_b85)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext85 [] 0
    lkFkRtArm64Mat.fn.f85 lkFkRtArm64Mat.flat.f85 rfl
    lkFkRtArm64_h85 lkFkRtArm64_c85 lkFkRtArm64_b85 (by t_kernel_rfl)

theorem lkFkRtArm64_cm101 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext101 [] 0
      [lkFkRtArm64Mat.fn.f101] [lkFkRtArm64_h101] =
    .ok (lkFkRtArm64_c101, [(lkFkRtArm64Mat.fn.f101.name, lkFkRtArm64_b101)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext101 [] 0
    lkFkRtArm64Mat.fn.f101 lkFkRtArm64Mat.flat.f101 rfl
    lkFkRtArm64_h101 lkFkRtArm64_c101 lkFkRtArm64_b101 (by t_kernel_rfl)

theorem lkFkRtArm64_cm117 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext117 [] 0
      [lkFkRtArm64Mat.fn.f117] [lkFkRtArm64_h117] =
    .ok (lkFkRtArm64_c117, [(lkFkRtArm64Mat.fn.f117.name, lkFkRtArm64_b117)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext117 [] 0
    lkFkRtArm64Mat.fn.f117 lkFkRtArm64Mat.flat.f117 rfl
    lkFkRtArm64_h117 lkFkRtArm64_c117 lkFkRtArm64_b117 (by t_kernel_rfl)

theorem lkFkRtArm64_cm133 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext133 [] 0
      [lkFkRtArm64Mat.fn.f133] [lkFkRtArm64_h133] =
    .ok (lkFkRtArm64_c133, [(lkFkRtArm64Mat.fn.f133.name, lkFkRtArm64_b133)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext133 [] 0
    lkFkRtArm64Mat.fn.f133 lkFkRtArm64Mat.flat.f133 rfl
    lkFkRtArm64_h133 lkFkRtArm64_c133 lkFkRtArm64_b133 (by t_kernel_rfl)

theorem lkFkRtArm64_cm149 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext149 [] 0
      [lkFkRtArm64Mat.fn.f149] [lkFkRtArm64_h149] =
    .ok (lkFkRtArm64_c149, [(lkFkRtArm64Mat.fn.f149.name, lkFkRtArm64_b149)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext149 [] 0
    lkFkRtArm64Mat.fn.f149 lkFkRtArm64Mat.flat.f149 rfl
    lkFkRtArm64_h149 lkFkRtArm64_c149 lkFkRtArm64_b149 (by t_kernel_rfl)

theorem lkFkRtArm64_cm165 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext165 [] 0
      [lkFkRtArm64Mat.fn.f165] [lkFkRtArm64_h165] =
    .ok (lkFkRtArm64_c165, [(lkFkRtArm64Mat.fn.f165.name, lkFkRtArm64_b165)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext165 [] 0
    lkFkRtArm64Mat.fn.f165 lkFkRtArm64Mat.flat.f165 rfl
    lkFkRtArm64_h165 lkFkRtArm64_c165 lkFkRtArm64_b165 (by t_kernel_rfl)

theorem lkFkRtArm64_cm181 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext181 [] 0
      [lkFkRtArm64Mat.fn.f181] [lkFkRtArm64_h181] =
    .ok (lkFkRtArm64_c181, [(lkFkRtArm64Mat.fn.f181.name, lkFkRtArm64_b181)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext181 [] 0
    lkFkRtArm64Mat.fn.f181 lkFkRtArm64Mat.flat.f181 rfl
    lkFkRtArm64_h181 lkFkRtArm64_c181 lkFkRtArm64_b181 (by t_kernel_rfl)

theorem lkFkRtArm64_cm197 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext197 [] 0
      [lkFkRtArm64Mat.fn.f197] [lkFkRtArm64_h197] =
    .ok (lkFkRtArm64_c197, [(lkFkRtArm64Mat.fn.f197.name, lkFkRtArm64_b197)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext197 [] 0
    lkFkRtArm64Mat.fn.f197 lkFkRtArm64Mat.flat.f197 rfl
    lkFkRtArm64_h197 lkFkRtArm64_c197 lkFkRtArm64_b197 (by t_kernel_rfl)

theorem lkFkRtArm64_cm213 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext213 [] 0
      [lkFkRtArm64Mat.fn.f213] [lkFkRtArm64_h213] =
    .ok (lkFkRtArm64_c213, [(lkFkRtArm64Mat.fn.f213.name, lkFkRtArm64_b213)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext213 [] 0
    lkFkRtArm64Mat.fn.f213 lkFkRtArm64Mat.flat.f213 rfl
    lkFkRtArm64_h213 lkFkRtArm64_c213 lkFkRtArm64_b213 (by t_kernel_rfl)

theorem lkFkRtArm64_cm229 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext229 [] 0
      [lkFkRtArm64Mat.fn.f229] [lkFkRtArm64_h229] =
    .ok (lkFkRtArm64_c229, [(lkFkRtArm64Mat.fn.f229.name, lkFkRtArm64_b229)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext229 [] 0
    lkFkRtArm64Mat.fn.f229 lkFkRtArm64Mat.flat.f229 rfl
    lkFkRtArm64_h229 lkFkRtArm64_c229 lkFkRtArm64_b229 (by t_kernel_rfl)

theorem lkFkRtArm64_cm245 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext245 [] 0
      [lkFkRtArm64Mat.fn.f245] [lkFkRtArm64_h245] =
    .ok (lkFkRtArm64_c245, [(lkFkRtArm64Mat.fn.f245.name, lkFkRtArm64_b245)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext245 [] 0
    lkFkRtArm64Mat.fn.f245 lkFkRtArm64Mat.flat.f245 rfl
    lkFkRtArm64_h245 lkFkRtArm64_c245 lkFkRtArm64_b245 (by t_kernel_rfl)

theorem lkFkRtArm64_cm261 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext261 [] 0
      [lkFkRtArm64Mat.fn.f261] [lkFkRtArm64_h261] =
    .ok (lkFkRtArm64_c261, [(lkFkRtArm64Mat.fn.f261.name, lkFkRtArm64_b261)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext261 [] 0
    lkFkRtArm64Mat.fn.f261 lkFkRtArm64Mat.flat.f261 rfl
    lkFkRtArm64_h261 lkFkRtArm64_c261 lkFkRtArm64_b261 (by t_kernel_rfl)

theorem lkFkRtArm64_cm277 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext277 [] 0
      [lkFkRtArm64Mat.fn.f277] [lkFkRtArm64_h277] =
    .ok (lkFkRtArm64_c277, [(lkFkRtArm64Mat.fn.f277.name, lkFkRtArm64_b277)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext277 [] 0
    lkFkRtArm64Mat.fn.f277 lkFkRtArm64Mat.flat.f277 rfl
    lkFkRtArm64_h277 lkFkRtArm64_c277 lkFkRtArm64_b277 (by t_kernel_rfl)

theorem lkFkRtArm64_cm293 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext293 [] 0
      [lkFkRtArm64Mat.fn.f293] [lkFkRtArm64_h293] =
    .ok (lkFkRtArm64_c293, [(lkFkRtArm64Mat.fn.f293.name, lkFkRtArm64_b293)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext293 [] 0
    lkFkRtArm64Mat.fn.f293 lkFkRtArm64Mat.flat.f293 rfl
    lkFkRtArm64_h293 lkFkRtArm64_c293 lkFkRtArm64_b293 (by t_kernel_rfl)

theorem lkFkRtArm64_cm309 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext309 [] 0
      [lkFkRtArm64Mat.fn.f309] [lkFkRtArm64_h309] =
    .ok (lkFkRtArm64_c309, [(lkFkRtArm64Mat.fn.f309.name, lkFkRtArm64_b309)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext309 [] 0
    lkFkRtArm64Mat.fn.f309 lkFkRtArm64Mat.flat.f309 rfl
    lkFkRtArm64_h309 lkFkRtArm64_c309 lkFkRtArm64_b309 (by t_kernel_rfl)

theorem lkFkRtArm64_cm325 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext325 [] 0
      [lkFkRtArm64Mat.fn.f325] [lkFkRtArm64_h325] =
    .ok (lkFkRtArm64_c325, [(lkFkRtArm64Mat.fn.f325.name, lkFkRtArm64_b325)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext325 [] 0
    lkFkRtArm64Mat.fn.f325 lkFkRtArm64Mat.flat.f325 rfl
    lkFkRtArm64_h325 lkFkRtArm64_c325 lkFkRtArm64_b325 (by t_kernel_rfl)

theorem lkFkRtArm64_cm341 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext341 [] 0
      [lkFkRtArm64Mat.fn.f341] [lkFkRtArm64_h341] =
    .ok (lkFkRtArm64_c341, [(lkFkRtArm64Mat.fn.f341.name, lkFkRtArm64_b341)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext341 [] 0
    lkFkRtArm64Mat.fn.f341 lkFkRtArm64Mat.flat.f341 rfl
    lkFkRtArm64_h341 lkFkRtArm64_c341 lkFkRtArm64_b341 (by t_kernel_rfl)

theorem lkFkRtArm64_cm357 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext357 [] 0
      [lkFkRtArm64Mat.fn.f357] [lkFkRtArm64_h357] =
    .ok (lkFkRtArm64_c357, [(lkFkRtArm64Mat.fn.f357.name, lkFkRtArm64_b357)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext357 [] 0
    lkFkRtArm64Mat.fn.f357 lkFkRtArm64Mat.flat.f357 rfl
    lkFkRtArm64_h357 lkFkRtArm64_c357 lkFkRtArm64_b357 (by t_kernel_rfl)

theorem lkFkRtArm64_cm373 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext373 [] 0
      [lkFkRtArm64Mat.fn.f373] [lkFkRtArm64_h373] =
    .ok (lkFkRtArm64_c373, [(lkFkRtArm64Mat.fn.f373.name, lkFkRtArm64_b373)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext373 [] 0
    lkFkRtArm64Mat.fn.f373 lkFkRtArm64Mat.flat.f373 rfl
    lkFkRtArm64_h373 lkFkRtArm64_c373 lkFkRtArm64_b373 (by t_kernel_rfl)

theorem lkFkRtArm64_cm389 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext389 [] 0
      [lkFkRtArm64Mat.fn.f389] [lkFkRtArm64_h389] =
    .ok (lkFkRtArm64_c389, [(lkFkRtArm64Mat.fn.f389.name, lkFkRtArm64_b389)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext389 [] 0
    lkFkRtArm64Mat.fn.f389 lkFkRtArm64Mat.flat.f389 rfl
    lkFkRtArm64_h389 lkFkRtArm64_c389 lkFkRtArm64_b389 (by t_kernel_rfl)

theorem lkFkRtArm64_cm405 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext405 [] 0
      [lkFkRtArm64Mat.fn.f405] [lkFkRtArm64_h405] =
    .ok (lkFkRtArm64_c405, [(lkFkRtArm64Mat.fn.f405.name, lkFkRtArm64_b405)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext405 [] 0
    lkFkRtArm64Mat.fn.f405 lkFkRtArm64Mat.flat.f405 rfl
    lkFkRtArm64_h405 lkFkRtArm64_c405 lkFkRtArm64_b405 (by t_kernel_rfl)

theorem lkFkRtArm64_cm421 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext421 [] 0
      [lkFkRtArm64Mat.fn.f421] [lkFkRtArm64_h421] =
    .ok (lkFkRtArm64_c421, [(lkFkRtArm64Mat.fn.f421.name, lkFkRtArm64_b421)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext421 [] 0
    lkFkRtArm64Mat.fn.f421 lkFkRtArm64Mat.flat.f421 rfl
    lkFkRtArm64_h421 lkFkRtArm64_c421 lkFkRtArm64_b421 (by t_kernel_rfl)

theorem lkFkRtArm64_cm437 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext437 [] 0
      [lkFkRtArm64Mat.fn.f437] [lkFkRtArm64_h437] =
    .ok (lkFkRtArm64_c437, [(lkFkRtArm64Mat.fn.f437.name, lkFkRtArm64_b437)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext437 [] 0
    lkFkRtArm64Mat.fn.f437 lkFkRtArm64Mat.flat.f437 rfl
    lkFkRtArm64_h437 lkFkRtArm64_c437 lkFkRtArm64_b437 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS5
