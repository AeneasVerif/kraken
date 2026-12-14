/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `5/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS5

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm5 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext5 [] 0
      [lkFkRtX64Mat.fn.f5] [lkFkRtX64_h5] =
    .ok (lkFkRtX64_c5, [(lkFkRtX64Mat.fn.f5.name, lkFkRtX64_b5)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext5 [] 0
    lkFkRtX64Mat.fn.f5 lkFkRtX64Mat.flat.f5 rfl
    lkFkRtX64_h5 lkFkRtX64_c5 lkFkRtX64_b5 (by t_kernel_rfl)

theorem lkFkRtX64_cm21 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext21 [] 0
      [lkFkRtX64Mat.fn.f21] [lkFkRtX64_h21] =
    .ok (lkFkRtX64_c21, [(lkFkRtX64Mat.fn.f21.name, lkFkRtX64_b21)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext21 [] 0
    lkFkRtX64Mat.fn.f21 lkFkRtX64Mat.flat.f21 rfl
    lkFkRtX64_h21 lkFkRtX64_c21 lkFkRtX64_b21 (by t_kernel_rfl)

theorem lkFkRtX64_cm37 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext37 [] 0
      [lkFkRtX64Mat.fn.f37] [lkFkRtX64_h37] =
    .ok (lkFkRtX64_c37, [(lkFkRtX64Mat.fn.f37.name, lkFkRtX64_b37)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext37 [] 0
    lkFkRtX64Mat.fn.f37 lkFkRtX64Mat.flat.f37 rfl
    lkFkRtX64_h37 lkFkRtX64_c37 lkFkRtX64_b37 (by t_kernel_rfl)

theorem lkFkRtX64_cm53 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext53 [] 0
      [lkFkRtX64Mat.fn.f53] [lkFkRtX64_h53] =
    .ok (lkFkRtX64_c53, [(lkFkRtX64Mat.fn.f53.name, lkFkRtX64_b53)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext53 [] 0
    lkFkRtX64Mat.fn.f53 lkFkRtX64Mat.flat.f53 rfl
    lkFkRtX64_h53 lkFkRtX64_c53 lkFkRtX64_b53 (by t_kernel_rfl)

theorem lkFkRtX64_cm69 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext69 [] 0
      [lkFkRtX64Mat.fn.f69] [lkFkRtX64_h69] =
    .ok (lkFkRtX64_c69, [(lkFkRtX64Mat.fn.f69.name, lkFkRtX64_b69)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext69 [] 0
    lkFkRtX64Mat.fn.f69 lkFkRtX64Mat.flat.f69 rfl
    lkFkRtX64_h69 lkFkRtX64_c69 lkFkRtX64_b69 (by t_kernel_rfl)

theorem lkFkRtX64_cm85 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext85 [] 0
      [lkFkRtX64Mat.fn.f85] [lkFkRtX64_h85] =
    .ok (lkFkRtX64_c85, [(lkFkRtX64Mat.fn.f85.name, lkFkRtX64_b85)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext85 [] 0
    lkFkRtX64Mat.fn.f85 lkFkRtX64Mat.flat.f85 rfl
    lkFkRtX64_h85 lkFkRtX64_c85 lkFkRtX64_b85 (by t_kernel_rfl)

theorem lkFkRtX64_cm101 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext101 [] 0
      [lkFkRtX64Mat.fn.f101] [lkFkRtX64_h101] =
    .ok (lkFkRtX64_c101, [(lkFkRtX64Mat.fn.f101.name, lkFkRtX64_b101)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext101 [] 0
    lkFkRtX64Mat.fn.f101 lkFkRtX64Mat.flat.f101 rfl
    lkFkRtX64_h101 lkFkRtX64_c101 lkFkRtX64_b101 (by t_kernel_rfl)

theorem lkFkRtX64_cm117 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext117 [] 0
      [lkFkRtX64Mat.fn.f117] [lkFkRtX64_h117] =
    .ok (lkFkRtX64_c117, [(lkFkRtX64Mat.fn.f117.name, lkFkRtX64_b117)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext117 [] 0
    lkFkRtX64Mat.fn.f117 lkFkRtX64Mat.flat.f117 rfl
    lkFkRtX64_h117 lkFkRtX64_c117 lkFkRtX64_b117 (by t_kernel_rfl)

theorem lkFkRtX64_cm133 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext133 [] 0
      [lkFkRtX64Mat.fn.f133] [lkFkRtX64_h133] =
    .ok (lkFkRtX64_c133, [(lkFkRtX64Mat.fn.f133.name, lkFkRtX64_b133)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext133 [] 0
    lkFkRtX64Mat.fn.f133 lkFkRtX64Mat.flat.f133 rfl
    lkFkRtX64_h133 lkFkRtX64_c133 lkFkRtX64_b133 (by t_kernel_rfl)

theorem lkFkRtX64_cm149 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext149 [] 0
      [lkFkRtX64Mat.fn.f149] [lkFkRtX64_h149] =
    .ok (lkFkRtX64_c149, [(lkFkRtX64Mat.fn.f149.name, lkFkRtX64_b149)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext149 [] 0
    lkFkRtX64Mat.fn.f149 lkFkRtX64Mat.flat.f149 rfl
    lkFkRtX64_h149 lkFkRtX64_c149 lkFkRtX64_b149 (by t_kernel_rfl)

theorem lkFkRtX64_cm165 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext165 [] 0
      [lkFkRtX64Mat.fn.f165] [lkFkRtX64_h165] =
    .ok (lkFkRtX64_c165, [(lkFkRtX64Mat.fn.f165.name, lkFkRtX64_b165)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext165 [] 0
    lkFkRtX64Mat.fn.f165 lkFkRtX64Mat.flat.f165 rfl
    lkFkRtX64_h165 lkFkRtX64_c165 lkFkRtX64_b165 (by t_kernel_rfl)

theorem lkFkRtX64_cm181 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext181 [] 0
      [lkFkRtX64Mat.fn.f181] [lkFkRtX64_h181] =
    .ok (lkFkRtX64_c181, [(lkFkRtX64Mat.fn.f181.name, lkFkRtX64_b181)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext181 [] 0
    lkFkRtX64Mat.fn.f181 lkFkRtX64Mat.flat.f181 rfl
    lkFkRtX64_h181 lkFkRtX64_c181 lkFkRtX64_b181 (by t_kernel_rfl)

theorem lkFkRtX64_cm197 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext197 [] 0
      [lkFkRtX64Mat.fn.f197] [lkFkRtX64_h197] =
    .ok (lkFkRtX64_c197, [(lkFkRtX64Mat.fn.f197.name, lkFkRtX64_b197)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext197 [] 0
    lkFkRtX64Mat.fn.f197 lkFkRtX64Mat.flat.f197 rfl
    lkFkRtX64_h197 lkFkRtX64_c197 lkFkRtX64_b197 (by t_kernel_rfl)

theorem lkFkRtX64_cm213 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext213 [] 0
      [lkFkRtX64Mat.fn.f213] [lkFkRtX64_h213] =
    .ok (lkFkRtX64_c213, [(lkFkRtX64Mat.fn.f213.name, lkFkRtX64_b213)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext213 [] 0
    lkFkRtX64Mat.fn.f213 lkFkRtX64Mat.flat.f213 rfl
    lkFkRtX64_h213 lkFkRtX64_c213 lkFkRtX64_b213 (by t_kernel_rfl)

theorem lkFkRtX64_cm229 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext229 [] 0
      [lkFkRtX64Mat.fn.f229] [lkFkRtX64_h229] =
    .ok (lkFkRtX64_c229, [(lkFkRtX64Mat.fn.f229.name, lkFkRtX64_b229)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext229 [] 0
    lkFkRtX64Mat.fn.f229 lkFkRtX64Mat.flat.f229 rfl
    lkFkRtX64_h229 lkFkRtX64_c229 lkFkRtX64_b229 (by t_kernel_rfl)

theorem lkFkRtX64_cm245 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext245 [] 0
      [lkFkRtX64Mat.fn.f245] [lkFkRtX64_h245] =
    .ok (lkFkRtX64_c245, [(lkFkRtX64Mat.fn.f245.name, lkFkRtX64_b245)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext245 [] 0
    lkFkRtX64Mat.fn.f245 lkFkRtX64Mat.flat.f245 rfl
    lkFkRtX64_h245 lkFkRtX64_c245 lkFkRtX64_b245 (by t_kernel_rfl)

theorem lkFkRtX64_cm261 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext261 [] 0
      [lkFkRtX64Mat.fn.f261] [lkFkRtX64_h261] =
    .ok (lkFkRtX64_c261, [(lkFkRtX64Mat.fn.f261.name, lkFkRtX64_b261)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext261 [] 0
    lkFkRtX64Mat.fn.f261 lkFkRtX64Mat.flat.f261 rfl
    lkFkRtX64_h261 lkFkRtX64_c261 lkFkRtX64_b261 (by t_kernel_rfl)

theorem lkFkRtX64_cm277 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext277 [] 0
      [lkFkRtX64Mat.fn.f277] [lkFkRtX64_h277] =
    .ok (lkFkRtX64_c277, [(lkFkRtX64Mat.fn.f277.name, lkFkRtX64_b277)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext277 [] 0
    lkFkRtX64Mat.fn.f277 lkFkRtX64Mat.flat.f277 rfl
    lkFkRtX64_h277 lkFkRtX64_c277 lkFkRtX64_b277 (by t_kernel_rfl)

theorem lkFkRtX64_cm293 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext293 [] 0
      [lkFkRtX64Mat.fn.f293] [lkFkRtX64_h293] =
    .ok (lkFkRtX64_c293, [(lkFkRtX64Mat.fn.f293.name, lkFkRtX64_b293)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext293 [] 0
    lkFkRtX64Mat.fn.f293 lkFkRtX64Mat.flat.f293 rfl
    lkFkRtX64_h293 lkFkRtX64_c293 lkFkRtX64_b293 (by t_kernel_rfl)

theorem lkFkRtX64_cm309 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext309 [] 0
      [lkFkRtX64Mat.fn.f309] [lkFkRtX64_h309] =
    .ok (lkFkRtX64_c309, [(lkFkRtX64Mat.fn.f309.name, lkFkRtX64_b309)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext309 [] 0
    lkFkRtX64Mat.fn.f309 lkFkRtX64Mat.flat.f309 rfl
    lkFkRtX64_h309 lkFkRtX64_c309 lkFkRtX64_b309 (by t_kernel_rfl)

theorem lkFkRtX64_cm325 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext325 [] 0
      [lkFkRtX64Mat.fn.f325] [lkFkRtX64_h325] =
    .ok (lkFkRtX64_c325, [(lkFkRtX64Mat.fn.f325.name, lkFkRtX64_b325)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext325 [] 0
    lkFkRtX64Mat.fn.f325 lkFkRtX64Mat.flat.f325 rfl
    lkFkRtX64_h325 lkFkRtX64_c325 lkFkRtX64_b325 (by t_kernel_rfl)

theorem lkFkRtX64_cm341 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext341 [] 0
      [lkFkRtX64Mat.fn.f341] [lkFkRtX64_h341] =
    .ok (lkFkRtX64_c341, [(lkFkRtX64Mat.fn.f341.name, lkFkRtX64_b341)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext341 [] 0
    lkFkRtX64Mat.fn.f341 lkFkRtX64Mat.flat.f341 rfl
    lkFkRtX64_h341 lkFkRtX64_c341 lkFkRtX64_b341 (by t_kernel_rfl)

theorem lkFkRtX64_cm357 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext357 [] 0
      [lkFkRtX64Mat.fn.f357] [lkFkRtX64_h357] =
    .ok (lkFkRtX64_c357, [(lkFkRtX64Mat.fn.f357.name, lkFkRtX64_b357)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext357 [] 0
    lkFkRtX64Mat.fn.f357 lkFkRtX64Mat.flat.f357 rfl
    lkFkRtX64_h357 lkFkRtX64_c357 lkFkRtX64_b357 (by t_kernel_rfl)

theorem lkFkRtX64_cm373 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext373 [] 0
      [lkFkRtX64Mat.fn.f373] [lkFkRtX64_h373] =
    .ok (lkFkRtX64_c373, [(lkFkRtX64Mat.fn.f373.name, lkFkRtX64_b373)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext373 [] 0
    lkFkRtX64Mat.fn.f373 lkFkRtX64Mat.flat.f373 rfl
    lkFkRtX64_h373 lkFkRtX64_c373 lkFkRtX64_b373 (by t_kernel_rfl)

theorem lkFkRtX64_cm389 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext389 [] 0
      [lkFkRtX64Mat.fn.f389] [lkFkRtX64_h389] =
    .ok (lkFkRtX64_c389, [(lkFkRtX64Mat.fn.f389.name, lkFkRtX64_b389)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext389 [] 0
    lkFkRtX64Mat.fn.f389 lkFkRtX64Mat.flat.f389 rfl
    lkFkRtX64_h389 lkFkRtX64_c389 lkFkRtX64_b389 (by t_kernel_rfl)

theorem lkFkRtX64_cm405 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext405 [] 0
      [lkFkRtX64Mat.fn.f405] [lkFkRtX64_h405] =
    .ok (lkFkRtX64_c405, [(lkFkRtX64Mat.fn.f405.name, lkFkRtX64_b405)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext405 [] 0
    lkFkRtX64Mat.fn.f405 lkFkRtX64Mat.flat.f405 rfl
    lkFkRtX64_h405 lkFkRtX64_c405 lkFkRtX64_b405 (by t_kernel_rfl)

theorem lkFkRtX64_cm421 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext421 [] 0
      [lkFkRtX64Mat.fn.f421] [lkFkRtX64_h421] =
    .ok (lkFkRtX64_c421, [(lkFkRtX64Mat.fn.f421.name, lkFkRtX64_b421)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext421 [] 0
    lkFkRtX64Mat.fn.f421 lkFkRtX64Mat.flat.f421 rfl
    lkFkRtX64_h421 lkFkRtX64_c421 lkFkRtX64_b421 (by t_kernel_rfl)

theorem lkFkRtX64_cm437 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext437 [] 0
      [lkFkRtX64Mat.fn.f437] [lkFkRtX64_h437] =
    .ok (lkFkRtX64_c437, [(lkFkRtX64Mat.fn.f437.name, lkFkRtX64_b437)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext437 [] 0
    lkFkRtX64Mat.fn.f437 lkFkRtX64Mat.flat.f437 rfl
    lkFkRtX64_h437 lkFkRtX64_c437 lkFkRtX64_b437 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS5
