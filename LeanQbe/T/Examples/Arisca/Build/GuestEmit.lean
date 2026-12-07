/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Opt
public import LeanQbe.T.Examples.Arisca.Build.GuestWm

/-! # Computable Topological `Fn` List for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestEmit

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.Arisca.Build.GuestWm

/-- Topological permutation indices over `GuestWm.guestWm.funcs` matching `GuestFlat`. -/
@[expose] def guestPermIdxs : List Nat := [0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298,
  303, 1, 3, 2, 289, 292, 4, 6, 5, 7, 8, 13, 23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66,
  63, 64, 61, 28, 44, 45, 43, 38, 27, 21, 35, 36, 46, 60, 50, 59, 58, 49, 37, 34, 33, 52, 55,
  57, 54, 56, 53, 51, 48, 32, 25, 26, 47, 42, 31, 41, 30, 40, 39, 29, 24, 20, 18, 16, 67, 68,
  69, 70, 71, 75, 79, 73, 74, 72, 76, 78, 77, 80, 81, 83, 92, 95, 102, 101, 85, 100, 104, 94,
  91, 93, 103, 86, 84, 82, 87, 90, 89, 88, 97, 96, 98, 99, 105, 108, 107, 106, 109, 110, 111,
  113, 114, 112, 115, 116, 118, 119, 117, 120, 121, 122, 124, 123, 125, 126, 129, 128, 127, 130,
  149, 148, 150, 134, 156, 159, 158, 155, 153, 154, 152, 151, 136, 135, 133, 132, 131, 137, 138,
  139, 140, 142, 141, 143, 160, 144, 145, 146, 147, 157, 297, 168, 167, 194, 218, 189, 219, 228,
  263, 251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244, 248, 246, 243, 239, 240,
  236, 242, 238, 237, 235, 233, 230, 232, 229, 223, 221, 227, 259, 256, 255, 254, 226, 258, 257,
  198, 203, 253, 225, 222, 217, 213, 276, 275, 274, 272, 273, 271, 270, 266, 262, 269, 267, 268,
  265, 261, 173, 190, 175, 197, 196, 188, 195, 182, 220, 215, 214, 208, 204, 212, 211, 210, 209,
  207, 205, 206, 202, 201, 193, 192, 200, 199, 191, 187, 174, 264, 260, 176, 304, 166, 165, 178,
  171, 181, 184, 185, 183, 180, 179, 172, 164, 177, 169, 170, 163, 162, 161, 216, 280, 281, 279,
  278, 283, 287, 288, 285, 284, 282, 286, 296, 305, 307, 308, 309, 306]

/-- Computable `310`-function list matching `GuestFlat.guestTopoFns` verbatim. -/
@[expose] def fns : List Fn :=
  guestPermIdxs.filterMap fun wi =>
    guestWm.funcs[wi]?.map fun wf => Fn.renorm (lowerFn guestWm wf)

/-- Exported/internal symbol list matching `fns`. -/
@[expose] def globals : List String := fns.map (·.name)

end LeanQbe.T.Examples.Arisca.Build.GuestEmit
