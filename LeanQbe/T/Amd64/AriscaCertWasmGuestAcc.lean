/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

/-! # Cumulative Group Tables for Amd64 Wasm Guest Linking -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestAcc

open LeanQbe.T LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] def ext0 : List (SigEntry × Nat) := []
@[expose] def sigs0 : List SigEntry := []

@[expose] def dExt0 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs0 [800, 880, 480, 136, 352, 1184, 1024, 464, 832, 608, 480, 360, 184,
    88, 384, 944, 864, 416, 448, 88, 256, 688, 448, 416, 336, 320, 224, 40, 320, 256, 224, 112, 0,
    88, 56, 0]
@[expose] def ext1 : List (SigEntry × Nat) := dExt0 ++ ext0
@[expose] def dSigs0 : List SigEntry :=
  mkGuestDSigs guestGroupSigs0 [1, 1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs1 : List SigEntry := dSigs0 ++ sigs0
@[expose] def names0 : List Sym := guestNames0

@[expose] def dExt1 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs1 [104, 784, 640, 480, 1808, 1600, 1072, 864, 560, 624, 592, 528, 368,
    704, 56, 496, 416, 1216, 816, 496, 576, 880, 592, 72, 216, 464, 1680, 1552, 608, 216, 152, 0,
    1328, 560, 72, 1056]
@[expose] def ext2 : List (SigEntry × Nat) := dExt1 ++ ext1
@[expose] def dSigs1 : List SigEntry :=
  mkGuestDSigs guestGroupSigs1 [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] []
@[expose] def sigs2 : List SigEntry := dSigs1 ++ sigs1
@[expose] def names1 : List Sym := guestNames1

@[expose] def dExt2 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs2 [688, 592, 464, 336, 368, 432, 352, 448, 88, 328, 232, 56, 368, 24,
    912, 1216, 512, 560, 1024, 832, 448, 368, 200, 528, 448, 464, 56, 336, 2192, 2016, 1968, 944,
    768, 416, 480, 432]
@[expose] def ext3 : List (SigEntry × Nat) := dExt2 ++ ext2
@[expose] def dSigs2 : List SigEntry :=
  mkGuestDSigs guestGroupSigs2 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 2, 1, 2, 1, 1, 1, 1, 1] []
@[expose] def sigs3 : List SigEntry := dSigs2 ++ sigs2
@[expose] def names2 : List Sym := guestNames2

@[expose] def dExt3 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs3 [512, 720, 624, 480, 496, 400, 624, 416, 232, 1056, 1472, 944, 512,
    352, 1296, 432, 1440, 1088, 352, 704, 1088, 216, 960, 512, 352, 544, 40, 40, 608, 512, 480,
    400, 400, 1088, 1088, 864]
@[expose] def ext4 : List (SigEntry × Nat) := dExt3 ++ ext3
@[expose] def dSigs3 : List SigEntry :=
  mkGuestDSigs guestGroupSigs3 [1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs4 : List SigEntry := dSigs3 ++ sigs3
@[expose] def names3 : List Sym := guestNames3

@[expose] def dExt4 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs4 [136, 216, 168, 248, 184, 24, 720, 2336, 592, 528, 688, 416, 544,
    576, 352, 2128, 1952, 1856, 480, 1776, 200, 1552, 568, 1456, 1360, 448, 1264, 1296, 944, 688,
    576, 88, 56, 616, 168, 424]
@[expose] def ext5 : List (SigEntry × Nat) := dExt4 ++ ext4
@[expose] def dSigs4 : List SigEntry :=
  mkGuestDSigs guestGroupSigs4 [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1] []
@[expose] def sigs5 : List SigEntry := dSigs4 ++ sigs4
@[expose] def names4 : List Sym := guestNames4

@[expose] def dExt5 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs5 [3216, 784, 576, 3280, 3232, 3072, 496, 384, 2992, 2880, 976, 704,
    496, 56, 2720, 2640, 2192, 2096, 1888, 168, 2208, 2080, 1360, 416, 1984, 280, 24, 216, 592,
    1744, 608, 512, 448, 2464, 216, 168]
@[expose] def ext6 : List (SigEntry × Nat) := dExt5 ++ ext5
@[expose] def dSigs5 : List SigEntry :=
  mkGuestDSigs guestGroupSigs5 [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs6 : List SigEntry := dSigs5 ++ sigs5
@[expose] def names5 : List Sym := guestNames5

@[expose] def dExt6 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs6 [4416, 4320, 1328, 512, 480, 1184, 976, 816, 512, 120, 4064, 3840,
    736, 1184, 352, 168, 136, 912, 688, 800, 328, 24, 184, 1232, 880, 352, 704, 432, 4768, 4656,
    40, 4448, 4368, 3872, 3984, 3888, 1584, 3696, 72, 3488, 800, 736, 528, 672, 592, 528, 3328,
    672]
@[expose] def ext7 : List (SigEntry × Nat) := dExt6 ++ ext6
@[expose] def dSigs6 : List SigEntry :=
  mkGuestDSigs guestGroupSigs6 [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs7 : List SigEntry := dSigs6 ++ sigs6
@[expose] def names6 : List Sym := guestNames6

@[expose] def dExt7 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs7 [6352, 104, 416, 416, 32, 40, 368, 6192, 6080, 5728, 352, 336, 24,
    496, 400, 328, 56, 3504, 5600, 5520, 1264, 1168, 896, 640, 2064, 1872, 1712, 632, 216, 456,
    184, 1440, 688, 480, 4896, 5344, 48, 5120, 5008, 4928, 4816, 4592, 848, 528, 592, 336]
@[expose] def ext8 : List (SigEntry × Nat) := dExt7 ++ ext7
@[expose] def dSigs7 : List SigEntry :=
  mkGuestDSigs guestGroupSigs7 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 4, 2, 1] []
@[expose] def sigs8 : List SigEntry := dSigs7 ++ sigs7
@[expose] def names7 : List Sym := guestNames7

end LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
