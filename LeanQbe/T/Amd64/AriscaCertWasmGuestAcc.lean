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
  mkGuestDExt guestGroupSigs0 [720, 784, 416, 136, 320, 1152, 992, 432, 800, 576, 448, 360, 184,
    88, 352, 864, 784, 384, 416, 88, 224, 608, 400, 384, 304, 288, 176, 40, 288, 224, 192, 80, 0,
    88, 56, 0]
@[expose] def ext1 : List (SigEntry × Nat) := dExt0 ++ ext0
@[expose] def dSigs0 : List SigEntry :=
  mkGuestDSigs guestGroupSigs0 [1, 2, 1, 1, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs1 : List SigEntry := dSigs0 ++ sigs0
@[expose] def names0 : List Sym := guestNames0

@[expose] def dExt1 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs1 [120, 720, 592, 448, 1760, 1552, 1088, 864, 544, 592, 560, 496, 336,
    704, 56, 480, 384, 1184, 784, 432, 544, 848, 560, 56, 216, 432, 1664, 1536, 576, 216, 168, 0,
    1232, 512, 72, 960]
@[expose] def ext2 : List (SigEntry × Nat) := dExt1 ++ ext1
@[expose] def dSigs1 : List SigEntry :=
  mkGuestDSigs guestGroupSigs1 [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] []
@[expose] def sigs2 : List SigEntry := dSigs1 ++ sigs1
@[expose] def names1 : List Sym := guestNames1

@[expose] def dExt2 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs2 [624, 528, 400, 304, 320, 400, 320, 440, 104, 328, 232, 56, 336, 24,
    928, 1216, 480, 528, 1024, 848, 416, 336, 216, 496, 416, 416, 56, 304, 2128, 1952, 1920, 896,
    736, 400, 448, 400]
@[expose] def ext3 : List (SigEntry × Nat) := dExt2 ++ ext2
@[expose] def dSigs2 : List SigEntry :=
  mkGuestDSigs guestGroupSigs2 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 2, 1, 2, 1, 1, 1, 1, 1] []
@[expose] def sigs3 : List SigEntry := dSigs2 ++ sigs2
@[expose] def names2 : List Sym := guestNames2

@[expose] def dExt3 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs3 [480, 688, 592, 448, 464, 352, 592, 384, 232, 1104, 1408, 912, 480,
    320, 1232, 384, 1392, 1056, 320, 656, 1056, 216, 928, 480, 320, 496, 40, 40, 528, 464, 448,
    368, 368, 1072, 1072, 800]
@[expose] def ext4 : List (SigEntry × Nat) := dExt3 ++ ext3
@[expose] def dSigs3 : List SigEntry :=
  mkGuestDSigs guestGroupSigs3 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs4 : List SigEntry := dSigs3 ++ sigs3
@[expose] def names3 : List Sym := guestNames3

@[expose] def dExt4 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs4 [136, 200, 152, 232, 168, 24, 688, 2368, 560, 496, 640, 384, 512,
    544, 320, 2160, 1984, 1888, 432, 1808, 200, 1584, 552, 1488, 1376, 416, 1232, 1312, 912, 656,
    576, 104, 56, 616, 184, 424]
@[expose] def ext5 : List (SigEntry × Nat) := dExt4 ++ ext4
@[expose] def dSigs4 : List SigEntry :=
  mkGuestDSigs guestGroupSigs4 [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1] []
@[expose] def sigs5 : List SigEntry := dSigs4 ++ sigs4
@[expose] def names4 : List Sym := guestNames4

@[expose] def dExt5 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs5 [3152, 736, 528, 3200, 3168, 3008, 384, 320, 2928, 2816, 960, 672,
    464, 56, 2656, 2576, 2160, 2064, 1840, 168, 2160, 2048, 1360, 384, 1952, 264, 24, 200, 544,
    1696, 560, 464, 416, 2480, 216, 168]
@[expose] def ext6 : List (SigEntry × Nat) := dExt5 ++ ext5
@[expose] def dSigs5 : List SigEntry :=
  mkGuestDSigs guestGroupSigs5 [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs6 : List SigEntry := dSigs5 ++ sigs5
@[expose] def names5 : List Sym := guestNames5

@[expose] def dExt6 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs6 [4352, 4256, 1312, 480, 432, 1168, 944, 784, 480, 120, 4000, 3776,
    720, 1248, 320, 168, 136, 880, 656, 768, 312, 24, 184, 1216, 800, 320, 640, 368, 4656, 4544,
    40, 4336, 4256, 3808, 3888, 3824, 1520, 3632, 56, 3424, 768, 704, 496, 624, 544, 496, 3264,
    624]
@[expose] def ext7 : List (SigEntry × Nat) := dExt6 ++ ext6
@[expose] def dSigs6 : List SigEntry :=
  mkGuestDSigs guestGroupSigs6 [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs7 : List SigEntry := dSigs6 ++ sigs6
@[expose] def names6 : List Sym := guestNames6

@[expose] def dExt7 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs7 [6272, 104, 368, 368, 32, 40, 320, 6096, 5984, 5616, 304, 288, 24,
    464, 368, 328, 56, 3440, 5488, 5424, 1312, 1216, 896, 624, 2144, 1936, 1776, 616, 216, 456,
    184, 1504, 672, 448, 4800, 5248, 32, 5024, 4912, 4832, 4720, 4528, 800, 480, 560, 304]
@[expose] def ext8 : List (SigEntry × Nat) := dExt7 ++ ext7
@[expose] def dSigs7 : List SigEntry :=
  mkGuestDSigs guestGroupSigs7 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 4, 2, 1] []
@[expose] def sigs8 : List SigEntry := dSigs7 ++ sigs7
@[expose] def names7 : List Sym := guestNames7

end LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
