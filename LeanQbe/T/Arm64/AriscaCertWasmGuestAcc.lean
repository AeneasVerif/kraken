/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

/-! # Cumulative Group Tables for Arm64 Wasm Guest Linking -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestAcc

open LeanQbe.T LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] def ext0 : List (SigEntry × Nat) := []
@[expose] def sigs0 : List SigEntry := []

@[expose] def dExt0 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs0 [640, 704, 320, 96, 208, 1104, 928, 304, 624, 416, 288, 256, 112,
    16, 208, 864, 768, 288, 320, 16, 112, 528, 288, 288, 192, 176, 128, 0, 176, 112, 96, 48, 0,
    16, 0, 0]
@[expose] def ext1 : List (SigEntry × Nat) := dExt0 ++ ext0
@[expose] def dSigs0 : List SigEntry :=
  mkGuestDSigs guestGroupSigs0 [1, 2, 1, 1, 3, 2, 2, 2, 3, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs1 : List SigEntry := dSigs0 ++ sigs0
@[expose] def names0 : List Sym := guestNames0

@[expose] def dExt1 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs1 [64, 624, 480, 336, 1776, 1664, 1008, 784, 496, 496, 464, 368,
    224, 624, 0, 336, 368, 1264, 848, 352, 480, 752, 448, 0, 144, 368, 1760, 1632, 512, 160,
    128, 0, 1232, 432, 32, 832]
@[expose] def ext2 : List (SigEntry × Nat) := dExt1 ++ ext1
@[expose] def dSigs1 : List SigEntry :=
  mkGuestDSigs guestGroupSigs1 [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] []
@[expose] def sigs2 : List SigEntry := dSigs1 ++ sigs1
@[expose] def names1 : List Sym := guestNames1

@[expose] def dExt2 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs2 [528, 416, 288, 192, 224, 288, 192, 352, 32, 224, 176, 0, 224, 0,
    848, 1280, 352, 416, 976, 784, 304, 224, 144, 368, 304, 304, 0, 192, 2208, 1984, 1952, 976,
    768, 304, 320, 304]
@[expose] def ext3 : List (SigEntry × Nat) := dExt2 ++ ext2
@[expose] def dSigs2 : List SigEntry :=
  mkGuestDSigs guestGroupSigs2 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 2, 1, 2, 2, 1, 1, 1] []
@[expose] def sigs3 : List SigEntry := dSigs2 ++ sigs2
@[expose] def names2 : List Sym := guestNames2

@[expose] def dExt3 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs3 [384, 624, 544, 384, 336, 192, 496, 288, 160, 1088, 1280, 800,
    336, 224, 1152, 272, 1344, 896, 224, 608, 1104, 128, 960, 384, 224, 368, 0, 0, 416, 336,
    336, 240, 240, 912, 896, 640]
@[expose] def ext4 : List (SigEntry × Nat) := dExt3 ++ ext3
@[expose] def dSigs3 : List SigEntry :=
  mkGuestDSigs guestGroupSigs3 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] []
@[expose] def sigs4 : List SigEntry := dSigs3 ++ sigs3
@[expose] def names3 : List Sym := guestNames3

@[expose] def dExt4 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs4 [96, 144, 96, 176, 112, 0, 608, 2624, 480, 368, 560, 272, 400,
    448, 208, 2416, 2192, 1984, 368, 1936, 144, 1664, 512, 1552, 1440, 320, 1232, 1360, 880,
    576, 480, 32, 0, 640, 144, 400]
@[expose] def ext5 : List (SigEntry × Nat) := dExt4 ++ ext4
@[expose] def dSigs4 : List SigEntry :=
  mkGuestDSigs guestGroupSigs4 [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 1] []
@[expose] def sigs5 : List SigEntry := dSigs4 ++ sigs4
@[expose] def names4 : List Sym := guestNames4

@[expose] def dExt5 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs5 [3328, 688, 432, 3296, 3328, 3168, 272, 208, 3072, 2960, 944, 640,
    352, 0, 2736, 2704, 2240, 2144, 1840, 96, 2144, 2032, 1424, 256, 1904, 192, 0, 144, 448,
    1664, 480, 384, 304, 2736, 176, 112]
@[expose] def ext6 : List (SigEntry × Nat) := dExt5 ++ ext5
@[expose] def dSigs5 : List SigEntry :=
  mkGuestDSigs guestGroupSigs5 [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs6 : List SigEntry := dSigs5 ++ sigs5
@[expose] def names5 : List Sym := guestNames5

@[expose] def dExt6 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs6 [4608, 4512, 1280, 448, 336, 1152, 928, 768, 384, 64, 4176, 3936,
    672, 1216, 208, 96, 64, 864, 592, 752, 272, 16, 112, 1104, 752, 208, 688, 272, 5136, 5024,
    0, 4752, 4720, 4208, 4080, 4016, 1584, 3792, 0, 3616, 704, 640, 416, 512, 464, 448, 3472,
    656]
@[expose] def ext7 : List (SigEntry × Nat) := dExt6 ++ ext6
@[expose] def dSigs6 : List SigEntry :=
  mkGuestDSigs guestGroupSigs6 [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs7 : List SigEntry := dSigs6 ++ sigs6
@[expose] def names6 : List Sym := guestNames6

@[expose] def dExt7 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs7 [6656, 16, 272, 272, 32, 0, 208, 6464, 6336, 6000, 192, 176, 0,
    448, 192, 352, 0, 3632, 5856, 5824, 1392, 1280, 832, 512, 2400, 2176, 2016, 496, 160, 352,
    128, 1616, 528, 336, 5104, 5648, 32, 5344, 5200, 5104, 4992, 4800, 880, 400, 496, 208]
@[expose] def ext8 : List (SigEntry × Nat) := dExt7 ++ ext7
@[expose] def dSigs7 : List SigEntry :=
  mkGuestDSigs guestGroupSigs7 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 4, 2, 1] []
@[expose] def sigs8 : List SigEntry := dSigs7 ++ sigs7
@[expose] def names7 : List Sym := guestNames7

end LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
