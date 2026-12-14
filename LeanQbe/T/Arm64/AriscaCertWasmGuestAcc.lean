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
  mkGuestDExt guestGroupSigs0 [576, 624, 320, 64, 176, 896, 768, 304, 608, 416, 288, 272, 128, 16,
    208, 688, 640, 272, 304, 16, 112, 480, 272, 256, 192, 176, 128, 0, 176, 112, 96, 48, 0, 16, 0,
    0]
@[expose] def ext1 : List (SigEntry × Nat) := dExt0 ++ ext0
@[expose] def dSigs0 : List SigEntry :=
  mkGuestDSigs guestGroupSigs0 [1, 2, 1, 1, 3, 1, 3, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1] []
@[expose] def sigs1 : List SigEntry := dSigs0 ++ sigs0
@[expose] def names0 : List Sym := guestNames0

@[expose] def dExt1 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs1 [48, 608, 480, 336, 1440, 1328, 880, 704, 416, 464, 432, 352, 224,
    544, 0, 272, 272, 960, 640, 336, 416, 672, 432, 0, 128, 320, 1376, 1264, 448, 128, 96, 0, 992,
    400, 0, 736]
@[expose] def ext2 : List (SigEntry × Nat) := dExt1 ++ ext1
@[expose] def dSigs1 : List SigEntry :=
  mkGuestDSigs guestGroupSigs1 [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] []
@[expose] def sigs2 : List SigEntry := dSigs1 ++ sigs1
@[expose] def names1 : List Sym := guestNames1

@[expose] def dExt2 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs2 [480, 384, 272, 176, 208, 256, 176, 320, 32, 208, 160, 0, 208, 0,
    720, 1008, 336, 416, 832, 656, 288, 208, 144, 368, 304, 304, 0, 176, 1792, 1632, 1600, 752,
    608, 272, 320, 288]
@[expose] def ext3 : List (SigEntry × Nat) := dExt2 ++ ext2
@[expose] def dSigs2 : List SigEntry :=
  mkGuestDSigs guestGroupSigs2 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 2, 1, 2, 1, 1, 1, 1, 1] []
@[expose] def sigs3 : List SigEntry := dSigs2 ++ sigs2
@[expose] def names2 : List Sym := guestNames2

@[expose] def dExt3 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs3 [368, 576, 480, 336, 272, 176, 480, 272, 160, 832, 1184, 688, 336,
    208, 1040, 256, 1104, 800, 208, 512, 928, 128, 800, 368, 208, 336, 0, 0, 368, 304, 304, 224,
    224, 816, 800, 592]
@[expose] def ext4 : List (SigEntry × Nat) := dExt3 ++ ext3
@[expose] def dSigs3 : List SigEntry :=
  mkGuestDSigs guestGroupSigs3 [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs4 : List SigEntry := dSigs3 ++ sigs3
@[expose] def names3 : List Sym := guestNames3

@[expose] def dExt4 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs4 [64, 128, 80, 176, 112, 0, 544, 2096, 448, 368, 512, 272, 400, 416,
    208, 1904, 1744, 1616, 320, 1568, 144, 1360, 464, 1264, 1168, 304, 1040, 1104, 752, 512, 416,
    32, 0, 528, 112, 352]
@[expose] def ext5 : List (SigEntry × Nat) := dExt4 ++ ext4
@[expose] def dSigs4 : List SigEntry :=
  mkGuestDSigs guestGroupSigs4 [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1] []
@[expose] def sigs5 : List SigEntry := dSigs4 ++ sigs4
@[expose] def names4 : List Sym := guestNames4

@[expose] def dExt5 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs5 [2608, 608, 400, 2608, 2608, 2464, 272, 192, 2384, 2288, 816, 560,
    352, 0, 2128, 2096, 1824, 1728, 1536, 96, 1760, 1648, 1152, 240, 1552, 176, 0, 128, 448, 1392,
    448, 352, 304, 2208, 144, 96]
@[expose] def ext6 : List (SigEntry × Nat) := dExt5 ++ ext5
@[expose] def dSigs5 : List SigEntry :=
  mkGuestDSigs guestGroupSigs5 [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs6 : List SigEntry := dSigs5 ++ sigs5
@[expose] def names5 : List Sym := guestNames5

@[expose] def dExt6 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs6 [3712, 3616, 1072, 352, 320, 976, 800, 656, 368, 64, 3360, 3136, 560,
    960, 208, 96, 64, 736, 544, 624, 256, 0, 112, 928, 672, 176, 480, 256, 3872, 3776, 0, 3568,
    3536, 3152, 3232, 3168, 1296, 2992, 0, 2848, 656, 592, 384, 480, 432, 352, 2720, 512]
@[expose] def ext7 : List (SigEntry × Nat) := dExt6 ++ ext6
@[expose] def dSigs6 : List SigEntry :=
  mkGuestDSigs guestGroupSigs6 [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] []
@[expose] def sigs7 : List SigEntry := dSigs6 ++ sigs6
@[expose] def names6 : List Sym := guestNames6

@[expose] def dExt7 : List (SigEntry × Nat) :=
  mkGuestDExt guestGroupSigs7 [5440, 16, 256, 256, 32, 0, 208, 5248, 5136, 4896, 192, 176, 0, 400,
    192, 304, 0, 2864, 4768, 4736, 1040, 960, 688, 480, 1840, 1664, 1520, 448, 160, 304, 112, 1248,
    528, 336, 4128, 4576, 32, 4352, 4240, 4160, 4048, 3872, 656, 368, 416, 192]
@[expose] def ext8 : List (SigEntry × Nat) := dExt7 ++ ext7
@[expose] def dSigs7 : List SigEntry :=
  mkGuestDSigs guestGroupSigs7 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 4, 2, 1] []
@[expose] def sigs8 : List SigEntry := dSigs7 ++ sigs7
@[expose] def names7 : List Sym := guestNames7

end LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
