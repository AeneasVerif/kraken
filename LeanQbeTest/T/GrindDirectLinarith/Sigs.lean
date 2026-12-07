/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main

/-!
# Cumulative Callee Stack-Bound Tables for `LFK1-Direct` x86-64 Cert Shards
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.GrindDirectLinarith.Sigs

open LeanQbe.T

@[expose] def i64 : Ty := Ty.bits 64
@[expose] def i32 : Ty := Ty.bits 32

@[expose] def allEntries : List (SigEntry × Nat) := [
  (("__init_data", [i64, i64], [i32, i64]), 0),
  (("wasm_fn_0", [i64, i64, i32, i32, i32], [i32, i64, i32]), 24),
  (("wasm_fn_1", [i64, i64, i32, i32], [i32, i64, i64]), 0),
  (("wasm_fn_2", [i64, i64, i32], [i32, i64, i32]), 48),
  (("wasm_fn_3", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 128),
  (("wasm_fn_4", [i64, i64, i32, i32, i32], [i32, i64, i32]), 8),
  (("wasm_fn_5", [i64, i64, i32, i32, i32], [i32, i64, i32]), 56),
  (("wasm_fn_6", [i64, i64, i32], [i32, i64, i32]), 56),
  (("wasm_fn_7", [i64, i64, i32], [i32, i64, i32]), 40),
  (("wasm_fn_8", [i64, i64, i32, i64, i64], [i32, i64]), 0),
  (("wasm_fn_9", [i64, i64, i32], [i32, i64]), 160),
  (("wasm_fn_10", [i64, i64, i32], [i32, i64]), 80),
  (("wasm_fn_11", [i64, i64, i32, i32, i32], [i32, i64]), 24),
  (("wasm_fn_12", [i64, i64, i32, i64], [i32, i64]), 0),
  (("wasm_fn_13", [i64, i64, i32], [i32, i64]), 8),
  (("wasm_fn_14", [i64, i64, i32, i32], [i32, i64]), 8),
  (("wasm_fn_15", [i64, i64, i32, i32], [i32, i64, i32]), 40),
  (("wasm_fn_16", [i64, i64, i32, i32], [i32, i64, i32]), 24),
  (("wasm_fn_17", [i64, i64, i32, i32, i32], [i32, i64]), 104),
  (("wasm_fn_18", [i64, i64, i32, i32], [i32, i64, i32]), 184),
  (("wasm_fn_19", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 280),
  (("wasm_fn_20", [i64, i64, i32, i32], [i32, i64]), 40),
  (("wasm_fn_21", [i64, i64, i32, i32, i32], [i32, i64]), 376),
  (("wasm_fn_22", [i64, i64, i32, i32, i32], [i32, i64, i32]), 472),
  (("wasm_fn_23", [i64, i64, i32, i32], [i32, i64, i32]), 0),
  (("wasm_fn_24", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 80),
  (("wasm_fn_25", [i64, i64, i32, i32], [i32, i64, i32]), 56),
  (("wasm_fn_26", [i64, i64, i32, i32, i32, i32], [i32, i64]), 136),
  (("wasm_fn_27", [i64, i64, i32, i32, i32, i32], [i32, i64]), 536),
  (("wasm_fn_28", [i64, i64, i32, i64, i32], [i32, i64]), 616),
  (("wasm_fn_29", [i64, i64, i32, i32], [i32, i64]), 24),
  (("wasm_fn_30", [i64, i64, i32], [i32, i64, i32]), 0),
  (("wasm_fn_31", [i64, i64, i64, i64], [i32, i64, i64]), 0),
  (("wasm_fn_32", [i64, i64, i64, i64, i32], [i32, i64, i32]), 0),
  (("wasm_fn_33", [i64, i64, i32, i64, i64, i32], [i32, i64, i32]), 64),
  (("wasm_fn_34", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 176),
  (("wasm_fn_35", [i64, i64, i32, i32, i32, i32], [i32, i64]), 40),
  (("wasm_fn_36", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 104),
  (("wasm_fn_37", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 168),
  (("wasm_fn_38", [i64, i64, i32, i32, i32], [i32, i64, i32]), 456),
  (("wasm_fn_39", [i64, i64, i32, i32, i32, i64], [i32, i64, i32]), 72),
  (("wasm_fn_40", [i64, i64, i32, i32, i32], [i32, i64, i32]), 168),
  (("wasm_fn_41", [i64, i64, i32, i32, i32], [i32, i64, i32]), 232),
  (("wasm_fn_42", [i64, i64, i32], [i32, i64, i32]), 504),
  (("wasm_fn_43", [i64, i64, i32, i32, i32], [i32, i64, i32]), 88),
  (("wasm_fn_44", [i64, i64, i32], [i32, i64, i32]), 184),
  (("wasm_fn_45", [i64, i64, i32, i32, i32, i32], [i32, i64]), 600),
  (("wasm_fn_46", [i64, i64, i32, i32, i32, i32], [i32, i64]), 664),
  (("wasm_fn_47", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 792),
  (("wasm_fn_48", [i64, i64, i32], [i32, i64, i32]), 872),
  (("wasm_fn_49", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 920),
  (("wasm_fn_50", [i64, i64, i32, i32], [i32, i64, i32]), 0),
  (("wasm_fn_51", [i64, i64, i32, i32, i32], [i32, i64, i32]), 248),
  (("wasm_fn_52", [i64, i64, i32, i32, i32], [i32, i64, i32]), 312),
  (("wasm_fn_53", [i64, i64, i32, i32, i32], [i32, i64, i32]), 312),
  (("wasm_fn_54", [i64, i64, i32], [i32, i64, i32]), 472),
  (("wasm_fn_55", [i64, i64, i32, i32], [i32, i64, i64]), 0),
  (("wasm_fn_56", [i64, i64, i32, i32], [i32, i64, i32]), 144),
  (("wasm_fn_57", [i64, i64, i32, i32, i32], [i32, i64, i32]), 264),
  (("wasm_fn_58", [i64, i64, i32, i32, i32], [i32, i64, i32]), 392),
  (("wasm_fn_59", [i64, i64, i32, i32, i32], [i32, i64]), 48),
  (("wasm_fn_60", [i64, i64, i32, i32, i32], [i32, i64]), 80),
  (("wasm_fn_61", [i64, i64, i32, i32, i32], [i32, i64, i32]), 240),
  (("wasm_fn_62", [i64, i64, i32, i32, i32], [i32, i64, i32]), 320),
  (("wasm_fn_63", [i64, i64, i32, i32], [i32, i64, i32]), 456),
  (("wasm_fn_64", [i64, i64, i32], [i32, i64, i32]), 552),
  (("wasm_fn_65", [i64, i64, i32, i32], [i32, i64, i32]), 456),
  (("wasm_fn_66", [i64, i64, i32], [i32, i64, i32]), 568),
  (("wasm_fn_67", [i64, i64, i32, i32, i32], [i32, i64, i32]), 376),
  (("wasm_fn_68", [i64, i64, i32, i32], [i32, i64, i32]), 456),
  (("wasm_fn_69", [i64, i64, i32], [i32, i64, i32]), 504),
  (("wasm_fn_70", [i64, i64, i32, i32, i64], [i32, i64]), 0),
  (("wasm_fn_71", [i64, i64, i32, i32], [i32, i64, i32]), 456),
  (("wasm_fn_72", [i64, i64, i32, i32], [i32, i64, i32]), 504),
  (("wasm_fn_73", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 96),
  (("wasm_fn_74", [i64, i64, i32, i32, i32], [i32, i64, i32]), 440),
  (("wasm_fn_75", [i64, i64, i32, i32], [i32, i64, i32]), 488),
  (("wasm_fn_76", [i64, i64, i32], [i32, i64, i32]), 552),
  (("wasm_fn_77", [i64, i64, i32, i32, i32], [i32, i64, i32]), 600),
  (("wasm_fn_78", [i64, i64, i32, i32, i32], [i32, i64]), 616),
  (("wasm_fn_79", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 112),
  (("wasm_fn_80", [i64, i64, i32], [i32, i64, i32]), 520),
  (("wasm_fn_81", [i64, i64, i32, i32, i32, i32], [i32, i64]), 600),
  (("wasm_fn_82", [i64, i64, i32, i32, i32, i32], [i32, i64]), 664),
  (("wasm_fn_83", [i64, i64, i32, i32], [i32, i64]), 728),
  (("wasm_fn_84", [i64, i64, i32, i32, i32], [i32, i64]), 776),
  (("wasm_fn_85", [i64, i64, i32, i32, i32], [i32, i64]), 856),
  (("wasm_fn_86", [i64, i64, i32, i32, i32, i32], [i32, i64]), 744),
  (("wasm_fn_87", [i64, i64, i32, i32, i32, i32], [i32, i64]), 856),
  (("wasm_fn_88", [i64, i64, i32, i32, i32, i32], [i32, i64]), 968),
  (("wasm_fn_89", [i64, i64, i32, i32, i32], [i32, i64]), 1080),
  (("wasm_fn_90", [i64, i64, i32, i32, i32], [i32, i64]), 1144),
  (("wasm_fn_91", [i64, i64, i32, i32, i32, i32], [i32, i64]), 1208),
  (("wasm_fn_92", [i64, i64, i32], [i32, i64, i32]), 1272),
  (("wasm_fn_93", [i64, i64, i32, i32, i32, i32], [i32, i64, i32]), 1304),
  (("simplex_wasm_solve", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1368),
  (("bn_trim", [i64, i64], [i64]), 0),
  (("bn_copy", [i64, i64, i64], []), 0),
  (("bn_zero", [i64, i64], []), 0),
  (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0),
  (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
  (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
  (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
  (("lfk_add128_pair", [i64, i64, i64], [i64]), 0),
  (("lfk_accum_hyp_i128", [i64, i64, i64, i64, i64, i64], [i64]), 96),
  (("lfk_check_eq_i128", [i64, i64], [i64]), 0),
  (("lfk_accum_i128", [i64, i64, i64, i64, i64, i64], [i64]), 192),
  (("lfk_bn_add_acc", [i64, i64, i64, i64, i64, i64], [i64]), 64),
  (("lfk_accum_hyp_bn", [i64, i64, i64, i64, i64, i64], [i64]), 240),
  (("lfk_check_eq_bn", [i64, i64, i64], [i64]), 112),
  (("lfk_accum_bn", [i64, i64, i64, i64, i64, i64], [i64]), 416),
  (("lfk_check_words", [i64, i64, i64, i64, i64, i64], [i64]), 480),
  (("lfk_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 496),
  (("lfk_direct_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 1448)
]

@[expose] def extBefore_00 : List (SigEntry × Nat) :=
  []
@[expose] def extBefore_01 : List (SigEntry × Nat) :=
  (allEntries.take 7).reverse
@[expose] def extBefore_02 : List (SigEntry × Nat) :=
  (allEntries.take 11).reverse
@[expose] def extBefore_03 : List (SigEntry × Nat) :=
  (allEntries.take 18).reverse
@[expose] def extBefore_04 : List (SigEntry × Nat) :=
  (allEntries.take 20).reverse
@[expose] def extBefore_05 : List (SigEntry × Nat) :=
  (allEntries.take 22).reverse
@[expose] def extBefore_06 : List (SigEntry × Nat) :=
  (allEntries.take 24).reverse
@[expose] def extBefore_07 : List (SigEntry × Nat) :=
  (allEntries.take 28).reverse
@[expose] def extBefore_08 : List (SigEntry × Nat) :=
  (allEntries.take 35).reverse
@[expose] def extBefore_09 : List (SigEntry × Nat) :=
  (allEntries.take 37).reverse
@[expose] def extBefore_10 : List (SigEntry × Nat) :=
  (allEntries.take 44).reverse
@[expose] def extBefore_11 : List (SigEntry × Nat) :=
  (allEntries.take 47).reverse
@[expose] def extBefore_12 : List (SigEntry × Nat) :=
  (allEntries.take 50).reverse
@[expose] def extBefore_13 : List (SigEntry × Nat) :=
  (allEntries.take 55).reverse
@[expose] def extBefore_14 : List (SigEntry × Nat) :=
  (allEntries.take 57).reverse
@[expose] def extBefore_15 : List (SigEntry × Nat) :=
  (allEntries.take 60).reverse
@[expose] def extBefore_16 : List (SigEntry × Nat) :=
  (allEntries.take 63).reverse
@[expose] def extBefore_17 : List (SigEntry × Nat) :=
  (allEntries.take 66).reverse
@[expose] def extBefore_18 : List (SigEntry × Nat) :=
  (allEntries.take 69).reverse
@[expose] def extBefore_19 : List (SigEntry × Nat) :=
  (allEntries.take 74).reverse
@[expose] def extBefore_20 : List (SigEntry × Nat) :=
  (allEntries.take 80).reverse
@[expose] def extBefore_21 : List (SigEntry × Nat) :=
  (allEntries.take 85).reverse
@[expose] def extBefore_22 : List (SigEntry × Nat) :=
  (allEntries.take 92).reverse
@[expose] def extBefore_23 : List (SigEntry × Nat) :=
  (allEntries.take 101).reverse
@[expose] def extBefore_24 : List (SigEntry × Nat) :=
  (allEntries.take 110).reverse

end LeanQbeTest.T.GrindDirectLinarith.Sigs

end
