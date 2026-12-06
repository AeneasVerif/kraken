/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized `arisca_certgen_cpp.wasm` `WFunc` Shard S00 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestWmS00

open LeanQbe.T.Wasm

@[expose] def wf_0_s0 : List WInstr := [.i32_const 1024#32, .i64_const 18374951396690406058#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1032#32, .i64_const 18446462607323037695#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1040#32, .i64_const 2533274790330369#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1048#32, .i64_const 2814749767041024#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1056#32, .i64_const 18446462645978202111#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1064#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1072#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1080#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1088#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1096#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1104#32, .i64_const 2533274790395903#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1112#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1120#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1128#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1136#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1144#32, .i64_const 2814749767106559#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1152#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1160#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1168#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1176#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1184#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1192#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1200#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1208#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1216#32, .i64_const 18446744069415305215#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1224#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1232#32, .i64_const 18446744073709551615#64]

@[expose] def wf_0_s1 : List WInstr := [.store .i64 .w64 ⟨0, 3⟩, .i32_const 1240#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1248#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1256#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1264#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1272#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1280#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1288#32,
  .i64_const 18446744069414846463#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1296#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1304#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1312#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1320#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1328#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1336#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1344#32,
  .i64_const 18446462650272448511#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1352#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1360#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1368#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1376#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1384#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1392#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1400#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1408#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1416#32,
  .i64_const 18446462611617742847#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1424#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1432#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1440#32,
  .i64_const 18446744073709551615#64, .store .i64 .w64 ⟨0, 3⟩, .i32_const 1448#32]

@[expose] def wf_0_s2 : List WInstr := [.i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1456#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1464#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1472#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1480#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1488#32, .i64_const 18446744073709486081#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1496#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1504#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1512#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1520#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1528#32, .i64_const 18446744073709486080#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1536#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1544#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1552#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1560#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1568#32, .i64_const 18446744073709551615#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1576#32, .i64_const 216456456164212992#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1584#32, .i64_const 216174985465627392#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1592#32, .i64_const 72060901196301057#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1600#32, .i64_const 4294967297#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1608#32, .i64_const 4294967297#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1616#32, .i64_const 8589934593#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1624#32, .i64_const 8589934594#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1632#32, .i64_const 8589934594#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1640#32, .i64_const 12884901891#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1648#32, .i64_const 12884901890#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1656#32, .i64_const 8589934594#64,
  .store .i64 .w64 ⟨0, 3⟩]

@[expose] def wf_0_s3 : List WInstr := [.i32_const 1664#32, .i64_const 12884901891#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1672#32, .i64_const 12297829382473034410#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1680#32, .i64_const 14757395258967641292#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1688#32, .i64_const 17361641481138401520#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1696#32, .i64_const 18374966859414961920#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1704#32, .i64_const 18446462603027742720#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1712#32, .i64_const 18446744069414584320#64,
  .store .i64 .w64 ⟨0, 3⟩, .i32_const 1020#32, .i32_const 1050736#32, .store .i32 .w32 ⟨0, 2⟩,
  .i32_const 1016#32, .i32_const 1#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_0_s4 : List WInstr :=
  wf_0_s0 ++ wf_0_s1 ++ wf_0_s2 ++ wf_0_s3

@[expose] def wf_0 : WFunc where
  name := "__init_data"
  typeIdx := 0
  locals := []
  body := wf_0_s4

@[expose] def wf_1_s0 : List WInstr := [.local_get 1, .local_get 2, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_1_s1 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 4, .i32_const 1#32, .binop .i32 .shr_u, .local_get 4, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_1_s2 : List WInstr := [.block (.empty) (wf_1_s0), .block (.empty) (wf_1_s1),
  .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_1_s3 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 3,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 4, .i32_const 1#32,
  .binop .i32 .add, .local_set 5, .block (.empty) (wf_1_s2), .local_get 0, .local_get 2,
  .local_get 1, .local_get 5, .local_get 1, .local_get 5, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 1,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 1, .local_get 3, .binop .i32 .add, .local_set 1]

@[expose] def wf_1_s4 : List WInstr := [.local_get 1, .local_get 2, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_1_s5 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_1_s6 : List WInstr := [.block (.empty) (wf_1_s4), .block (.empty) (wf_1_s5),
  .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_1_s7 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨32, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 2, .binop .i32 .sub,
  .local_tee 3, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 5, .block (.empty) (wf_1_s6), .local_get 0, .local_get 2, .local_get 1,
  .local_get 5, .local_get 1, .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 1, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 1, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .local_get 1, .local_get 3, .binop .i32 .add, .local_set 1]

@[expose] def wf_1_s8 : List WInstr := [.local_get 1, .local_get 2, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_1_s9 : List WInstr := [.local_get 3, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_1_s10 : List WInstr := [.block (.empty) (wf_1_s8), .block (.empty) (wf_1_s9),
  .local_get 3, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_1_s11 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 2, .binop .i32 .sub,
  .local_tee 3, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 3,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 5, .block (.empty) (wf_1_s10), .local_get 0, .local_get 2, .local_get 1,
  .local_get 5, .local_get 1, .local_get 5, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 1, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 0, .local_get 1, .local_get 5, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 1, .local_get 3, .binop .i32 .add, .local_set 1]

@[expose] def wf_1_s12 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 2, .binop .i32 .sub,
  .local_tee 3, .i32_const 2#32, .binop .i32 .shr_s, .local_set 4, .block (.empty) (wf_1_s3),
  .local_get 1, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_1_s7),
  .local_get 1, .local_get 4, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨28, 2⟩, .block (.empty) (wf_1_s11),
  .local_get 1, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩, .local_get 4]

@[expose] def wf_1 : WFunc where
  name := "wasm_fn_0"
  typeIdx := 1
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_1_s12

@[expose] def wf_2_s0 : List WInstr := [.local_get 2, .i32_const 7#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .i32_const 0#32,
  .local_set 6, .br 1]

@[expose] def wf_2_s1 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_2_s2 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_get 11, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_2_s3 : List WInstr := [.block (.empty) (wf_2_s1), .block (.empty) (wf_2_s2),
  .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_2_s4 : List WInstr := [.local_get 2, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .relop .i32 .ne, .br_if 0, .local_get 10,
  .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 11, .i32_const 1#32,
  .binop .i32 .add, .local_set 12, .block (.empty) (wf_2_s3), .local_get 1, .local_get 9,
  .local_get 2, .local_get 12, .local_get 2, .local_get 12, .relop .i32 .gt_u, .select,
  .i32_const 2#32, .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 1, .local_get 2, .local_get 12, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 2, .local_get 10, .binop .i32 .add, .local_set 2]

@[expose] def wf_2_s5 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 2, .br 1]

@[expose] def wf_2_s6 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 13, .i32_const 1#32, .binop .i32 .shr_u, .local_get 13, .binop .i32 .add,
  .local_set 2, .br 1]

@[expose] def wf_2_s7 : List WInstr := [.block (.empty) (wf_2_s5), .block (.empty) (wf_2_s6),
  .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 2]

@[expose] def wf_2_s8 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨52, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨56, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 2, .local_get 1, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 13, .i32_const 1#32, .binop .i32 .add,
  .local_set 12, .block (.empty) (wf_2_s7), .local_get 1, .local_get 9, .local_get 2,
  .local_get 12, .local_get 2, .local_get 12, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 2, .store .i32 .w32 ⟨48, 2⟩,
  .local_get 1, .local_get 2, .local_get 12, .binop .i32 .add, .store .i32 .w32 ⟨56, 2⟩,
  .local_get 2, .local_get 10, .binop .i32 .add, .local_set 2]

@[expose] def wf_2_s9 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 2, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 9, .binop .i32 .sub,
  .local_tee 10, .i32_const 2#32, .binop .i32 .shr_s, .local_set 11, .block (.empty) (wf_2_s4),
  .local_get 2, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 2,
  .i32_const 4#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .block (.empty) (wf_2_s8),
  .local_get 2, .i32_const 4294967295#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .local_get 11,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .local_get 2, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨52, 2⟩, .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7,
  .local_get 8, .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_2_s10 : List WInstr := [.block (.empty) (wf_2_s0), .local_get 0,
  .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩, .local_get 0, .local_set 7, .local_get 2,
  .i32_const 2#32, .binop .i32 .shl, .load .i32 .w32 false ⟨1600, 2⟩, .local_tee 6,
  .local_set 8, .loop (.empty) (wf_2_s9)]

@[expose] def wf_2_s11 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 16#32, .binop .i32 .sub, .local_tee 4, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .local_get 2, .store .i32 .w8 ⟨15, 0⟩,
  .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .binop .i32 .sub, .i32_const 24#32, .binop .i32 .div_s, .local_set 5,
  .block (.empty) (wf_2_s10), .local_get 4, .local_get 6, .store .i32 .w32 ⟨8, 2⟩, .local_get 4,
  .local_get 0, .store .i32 .w32 ⟨4, 2⟩, .local_get 1, .local_get 4, .i32_const 15#32,
  .binop .i32 .add, .local_get 3, .local_get 4, .i32_const 4#32, .binop .i32 .add, .call 3,
  .drop, .local_get 4, .i32_const 16#32, .binop .i32 .add, .local_set 14, .i32_const 1020#32,
  .local_get 14, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_2 : WFunc where
  name := "wasm_fn_1"
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_2_s11

@[expose] def wf_3_s0 : List WInstr := [.local_get 4, .local_get 5, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 4, .br 1]

@[expose] def wf_3_s1 : List WInstr := [.local_get 6, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 7, .i32_const 1#32, .binop .i32 .shr_u, .local_get 7, .binop .i32 .add,
  .local_set 4, .br 1]

@[expose] def wf_3_s2 : List WInstr := [.block (.empty) (wf_3_s0), .block (.empty) (wf_3_s1),
  .local_get 7, .i32_const 1#32, .binop .i32 .shl, .local_set 4]

@[expose] def wf_3_s3 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨8, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 4, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .binop .i32 .sub,
  .local_tee 6, .i32_const 24#32, .binop .i32 .div_s, .local_set 7, .local_get 6,
  .i32_const 4294967272#32, .relop .i32 .eq, .br_if 0, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_set 8, .block (.empty) (wf_3_s2), .local_get 0, .local_get 5,
  .local_get 4, .local_get 8, .local_get 4, .local_get 8, .relop .i32 .gt_u, .select,
  .i32_const 24#32, .binop .i32 .mul, .local_tee 7, .call 303, .local_tee 4,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 4, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 4, .local_get 6, .binop .i32 .add,
  .local_tee 4, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_3_s4 : List WInstr := [.local_get 9, .i64_const 4294967295#64,
  .relop .i64 .le_u, .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_get 9,
  .wrap_i64, .local_tee 3, .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨0, 2⟩, .local_get 12,
  .i64_const 1#64, .relop .i64 .eq, .br_if 0, .local_get 4, .local_get 3,
  .load .i32 .w32 false ⟨4, 2⟩, .store .i32 .w32 ⟨8, 2⟩, .local_get 12, .i64_const 2#64,
  .relop .i64 .eq, .br_if 0, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨8, 2⟩,
  .store .i32 .w32 ⟨12, 2⟩]

@[expose] def wf_3_s5 : List WInstr := [.local_get 10, .i64_const 4294967296#64,
  .relop .i64 .lt_u, .br_if 0, .local_get 4, .local_get 10, .wrap_i64, .local_tee 3,
  .load .i32 .w32 false ⟨0, 2⟩, .store .i32 .w32 ⟨16, 2⟩, .local_get 11, .i64_const 1#64,
  .relop .i64 .eq, .br_if 0, .local_get 4, .local_get 3, .load .i32 .w32 false ⟨4, 2⟩,
  .store .i32 .w32 ⟨20, 2⟩]

@[expose] def wf_3_s6 : List WInstr := [.block (.empty) (wf_3_s3), .local_get 2,
  .load .i64 .w64 false ⟨0, 2⟩, .local_set 9, .local_get 3, .load .i64 .w64 false ⟨0, 2⟩,
  .local_set 10, .local_get 1, .load .i32 .w8 false ⟨0, 0⟩, .local_set 3, .local_get 4,
  .i64_const 0#64, .store .i64 .w64 ⟨4, 2⟩, .local_get 4, .local_get 3, .store .i32 .w8 ⟨0, 0⟩,
  .local_get 4, .i32_const 12#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 4, .i32_const 20#32, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 4, .local_get 10, .i64_const 32#64, .binop .i64 .shr_u, .local_tee 11,
  .store .i64 .w8 ⟨2, 0⟩, .local_get 4, .local_get 9, .i64_const 32#64, .binop .i64 .shr_u,
  .local_tee 12, .store .i64 .w8 ⟨1, 0⟩, .block (.empty) (wf_3_s4), .block (.empty) (wf_3_s5),
  .local_get 0, .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .i32_const 24#32, .binop .i32 .add,
  .store .i32 .w32 ⟨4, 2⟩, .local_get 4]

@[expose] def wf_3 : WFunc where
  name := "wasm_fn_2"
  typeIdx := 3
  locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64, .i64, .i64]
  body := wf_3_s6

@[expose] def wf_4_s0 : List WInstr := [.local_get 5, .eqz .i32, .br_if 0, .local_get 2,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_4_s1 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .eq,
  .local_tee 6, .br_if 0, .local_get 0, .local_get 5, .call 289, .local_tee 2,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 2, .local_get 5, .binop .i32 .add,
  .local_tee 7, .store .i32 .w32 ⟨20, 2⟩, .block (.empty) (wf_4_s0), .local_get 0, .local_get 7,
  .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_4_s2 : List WInstr := [.local_get 2, .local_get 8, .local_get 7,
  .binop .i32 .add, .i32_const 4#32, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .local_tee 11, .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32,
  .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 10, .local_get 7, .i32_const 4#32,
  .binop .i32 .add, .local_tee 7, .relop .i32 .ne, .br_if 0]

@[expose] def wf_4_s3 : List WInstr := [.local_get 8, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 7,
  .eqz .i32, .br_if 0, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_set 10,
  .i32_const 0#32, .local_set 7, .loop (.empty) (wf_4_s2)]

@[expose] def wf_4_s4 : List WInstr := [.block (.empty) (wf_4_s3), .local_get 8,
  .i32_const 24#32, .binop .i32 .add, .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_4_s5 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .loop (.empty) (wf_4_s4)]

@[expose] def wf_4_s6 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .i32_const 0#32,
  .local_set 2, .i32_const 0#32, .local_set 9, .br 1]

@[expose] def wf_4_s7 : List WInstr := [.local_get 5, .i32_const 4294967292#32,
  .binop .i32 .and, .local_tee 7, .eqz .i32, .br_if 0, .local_get 9, .i32_const 0#32,
  .local_get 7, .memory_fill]

@[expose] def wf_4_s8 : List WInstr := [.block (.empty) (wf_4_s6), .local_get 0,
  .i32_const 0#32, .local_get 10, .i32_const 4#32, .local_get 10, .i32_const 4#32,
  .relop .i32 .gt_u, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 7, .call 303,
  .local_tee 9, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 9, .local_get 7,
  .binop .i32 .add, .store .i32 .w32 ⟨8, 2⟩, .block (.empty) (wf_4_s7), .local_get 0,
  .local_get 9, .local_get 5, .binop .i32 .add, .local_tee 2, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_4_s9 : List WInstr := [.local_get 3, .local_get 4, .relop .i32 .ne, .br_if 0,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .local_set 11, .br 1]

@[expose] def wf_4_s10 : List WInstr := [.local_get 8, .local_get 7, .store .i32 .w32 ⟨0, 2⟩,
  .local_get 8, .i32_const 4#32, .binop .i32 .add, .local_set 8, .local_get 11,
  .load .i32 .w32 false ⟨0, 2⟩, .local_get 7, .binop .i32 .add, .local_set 7, .local_get 11,
  .i32_const 4#32, .binop .i32 .add, .local_set 11, .local_get 10, .i32_const 4294967295#32,
  .binop .i32 .add, .local_tee 10, .br_if 0]

@[expose] def wf_4_s11 : List WInstr := [.local_get 7, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 7, .eqz .i32, .br_if 0, .local_get 8, .i32_const 0#32, .local_get 7, .memory_fill]

@[expose] def wf_4_s12 : List WInstr := [.block (.empty) (wf_4_s9), .local_get 0,
  .load .i32 .w32 false ⟨12, 2⟩, .local_set 11, .i32_const 0#32, .local_set 7, .local_get 9,
  .local_set 8, .loop (.empty) (wf_4_s10), .local_get 0, .i32_const 24#32, .binop .i32 .add,
  .local_set 11, .local_get 7, .eqz .i32, .br_if 0, .local_get 0, .i32_const 0#32, .local_get 7,
  .i32_const 4#32, .local_get 7, .i32_const 4#32, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 10, .call 303, .local_tee 8, .store .i32 .w32 ⟨24, 2⟩,
  .local_get 0, .local_get 8, .local_get 10, .binop .i32 .add, .store .i32 .w32 ⟨32, 2⟩,
  .block (.empty) (wf_4_s11), .local_get 0, .local_get 8, .local_get 7, .binop .i32 .add,
  .store .i32 .w32 ⟨28, 2⟩]

@[expose] def wf_4_s13 : List WInstr := [.local_get 2, .local_get 9, .relop .i32 .ne, .br_if 0,
  .i32_const 0#32, .local_set 2, .br 1]

@[expose] def wf_4_s14 : List WInstr := [.block (.empty) (wf_4_s13), .local_get 2, .local_get 9,
  .binop .i32 .sub, .local_tee 7, .call 289, .local_set 2, .local_get 7, .eqz .i32, .br_if 0,
  .local_get 2, .local_get 9, .local_get 7, .memory_copy]

@[expose] def wf_4_s15 : List WInstr := [.local_get 2, .local_get 7,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32,
  .binop .i32 .and, .binop .i32 .add, .local_tee 8, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .i32_const 1#32, .binop .i32 .add, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .local_get 8, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 10,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 7, .i32_const 4#32, .binop .i32 .add, .local_set 7,
  .local_get 11, .i32_const 4294967292#32, .binop .i32 .add, .local_tee 11, .br_if 0]

@[expose] def wf_4_s16 : List WInstr := [.local_get 1, .local_get 10, .i32_const 24#32,
  .binop .i32 .mul, .binop .i32 .add, .load .i32 .w8 false ⟨1, 0⟩, .local_tee 7, .eqz .i32,
  .br_if 0, .local_get 7, .i32_const 2#32, .binop .i32 .shl, .local_set 11, .local_get 0,
  .local_set 7, .loop (.empty) (wf_4_s15)]

@[expose] def wf_4_s17 : List WInstr := [.block (.empty) (wf_4_s16), .local_get 0,
  .i32_const 24#32, .binop .i32 .add, .local_set 0, .local_get 10, .i32_const 1#32,
  .binop .i32 .add, .local_tee 10, .local_get 5, .relop .i32 .ne, .br_if 0]

@[expose] def wf_4_s18 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 1, .relop .i32 .eq,
  .br_if 0, .local_get 1, .i32_const 4#32, .binop .i32 .add, .local_set 0, .local_get 7,
  .local_get 1, .binop .i32 .sub, .i32_const 24#32, .binop .i32 .div_s, .local_set 5,
  .local_get 11, .load .i32 .w32 false ⟨0, 2⟩, .local_set 9, .i32_const 0#32, .local_set 10,
  .loop (.empty) (wf_4_s17)]

@[expose] def wf_4_s19 : List WInstr := [.local_get 2, .eqz .i32, .br_if 0, .local_get 2,
  .call 292]

@[expose] def wf_4_s20 : List WInstr := [.local_get 0, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 8#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 16#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .local_get 0, .i32_const 24#32, .binop .i32 .add, .i64_const 0#64, .store .i64 .w64 ⟨0, 2⟩,
  .i32_const 0#32, .local_set 2, .local_get 0, .i32_const 32#32, .binop .i32 .add,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 3, .local_get 1, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 4, .binop .i32 .sub,
  .local_set 5, .block (.empty) (wf_4_s1), .block (.empty) (wf_4_s5), .local_get 5,
  .i32_const 2#32, .binop .i32 .shr_s, .local_set 10, .block (.empty) (wf_4_s8),
  .block (.empty) (wf_4_s12), .block (.empty) (wf_4_s14), .block (.empty) (wf_4_s18),
  .block (.empty) (wf_4_s19)]

@[expose] def wf_4 : WFunc where
  name := "wasm_fn_3"
  typeIdx := 4
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_4_s20

@[expose] def wf_5_s0 : List WInstr := [.i32_const 72#32, .eqz .i32, .br_if 0, .local_get 0,
  .i32_const 0#32, .i32_const 72#32, .memory_fill]

@[expose] def wf_5_s1 : List WInstr := [.local_get 5, .i32_const 1#32, .binop .i32 .add,
  .local_tee 5, .eqz .i32, .br_if 0, .local_get 5, .i32_const 2#32, .binop .i32 .shl,
  .local_tee 5, .call 289, .local_set 4, .local_get 5, .eqz .i32, .br_if 0, .local_get 4,
  .i32_const 0#32, .local_get 5, .memory_fill]

@[expose] def wf_5_s2 : List WInstr := [.local_get 0, .call 1, .local_tee 9, .local_get 0,
  .load .i32 .w32 false ⟨52, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 10,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0,
  .local_get 10, .local_get 9, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 8, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_5_s3 : List WInstr := [.block (.empty) (wf_5_s2), .local_get 5, .local_get 9,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 8, .i32_const 2#32, .binop .i32 .add, .local_set 8,
  .local_get 5, .i32_const 4#32, .binop .i32 .add, .local_set 5, .local_get 7, .i32_const 1#32,
  .binop .i32 .add, .local_tee 7, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9,
  .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_5_s4 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .eqz .i32,
  .br_if 0, .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 5, .i32_const 0#32,
  .local_set 7, .i32_const 2#32, .local_set 8, .loop (.empty) (wf_5_s3), .local_get 9,
  .eqz .i32, .local_set 6]

@[expose] def wf_5_s5 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 1#32, .relop .i32 .gt_u, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .relop .i32 .gt_u, .binop .i32 .and,
  .local_tee 7, .i32_const 1#32, .relop .i32 .ne, .br_if 1, .local_get 5, .i32_const 8#32,
  .binop .i32 .add, .local_tee 5, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_5_s6 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .local_get 8, .local_set 5, .loop (.empty) (wf_5_s5)]

@[expose] def wf_5_s7 : List WInstr := [.local_get 5, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 10, .i32_const 1#32, .relop .i32 .gt_u, .local_set 11, .local_get 10,
  .i32_const 2#32, .relop .i32 .lt_u, .br_if 1, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .local_tee 5, .local_get 12, .relop .i32 .ne, .br_if 0]

@[expose] def wf_5_s8 : List WInstr := [.local_get 2, .i32_const 2#32, .relop .i32 .eq,
  .br_if 0, .local_get 1, .load .i32 .w32 false ⟨16, 2⟩, .local_tee 5, .local_get 1,
  .load .i32 .w32 false ⟨20, 2⟩, .local_tee 12, .relop .i32 .eq, .br_if 0,
  .loop (.empty) (wf_5_s7)]

@[expose] def wf_5_s9 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 5, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 8, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 8, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_5_s10 : List WInstr := [.local_get 6, .local_get 7, .local_get 11,
  .binop .i32 .and, .binop .i32 .or, .br_if 0, .local_get 3, .local_get 4,
  .load .i32 .w32 false ⟨4, 2⟩, .i32_const 1#32, .binop .i32 .shl, .local_tee 5,
  .store .i32 .w32 ⟨40, 2⟩, .local_get 3, .local_get 5, .i32_const 1#32, .binop .i32 .or,
  .store .i32 .w32 ⟨44, 2⟩, .local_get 3, .local_get 3, .i32_const 40#32, .binop .i32 .add,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .i32_const 2#32, .store .i32 .w32 ⟨28, 2⟩,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨24, 2⟩, .store .i64 .w64 ⟨8, 3⟩,
  .local_get 3, .i32_const 32#32, .binop .i32 .add, .local_get 0, .i32_const 0#32, .local_get 3,
  .i32_const 8#32, .binop .i32 .add, .call 2, .block (.empty) (wf_5_s9), .local_get 4,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩,
  .local_set 8, .local_get 1, .load .i32 .w32 false ⟨8, 2⟩, .local_set 9]

@[expose] def wf_5_s11 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨32, 2⟩,
  .local_tee 8, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 10, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 10, .local_get 8, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 5, .i32_const 1#32, .binop .i32 .shl,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_5_s12 : List WInstr := [.local_get 4, .local_get 8, .local_get 9,
  .binop .i32 .add, .local_tee 8, .i32_const 4294967292#32, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_tee 5, .local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 8, .local_get 5, .local_get 8, .relop .i32 .gt_u, .select, .local_tee 10,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 11, .local_get 1,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 12, .local_get 3, .local_get 4, .local_get 5,
  .local_get 8, .local_get 5, .local_get 8, .relop .i32 .lt_u, .select, .local_tee 5,
  .i32_const 1#32, .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .i32_const 1#32, .binop .i32 .shl,
  .local_get 5, .i32_const 1#32, .binop .i32 .and, .binop .i32 .or, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 3, .local_get 11, .i32_const 1#32, .binop .i32 .shl, .local_get 10,
  .i32_const 1#32, .binop .i32 .and, .binop .i32 .or, .store .i32 .w32 ⟨40, 2⟩, .local_get 3,
  .local_get 3, .i32_const 40#32, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩, .local_get 3,
  .i32_const 2#32, .store .i32 .w32 ⟨20, 2⟩, .local_get 3, .local_get 3,
  .load .i64 .w64 false ⟨16, 2⟩, .store .i64 .w64 ⟨0, 3⟩, .local_get 3, .i32_const 32#32,
  .binop .i32 .add, .local_get 0, .i32_const 0#32, .local_get 3, .call 2, .local_get 12,
  .local_get 7, .i32_const 1#32]

@[expose] def wf_5_s13 : List WInstr := [.binop .i32 .add, .local_tee 7, .binop .i32 .add,
  .local_set 5, .block (.empty) (wf_5_s11), .local_get 4, .local_get 5, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 8, .store .i32 .w32 ⟨0, 2⟩, .local_get 9,
  .i32_const 8#32, .binop .i32 .add, .local_set 9, .local_get 7, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .local_tee 8,
  .binop .i32 .sub, .i32_const 3#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_5_s14 : List WInstr :=
  wf_5_s12 ++ wf_5_s13

@[expose] def wf_5_s15 : List WInstr := [.local_get 9, .local_get 8, .relop .i32 .eq, .br_if 0,
  .i32_const 4#32, .local_set 9, .i32_const 0#32, .local_set 7, .loop (.empty) (wf_5_s14)]

@[expose] def wf_5_s16 : List WInstr := [.local_get 1, .local_get 11, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_5_s17 : List WInstr := [.local_get 10, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 2, .i32_const 1#32, .binop .i32 .shr_u, .local_get 2, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_5_s18 : List WInstr := [.block (.empty) (wf_5_s16), .block (.empty) (wf_5_s17),
  .local_get 10, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_5_s19 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 11, .binop .i32 .sub,
  .local_tee 10, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 10,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 2, .i32_const 1#32, .binop .i32 .add,
  .local_set 12, .block (.empty) (wf_5_s18), .local_get 0, .local_get 11, .local_get 1,
  .local_get 12, .local_get 1, .local_get 12, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 12, .call 303, .local_tee 1, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 1, .local_get 12, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 1, .local_get 10, .binop .i32 .add, .local_set 1]

@[expose] def wf_5_s20 : List WInstr := [.local_get 7, .br_if 0, .local_get 5, .i32_const 1#32,
  .relop .i32 .gt_u, .br_if 0, .block (.empty) (wf_5_s19), .local_get 1, .local_get 5,
  .store .i32 .w32 ⟨0, 2⟩, .br 1]

@[expose] def wf_5_s21 : List WInstr := [.local_get 1, .local_get 12, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 1, .br 1]

@[expose] def wf_5_s22 : List WInstr := [.local_get 11, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 6, .i32_const 1#32, .binop .i32 .shr_u, .local_get 6, .binop .i32 .add,
  .local_set 1, .br 1]

@[expose] def wf_5_s23 : List WInstr := [.block (.empty) (wf_5_s21), .block (.empty) (wf_5_s22),
  .local_get 11, .i32_const 1#32, .binop .i32 .shr_u, .local_set 1]

@[expose] def wf_5_s24 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_tee 1, .local_get 0, .load .i32 .w32 false ⟨44, 2⟩, .relop .i32 .ne, .br_if 0,
  .local_get 1, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 12, .binop .i32 .sub,
  .local_tee 11, .i32_const 4294967292#32, .relop .i32 .eq, .br_if 0, .local_get 11,
  .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .i32_const 1#32, .binop .i32 .add,
  .local_set 2, .block (.empty) (wf_5_s23), .local_get 0, .local_get 12, .local_get 1,
  .local_get 2, .local_get 1, .local_get 2, .relop .i32 .gt_u, .select, .i32_const 2#32,
  .binop .i32 .shl, .local_tee 2, .call 303, .local_tee 1, .store .i32 .w32 ⟨36, 2⟩,
  .local_get 0, .local_get 1, .local_get 2, .binop .i32 .add, .store .i32 .w32 ⟨44, 2⟩,
  .local_get 1, .local_get 11, .binop .i32 .add, .local_set 1]

@[expose] def wf_5_s25 : List WInstr := [.block (.empty) (wf_5_s20), .local_get 5,
  .i32_const 1#32, .binop .i32 .and, .local_set 10, .local_get 4, .local_get 5, .i32_const 1#32,
  .binop .i32 .shl, .i32_const 4294967292#32, .binop .i32 .and, .binop .i32 .add,
  .load .i32 .w32 false ⟨0, 2⟩, .local_set 5, .block (.empty) (wf_5_s24), .local_get 1,
  .local_get 5, .i32_const 1#32, .binop .i32 .shl, .local_get 10, .binop .i32 .or,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_5_s26 : List WInstr := [.local_get 8, .load .i32 .w32 false ⟨0, 2⟩,
  .local_set 5, .block (.empty) (wf_5_s25), .local_get 0, .local_get 1, .i32_const 4#32,
  .binop .i32 .add, .store .i32 .w32 ⟨40, 2⟩, .local_get 8, .i32_const 4#32, .binop .i32 .add,
  .local_tee 8, .local_get 9, .relop .i32 .ne, .br_if 0]

@[expose] def wf_5_s27 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 8, .local_get 1, .load .i32 .w32 false ⟨20, 2⟩, .local_tee 9, .relop .i32 .eq,
  .br_if 0, .local_get 2, .i32_const 2#32, .relop .i32 .ne, .local_set 7,
  .loop (.empty) (wf_5_s26)]

@[expose] def wf_5_s28 : List WInstr := [.local_get 4, .eqz .i32, .br_if 0, .local_get 4,
  .call 292]

@[expose] def wf_5_s29 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 48#32, .binop .i32 .sub, .local_tee 3, .local_set 13, .i32_const 1020#32,
  .local_get 13, .store .i32 .w32 ⟨0, 2⟩, .i32_const 0#32, .local_set 4,
  .block (.empty) (wf_5_s0), .local_get 0, .i32_const 0#32, .i32_const 16#32, .call 303,
  .local_tee 5, .store .i32 .w32 ⟨12, 2⟩, .local_get 5, .i32_const 4294967295#32,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨16, 2⟩, .i32_const 0#32, .i32_const 16#32, .call 303, .local_tee 5,
  .i32_const 0#32, .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 5,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 5, .i32_const 16#32, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 5, .i32_const 4#32, .binop .i32 .add,
  .store .i32 .w32 ⟨52, 2⟩, .i32_const 1#32, .local_set 6, .local_get 0, .local_get 1,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 1, .load .i32 .w32 false ⟨4, 2⟩, .binop .i32 .sub,
  .i32_const 3#32, .binop .i32 .shr_s, .local_tee 5, .i32_const 1#32, .binop .i32 .add,
  .local_get 5, .local_get 1, .load .i32 .w32 false ⟨0, 2⟩, .binop .i32 .add, .local_tee 5,
  .i32_const 2#32, .binop .i32 .add, .call 6, .block (.empty) (wf_5_s1),
  .block (.empty) (wf_5_s4), .i32_const 1#32, .local_set 11, .i32_const 1#32, .local_set 7,
  .block (.empty) (wf_5_s6), .block (.empty) (wf_5_s8), .block (.empty) (wf_5_s10)]

@[expose] def wf_5_s30 : List WInstr := [.block (.empty) (wf_5_s15), .block (.empty) (wf_5_s27),
  .block (.empty) (wf_5_s28), .local_get 3, .i32_const 48#32, .binop .i32 .add, .local_set 13,
  .i32_const 1020#32, .local_get 13, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_5_s31 : List WInstr :=
  wf_5_s29 ++ wf_5_s30

@[expose] def wf_5 : WFunc where
  name := "wasm_fn_4"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := wf_5_s31

@[expose] def wf_6_s0 : List WInstr := [.local_get 1, .local_get 0,
  .load .i32 .w32 false ⟨8, 2⟩, .local_get 0, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 3,
  .binop .i32 .sub, .i32_const 24#32, .binop .i32 .div_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨4, 2⟩, .local_set 4, .local_get 0, .local_get 3,
  .local_get 1, .i32_const 24#32, .binop .i32 .mul, .local_tee 5, .call 303, .local_tee 1,
  .store .i32 .w32 ⟨0, 2⟩, .local_get 0, .local_get 1, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 0, .local_get 1, .local_get 4, .local_get 3,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨4, 2⟩]

@[expose] def wf_6_s1 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨20, 2⟩, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 1,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨16, 2⟩, .local_set 4, .local_get 0, .local_get 1,
  .local_get 2, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 3,
  .store .i32 .w32 ⟨12, 2⟩, .local_get 0, .local_get 3, .local_get 5, .binop .i32 .add,
  .store .i32 .w32 ⟨20, 2⟩, .local_get 0, .local_get 3, .local_get 4, .local_get 1,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨16, 2⟩]

@[expose] def wf_6_s2 : List WInstr := [.local_get 2, .local_get 0,
  .load .i32 .w32 false ⟨56, 2⟩, .local_get 0, .load .i32 .w32 false ⟨48, 2⟩, .local_tee 1,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .le_u, .br_if 0,
  .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_set 3, .local_get 0, .local_get 1,
  .local_get 2, .i32_const 2#32, .binop .i32 .shl, .local_tee 4, .call 303, .local_tee 2,
  .store .i32 .w32 ⟨48, 2⟩, .local_get 0, .local_get 2, .local_get 4, .binop .i32 .add,
  .store .i32 .w32 ⟨56, 2⟩, .local_get 0, .local_get 2, .local_get 3, .local_get 1,
  .binop .i32 .sub, .binop .i32 .add, .store .i32 .w32 ⟨52, 2⟩]

@[expose] def wf_6_s3 : List WInstr := [.block (.empty) (wf_6_s0), .block (.empty) (wf_6_s1),
  .block (.empty) (wf_6_s2)]

@[expose] def wf_6 : WFunc where
  name := "wasm_fn_5"
  typeIdx := 5
  locals := [.i32, .i32, .i32]
  body := wf_6_s3

@[expose] def wf_7_s0 : List WInstr := [.local_get 6, .eqz .i32, .br_if 0, .local_get 7,
  .i32_const 255#32, .local_get 6, .memory_fill]

@[expose] def wf_7_s1 : List WInstr := [.local_get 7, .local_get 4,
  .load .i32 .w32 false ⟨0, 2⟩, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add,
  .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .local_get 4, .i32_const 4#32, .binop .i32 .add,
  .local_set 4, .local_get 5, .i32_const 2#32, .binop .i32 .add, .local_set 5, .local_get 8,
  .i32_const 4294967295#32, .binop .i32 .add, .local_tee 8, .br_if 0]

@[expose] def wf_7_s2 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨28, 2⟩,
  .local_tee 5, .local_get 0, .load .i32 .w32 false ⟨24, 2⟩, .local_tee 4, .relop .i32 .eq,
  .br_if 0, .local_get 5, .local_get 4, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s,
  .local_set 8, .i32_const 2#32, .local_set 5, .loop (.empty) (wf_7_s1)]

@[expose] def wf_7_s3 : List WInstr := [.local_get 10, .br_if 0, .local_get 5, .i32_const 2#32,
  .relop .i32 .lt_u, .br_if 1]

@[expose] def wf_7_s4 : List WInstr := [.local_get 9, .i32_const 2#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 15, .local_get 2, .relop .i32 .eq, .br_if 2]

@[expose] def wf_7_s5 : List WInstr := [.local_get 3, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 9, .local_get 0, .load .i32 .w32 false ⟨52, 2⟩, .local_get 0,
  .load .i32 .w32 false ⟨48, 2⟩, .local_tee 6, .binop .i32 .sub, .i32_const 2#32,
  .binop .i32 .shr_s, .relop .i32 .ge_u, .br_if 0, .local_get 6, .local_get 9, .i32_const 2#32,
  .binop .i32 .shl, .binop .i32 .add, .local_get 5, .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_7_s6 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 15, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 16, .binop .i32 .sub,
  .local_tee 2, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 6, .local_get 14,
  .relop .i32 .ge_u, .br_if 0, .local_get 7, .local_get 2, .binop .i32 .add, .local_set 11,
  .br 1]

@[expose] def wf_7_s7 : List WInstr := [.local_get 6, .local_get 12, .local_get 7,
  .binop .i32 .sub, .local_tee 14, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 17,
  .relop .i32 .gt_u, .br_if 0, .local_get 11, .local_set 6, .br 1]

@[expose] def wf_7_s8 : List WInstr := [.local_get 12, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 14, .br 1]

@[expose] def wf_7_s9 : List WInstr := [.local_get 14, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u, .local_get 17, .binop .i32 .add,
  .local_set 14, .br 1]

@[expose] def wf_7_s10 : List WInstr := [.block (.empty) (wf_7_s8), .block (.empty) (wf_7_s9),
  .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_set 14]

@[expose] def wf_7_s11 : List WInstr := [.block (.empty) (wf_7_s7), .block (.empty) (wf_7_s10),
  .local_get 7, .local_get 14, .local_get 6, .local_get 14, .local_get 6, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6, .call 303, .local_tee 7,
  .local_get 6, .binop .i32 .add, .local_set 12, .local_get 7, .local_get 13, .binop .i32 .add,
  .local_set 6]

@[expose] def wf_7_s12 : List WInstr := [.local_get 9, .local_get 14, .relop .i32 .lt_u,
  .br_if 0, .block (.empty) (wf_7_s6), .local_get 6, .local_get 14, .relop .i32 .le_u, .br_if 0,
  .block (.empty) (wf_7_s11), .local_get 6, .local_get 7, .local_get 2, .binop .i32 .add,
  .local_tee 11, .relop .i32 .eq, .br_if 0, .local_get 7, .local_get 15, .binop .i32 .add,
  .local_get 6, .local_get 16, .binop .i32 .add, .binop .i32 .sub, .i32_const 4294967292#32,
  .binop .i32 .add, .i32_const 4294967292#32, .binop .i32 .and, .i32_const 4#32,
  .binop .i32 .add, .local_tee 2, .eqz .i32, .br_if 0, .local_get 6, .i32_const 255#32,
  .local_get 2, .memory_fill]

@[expose] def wf_7_s13 : List WInstr := [.local_get 9, .i32_const 1#32, .binop .i32 .shr_u,
  .local_tee 6, .local_get 11, .local_get 7, .binop .i32 .sub, .local_tee 13, .i32_const 2#32,
  .binop .i32 .shr_s, .local_tee 14, .relop .i32 .ge_u, .br_if 0, .local_get 7, .local_get 6,
  .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩,
  .local_tee 15, .i32_const 4294967295#32, .relop .i32 .eq, .br_if 1, .block (.empty) (wf_7_s4),
  .local_get 3, .local_get 9, .store .i32 .w32 ⟨28, 2⟩, .local_get 3, .local_get 9,
  .store .i32 .w32 ⟨24, 2⟩, .local_get 3, .local_get 3, .i32_const 24#32, .binop .i32 .add,
  .store .i32 .w32 ⟨8, 2⟩, .local_get 3, .i32_const 2#32, .store .i32 .w32 ⟨12, 2⟩,
  .local_get 3, .local_get 3, .load .i64 .w64 false ⟨8, 2⟩, .store .i64 .w64 ⟨0, 3⟩,
  .local_get 3, .i32_const 16#32, .binop .i32 .add, .local_get 0, .i32_const 0#32, .local_get 3,
  .call 2, .block (.empty) (wf_7_s5), .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_get 4,
  .binop .i32 .add, .local_get 9, .i32_const 1#32, .binop .i32 .shl, .store .i32 .w32 ⟨0, 2⟩,
  .block (.empty) (wf_7_s12), .local_get 7, .local_get 9, .i32_const 2#32, .binop .i32 .shl,
  .binop .i32 .add, .local_get 5, .store .i32 .w32 ⟨0, 2⟩, .br 2]

@[expose] def wf_7_s14 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨16, 2⟩,
  .local_tee 15, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩, .local_tee 16, .binop .i32 .sub,
  .local_tee 9, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 5, .local_get 14,
  .relop .i32 .ge_u, .br_if 0, .local_get 7, .local_get 9, .binop .i32 .add, .local_set 11,
  .br 1]

@[expose] def wf_7_s15 : List WInstr := [.local_get 5, .local_get 12, .local_get 7,
  .binop .i32 .sub, .local_tee 14, .i32_const 2#32, .binop .i32 .shr_s, .local_tee 17,
  .relop .i32 .gt_u, .br_if 0, .local_get 11, .local_set 5, .br 1]

@[expose] def wf_7_s16 : List WInstr := [.local_get 12, .local_get 7, .relop .i32 .ne, .br_if 0,
  .i32_const 4#32, .local_set 14, .br 1]

@[expose] def wf_7_s17 : List WInstr := [.local_get 14, .i32_const 65536#32, .relop .i32 .lt_u,
  .br_if 0, .local_get 17, .i32_const 1#32, .binop .i32 .shr_u, .local_get 17, .binop .i32 .add,
  .local_set 14, .br 1]

@[expose] def wf_7_s18 : List WInstr := [.block (.empty) (wf_7_s16), .block (.empty) (wf_7_s17),
  .local_get 14, .i32_const 1#32, .binop .i32 .shr_u, .local_set 14]

@[expose] def wf_7_s19 : List WInstr := [.block (.empty) (wf_7_s15), .block (.empty) (wf_7_s18),
  .local_get 7, .local_get 14, .local_get 5, .local_get 14, .local_get 5, .relop .i32 .gt_u,
  .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 5, .call 303, .local_tee 7,
  .local_get 5, .binop .i32 .add, .local_set 12, .local_get 7, .local_get 13, .binop .i32 .add,
  .local_set 5]

@[expose] def wf_7_s20 : List WInstr := [.block (.empty) (wf_7_s13), .block (.empty) (wf_7_s14),
  .local_get 5, .local_get 14, .relop .i32 .le_u, .br_if 0, .block (.empty) (wf_7_s19),
  .local_get 5, .local_get 7, .local_get 9, .binop .i32 .add, .local_tee 11, .relop .i32 .eq,
  .br_if 0, .local_get 7, .local_get 15, .binop .i32 .add, .local_get 5, .local_get 16,
  .binop .i32 .add, .binop .i32 .sub, .i32_const 4294967292#32, .binop .i32 .add,
  .i32_const 4294967292#32, .binop .i32 .and, .i32_const 4#32, .binop .i32 .add, .local_tee 9,
  .eqz .i32, .br_if 0, .local_get 5, .i32_const 255#32, .local_get 9, .memory_fill]

@[expose] def wf_7_s21 : List WInstr := [.block (.empty) (wf_7_s3), .local_get 9, .local_get 4,
  .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_tee 9, .i32_const 1#32,
  .binop .i32 .and, .local_get 5, .binop .i32 .xor, .local_set 2, .block (.empty) (wf_7_s20),
  .local_get 7, .local_get 6, .i32_const 2#32, .binop .i32 .shl, .binop .i32 .add, .local_get 2,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_7_s22 : List WInstr := [.local_get 1, .load .i32 .w32 false ⟨16, 2⟩,
  .local_get 4, .binop .i32 .add, .load .i32 .w32 false ⟨0, 2⟩, .local_set 5,
  .block (.empty) (wf_7_s21), .local_get 4, .i32_const 4#32, .binop .i32 .add, .local_set 4,
  .local_get 8, .i32_const 1#32, .binop .i32 .add, .local_tee 8, .local_get 0,
  .load .i32 .w32 false ⟨40, 2⟩, .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 9,
  .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_s, .relop .i32 .lt_u, .br_if 0]

@[expose] def wf_7_s23 : List WInstr := [.local_get 0, .load .i32 .w32 false ⟨40, 2⟩,
  .local_get 0, .load .i32 .w32 false ⟨36, 2⟩, .local_tee 9, .relop .i32 .eq, .br_if 0,
  .local_get 2, .i32_const 2#32, .relop .i32 .ne, .local_set 10, .i32_const 0#32, .local_set 4,
  .i32_const 0#32, .local_set 8, .local_get 7, .local_get 6, .binop .i32 .add, .local_tee 11,
  .local_set 12, .loop (.empty) (wf_7_s22), .local_get 7, .eqz .i32, .br_if 1]

@[expose] def wf_7_s24 : List WInstr := [.block (.empty) (wf_7_s23), .local_get 7, .call 292]

@[expose] def wf_7_s25 : List WInstr := [.i32_const 1020#32, .load .i32 .w32 false ⟨0, 2⟩,
  .i32_const 32#32, .binop .i32 .sub, .local_tee 3, .local_set 18, .i32_const 1020#32,
  .local_get 18, .store .i32 .w32 ⟨0, 2⟩, .i32_const 1#32, .local_get 0,
  .load .i32 .w32 false ⟨16, 2⟩, .local_tee 4, .local_get 0, .load .i32 .w32 false ⟨12, 2⟩,
  .local_tee 5, .binop .i32 .sub, .i32_const 2#32, .binop .i32 .shr_u, .local_get 4,
  .local_get 5, .relop .i32 .eq, .select, .i32_const 2#32, .binop .i32 .shl, .local_tee 6,
  .call 289, .local_set 7, .block (.empty) (wf_7_s0), .local_get 7, .i32_const 0#32,
  .store .i32 .w32 ⟨0, 2⟩, .block (.empty) (wf_7_s2), .block (.empty) (wf_7_s24), .local_get 3,
  .i32_const 32#32, .binop .i32 .add, .local_set 18, .i32_const 1020#32, .local_get 18,
  .store .i32 .w32 ⟨0, 2⟩]

@[expose] def wf_7 : WFunc where
  name := "wasm_fn_6"
  typeIdx := 5
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
    .i32, .i32]
  body := wf_7_s25

@[expose] def funcsS00 : List WFunc := [wf_0, wf_1, wf_2, wf_3, wf_4, wf_5, wf_6, wf_7]

end LeanQbe.T.Examples.Arisca.Build.GuestWmS00
