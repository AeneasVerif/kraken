module

public import LeanQbe.T.Wasm.Ast

/-! # Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 0) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.WasmShowcase

open LeanQbe.T.Wasm

@[expose] public section

def lz4CoreFn0 : WFunc :=
  { name := "__init_data"
    typeIdx := 0
    locals := []
    body := [
      .i32_const (0x3fc#32), .i32_const (0x9000#32),
      .store .i32 .w32 { offset := 0, align := 2 }, .i32_const (0x3f8#32), .i32_const (0x1#32),
      .store .i32 .w32 { offset := 0, align := 2 }
    ] }

/-- One-shot `__init_data` guard prepended to non-isolated entry points. -/
def lz4InitGuard : WInstr :=
  .block (.empty) [
    .i32_const (0x3f8#32), .load .i32 .w32 false { offset := 0, align := 2 }, .br_if 0,
    .call 0
  ]

/-- Stack-pointer reset sequence (`0x3fc := 0x9000`) for non-isolated entry points. -/
def lz4SpReset : List WInstr :=
  [.i32_const (0x3fc#32), .i32_const (0x9000#32),
   .store .i32 .w32 { offset := 0, align := 2 }]

/-- Shared inner body of `lz4_compress_block` across standard and isolated-aux builds. -/
def lz4CompressCore : WInstr :=
      .block (.empty) [
        .block (.empty) [
          .local_get 1, .br_if 0, .i32_const (0#32), .local_set 5, .br 1
        ],
        .i32_const (0xffffffff#32), .local_set 5, .local_get 1, .i32_const (0x7e000000#32),
        .relop .i32 .gt_u, .br_if 0, .local_get 3, .i32_const (0x7e000000#32),
        .relop .i32 .gt_u, .br_if 0, .local_get 4, .local_set 6, .i32_const (0xfffffffe#32),
        .local_set 7,
        .loop (.empty) [
          .local_get 6, .i64_const (0#64), .store .i64 .w64 { offset := 0, align := 3 },
          .local_get 6, .i32_const (0x38#32), .binop .i32 .add, .i64_const (0#64),
          .store .i64 .w64 { offset := 0, align := 3 }, .local_get 6, .i32_const (0x30#32),
          .binop .i32 .add, .i64_const (0#64), .store .i64 .w64 { offset := 0, align := 3 },
          .local_get 6, .i32_const (0x28#32), .binop .i32 .add, .i64_const (0#64),
          .store .i64 .w64 { offset := 0, align := 3 }, .local_get 6, .i32_const (0x20#32),
          .binop .i32 .add, .i64_const (0#64), .store .i64 .w64 { offset := 0, align := 3 },
          .local_get 6, .i32_const (0x18#32), .binop .i32 .add, .i64_const (0#64),
          .store .i64 .w64 { offset := 0, align := 3 }, .local_get 6, .i32_const (0x10#32),
          .binop .i32 .add, .i64_const (0#64), .store .i64 .w64 { offset := 0, align := 3 },
          .local_get 6, .i32_const (0x8#32), .binop .i32 .add, .i64_const (0#64),
          .store .i64 .w64 { offset := 0, align := 3 }, .local_get 6, .i32_const (0x40#32),
          .binop .i32 .add, .local_set 6, .local_get 7, .i32_const (0x10#32), .binop .i32 .add,
          .local_tee 7, .i32_const (0xffe#32), .relop .i32 .lt_u, .br_if 0
        ],
        .local_get 2, .local_get 3, .binop .i32 .add, .local_set 8, .local_get 0, .local_get 1,
        .binop .i32 .add, .local_set 9,
        .block (.empty) [
          .block (.empty) [
            .local_get 1, .i32_const (0xc#32), .relop .i32 .gt_u, .br_if 0, .local_get 2,
            .local_set 10, .local_get 0, .local_set 11, .br 1
          ],
          .local_get 9, .i32_const (0xfffffffb#32), .binop .i32 .add, .local_set 12,
          .local_get 4, .local_get 0, .load .i32 .w32 false {}, .i32_const (0x9e3779b1#32),
          .binop .i32 .mul, .i32_const (0x12#32), .binop .i32 .shr_u, .i32_const (0x3ffc#32),
          .binop .i32 .and, .binop .i32 .add, .i32_const (0x1#32),
          .store .i32 .w32 { offset := 0, align := 2 }, .i32_const (0x1#32), .local_get 0,
          .binop .i32 .sub, .local_set 13, .local_get 0, .i32_const (0x1#32), .binop .i32 .add,
          .local_set 6, .local_get 9, .i32_const (0xfffffff4#32), .binop .i32 .add,
          .local_set 14, .local_get 0, .local_set 11, .local_get 2, .local_set 10,
          .loop (.empty) [
            .local_get 6, .local_get 14, .relop .i32 .gt_u, .br_if 1, .i32_const (0x1#32),
            .local_set 1, .local_get 6, .i32_const (0x1#32), .binop .i32 .add, .local_set 3,
            .i32_const (0x41#32), .local_set 5,
            .block (.empty) [
              .block (.empty) [
                .loop (.empty) [
                  .local_get 6, .local_set 7, .local_get 3, .local_set 6, .local_get 1,
                  .local_set 15, .local_get 5, .local_set 1, .local_get 4, .local_get 7,
                  .load .i32 .w32 false {}, .local_tee 16, .i32_const (0x9e3779b1#32),
                  .binop .i32 .mul, .i32_const (0x12#32), .binop .i32 .shr_u,
                  .i32_const (0x3ffc#32), .binop .i32 .and, .binop .i32 .add, .local_tee 5,
                  .load .i32 .w32 false { offset := 0, align := 2 }, .local_set 3, .local_get 5,
                  .local_get 7, .local_get 13, .binop .i32 .add,
                  .store .i32 .w32 { offset := 0, align := 2 },
                  .block (.empty) [
                    .local_get 3, .eqz .i32, .br_if 0, .local_get 7, .local_get 0, .local_get 3,
                    .binop .i32 .add, .local_tee 5, .i32_const (0xffffffff#32),
                    .binop .i32 .add, .local_tee 3, .binop .i32 .sub, .i32_const (0xffff#32),
                    .relop .i32 .gt_u, .br_if 0, .local_get 3, .load .i32 .w32 false {},
                    .local_get 16, .relop .i32 .ne, .br_if 0,
                    .block (.empty) [
                      .local_get 3, .local_get 0, .relop .i32 .gt_u, .br_if 0, .local_get 7,
                      .local_set 17, .br 4
                    ],
                    .block (.empty) [
                      .local_get 7, .local_get 11, .relop .i32 .gt_u, .br_if 0, .local_get 7,
                      .local_set 17, .br 4
                    ],
                    .i32_const (0#32), .local_set 6, .br 2
                  ],
                  .local_get 1, .i32_const (0x1#32), .binop .i32 .add, .local_set 5,
                  .local_get 1, .i32_const (0x6#32), .binop .i32 .shr_u, .local_set 1,
                  .local_get 6, .local_get 15, .binop .i32 .add, .local_set 3, .local_get 6,
                  .local_get 14, .relop .i32 .le_u, .br_if 0, .br 4
                ]
              ],
              .block (.empty) [
                .block (.empty) [
                  .loop (.empty) [
                    .local_get 7, .local_get 6, .binop .i32 .add, .local_tee 17,
                    .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 3,
                    .load .i32 .w8 false {}, .local_get 5, .local_get 6, .binop .i32 .add,
                    .local_tee 15, .i32_const (0xfffffffe#32), .binop .i32 .add, .local_tee 1,
                    .load .i32 .w8 false {}, .relop .i32 .ne, .br_if 1, .local_get 6,
                    .i32_const (0xffffffff#32), .binop .i32 .add, .local_set 6, .local_get 1,
                    .local_get 0, .relop .i32 .le_u, .br_if 2, .local_get 3, .local_get 11,
                    .relop .i32 .le_u, .br_if 2, .br 0
                  ]
                ],
                .local_get 15, .i32_const (0xffffffff#32), .binop .i32 .add, .local_set 3, .br 1
              ],
              .local_get 7, .local_get 6, .binop .i32 .add, .local_set 17, .local_get 5,
              .local_get 6, .binop .i32 .add, .i32_const (0xffffffff#32), .binop .i32 .add,
              .local_set 3
            ],
            .i32_const (0xffffffff#32), .local_set 5, .local_get 10, .local_get 8,
            .relop .i32 .ge_u, .br_if 2, .local_get 10, .i32_const (0x1#32), .binop .i32 .add,
            .local_set 7,
            .block (.empty) [
              .block (.empty) [
                .local_get 17, .local_get 11, .binop .i32 .sub, .local_tee 18,
                .i32_const (0xf#32), .relop .i32 .lt_u, .br_if 0, .local_get 10,
                .i32_const (0xf0#32), .store .i32 .w8 {},
                .block (.empty) [
                  .local_get 18, .i32_const (0xfffffff1#32), .binop .i32 .add, .local_tee 6,
                  .i32_const (0xff#32), .relop .i32 .lt_u, .br_if 0,
                  .loop (.empty) [
                    .local_get 7, .local_get 8, .relop .i32 .ge_u, .br_if 6, .local_get 7,
                    .i32_const (0xff#32), .store .i32 .w8 {}, .local_get 7, .i32_const (0x1#32),
                    .binop .i32 .add, .local_set 7, .local_get 6, .i32_const (0xffffff01#32),
                    .binop .i32 .add, .local_tee 6, .i32_const (0xfe#32), .relop .i32 .gt_u,
                    .br_if 0
                  ]
                ],
                .local_get 7, .local_get 8, .relop .i32 .ge_u, .br_if 4, .local_get 7,
                .local_get 6, .store .i32 .w8 {}, .local_get 7, .i32_const (0x1#32),
                .binop .i32 .add, .local_set 7, .br 1
              ],
              .local_get 10, .local_get 18, .i32_const (0x4#32), .binop .i32 .shl,
              .store .i32 .w8 {}
            ],
            .local_get 18, .local_get 8, .local_get 7, .binop .i32 .sub, .relop .i32 .gt_u,
            .br_if 2, .i32_const (0#32), .local_set 1,
            .block (.empty) [
              .local_get 18, .i32_const (0x8#32), .relop .i32 .lt_u, .br_if 0,
              .i32_const (0#32), .local_set 1,
              .loop (.empty) [
                .local_get 7, .local_get 1, .local_tee 6, .binop .i32 .add, .local_get 11,
                .local_get 6, .binop .i32 .add, .load .i64 .w64 false {}, .store .i64 .w64 {},
                .local_get 6, .i32_const (0x8#32), .binop .i32 .add, .local_set 1, .local_get 6,
                .i32_const (0x10#32), .binop .i32 .add, .local_get 18, .relop .i32 .le_u,
                .br_if 0
              ]
            ],
            .block (.empty) [
              .local_get 1, .local_get 18, .relop .i32 .ge_u, .br_if 0, .local_get 1,
              .local_set 6,
              .block (.empty) [
                .local_get 17, .local_get 11, .binop .i32 .sub, .i32_const (0x3#32),
                .binop .i32 .and, .local_tee 15, .eqz .i32, .br_if 0, .local_get 1,
                .local_set 6,
                .loop (.empty) [
                  .local_get 7, .local_get 6, .binop .i32 .add, .local_get 11, .local_get 6,
                  .binop .i32 .add, .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 6,
                  .i32_const (0x1#32), .binop .i32 .add, .local_set 6, .local_get 15,
                  .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 15, .br_if 0
                ]
              ],
              .local_get 7, .local_set 16, .local_get 18, .local_set 19, .local_get 1,
              .local_get 17, .binop .i32 .sub, .local_get 11, .binop .i32 .add,
              .i32_const (0xfffffffc#32), .relop .i32 .gt_u, .br_if 0,
              .loop (.empty) [
                .local_get 16, .local_get 6, .binop .i32 .add, .local_tee 1, .local_get 11,
                .local_get 6, .binop .i32 .add, .local_tee 15, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x1#32), .binop .i32 .add,
                .local_get 15, .i32_const (0x1#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x2#32), .binop .i32 .add,
                .local_get 15, .i32_const (0x2#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x3#32), .binop .i32 .add,
                .local_get 15, .i32_const (0x3#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 11, .i32_const (0x4#32), .binop .i32 .add,
                .local_set 11, .local_get 16, .i32_const (0x4#32), .binop .i32 .add,
                .local_set 16, .local_get 6, .local_get 19, .i32_const (0xfffffffc#32),
                .binop .i32 .add, .local_tee 19, .relop .i32 .ne, .br_if 0
              ]
            ],
            .local_get 8, .local_get 7, .local_get 18, .binop .i32 .add, .local_tee 6,
            .binop .i32 .sub, .i32_const (0x2#32), .relop .i32 .lt_u, .br_if 2, .local_get 17,
            .local_set 11,
            .loop (.empty) [
              .local_get 6, .local_get 11, .local_get 3, .binop .i32 .sub, .store .i32 .w16 {},
              .local_get 3, .i32_const (0x4#32), .binop .i32 .add, .local_set 7, .local_get 6,
              .i32_const (0x2#32), .binop .i32 .add, .local_set 3, .local_get 11,
              .i32_const (0x4#32), .binop .i32 .add, .local_tee 15, .local_set 6,
              .block (.empty) [
                .loop (.empty) [
                  .block (.empty) [
                    .local_get 6, .i32_const (0x8#32), .binop .i32 .add, .local_tee 1,
                    .local_get 12, .relop .i32 .le_u, .br_if 0,
                    .block (.empty) [
                      .local_get 6, .local_get 12, .relop .i32 .lt_u, .br_if 0, .local_get 6,
                      .local_set 11, .br 3
                    ],
                    .i32_const (0#32), .local_set 1,
                    .loop (.empty) [
                      .local_get 6, .local_get 1, .binop .i32 .add, .local_tee 11,
                      .load .i32 .w8 false {}, .local_get 7, .local_get 1, .binop .i32 .add,
                      .load .i32 .w8 false {}, .relop .i32 .ne, .br_if 3, .local_get 6,
                      .local_get 1, .i32_const (0x1#32), .binop .i32 .add, .local_tee 1,
                      .binop .i32 .add, .local_tee 11, .local_get 12, .relop .i32 .lt_u,
                      .br_if 0, .br 3
                    ]
                  ],
                  .local_get 7, .load .i64 .w64 false {}, .local_set 20, .local_get 6,
                  .load .i64 .w64 false {}, .local_set 21, .local_get 7, .i32_const (0x8#32),
                  .binop .i32 .add, .local_set 7, .local_get 1, .local_set 6, .local_get 21,
                  .local_get 20, .relop .i64 .eq, .br_if 0
                ],
                .local_get 1, .local_get 20, .local_get 21, .binop .i64 .xor, .unop .i64 .ctz,
                .wrap_i64, .i32_const (0x3#32), .binop .i32 .shr_u, .binop .i32 .add,
                .i32_const (0xfffffff8#32), .binop .i32 .add, .local_set 11
              ],
              .local_get 10, .load .i32 .w8 false {}, .local_set 6,
              .block (.empty) [
                .block (.empty) [
                  .local_get 11, .local_get 15, .binop .i32 .sub, .local_tee 7,
                  .i32_const (0xf#32), .relop .i32 .lt_u, .br_if 0, .local_get 10, .local_get 6,
                  .i32_const (0xf#32), .binop .i32 .or, .store .i32 .w8 {},
                  .block (.empty) [
                    .local_get 7, .i32_const (0xfffffff1#32), .binop .i32 .add, .local_tee 6,
                    .i32_const (0xff#32), .relop .i32 .lt_u, .br_if 0,
                    .loop (.empty) [
                      .local_get 3, .local_get 8, .relop .i32 .ge_u, .br_if 7, .local_get 3,
                      .i32_const (0xff#32), .store .i32 .w8 {}, .local_get 3,
                      .i32_const (0x1#32), .binop .i32 .add, .local_set 3, .local_get 6,
                      .i32_const (0xffffff01#32), .binop .i32 .add, .local_tee 6,
                      .i32_const (0xfe#32), .relop .i32 .gt_u, .br_if 0
                    ]
                  ],
                  .local_get 3, .local_get 8, .relop .i32 .ge_u, .br_if 5, .local_get 3,
                  .local_get 6, .store .i32 .w8 {}, .local_get 3, .i32_const (0x1#32),
                  .binop .i32 .add, .local_set 10, .br 1
                ],
                .local_get 10, .local_get 6, .local_get 7, .binop .i32 .or, .store .i32 .w8 {},
                .local_get 3, .local_set 10
              ],
              .local_get 11, .local_get 14, .relop .i32 .gt_u, .br_if 2, .local_get 4,
              .local_get 11, .i32_const (0xfffffffe#32), .binop .i32 .add, .local_tee 6,
              .load .i32 .w32 false {}, .i32_const (0x9e3779b1#32), .binop .i32 .mul,
              .i32_const (0x12#32), .binop .i32 .shr_u, .i32_const (0x3ffc#32),
              .binop .i32 .and, .binop .i32 .add, .local_get 6, .local_get 13, .binop .i32 .add,
              .store .i32 .w32 { offset := 0, align := 2 }, .local_get 4, .local_get 11,
              .load .i32 .w32 false {}, .local_tee 1, .i32_const (0x9e3779b1#32),
              .binop .i32 .mul, .i32_const (0x12#32), .binop .i32 .shr_u,
              .i32_const (0x3ffc#32), .binop .i32 .and, .binop .i32 .add, .local_tee 7,
              .load .i32 .w32 false { offset := 0, align := 2 }, .local_set 6, .local_get 7,
              .local_get 11, .local_get 13, .binop .i32 .add,
              .store .i32 .w32 { offset := 0, align := 2 },
              .block (.empty) [
                .local_get 6, .eqz .i32, .br_if 0, .local_get 11, .local_get 0, .local_get 6,
                .binop .i32 .add, .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 3,
                .binop .i32 .sub, .i32_const (0xffff#32), .relop .i32 .gt_u, .br_if 0,
                .local_get 3, .load .i32 .w32 false {}, .local_get 1, .relop .i32 .ne, .br_if 0,
                .local_get 10, .local_get 8, .relop .i32 .ge_u, .br_if 4, .local_get 10,
                .i32_const (0#32), .store .i32 .w8 {}, .local_get 8, .local_get 10,
                .i32_const (0x1#32), .binop .i32 .add, .local_tee 6, .binop .i32 .sub,
                .i32_const (0x2#32), .relop .i32 .ge_u, .br_if 1, .br 4
              ]
            ],
            .local_get 11, .i32_const (0x1#32), .binop .i32 .add, .local_tee 6, .local_get 14,
            .relop .i32 .le_u, .br_if 0
          ]
        ],
        .i32_const (0xffffffff#32), .local_set 5, .local_get 10, .local_get 8,
        .relop .i32 .ge_u, .br_if 0, .local_get 10, .i32_const (0x1#32), .binop .i32 .add,
        .local_set 6,
        .block (.empty) [
          .block (.empty) [
            .local_get 9, .local_get 11, .binop .i32 .sub, .local_tee 15, .i32_const (0xf#32),
            .relop .i32 .lt_u, .br_if 0, .local_get 10, .i32_const (0xf0#32),
            .store .i32 .w8 {},
            .block (.empty) [
              .local_get 15, .i32_const (0xfffffff1#32), .binop .i32 .add, .local_tee 7,
              .i32_const (0xff#32), .relop .i32 .lt_u, .br_if 0,
              .loop (.empty) [
                .local_get 6, .local_get 8, .relop .i32 .ge_u, .br_if 4, .local_get 6,
                .i32_const (0xff#32), .store .i32 .w8 {}, .local_get 6, .i32_const (0x1#32),
                .binop .i32 .add, .local_set 6, .local_get 7, .i32_const (0xffffff01#32),
                .binop .i32 .add, .local_tee 7, .i32_const (0xfe#32), .relop .i32 .gt_u,
                .br_if 0
              ]
            ],
            .local_get 6, .local_get 8, .relop .i32 .ge_u, .br_if 2, .local_get 6, .local_get 7,
            .store .i32 .w8 {}, .local_get 6, .i32_const (0x1#32), .binop .i32 .add,
            .local_set 6, .br 1
          ],
          .local_get 10, .local_get 15, .i32_const (0x4#32), .binop .i32 .shl,
          .store .i32 .w8 {}
        ],
        .local_get 15, .local_get 8, .local_get 6, .binop .i32 .sub, .relop .i32 .gt_u,
        .br_if 0, .i32_const (0#32), .local_set 3,
        .block (.empty) [
          .local_get 15, .i32_const (0x8#32), .relop .i32 .lt_u, .br_if 0, .i32_const (0#32),
          .local_set 3,
          .loop (.empty) [
            .local_get 6, .local_get 3, .local_tee 7, .binop .i32 .add, .local_get 11,
            .local_get 7, .binop .i32 .add, .load .i64 .w64 false {}, .store .i64 .w64 {},
            .local_get 7, .i32_const (0x8#32), .binop .i32 .add, .local_set 3, .local_get 7,
            .i32_const (0x10#32), .binop .i32 .add, .local_get 15, .relop .i32 .le_u, .br_if 0
          ]
        ],
        .block (.empty) [
          .local_get 3, .local_get 15, .relop .i32 .ge_u, .br_if 0, .local_get 11, .local_get 3,
          .binop .i32 .add, .local_set 7, .local_get 6, .local_get 3, .binop .i32 .add,
          .local_set 1, .local_get 9, .local_get 3, .binop .i32 .sub, .local_get 11,
          .binop .i32 .sub, .local_set 3,
          .loop (.empty) [
            .local_get 1, .local_get 7, .load .i32 .w8 false {}, .store .i32 .w8 {},
            .local_get 7, .i32_const (0x1#32), .binop .i32 .add, .local_set 7, .local_get 1,
            .i32_const (0x1#32), .binop .i32 .add, .local_set 1, .local_get 3,
            .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 3, .br_if 0
          ]
        ],
        .local_get 6, .local_get 15, .binop .i32 .add, .local_get 2, .binop .i32 .sub,
        .local_set 5
      ]

/-- Parameterized `lz4_compress_block` builder (`iso := true` uses isolated aux memory). -/
def mkLz4CompressFn (iso : Bool) : WFunc :=
  let spLoad : List WInstr :=
    if iso then [.i32_const (0#32), .aux_load .i32 {}]
    else [.i32_const (0x3fc#32), .load .i32 .w32 false { offset := 0, align := 2 }]
  let spStore : List WInstr :=
    if iso then [.i32_const (0#32), .local_get 22, .aux_store .i32 {}]
    else [.i32_const (0x3fc#32), .local_get 22, .store .i32 .w32 { offset := 0, align := 2 }]
  let guard : List WInstr := if iso then [] else [lz4InitGuard]
  { name := "lz4_compress_block"
    typeIdx := if iso then 0 else 1
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
      .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i64, .i32]
    body := guard ++ spLoad ++
      [.i32_const (0x4000#32), .binop .i32 .sub, .local_tee 4, .local_set 22] ++
      spStore ++ [lz4CompressCore] ++
      [.local_get 4, .i32_const (0x4000#32), .binop .i32 .add, .local_set 22] ++
      spStore ++ [.local_get 5] }

def lz4CoreFn1 : WFunc := mkLz4CompressFn false

/-- Shared inner body of `lz4_decompress_block` across standard and isolated-aux builds. -/
def lz4DecompressCore : List WInstr := [
      .block (.empty) [
        .local_get 1, .br_if 0, .i32_const (0#32), .return_
      ],
      .i32_const (0xffffffff#32), .local_set 4,
      .block (.empty) [
        .local_get 1, .i32_const (0x7e000000#32), .relop .i32 .gt_u, .br_if 0, .local_get 3,
        .i32_const (0x7e000000#32), .relop .i32 .gt_u, .br_if 0, .local_get 2, .local_get 3,
        .binop .i32 .add, .local_set 5, .local_get 0, .local_get 1, .binop .i32 .add,
        .local_set 6, .local_get 2, .local_set 7,
        .loop (.empty) [
          .local_get 0, .i32_const (0x1#32), .binop .i32 .add, .local_set 3,
          .block (.empty) [
            .local_get 0, .load .i32 .w8 false {}, .local_tee 8, .i32_const (0x4#32),
            .binop .i32 .shr_u, .local_tee 9, .i32_const (0xf#32), .relop .i32 .ne, .br_if 0,
            .i32_const (0xffffffff#32), .local_set 4, .local_get 3, .local_get 6,
            .relop .i32 .ge_u, .br_if 2, .i32_const (0xf#32), .local_set 9,
            .loop (.empty) [
              .local_get 9, .i32_const (0x7e000000#32), .local_get 3, .load .i32 .w8 false {},
              .local_tee 1, .binop .i32 .sub, .relop .i32 .gt_u, .br_if 3, .local_get 9,
              .local_get 1, .binop .i32 .add, .local_set 9,
              .block (.empty) [
                .local_get 1, .i32_const (0xff#32), .relop .i32 .ne, .br_if 0, .local_get 3,
                .i32_const (0x1#32), .binop .i32 .add, .local_tee 3, .local_get 6,
                .relop .i32 .ge_u, .br_if 4, .br 1
              ]
            ],
            .local_get 3, .i32_const (0x1#32), .binop .i32 .add, .local_set 3
          ],
          .i32_const (0xffffffff#32), .local_set 4, .local_get 9, .local_get 6, .local_get 3,
          .binop .i32 .sub, .relop .i32 .gt_u, .br_if 1, .local_get 9, .local_get 5,
          .local_get 7, .binop .i32 .sub, .relop .i32 .gt_u, .br_if 1, .i32_const (0#32),
          .local_set 0,
          .block (.empty) [
            .local_get 9, .i32_const (0x8#32), .relop .i32 .lt_u, .br_if 0, .local_get 9,
            .i32_const (0xfffffff8#32), .binop .i32 .add, .local_tee 1, .i32_const (0x3#32),
            .binop .i32 .shr_u, .i32_const (0x1#32), .binop .i32 .add, .local_tee 0,
            .i32_const (0x3#32), .binop .i32 .and, .local_set 10,
            .block (.empty) [
              .block (.empty) [
                .local_get 1, .i32_const (0x18#32), .relop .i32 .ge_u, .br_if 0,
                .i32_const (0#32), .local_set 0, .i32_const (0x8#32), .local_set 1, .br 1
              ],
              .local_get 0, .i32_const (0x3ffffffc#32), .binop .i32 .and, .local_set 11,
              .i32_const (0#32), .local_set 0,
              .loop (.empty) [
                .local_get 7, .local_get 0, .binop .i32 .add, .local_tee 1, .local_get 3,
                .local_get 0, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false {},
                .store .i64 .w64 {}, .local_get 1, .i32_const (0x8#32), .binop .i32 .add,
                .local_get 12, .i32_const (0x8#32), .binop .i32 .add, .load .i64 .w64 false {},
                .store .i64 .w64 {}, .local_get 1, .i32_const (0x10#32), .binop .i32 .add,
                .local_get 12, .i32_const (0x10#32), .binop .i32 .add, .load .i64 .w64 false {},
                .store .i64 .w64 {}, .local_get 1, .i32_const (0x18#32), .binop .i32 .add,
                .local_get 12, .i32_const (0x18#32), .binop .i32 .add, .load .i64 .w64 false {},
                .store .i64 .w64 {}, .local_get 0, .i32_const (0x20#32), .binop .i32 .add,
                .local_set 0, .local_get 11, .i32_const (0xfffffffc#32), .binop .i32 .add,
                .local_tee 11, .br_if 0
              ],
              .local_get 10, .eqz .i32, .br_if 1, .local_get 0, .i32_const (0x8#32),
              .binop .i32 .add, .local_set 1
            ],
            .loop (.empty) [
              .local_get 7, .local_get 0, .local_tee 0, .binop .i32 .add, .local_get 3,
              .local_get 0, .binop .i32 .add, .load .i64 .w64 false {}, .store .i64 .w64 {},
              .local_get 1, .local_tee 0, .i32_const (0x8#32), .binop .i32 .add, .local_set 1,
              .local_get 10, .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 10,
              .br_if 0
            ],
            .local_get 1, .i32_const (0xfffffff8#32), .binop .i32 .add, .local_set 0
          ],
          .block (.empty) [
            .local_get 0, .local_get 9, .relop .i32 .ge_u, .br_if 0, .local_get 0, .local_set 1,
            .block (.empty) [
              .local_get 9, .local_get 0, .binop .i32 .sub, .i32_const (0x3#32),
              .binop .i32 .and, .local_tee 12, .eqz .i32, .br_if 0, .local_get 0, .local_set 1,
              .loop (.empty) [
                .local_get 7, .local_get 1, .binop .i32 .add, .local_get 3, .local_get 1,
                .binop .i32 .add, .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1,
                .i32_const (0x1#32), .binop .i32 .add, .local_set 1, .local_get 12,
                .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 12, .br_if 0
              ]
            ],
            .local_get 3, .local_set 10, .local_get 7, .local_set 11, .local_get 9,
            .local_set 13, .local_get 0, .local_get 9, .binop .i32 .sub,
            .i32_const (0xfffffffc#32), .relop .i32 .gt_u, .br_if 0,
            .loop (.empty) [
              .local_get 11, .local_get 1, .binop .i32 .add, .local_tee 0, .local_get 10,
              .local_get 1, .binop .i32 .add, .local_tee 12, .load .i32 .w8 false {},
              .store .i32 .w8 {}, .local_get 0, .i32_const (0x1#32), .binop .i32 .add,
              .local_get 12, .i32_const (0x1#32), .binop .i32 .add, .load .i32 .w8 false {},
              .store .i32 .w8 {}, .local_get 0, .i32_const (0x2#32), .binop .i32 .add,
              .local_get 12, .i32_const (0x2#32), .binop .i32 .add, .load .i32 .w8 false {},
              .store .i32 .w8 {}, .local_get 0, .i32_const (0x3#32), .binop .i32 .add,
              .local_get 12, .i32_const (0x3#32), .binop .i32 .add, .load .i32 .w8 false {},
              .store .i32 .w8 {}, .local_get 10, .i32_const (0x4#32), .binop .i32 .add,
              .local_set 10, .local_get 11, .i32_const (0x4#32), .binop .i32 .add,
              .local_set 11, .local_get 1, .local_get 13, .i32_const (0xfffffffc#32),
              .binop .i32 .add, .local_tee 13, .relop .i32 .ne, .br_if 0
            ]
          ],
          .local_get 7, .local_get 9, .binop .i32 .add, .local_set 14,
          .block (.empty) [
            .block (.empty) [
              .local_get 3, .local_get 9, .binop .i32 .add, .local_tee 1, .local_get 6,
              .relop .i32 .ne, .br_if 0, .local_get 14, .local_set 7, .br 1
            ],
            .local_get 6, .local_get 1, .binop .i32 .sub, .i32_const (0x2#32),
            .relop .i32 .lt_u, .br_if 2, .local_get 1, .load .i32 .w16 false {}, .local_tee 3,
            .eqz .i32, .br_if 2, .local_get 14, .local_get 2, .binop .i32 .sub, .local_get 3,
            .relop .i32 .lt_u, .br_if 2, .local_get 1, .i32_const (0x2#32), .binop .i32 .add,
            .local_set 0,
            .block (.empty) [
              .block (.empty) [
                .local_get 8, .i32_const (0xf#32), .binop .i32 .and, .local_tee 1,
                .i32_const (0xf#32), .relop .i32 .eq, .br_if 0, .local_get 1,
                .i32_const (0x4#32), .binop .i32 .add, .local_set 10, .br 1
              ],
              .local_get 0, .local_get 6, .relop .i32 .ge_u, .br_if 3, .i32_const (0x13#32),
              .local_set 10,
              .loop (.empty) [
                .local_get 10, .i32_const (0x7e000000#32), .local_get 0,
                .load .i32 .w8 false {}, .local_tee 1, .binop .i32 .sub, .relop .i32 .gt_u,
                .br_if 4, .local_get 10, .local_get 1, .binop .i32 .add, .local_set 10,
                .block (.empty) [
                  .local_get 1, .i32_const (0xff#32), .relop .i32 .ne, .br_if 0, .local_get 0,
                  .i32_const (0x1#32), .binop .i32 .add, .local_tee 0, .local_get 6,
                  .relop .i32 .ge_u, .br_if 5, .br 1
                ]
              ],
              .local_get 0, .i32_const (0x1#32), .binop .i32 .add, .local_set 0
            ],
            .local_get 10, .local_get 5, .local_get 14, .binop .i32 .sub, .relop .i32 .gt_u,
            .br_if 2, .local_get 14, .local_get 3, .binop .i32 .sub, .local_set 4,
            .i32_const (0#32), .local_get 3, .binop .i32 .sub, .local_set 11,
            .block (.empty) [
              .block (.empty) [
                .local_get 3, .i32_const (0x7#32), .relop .i32 .gt_u, .br_if 0, .local_get 10,
                .i32_const (0x3#32), .binop .i32 .and, .local_set 13, .i32_const (0#32),
                .local_set 1,
                .block (.empty) [
                  .local_get 10, .i32_const (0xffffffff#32), .binop .i32 .add,
                  .i32_const (0x3#32), .relop .i32 .lt_u, .br_if 0, .local_get 10,
                  .i32_const (0xfffffffc#32), .binop .i32 .and, .local_set 8, .i32_const (0#32),
                  .local_set 1,
                  .loop (.empty) [
                    .local_get 14, .local_get 1, .binop .i32 .add, .local_tee 3, .local_get 4,
                    .local_get 1, .binop .i32 .add, .local_tee 12, .load .i32 .w8 false {},
                    .store .i32 .w8 {}, .local_get 3, .i32_const (0x1#32), .binop .i32 .add,
                    .local_get 12, .i32_const (0x1#32), .binop .i32 .add,
                    .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 3,
                    .i32_const (0x2#32), .binop .i32 .add, .local_get 12, .i32_const (0x2#32),
                    .binop .i32 .add, .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 3,
                    .i32_const (0x3#32), .binop .i32 .add, .local_get 12, .i32_const (0x3#32),
                    .binop .i32 .add, .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 8,
                    .local_get 1, .i32_const (0x4#32), .binop .i32 .add, .local_tee 1,
                    .relop .i32 .ne, .br_if 0
                  ],
                  .local_get 13, .eqz .i32, .br_if 2
                ],
                .local_get 7, .local_get 9, .local_get 1, .binop .i32 .add, .binop .i32 .add,
                .local_set 1,
                .loop (.empty) [
                  .local_get 1, .local_get 1, .local_get 11, .binop .i32 .add,
                  .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1,
                  .i32_const (0x1#32), .binop .i32 .add, .local_set 1, .local_get 13,
                  .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 13, .br_if 0, .br 2
                ]
              ],
              .i32_const (0#32), .local_set 1,
              .block (.empty) [
                .local_get 10, .i32_const (0x8#32), .relop .i32 .lt_u, .br_if 0, .local_get 10,
                .i32_const (0xfffffff8#32), .binop .i32 .add, .local_tee 1, .i32_const (0x3#32),
                .binop .i32 .shr_u, .i32_const (0x1#32), .binop .i32 .add, .local_tee 3,
                .i32_const (0x3#32), .binop .i32 .and, .local_set 13,
                .block (.empty) [
                  .block (.empty) [
                    .block (.empty) [
                      .local_get 1, .i32_const (0x18#32), .relop .i32 .ge_u, .br_if 0,
                      .i32_const (0#32), .local_set 1, .i32_const (0x8#32), .local_set 3, .br 1
                    ],
                    .local_get 3, .i32_const (0x3ffffffc#32), .binop .i32 .and, .local_set 8,
                    .i32_const (0#32), .local_set 1,
                    .loop (.empty) [
                      .local_get 14, .local_get 1, .binop .i32 .add, .local_tee 3, .local_get 4,
                      .local_get 1, .binop .i32 .add, .local_tee 12, .load .i64 .w64 false {},
                      .store .i64 .w64 {}, .local_get 3, .i32_const (0x8#32), .binop .i32 .add,
                      .local_get 12, .i32_const (0x8#32), .binop .i32 .add,
                      .load .i64 .w64 false {}, .store .i64 .w64 {}, .local_get 3,
                      .i32_const (0x10#32), .binop .i32 .add, .local_get 12,
                      .i32_const (0x10#32), .binop .i32 .add, .load .i64 .w64 false {},
                      .store .i64 .w64 {}, .local_get 3, .i32_const (0x18#32), .binop .i32 .add,
                      .local_get 12, .i32_const (0x18#32), .binop .i32 .add,
                      .load .i64 .w64 false {}, .store .i64 .w64 {}, .local_get 1,
                      .i32_const (0x20#32), .binop .i32 .add, .local_set 1, .local_get 8,
                      .i32_const (0xfffffffc#32), .binop .i32 .add, .local_tee 8, .br_if 0
                    ],
                    .local_get 13, .eqz .i32, .br_if 1, .local_get 1, .i32_const (0x8#32),
                    .binop .i32 .add, .local_set 3
                  ],
                  .loop (.empty) [
                    .local_get 14, .local_get 1, .local_tee 1, .binop .i32 .add, .local_get 4,
                    .local_get 1, .binop .i32 .add, .load .i64 .w64 false {},
                    .store .i64 .w64 {}, .local_get 3, .local_tee 1, .i32_const (0x8#32),
                    .binop .i32 .add, .local_set 3, .local_get 13, .i32_const (0xffffffff#32),
                    .binop .i32 .add, .local_tee 13, .br_if 0
                  ],
                  .local_get 3, .i32_const (0xfffffff8#32), .binop .i32 .add, .local_set 1
                ],
                .local_get 1, .local_get 10, .relop .i32 .ge_u, .br_if 1
              ],
              .local_get 1, .local_set 3,
              .block (.empty) [
                .local_get 10, .local_get 1, .binop .i32 .sub, .i32_const (0x3#32),
                .binop .i32 .and, .local_tee 13, .eqz .i32, .br_if 0, .i32_const (0#32),
                .local_get 1, .binop .i32 .sub, .local_set 12, .local_get 7, .local_get 9,
                .local_get 1, .binop .i32 .add, .binop .i32 .add, .local_set 3,
                .loop (.empty) [
                  .local_get 3, .local_get 3, .local_get 11, .binop .i32 .add,
                  .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 3,
                  .i32_const (0x1#32), .binop .i32 .add, .local_set 3, .local_get 12,
                  .i32_const (0xffffffff#32), .binop .i32 .add, .local_set 12, .local_get 13,
                  .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 13, .br_if 0
                ],
                .i32_const (0#32), .local_get 12, .binop .i32 .sub, .local_set 3
              ],
              .local_get 1, .local_get 10, .binop .i32 .sub, .i32_const (0xfffffffc#32),
              .relop .i32 .gt_u, .br_if 0, .local_get 10, .local_get 3, .binop .i32 .sub,
              .local_set 12, .local_get 7, .local_get 3, .local_get 9, .binop .i32 .add,
              .binop .i32 .add, .local_set 1,
              .loop (.empty) [
                .local_get 1, .local_get 1, .local_get 11, .binop .i32 .add, .local_tee 3,
                .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1, .i32_const (0x1#32),
                .binop .i32 .add, .local_get 3, .i32_const (0x1#32), .binop .i32 .add,
                .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1, .i32_const (0x2#32),
                .binop .i32 .add, .local_get 3, .i32_const (0x2#32), .binop .i32 .add,
                .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1, .i32_const (0x3#32),
                .binop .i32 .add, .local_get 3, .i32_const (0x3#32), .binop .i32 .add,
                .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1, .i32_const (0x4#32),
                .binop .i32 .add, .local_set 1, .local_get 12, .i32_const (0xfffffffc#32),
                .binop .i32 .add, .local_tee 12, .br_if 0
              ]
            ],
            .local_get 14, .local_get 10, .binop .i32 .add, .local_set 7, .local_get 0,
            .local_get 6, .relop .i32 .lt_u, .br_if 1
          ]
        ],
        .local_get 7, .local_get 2, .binop .i32 .sub, .local_set 4
      ],
      .local_get 4
    ]

/-- Parameterized `lz4_decompress_block` builder (`iso := true` drops guard). -/
def mkLz4DecompressFn (iso : Bool) : WFunc :=
  { name := "lz4_decompress_block"
    typeIdx := if iso then 0 else 1
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
      .i32]
    body := (if iso then [] else [lz4InitGuard]) ++ lz4DecompressCore }

def lz4CoreFn2 : WFunc := mkLz4DecompressFn false

/-- Shared inner body of `lz4_decompress_hostile` across standard and isolated-aux builds. -/
def lz4DecompressHostileCore : List WInstr := [
      .local_get 2, .local_set 4,
      .block (.empty) [
        .local_get 1, .eqz .i32, .br_if 0, .local_get 0, .local_get 1, .binop .i32 .add,
        .local_set 5, .local_get 2, .local_set 4,
        .loop (.empty) [
          .local_get 0, .i32_const (0x1#32), .binop .i32 .add, .local_set 6,
          .block (.empty) [
            .local_get 0, .load .i32 .w8 false {}, .local_tee 7, .i32_const (0x4#32),
            .binop .i32 .shr_u, .local_tee 8, .i32_const (0xf#32), .relop .i32 .ne, .br_if 0,
            .i32_const (0xf#32), .local_set 8,
            .loop (.empty) [
              .local_get 6, .local_tee 1, .i32_const (0x1#32), .binop .i32 .add, .local_set 6,
              .local_get 8, .local_get 1, .load .i32 .w8 false {}, .local_tee 1,
              .binop .i32 .add, .local_set 8, .local_get 1, .i32_const (0xff#32),
              .relop .i32 .eq, .br_if 0
            ]
          ],
          .block (.empty) [
            .local_get 8, .eqz .i32, .br_if 0, .local_get 8, .i32_const (0x3#32),
            .binop .i32 .and, .local_set 9, .i32_const (0#32), .local_set 10,
            .block (.empty) [
              .local_get 8, .i32_const (0x4#32), .relop .i32 .lt_u, .br_if 0, .local_get 8,
              .i32_const (0xfffffffc#32), .binop .i32 .and, .local_set 0, .i32_const (0#32),
              .local_set 10,
              .loop (.empty) [
                .local_get 4, .local_get 10, .binop .i32 .add, .local_tee 1, .local_get 6,
                .local_get 10, .binop .i32 .add, .local_tee 11, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x1#32), .binop .i32 .add,
                .local_get 11, .i32_const (0x1#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x2#32), .binop .i32 .add,
                .local_get 11, .i32_const (0x2#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 1, .i32_const (0x3#32), .binop .i32 .add,
                .local_get 11, .i32_const (0x3#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 0, .local_get 10, .i32_const (0x4#32),
                .binop .i32 .add, .local_tee 10, .relop .i32 .ne, .br_if 0
              ],
              .local_get 9, .eqz .i32, .br_if 1
            ],
            .local_get 6, .local_get 10, .binop .i32 .add, .local_set 1, .local_get 4,
            .local_get 10, .binop .i32 .add, .local_set 10,
            .loop (.empty) [
              .local_get 10, .local_get 1, .load .i32 .w8 false {}, .store .i32 .w8 {},
              .local_get 1, .i32_const (0x1#32), .binop .i32 .add, .local_set 1, .local_get 10,
              .i32_const (0x1#32), .binop .i32 .add, .local_set 10, .local_get 9,
              .i32_const (0xffffffff#32), .binop .i32 .add, .local_tee 9, .br_if 0
            ]
          ],
          .local_get 4, .local_get 8, .binop .i32 .add, .local_set 12,
          .block (.empty) [
            .local_get 6, .local_get 8, .binop .i32 .add, .local_tee 1, .local_get 5,
            .relop .i32 .lt_u, .br_if 0, .local_get 12, .local_get 2, .binop .i32 .sub, .return_
          ],
          .local_get 1, .i32_const (0x2#32), .binop .i32 .add, .local_set 0, .local_get 1,
          .load .i32 .w16 false {}, .local_set 10,
          .block (.empty) [
            .block (.empty) [
              .block (.empty) [
                .local_get 7, .i32_const (0xf#32), .binop .i32 .and, .local_tee 1,
                .i32_const (0xf#32), .relop .i32 .ne, .br_if 0, .i32_const (0x13#32),
                .local_set 9,
                .loop (.empty) [
                  .local_get 0, .local_tee 1, .i32_const (0x1#32), .binop .i32 .add,
                  .local_set 0, .local_get 9, .local_get 1, .load .i32 .w8 false {},
                  .local_tee 1, .binop .i32 .add, .local_set 9, .local_get 1,
                  .i32_const (0xff#32), .relop .i32 .eq, .br_if 0
                ],
                .local_get 9, .br_if 1, .i32_const (0#32), .local_set 9, .br 2
              ],
              .local_get 1, .i32_const (0x4#32), .binop .i32 .add, .local_set 9
            ],
            .i32_const (0#32), .local_get 10, .binop .i32 .sub, .local_set 7, .local_get 9,
            .i32_const (0x3#32), .binop .i32 .and, .local_set 11, .i32_const (0#32),
            .local_set 1,
            .block (.empty) [
              .local_get 9, .i32_const (0x4#32), .relop .i32 .lt_u, .br_if 0, .local_get 12,
              .local_get 7, .binop .i32 .add, .local_set 13, .local_get 9,
              .i32_const (0xfffffffc#32), .binop .i32 .and, .local_set 14, .i32_const (0#32),
              .local_set 1,
              .loop (.empty) [
                .local_get 12, .local_get 1, .binop .i32 .add, .local_tee 10, .local_get 13,
                .local_get 1, .binop .i32 .add, .local_tee 6, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 10, .i32_const (0x1#32), .binop .i32 .add,
                .local_get 6, .i32_const (0x1#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 10, .i32_const (0x2#32), .binop .i32 .add,
                .local_get 6, .i32_const (0x2#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 10, .i32_const (0x3#32), .binop .i32 .add,
                .local_get 6, .i32_const (0x3#32), .binop .i32 .add, .load .i32 .w8 false {},
                .store .i32 .w8 {}, .local_get 14, .local_get 1, .i32_const (0x4#32),
                .binop .i32 .add, .local_tee 1, .relop .i32 .ne, .br_if 0
              ],
              .local_get 11, .eqz .i32, .br_if 1
            ],
            .local_get 4, .local_get 8, .local_get 1, .binop .i32 .add, .binop .i32 .add,
            .local_set 1,
            .loop (.empty) [
              .local_get 1, .local_get 1, .local_get 7, .binop .i32 .add,
              .load .i32 .w8 false {}, .store .i32 .w8 {}, .local_get 1, .i32_const (0x1#32),
              .binop .i32 .add, .local_set 1, .local_get 11, .i32_const (0xffffffff#32),
              .binop .i32 .add, .local_tee 11, .br_if 0
            ]
          ],
          .local_get 12, .local_get 9, .binop .i32 .add, .local_set 4, .local_get 0,
          .local_get 5, .relop .i32 .lt_u, .br_if 0
        ]
      ],
      .local_get 4, .local_get 2, .binop .i32 .sub
    ]

/-- Parameterized `lz4_decompress_hostile` builder (`iso := true` omits SP reset & guard). -/
def mkLz4DecompressHostileFn (iso : Bool) : WFunc :=
  { name := "lz4_decompress_hostile"
    typeIdx := if iso then 0 else 1
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
      .i32]
    body := (if iso then [] else lz4InitGuard :: lz4SpReset) ++ lz4DecompressHostileCore }

def lz4CoreFn3 : WFunc := mkLz4DecompressHostileFn false

/-- Shared inner body of `lz4_crc32` across standard and isolated-aux builds. -/
def lz4Crc32Core : List WInstr := [
      .block (.empty) [
        .local_get 1, .br_if 0, .i32_const (0#32), .return_
      ],
      .i32_const (0xffffffff#32), .local_set 2,
      .loop (.empty) [
        .i32_const (0#32), .local_get 2, .local_get 0, .load .i32 .w8 false {},
        .binop .i32 .xor, .local_tee 2, .i32_const (0x1#32), .binop .i32 .and, .binop .i32 .sub,
        .i32_const (0xedb88320#32), .binop .i32 .and, .local_get 2, .i32_const (0x1#32),
        .binop .i32 .shr_u, .binop .i32 .xor, .local_tee 3, .i32_const (0x1#32),
        .binop .i32 .shr_u, .local_get 2, .i32_const (0x1e#32), .binop .i32 .shl,
        .i32_const (0x1f#32), .binop .i32 .shr_s, .i32_const (0xedb88320#32), .binop .i32 .and,
        .binop .i32 .xor, .local_tee 4, .i32_const (0x1a#32), .binop .i32 .shl,
        .i32_const (0x1f#32), .binop .i32 .shr_s, .i32_const (0xedb88320#32), .binop .i32 .and,
        .local_get 3, .i32_const (0x1a#32), .binop .i32 .shl, .i32_const (0x1f#32),
        .binop .i32 .shr_s, .i32_const (0x76dc4190#32), .binop .i32 .and, .binop .i32 .xor,
        .local_get 2, .i32_const (0x1a#32), .binop .i32 .shl, .i32_const (0x1f#32),
        .binop .i32 .shr_s, .i32_const (0xedb88320#32), .binop .i32 .and, .local_get 2,
        .i32_const (0x1b#32), .binop .i32 .shl, .i32_const (0x1f#32), .binop .i32 .shr_s,
        .i32_const (0x76dc4190#32), .binop .i32 .and, .binop .i32 .xor, .local_get 4,
        .i32_const (0x4#32), .binop .i32 .shr_u, .local_get 2, .i32_const (0x1c#32),
        .binop .i32 .shl, .i32_const (0x1f#32), .binop .i32 .shr_s, .i32_const (0x3b6e20c8#32),
        .binop .i32 .and, .local_get 2, .i32_const (0x1d#32), .binop .i32 .shl,
        .i32_const (0x1f#32), .binop .i32 .shr_s, .i32_const (0x1db71064#32), .binop .i32 .and,
        .binop .i32 .xor, .binop .i32 .xor, .binop .i32 .xor, .i32_const (0x2#32),
        .binop .i32 .shr_u, .binop .i32 .xor, .local_set 2, .local_get 0, .i32_const (0x1#32),
        .binop .i32 .add, .local_set 0, .local_get 1, .i32_const (0xffffffff#32),
        .binop .i32 .add, .local_tee 1, .br_if 0
      ],
      .local_get 2, .i32_const (0xffffffff#32), .binop .i32 .xor
    ]

/-- Parameterized `lz4_crc32` builder (`iso := true` omits `__init_data` guard). -/
def mkLz4Crc32Fn (iso : Bool) : WFunc :=
  { name := "lz4_crc32"
    typeIdx := if iso then 1 else 2
    locals := [.i32, .i32, .i32]
    body := (if iso then [] else [lz4InitGuard]) ++ lz4Crc32Core }

def lz4CoreFn4 : WFunc := mkLz4Crc32Fn false

/-- Parameterized `lz4_roundtrip_check` builder (`iso` shifts callees, drops guard). -/
def mkLz4RoundtripFn (iso : Bool) : WFunc :=
  let cOff : Nat := if iso then 0 else 1
  { name := "lz4_roundtrip_check"
    typeIdx := if iso then 0 else 1
    locals := [.i32, .i32, .i32]
    body := (if iso then [] else lz4InitGuard :: lz4SpReset) ++ [
      .i32_const (0xffffffff#32), .local_set 4,
      .block (.empty) [
        .local_get 0, .local_get 1, .local_get 2, .local_get 3, .i32_const (0x1#32),
        .binop .i32 .shr_u, .local_tee 3, .call cOff, .local_tee 5,
        .i32_const (0xffffffff#32), .relop .i32 .eq, .br_if 0, .local_get 2,
        .local_get 5, .local_get 3, .local_get 2, .binop .i32 .add, .local_tee 6,
        .local_get 3, .call (cOff + 1), .local_get 1, .relop .i32 .ne, .br_if 0,
        .local_get 5, .i32_const (0xffffffff#32), .local_get 0, .local_get 1,
        .call (cOff + 3), .local_get 6, .local_get 1, .call (cOff + 3),
        .relop .i32 .eq, .select, .local_set 4
      ],
      .local_get 4
    ] }

def lz4CoreFn5 : WFunc := mkLz4RoundtripFn false

def lz4CoreTypes : List WFuncTy :=
  [⟨[], []⟩,
   ⟨[.i32, .i32, .i32, .i32], [.i32]⟩,
   ⟨[.i32, .i32], [.i32]⟩]

def lz4CoreWm : WModule :=
  { types := lz4CoreTypes
    funcs := [lz4CoreFn0, lz4CoreFn1, lz4CoreFn2, lz4CoreFn3, lz4CoreFn4, lz4CoreFn5]
    memory := some { initPages := 8, maxPages := none }
    globals := []
    auxBytes := 0
    auxInits := [] }

end

end LeanQbe.T.Examples.WasmShowcase
