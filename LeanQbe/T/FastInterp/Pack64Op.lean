/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Flat 256-Constructor Packed Opcode Enum (`Pack64Op`)

Pure-Lean zero-`extern`, zero-`unsafe` 256-constructor opcode enumeration `PackOp` and
`@[noinline] PackOp.ofByte` decoder for single-switch flat dispatch in `Pack64VMStep` /
`Pack64VM`.

Marking the decoder `@[noinline]` prevents Lean LCNF from fusing the 256-way `UInt8` literal
chain into the outer `match` (preserving a single C `switch` in `EmitC`), while Clang `-O3`
collapses the unboxed `uint8_t → uint16_t` identity function to `zext i8` (`mov %edi,%eax; ret`)
and ThinLTO inlines and dead-strips it completely.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.FastInterp

/-- 256-constructor enumeration indexing every possible `UInt8` packed VM opcode byte. -/
public inductive PackOp where
  | op0 | op1 | op2 | op3 | op4 | op5 | op6 | op7 | op8 | op9
  | op10 | op11 | op12 | op13 | op14 | op15 | op16 | op17 | op18 | op19
  | op20 | op21 | op22 | op23 | op24 | op25 | op26 | op27 | op28 | op29
  | op30 | op31 | op32 | op33 | op34 | op35 | op36 | op37 | op38 | op39
  | op40 | op41 | op42 | op43 | op44 | op45 | op46 | op47 | op48 | op49
  | op50 | op51 | op52 | op53 | op54 | op55 | op56 | op57 | op58 | op59
  | op60 | op61 | op62 | op63 | op64 | op65 | op66 | op67 | op68 | op69
  | op70 | op71 | op72 | op73 | op74 | op75 | op76 | op77 | op78 | op79
  | op80 | op81 | op82 | op83 | op84 | op85 | op86 | op87 | op88 | op89
  | op90 | op91 | op92 | op93 | op94 | op95 | op96 | op97 | op98 | op99
  | op100 | op101 | op102 | op103 | op104 | op105 | op106 | op107 | op108 | op109
  | op110 | op111 | op112 | op113 | op114 | op115 | op116 | op117 | op118 | op119
  | op120 | op121 | op122 | op123 | op124 | op125 | op126 | op127 | op128 | op129
  | op130 | op131 | op132 | op133 | op134 | op135 | op136 | op137 | op138 | op139
  | op140 | op141 | op142 | op143 | op144 | op145 | op146 | op147 | op148 | op149
  | op150 | op151 | op152 | op153 | op154 | op155 | op156 | op157 | op158 | op159
  | op160 | op161 | op162 | op163 | op164 | op165 | op166 | op167 | op168 | op169
  | op170 | op171 | op172 | op173 | op174 | op175 | op176 | op177 | op178 | op179
  | op180 | op181 | op182 | op183 | op184 | op185 | op186 | op187 | op188 | op189
  | op190 | op191 | op192 | op193 | op194 | op195 | op196 | op197 | op198 | op199
  | op200 | op201 | op202 | op203 | op204 | op205 | op206 | op207 | op208 | op209
  | op210 | op211 | op212 | op213 | op214 | op215 | op216 | op217 | op218 | op219
  | op220 | op221 | op222 | op223 | op224 | op225 | op226 | op227 | op228 | op229
  | op230 | op231 | op232 | op233 | op234 | op235 | op236 | op237 | op238 | op239
  | op240 | op241 | op242 | op243 | op244 | op245 | op246 | op247 | op248 | op249
  | op250 | op251 | op252 | op253 | op254 | op255
  deriving Inhabited

/-- Inlineable 256-arm `UInt8 → PackOp` body shared by `PackOp.ofByte` and module-local
`@[noinline]` decoders so single-TU / ThinLTO builds share one source of truth.
Kept non-`@[expose]` so the 256-arm `match_1` stays out of `Pack64Op.olean`. -/
@[always_inline] public def PackOp.ofByteBody (b : UInt8) : PackOp :=
  match b with
  | 0 => .op0
  | 1 => .op1
  | 2 => .op2
  | 3 => .op3
  | 4 => .op4
  | 5 => .op5
  | 6 => .op6
  | 7 => .op7
  | 8 => .op8
  | 9 => .op9
  | 10 => .op10
  | 11 => .op11
  | 12 => .op12
  | 13 => .op13
  | 14 => .op14
  | 15 => .op15
  | 16 => .op16
  | 17 => .op17
  | 18 => .op18
  | 19 => .op19
  | 20 => .op20
  | 21 => .op21
  | 22 => .op22
  | 23 => .op23
  | 24 => .op24
  | 25 => .op25
  | 26 => .op26
  | 27 => .op27
  | 28 => .op28
  | 29 => .op29
  | 30 => .op30
  | 31 => .op31
  | 32 => .op32
  | 33 => .op33
  | 34 => .op34
  | 35 => .op35
  | 36 => .op36
  | 37 => .op37
  | 38 => .op38
  | 39 => .op39
  | 40 => .op40
  | 41 => .op41
  | 42 => .op42
  | 43 => .op43
  | 44 => .op44
  | 45 => .op45
  | 46 => .op46
  | 47 => .op47
  | 48 => .op48
  | 49 => .op49
  | 50 => .op50
  | 51 => .op51
  | 52 => .op52
  | 53 => .op53
  | 54 => .op54
  | 55 => .op55
  | 56 => .op56
  | 57 => .op57
  | 58 => .op58
  | 59 => .op59
  | 60 => .op60
  | 61 => .op61
  | 62 => .op62
  | 63 => .op63
  | 64 => .op64
  | 65 => .op65
  | 66 => .op66
  | 67 => .op67
  | 68 => .op68
  | 69 => .op69
  | 70 => .op70
  | 71 => .op71
  | 72 => .op72
  | 73 => .op73
  | 74 => .op74
  | 75 => .op75
  | 76 => .op76
  | 77 => .op77
  | 78 => .op78
  | 79 => .op79
  | 80 => .op80
  | 81 => .op81
  | 82 => .op82
  | 83 => .op83
  | 84 => .op84
  | 85 => .op85
  | 86 => .op86
  | 87 => .op87
  | 88 => .op88
  | 89 => .op89
  | 90 => .op90
  | 91 => .op91
  | 92 => .op92
  | 93 => .op93
  | 94 => .op94
  | 95 => .op95
  | 96 => .op96
  | 97 => .op97
  | 98 => .op98
  | 99 => .op99
  | 100 => .op100
  | 101 => .op101
  | 102 => .op102
  | 103 => .op103
  | 104 => .op104
  | 105 => .op105
  | 106 => .op106
  | 107 => .op107
  | 108 => .op108
  | 109 => .op109
  | 110 => .op110
  | 111 => .op111
  | 112 => .op112
  | 113 => .op113
  | 114 => .op114
  | 115 => .op115
  | 116 => .op116
  | 117 => .op117
  | 118 => .op118
  | 119 => .op119
  | 120 => .op120
  | 121 => .op121
  | 122 => .op122
  | 123 => .op123
  | 124 => .op124
  | 125 => .op125
  | 126 => .op126
  | 127 => .op127
  | 128 => .op128
  | 129 => .op129
  | 130 => .op130
  | 131 => .op131
  | 132 => .op132
  | 133 => .op133
  | 134 => .op134
  | 135 => .op135
  | 136 => .op136
  | 137 => .op137
  | 138 => .op138
  | 139 => .op139
  | 140 => .op140
  | 141 => .op141
  | 142 => .op142
  | 143 => .op143
  | 144 => .op144
  | 145 => .op145
  | 146 => .op146
  | 147 => .op147
  | 148 => .op148
  | 149 => .op149
  | 150 => .op150
  | 151 => .op151
  | 152 => .op152
  | 153 => .op153
  | 154 => .op154
  | 155 => .op155
  | 156 => .op156
  | 157 => .op157
  | 158 => .op158
  | 159 => .op159
  | 160 => .op160
  | 161 => .op161
  | 162 => .op162
  | 163 => .op163
  | 164 => .op164
  | 165 => .op165
  | 166 => .op166
  | 167 => .op167
  | 168 => .op168
  | 169 => .op169
  | 170 => .op170
  | 171 => .op171
  | 172 => .op172
  | 173 => .op173
  | 174 => .op174
  | 175 => .op175
  | 176 => .op176
  | 177 => .op177
  | 178 => .op178
  | 179 => .op179
  | 180 => .op180
  | 181 => .op181
  | 182 => .op182
  | 183 => .op183
  | 184 => .op184
  | 185 => .op185
  | 186 => .op186
  | 187 => .op187
  | 188 => .op188
  | 189 => .op189
  | 190 => .op190
  | 191 => .op191
  | 192 => .op192
  | 193 => .op193
  | 194 => .op194
  | 195 => .op195
  | 196 => .op196
  | 197 => .op197
  | 198 => .op198
  | 199 => .op199
  | 200 => .op200
  | 201 => .op201
  | 202 => .op202
  | 203 => .op203
  | 204 => .op204
  | 205 => .op205
  | 206 => .op206
  | 207 => .op207
  | 208 => .op208
  | 209 => .op209
  | 210 => .op210
  | 211 => .op211
  | 212 => .op212
  | 213 => .op213
  | 214 => .op214
  | 215 => .op215
  | 216 => .op216
  | 217 => .op217
  | 218 => .op218
  | 219 => .op219
  | 220 => .op220
  | 221 => .op221
  | 222 => .op222
  | 223 => .op223
  | 224 => .op224
  | 225 => .op225
  | 226 => .op226
  | 227 => .op227
  | 228 => .op228
  | 229 => .op229
  | 230 => .op230
  | 231 => .op231
  | 232 => .op232
  | 233 => .op233
  | 234 => .op234
  | 235 => .op235
  | 236 => .op236
  | 237 => .op237
  | 238 => .op238
  | 239 => .op239
  | 240 => .op240
  | 241 => .op241
  | 242 => .op242
  | 243 => .op243
  | 244 => .op244
  | 245 => .op245
  | 246 => .op246
  | 247 => .op247
  | 248 => .op248
  | 249 => .op249
  | 250 => .op250
  | 251 => .op251
  | 252 => .op252
  | 253 => .op253
  | 254 => .op254
  | _ => .op255

/-- Pure-Lean zero-`extern` `UInt8 → PackOp` decoder (`@[noinline]` keeps the outer C `switch`
intact in `EmitC` while Clang `-O3`/ThinLTO collapses it to `zext i8`). -/
@[expose, noinline] public def PackOp.ofByte (b : UInt8) : PackOp :=
  PackOp.ofByteBody b

set_option maxRecDepth 2048 in
private theorem PackOp.ctorIdx_ofByteBody_fin :
    ∀ n : Fin 256, (PackOp.ofByteBody (UInt8.ofNat n.val)).ctorIdx = n.val := by
  decide

/-- Kernel-verified (`<= std3`) exact bijection between `PackOp.ofByte` constructor tag and
the input byte's natural value. -/
public theorem PackOp.ctorIdx_ofByte (b : UInt8) : (PackOp.ofByte b).ctorIdx = b.toNat := by
  have h := PackOp.ctorIdx_ofByteBody_fin ⟨b.toNat, b.toFin.isLt⟩
  rwa [UInt8.ofNat_toNat] at h

/-- Recover the exact `UInt8` opcode literal from a `PackOp.ofByte` match branch in O(1). -/
public theorem PackOp.byte_eq {b : UInt8} {op : PackOp} {n : UInt8}
    (h : PackOp.ofByte b = op) (hn : UInt8.ofNat op.ctorIdx = n := by rfl) : b = n := by
  have hc := PackOp.ctorIdx_ofByte b
  rw [h] at hc
  rw [← hn, hc, UInt8.ofNat_toNat]

end LeanQbe.T.FastInterp
