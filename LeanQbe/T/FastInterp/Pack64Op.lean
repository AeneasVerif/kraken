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
set_option genInjectivity false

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

set_option maxRecDepth 2048 in
/-- Inlineable 256-arm `UInt8 → PackOp` body shared by `PackOp.ofByte` and module-local
`@[noinline]` decoders so single-TU / ThinLTO builds share one source of truth.
Written as a direct `if`-chain without `match` or `@[expose]` so no 256-arm `match_1` constant is
synthesized into `Pack64Op.olean` or `Pack64Op.olean.private`. -/
@[always_inline] public def PackOp.ofByteBody (b : UInt8) : PackOp :=
  if b = 0 then .op0 else if b = 1 then .op1 else if b = 2 then .op2 else
  if b = 3 then .op3 else if b = 4 then .op4 else if b = 5 then .op5 else
  if b = 6 then .op6 else if b = 7 then .op7 else if b = 8 then .op8 else
  if b = 9 then .op9 else if b = 10 then .op10 else if b = 11 then .op11 else
  if b = 12 then .op12 else if b = 13 then .op13 else if b = 14 then .op14 else
  if b = 15 then .op15 else if b = 16 then .op16 else if b = 17 then .op17 else
  if b = 18 then .op18 else if b = 19 then .op19 else if b = 20 then .op20 else
  if b = 21 then .op21 else if b = 22 then .op22 else if b = 23 then .op23 else
  if b = 24 then .op24 else if b = 25 then .op25 else if b = 26 then .op26 else
  if b = 27 then .op27 else if b = 28 then .op28 else if b = 29 then .op29 else
  if b = 30 then .op30 else if b = 31 then .op31 else if b = 32 then .op32 else
  if b = 33 then .op33 else if b = 34 then .op34 else if b = 35 then .op35 else
  if b = 36 then .op36 else if b = 37 then .op37 else if b = 38 then .op38 else
  if b = 39 then .op39 else if b = 40 then .op40 else if b = 41 then .op41 else
  if b = 42 then .op42 else if b = 43 then .op43 else if b = 44 then .op44 else
  if b = 45 then .op45 else if b = 46 then .op46 else if b = 47 then .op47 else
  if b = 48 then .op48 else if b = 49 then .op49 else if b = 50 then .op50 else
  if b = 51 then .op51 else if b = 52 then .op52 else if b = 53 then .op53 else
  if b = 54 then .op54 else if b = 55 then .op55 else if b = 56 then .op56 else
  if b = 57 then .op57 else if b = 58 then .op58 else if b = 59 then .op59 else
  if b = 60 then .op60 else if b = 61 then .op61 else if b = 62 then .op62 else
  if b = 63 then .op63 else if b = 64 then .op64 else if b = 65 then .op65 else
  if b = 66 then .op66 else if b = 67 then .op67 else if b = 68 then .op68 else
  if b = 69 then .op69 else if b = 70 then .op70 else if b = 71 then .op71 else
  if b = 72 then .op72 else if b = 73 then .op73 else if b = 74 then .op74 else
  if b = 75 then .op75 else if b = 76 then .op76 else if b = 77 then .op77 else
  if b = 78 then .op78 else if b = 79 then .op79 else if b = 80 then .op80 else
  if b = 81 then .op81 else if b = 82 then .op82 else if b = 83 then .op83 else
  if b = 84 then .op84 else if b = 85 then .op85 else if b = 86 then .op86 else
  if b = 87 then .op87 else if b = 88 then .op88 else if b = 89 then .op89 else
  if b = 90 then .op90 else if b = 91 then .op91 else if b = 92 then .op92 else
  if b = 93 then .op93 else if b = 94 then .op94 else if b = 95 then .op95 else
  if b = 96 then .op96 else if b = 97 then .op97 else if b = 98 then .op98 else
  if b = 99 then .op99 else if b = 100 then .op100 else if b = 101 then .op101 else
  if b = 102 then .op102 else if b = 103 then .op103 else if b = 104 then .op104 else
  if b = 105 then .op105 else if b = 106 then .op106 else if b = 107 then .op107 else
  if b = 108 then .op108 else if b = 109 then .op109 else if b = 110 then .op110 else
  if b = 111 then .op111 else if b = 112 then .op112 else if b = 113 then .op113 else
  if b = 114 then .op114 else if b = 115 then .op115 else if b = 116 then .op116 else
  if b = 117 then .op117 else if b = 118 then .op118 else if b = 119 then .op119 else
  if b = 120 then .op120 else if b = 121 then .op121 else if b = 122 then .op122 else
  if b = 123 then .op123 else if b = 124 then .op124 else if b = 125 then .op125 else
  if b = 126 then .op126 else if b = 127 then .op127 else if b = 128 then .op128 else
  if b = 129 then .op129 else if b = 130 then .op130 else if b = 131 then .op131 else
  if b = 132 then .op132 else if b = 133 then .op133 else if b = 134 then .op134 else
  if b = 135 then .op135 else if b = 136 then .op136 else if b = 137 then .op137 else
  if b = 138 then .op138 else if b = 139 then .op139 else if b = 140 then .op140 else
  if b = 141 then .op141 else if b = 142 then .op142 else if b = 143 then .op143 else
  if b = 144 then .op144 else if b = 145 then .op145 else if b = 146 then .op146 else
  if b = 147 then .op147 else if b = 148 then .op148 else if b = 149 then .op149 else
  if b = 150 then .op150 else if b = 151 then .op151 else if b = 152 then .op152 else
  if b = 153 then .op153 else if b = 154 then .op154 else if b = 155 then .op155 else
  if b = 156 then .op156 else if b = 157 then .op157 else if b = 158 then .op158 else
  if b = 159 then .op159 else if b = 160 then .op160 else if b = 161 then .op161 else
  if b = 162 then .op162 else if b = 163 then .op163 else if b = 164 then .op164 else
  if b = 165 then .op165 else if b = 166 then .op166 else if b = 167 then .op167 else
  if b = 168 then .op168 else if b = 169 then .op169 else if b = 170 then .op170 else
  if b = 171 then .op171 else if b = 172 then .op172 else if b = 173 then .op173 else
  if b = 174 then .op174 else if b = 175 then .op175 else if b = 176 then .op176 else
  if b = 177 then .op177 else if b = 178 then .op178 else if b = 179 then .op179 else
  if b = 180 then .op180 else if b = 181 then .op181 else if b = 182 then .op182 else
  if b = 183 then .op183 else if b = 184 then .op184 else if b = 185 then .op185 else
  if b = 186 then .op186 else if b = 187 then .op187 else if b = 188 then .op188 else
  if b = 189 then .op189 else if b = 190 then .op190 else if b = 191 then .op191 else
  if b = 192 then .op192 else if b = 193 then .op193 else if b = 194 then .op194 else
  if b = 195 then .op195 else if b = 196 then .op196 else if b = 197 then .op197 else
  if b = 198 then .op198 else if b = 199 then .op199 else if b = 200 then .op200 else
  if b = 201 then .op201 else if b = 202 then .op202 else if b = 203 then .op203 else
  if b = 204 then .op204 else if b = 205 then .op205 else if b = 206 then .op206 else
  if b = 207 then .op207 else if b = 208 then .op208 else if b = 209 then .op209 else
  if b = 210 then .op210 else if b = 211 then .op211 else if b = 212 then .op212 else
  if b = 213 then .op213 else if b = 214 then .op214 else if b = 215 then .op215 else
  if b = 216 then .op216 else if b = 217 then .op217 else if b = 218 then .op218 else
  if b = 219 then .op219 else if b = 220 then .op220 else if b = 221 then .op221 else
  if b = 222 then .op222 else if b = 223 then .op223 else if b = 224 then .op224 else
  if b = 225 then .op225 else if b = 226 then .op226 else if b = 227 then .op227 else
  if b = 228 then .op228 else if b = 229 then .op229 else if b = 230 then .op230 else
  if b = 231 then .op231 else if b = 232 then .op232 else if b = 233 then .op233 else
  if b = 234 then .op234 else if b = 235 then .op235 else if b = 236 then .op236 else
  if b = 237 then .op237 else if b = 238 then .op238 else if b = 239 then .op239 else
  if b = 240 then .op240 else if b = 241 then .op241 else if b = 242 then .op242 else
  if b = 243 then .op243 else if b = 244 then .op244 else if b = 245 then .op245 else
  if b = 246 then .op246 else if b = 247 then .op247 else if b = 248 then .op248 else
  if b = 249 then .op249 else if b = 250 then .op250 else if b = 251 then .op251 else
  if b = 252 then .op252 else if b = 253 then .op253 else if b = 254 then .op254 else
  .op255

/-- Pure-Lean zero-`extern` `UInt8 → PackOp` decoder (`@[noinline]` keeps the outer C `switch`
intact in `EmitC` while Clang `-O3`/ThinLTO collapses it to `zext i8`). -/
@[expose, noinline] public def PackOp.ofByte (b : UInt8) : PackOp :=
  PackOp.ofByteBody b

set_option maxRecDepth 4096 in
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
