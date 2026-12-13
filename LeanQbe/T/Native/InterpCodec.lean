module

public import LeanQbe.T.Native.InterpCodecBytes

/-!
# Verified Pure-`Nat` Binary Codec for `FlatModule` (`LeanQbe.T.Native.InterpCodec`)

Binary serialization and verified decoder for `OpCode` (all 64 constructors), `Op`, `TFlat`,
`TBlocks`, `FlatFn`, and `FlatModule` (`<= std3`, `0` ISA imports, `0` meta/`@[extern]`/`unsafe`).
- Encodes directly to balanced `O(N log N)` `ByteChunk` trees without `HashMap` or bignum div.
- Proves exact left-inverses `decodeFlatModule_encodeFlatModule` and
  `decodeFlatModule_encodeModuleToNat`, plus sharded `InterpRealization.ofFnChunks` for PR-4.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

/-! ## 1. Unified 64-Opcode Codec (`OpCode` & `Op`) -/

/-- Packed sigma wrapper for decoded typed opcodes. -/
public abbrev AnyOpCode := (as : List Ty) × (rs : List Ty) × OpCode as rs

public inductive OpPayload where
  | none
  | ty (t : Ty)
  | tyImm (t : Ty) (imm : BitVec 8)
  | nat1 (n : Nat)
  | nat2 (m n : Nat)
  | ty2 (t u : Ty)
  | cmp (o : CmpOp) (t : Ty)
  | fcmp (o : FCmpOp) (t : Ty)
  | fpNat (f : Fmt) (n : Nat)
  | natFp (n : Nat) (f : Fmt)
  | fcvt (f g : Fmt)
  | ty2Nat (t u : Ty) (i : Nat)

public inductive OpPayloadKind where
  | none | ty | tyImm | nat1 | nat2 | ty2 | cmp | fcmp | fpNat | natFp | fcvt | ty2Nat

@[expose] public def opTagAndPayload {as rs : List Ty} : OpCode as rs → Nat × OpPayload
  | .copy t => (0, .ty t)
  | .add t => (1, .ty t)
  | .sub t => (2, .ty t)
  | .mul t => (3, .ty t)
  | .neg t => (4, .ty t)
  | .and t => (5, .ty t)
  | .or t => (6, .ty t)
  | .xor t => (7, .ty t)
  | .not t => (8, .ty t)
  | .ternlog t imm => (9, .tyImm t imm)
  | .shl t => (10, .ty t)
  | .lshr t => (11, .ty t)
  | .ashr t => (12, .ty t)
  | .rotl t => (13, .ty t)
  | .rotr t => (14, .ty t)
  | .fshl n => (15, .nat1 n)
  | .fshr n => (16, .nat1 n)
  | .bswap t => (17, .ty t)
  | .clz n => (18, .nat1 n)
  | .cls n => (19, .nat1 n)
  | .rbit n => (20, .nat1 n)
  | .ctz n => (21, .nat1 n)
  | .popcnt n => (22, .nat1 n)
  | .cmp o t _ _ => (23, .cmp o t)
  | .select t => (24, .ty t)
  | .blend t _ _ => (25, .ty t)
  | .zext m n => (26, .nat2 m n)
  | .sext m n => (27, .nat2 m n)
  | .trunc m n => (28, .nat2 m n)
  | .ofBool n => (29, .nat1 n)
  | .addc n => (30, .nat1 n)
  | .subb n => (31, .nat1 n)
  | .umulw n => (32, .nat1 n)
  | .smulw n => (33, .nat1 n)
  | .udiv n => (34, .nat1 n)
  | .sdiv n => (35, .nat1 n)
  | .urem n => (36, .nat1 n)
  | .srem n => (37, .nat1 n)
  | .udiv0 n => (38, .nat1 n)
  | .sdiv0 n => (39, .nat1 n)
  | .mkpair a b => (40, .ty2 a b)
  | .unpair a b => (41, .ty2 a b)
  | .bitcast t u _ => (42, .ty2 t u)
  | .shufd t imm => (43, .tyImm t imm)
  | .shufb t => (44, .ty t)
  | .alignr t imm => (45, .tyImm t imm)
  | .blendw t imm => (46, .tyImm t imm)
  | .sha256rnds2 => (47, .none)
  | .sha256msg1 => (48, .none)
  | .sha256msg2 => (49, .none)
  | .fadd t => (50, .ty t)
  | .fsub t => (51, .ty t)
  | .fmul t => (52, .ty t)
  | .fdiv t => (53, .ty t)
  | .ffma t => (54, .ty t)
  | .fsqrt t => (55, .ty t)
  | .fneg t => (56, .ty t)
  | .fabs t => (57, .ty t)
  | .fcmp o t _ _ => (58, .fcmp o t)
  | .fptoui f n => (59, .fpNat f n)
  | .fptosi f n => (60, .fpNat f n)
  | .uitofp n f => (61, .natFp n f)
  | .sitofp n f => (62, .natFp n f)
  | .fcvt f g => (63, .fcvt f g)
  | .prefetch .t0 => (64, .none)
  | .prefetch .t1 => (65, .none)
  | .urem0 n => (66, .nat1 n)
  | .srem0 n => (67, .nat1 n)
  | .declassify t => (68, .ty t)
  | .pcmpMask o t => (69, .cmp o t)
  | .vmovemask t => (70, .ty t)
  | .splat s v => (71, .ty2 s v)
  | .insertLane v e i => (72, .ty2Nat v e i)
  | .extractLane v e i => (73, .ty2Nat v e i)
  | .perm128 t imm => (74, .tyImm t imm)
  | .permd idxTy t => (75, .ty2 idxTy t)
  | .vfcvt s d => (76, .ty2 s d)

@[expose] public def tagPayloadKind : Nat → Option OpPayloadKind
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14
  | 17 | 24 | 25 | 44 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 68 | 70 => some .ty
  | 9 | 43 | 45 | 46 | 74 => some .tyImm
  | 15 | 16 | 18 | 19 | 20 | 21 | 22 | 29 | 30 | 31
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 66 | 67 => some .nat1
  | 26 | 27 | 28 => some .nat2
  | 40 | 41 | 42 | 71 | 75 | 76 => some .ty2
  | 23 | 69 => some .cmp
  | 58 => some .fcmp
  | 59 | 60 => some .fpNat
  | 61 | 62 => some .natFp
  | 63 => some .fcvt
  | 72 | 73 => some .ty2Nat
  | 47 | 48 | 49 | 64 | 65 => some .none
  | _ => none

@[expose] public def buildOpFromPayload : Nat → OpPayload → Option AnyOpCode
  | 0, .ty t => some ⟨[t], [t], .copy t⟩
  | 1, .ty t => some ⟨[t, t], [t], .add t⟩
  | 2, .ty t => some ⟨[t, t], [t], .sub t⟩
  | 3, .ty t => some ⟨[t, t], [t], .mul t⟩
  | 4, .ty t => some ⟨[t], [t], .neg t⟩
  | 5, .ty t => some ⟨[t, t], [t], .and t⟩
  | 6, .ty t => some ⟨[t, t], [t], .or t⟩
  | 7, .ty t => some ⟨[t, t], [t], .xor t⟩
  | 8, .ty t => some ⟨[t], [t], .not t⟩
  | 9, .tyImm t imm => some ⟨[t, t, t], [t], .ternlog t imm⟩
  | 10, .ty t => some ⟨[t, t], [t], .shl t⟩
  | 11, .ty t => some ⟨[t, t], [t], .lshr t⟩
  | 12, .ty t => some ⟨[t, t], [t], .ashr t⟩
  | 13, .ty t => some ⟨[t, t], [t], .rotl t⟩
  | 14, .ty t => some ⟨[t, t], [t], .rotr t⟩
  | 15, .nat1 n => some ⟨[.bits n, .bits n, .bits n], [.bits n], .fshl n⟩
  | 16, .nat1 n => some ⟨[.bits n, .bits n, .bits n], [.bits n], .fshr n⟩
  | 17, .ty t => some ⟨[t], [t], .bswap t⟩
  | 18, .nat1 n => some ⟨[.bits n], [.bits n], .clz n⟩
  | 19, .nat1 n => some ⟨[.bits n], [.bits n], .cls n⟩
  | 20, .nat1 n => some ⟨[.bits n], [.bits n], .rbit n⟩
  | 21, .nat1 n => some ⟨[.bits n], [.bits n], .ctz n⟩
  | 22, .nat1 n => some ⟨[.bits n], [.bits n], .popcnt n⟩
  | 23, .cmp o t => some ⟨[t, t], [t.mask], .cmp o t t.mask rfl⟩
  | 24, .ty t => some ⟨[.bool, t, t], [t], .select t⟩
  | 25, .ty t => some ⟨[t.mask, t, t], [t], .blend t t.mask rfl⟩
  | 26, .nat2 m n => some ⟨[.bits m], [.bits n], .zext m n⟩
  | 27, .nat2 m n => some ⟨[.bits m], [.bits n], .sext m n⟩
  | 28, .nat2 m n => some ⟨[.bits m], [.bits n], .trunc m n⟩
  | 29, .nat1 n => some ⟨[.bool], [.bits n], .ofBool n⟩
  | 30, .nat1 n => some ⟨[.bits n, .bits n, .bool], [.bits n, .bool], .addc n⟩
  | 31, .nat1 n => some ⟨[.bits n, .bits n, .bool], [.bits n, .bool], .subb n⟩
  | 32, .nat1 n => some ⟨[.bits n, .bits n], [.bits n, .bits n], .umulw n⟩
  | 33, .nat1 n => some ⟨[.bits n, .bits n], [.bits n, .bits n], .smulw n⟩
  | 34, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .udiv n⟩
  | 35, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .sdiv n⟩
  | 36, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .urem n⟩
  | 37, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .srem n⟩
  | 38, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .udiv0 n⟩
  | 39, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .sdiv0 n⟩
  | 40, .ty2 a b => some ⟨[a, b], [.pair a b], .mkpair a b⟩
  | 41, .ty2 a b => some ⟨[.pair a b], [a, b], .unpair a b⟩
  | 42, .ty2 t u => if h : t.size = u.size then some ⟨[t], [u], .bitcast t u h⟩ else none
  | 43, .tyImm t imm => some ⟨[t], [t], .shufd t imm⟩
  | 44, .ty t => some ⟨[t, t], [t], .shufb t⟩
  | 45, .tyImm t imm => some ⟨[t, t], [t], .alignr t imm⟩
  | 46, .tyImm t imm => some ⟨[t, t], [t], .blendw t imm⟩
  | 47, .none => some ⟨[v4i32, v4i32, v4i32], [v4i32], .sha256rnds2⟩
  | 48, .none => some ⟨[v4i32, v4i32], [v4i32], .sha256msg1⟩
  | 49, .none => some ⟨[v4i32, v4i32], [v4i32], .sha256msg2⟩
  | 50, .ty t => some ⟨[t, t], [t], .fadd t⟩
  | 51, .ty t => some ⟨[t, t], [t], .fsub t⟩
  | 52, .ty t => some ⟨[t, t], [t], .fmul t⟩
  | 53, .ty t => some ⟨[t, t], [t], .fdiv t⟩
  | 54, .ty t => some ⟨[t, t, t], [t], .ffma t⟩
  | 55, .ty t => some ⟨[t], [t], .fsqrt t⟩
  | 56, .ty t => some ⟨[t], [t], .fneg t⟩
  | 57, .ty t => some ⟨[t], [t], .fabs t⟩
  | 58, .fcmp o t => some ⟨[t, t], [t.mask], .fcmp o t t.mask rfl⟩
  | 59, .fpNat f n => some ⟨[.float f], [.bits n], .fptoui f n⟩
  | 60, .fpNat f n => some ⟨[.float f], [.bits n], .fptosi f n⟩
  | 61, .natFp n f => some ⟨[.bits n], [.float f], .uitofp n f⟩
  | 62, .natFp n f => some ⟨[.bits n], [.float f], .sitofp n f⟩
  | 63, .fcvt f g => some ⟨[.float f], [.float g], .fcvt f g⟩
  | 64, .none => some ⟨[i64], [], .prefetch .t0⟩
  | 65, .none => some ⟨[i64], [], .prefetch .t1⟩
  | 66, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .urem0 n⟩
  | 67, .nat1 n => some ⟨[.bits n, .bits n], [.bits n], .srem0 n⟩
  | 68, .ty t => some ⟨[t], [t], .declassify t⟩
  | 69, .cmp o t => some ⟨[t, t], [t], .pcmpMask o t⟩
  | 70, .ty t => some ⟨[t], [i64], .vmovemask t⟩
  | 71, .ty2 s v => some ⟨[s], [v], .splat s v⟩
  | 72, .ty2Nat v e i => some ⟨[v, e], [v], .insertLane v e i⟩
  | 73, .ty2Nat v e i => some ⟨[v], [e], .extractLane v e i⟩
  | 74, .tyImm t imm => some ⟨[t, t], [t], .perm128 t imm⟩
  | 75, .ty2 idxTy t => some ⟨[idxTy, t], [t], .permd idxTy t⟩
  | 76, .ty2 s d => some ⟨[s], [d], .vfcvt s d⟩
  | _, _ => none

@[expose] public def OpPayload.kind : OpPayload → OpPayloadKind
  | .none => .none | .ty _ => .ty | .tyImm _ _ => .tyImm | .nat1 _ => .nat1
  | .nat2 _ _ => .nat2 | .ty2 _ _ => .ty2 | .cmp _ _ => .cmp | .fcmp _ _ => .fcmp
  | .fpNat _ _ => .fpNat | .natFp _ _ => .natFp | .fcvt _ _ => .fcvt | .ty2Nat _ _ _ => .ty2Nat

public def opPayloadBytes : OpPayload → List UInt8
  | .none => []
  | .ty t => tyBytes t
  | .tyImm t imm => tyBytes t ++ [UInt8.ofNat imm.toNat]
  | .nat1 n => varNatBytes n
  | .nat2 m n => varNatBytes m ++ varNatBytes n
  | .ty2 t u => tyBytes t ++ tyBytes u
  | .cmp o t => [UInt8.ofNat (cmpOpToNat o)] ++ tyBytes t
  | .fcmp o t => [UInt8.ofNat (fcmpOpToNat o)] ++ tyBytes t
  | .fpNat f n => fmtBytes f ++ varNatBytes n
  | .natFp n f => varNatBytes n ++ fmtBytes f
  | .fcvt f g => fmtBytes f ++ fmtBytes g
  | .ty2Nat t u i => tyBytes t ++ tyBytes u ++ varNatBytes i

@[expose] public def emitOpPayload : OpPayload → ChunkWriter → ChunkWriter
  | .none, w => w
  | .ty t, w => emitTy t w
  | .tyImm t imm, w => (emitTy t w).emitRawByte imm.toNat
  | .nat1 n, w => emitVarNat n w
  | .nat2 m n, w => emitVarNat n (emitVarNat m w)
  | .ty2 t u, w => emitTy u (emitTy t w)
  | .cmp o t, w => emitTy t (w.emitRawByte (cmpOpToNat o))
  | .fcmp o t, w => emitTy t (w.emitRawByte (fcmpOpToNat o))
  | .fpNat f n, w => emitVarNat n (emitFmt f w)
  | .natFp n f, w => emitFmt f (emitVarNat n w)
  | .fcvt f g, w => emitFmt g (emitFmt f w)
  | .ty2Nat t u i, w => emitVarNat i (emitTy u (emitTy t w))

private theorem toChunk_emitOpPayload (p : OpPayload) (w : ChunkWriter) :
    (emitOpPayload p w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (opPayloadBytes p)) := by
  cases p with
  | none =>
    simp only [emitOpPayload, opPayloadBytes, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | ty t => exact toChunk_emitTy t w
  | tyImm t imm =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitRawByte imm.isLt, toChunk_emitTy, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | nat1 n => exact toChunk_emitVarNat n w
  | nat2 m n =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitVarNat n, toChunk_emitVarNat m, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | ty2 t u =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitTy u, toChunk_emitTy t, ByteChunk.append_assoc, ByteChunk.ofBytes_append]
  | cmp o t =>
    have ho : cmpOpToNat o < 256 := by cases o <;> decide
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitTy, toChunk_emitRawByte ho w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | fcmp o t =>
    have ho : fcmpOpToNat o < 256 := by cases o <;> decide
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitTy, toChunk_emitRawByte ho w, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
  | fpNat f n =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitVarNat, toChunk_emitFmt, ByteChunk.append_assoc, ByteChunk.ofBytes_append]
  | natFp n f =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitFmt, toChunk_emitVarNat, ByteChunk.append_assoc, ByteChunk.ofBytes_append]
  | fcvt f g =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitFmt g, toChunk_emitFmt f, ByteChunk.append_assoc, ByteChunk.ofBytes_append]
  | ty2Nat t u i =>
    simp only [emitOpPayload, opPayloadBytes]
    rw [toChunk_emitVarNat i, toChunk_emitTy u, toChunk_emitTy t, ByteChunk.append_assoc,
      ByteChunk.append_assoc, ByteChunk.ofBytes_append, ByteChunk.ofBytes_append,
      List.append_assoc]

@[expose] public def decodeOpPayload : OpPayloadKind → ByteArray → Nat → Option (OpPayload × Nat)
  | .none, _, pos => some (.none, pos)
  | .ty, ba, pos => do let (t, pos1) ← decodeTy ba pos; some (.ty t, pos1)
  | .tyImm, ba, pos => do
    let (t, pos1) ← decodeTy ba pos
    let (b, pos2) ← readByte ba pos1
    some (.tyImm t (BitVec.ofNat 8 b.toNat), pos2)
  | .nat1, ba, pos => do let (n, pos1) ← decodeVarNat ba pos; some (.nat1 n, pos1)
  | .nat2, ba, pos => do
    let (m, pos1) ← decodeVarNat ba pos
    let (n, pos2) ← decodeVarNat ba pos1
    some (.nat2 m n, pos2)
  | .ty2, ba, pos => do
    let (t, pos1) ← decodeTy ba pos
    let (u, pos2) ← decodeTy ba pos1
    some (.ty2 t u, pos2)
  | .cmp, ba, pos => do
    let (b, pos1) ← readByte ba pos
    let o ← decodeCmpOp b.toNat
    let (t, pos2) ← decodeTy ba pos1
    some (.cmp o t, pos2)
  | .fcmp, ba, pos => do
    let (b, pos1) ← readByte ba pos
    let o ← decodeFCmpOp b.toNat
    let (t, pos2) ← decodeTy ba pos1
    some (.fcmp o t, pos2)
  | .fpNat, ba, pos => do
    let (f, pos1) ← decodeFmt ba pos
    let (n, pos2) ← decodeVarNat ba pos1
    some (.fpNat f n, pos2)
  | .natFp, ba, pos => do
    let (n, pos1) ← decodeVarNat ba pos
    let (f, pos2) ← decodeFmt ba pos1
    some (.natFp n f, pos2)
  | .fcvt, ba, pos => do
    let (f, pos1) ← decodeFmt ba pos
    let (g, pos2) ← decodeFmt ba pos1
    some (.fcvt f g, pos2)
  | .ty2Nat, ba, pos => do
    let (t, pos1) ← decodeTy ba pos
    let (u, pos2) ← decodeTy ba pos1
    let (i, pos3) ← decodeVarNat ba pos2
    some (.ty2Nat t u i, pos3)

private theorem decodeOpPayload_spec (p : OpPayload) (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ opPayloadBytes p ++ suf) :
    decodeOpPayload p.kind ba pref.length =
      some (p, pref.length + (opPayloadBytes p).length) := by
  cases p with
  | none => simp [decodeOpPayload, OpPayload.kind, opPayloadBytes]
  | ty t =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_tail decodeTy_decodes t ba pref suf hba]
    rfl
  | tyImm t imm =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢; dsimp only at hba ⊢
    rw [decodes_seq decodeTy_decodes t _ ba pref suf hba]; dsimp only
    rw [readByte_eq (hba_shift hba)]; dsimp only [bind, Option.bind]
    rw [u8_toNat_ofNat_lt imm.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp [Nat.add_assoc]
  | nat1 n =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_tail decodeVarNat_decodes n ba pref suf hba]
    rfl
  | nat2 m n =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_seq decodeVarNat_decodes m _ ba pref suf hba]; dsimp only
    rw [decodes_tail decodeVarNat_decodes n ba (pref ++ varNatBytes m) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]
  | ty2 t u =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_seq decodeTy_decodes t _ ba pref suf hba]; dsimp only
    rw [decodes_tail decodeTy_decodes u ba (pref ++ tyBytes t) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]
  | cmp o t =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_byte_seq (cmpOpToNat o) _ ba pref suf hba]; dsimp only
    have ho : decodeCmpOp (UInt8.ofNat (cmpOpToNat o)).toNat = some o := by cases o <;> rfl
    rw [ho]; dsimp only [bind, Option.bind]
    rw [decodes_tail decodeTy_decodes t ba _ suf (hba_shift hba)]
    simp only [List.length_append, List.length_singleton, Nat.add_assoc]
  | fcmp o t =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_byte_seq (fcmpOpToNat o) _ ba pref suf hba]; dsimp only
    have ho : decodeFCmpOp (UInt8.ofNat (fcmpOpToNat o)).toNat = some o := by cases o <;> rfl
    rw [ho]; dsimp only [bind, Option.bind]
    rw [decodes_tail decodeTy_decodes t ba _ suf (hba_shift hba)]
    simp only [List.length_append, List.length_singleton, Nat.add_assoc]
  | fpNat f n =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_seq decodeFmt_decodes f _ ba pref suf hba]; dsimp only
    rw [decodes_tail decodeVarNat_decodes n ba (pref ++ fmtBytes f) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]
  | natFp n f =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_seq decodeVarNat_decodes n _ ba pref suf hba]; dsimp only
    rw [decodes_tail decodeFmt_decodes f ba (pref ++ varNatBytes n) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]
  | fcvt f g =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    rw [decodes_seq decodeFmt_decodes f _ ba pref suf hba]; dsimp only
    rw [decodes_tail decodeFmt_decodes g ba (pref ++ fmtBytes f) suf (hba_shift hba)]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]
  | ty2Nat t u i =>
    unfold OpPayload.kind decodeOpPayload; dsimp only
    unfold opPayloadBytes at hba ⊢
    have hba1 :
        ba.data.toList = pref ++ (tyBytes t ++ (tyBytes u ++ varNatBytes i)) ++ suf := by
      simpa [List.append_assoc] using hba
    rw [decodes_seq decodeTy_decodes t (tyBytes u ++ varNatBytes i) ba pref suf hba1]; dsimp only
    have hba2 :
        ba.data.toList = (pref ++ tyBytes t) ++ (tyBytes u ++ varNatBytes i) ++ suf := by
      simpa [List.append_assoc] using hba
    rw [decodes_seq decodeTy_decodes u (varNatBytes i) ba (pref ++ tyBytes t) suf hba2]; dsimp only
    have hba3 :
        ba.data.toList = (pref ++ tyBytes t ++ tyBytes u) ++ varNatBytes i ++ suf := by
      simpa [List.append_assoc] using hba
    rw [decodes_tail decodeVarNat_decodes i ba (pref ++ tyBytes t ++ tyBytes u) suf hba3]
    simp only [bind, Option.bind, List.length_append, Nat.add_assoc]

public def opCodeBytes {as rs : List Ty} (c : OpCode as rs) : List UInt8 :=
  let (tag, payload) := opTagAndPayload c
  [UInt8.ofNat tag] ++ opPayloadBytes payload

/-- Emit any of the 64 `OpCode` constructors. -/
@[expose] public def emitOpCode {as rs : List Ty} (c : OpCode as rs) (w : ChunkWriter) :
    ChunkWriter :=
  let (tag, payload) := opTagAndPayload c
  emitOpPayload payload (w.emitRawByte tag)

private theorem opTagAndPayload_bounds {as rs : List Ty} (c : OpCode as rs) :
    (opTagAndPayload c).1 < 77 ∧
    tagPayloadKind (opTagAndPayload c).1 = some (opTagAndPayload c).2.kind ∧
    buildOpFromPayload (opTagAndPayload c).1 (opTagAndPayload c).2 = some ⟨as, rs, c⟩ := by
  cases c with
  | prefetch h =>
    cases h <;> dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind, buildOpFromPayload] <;>
      exact ⟨by decide, rfl, rfl⟩
  | cmp o t m h =>
    cases h
    dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind, buildOpFromPayload]
    exact ⟨by decide, rfl, rfl⟩
  | blend t m h =>
    cases h
    dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind, buildOpFromPayload]
    exact ⟨by decide, rfl, rfl⟩
  | fcmp o t m h =>
    cases h
    dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind, buildOpFromPayload]
    exact ⟨by decide, rfl, rfl⟩
  | bitcast t u h =>
    dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind]
    refine ⟨by decide, rfl, ?_⟩
    have hdef : buildOpFromPayload 42 (.ty2 t u) =
        (if h' : t.size = u.size then some ⟨[t], [u], .bitcast t u h'⟩ else none) := rfl
    rw [hdef, codec_dite_true_of h]
  | _ =>
    dsimp only [opTagAndPayload, OpPayload.kind, tagPayloadKind, buildOpFromPayload]
    exact ⟨by decide, rfl, rfl⟩

private theorem toChunk_emitOpCode {as rs : List Ty} (c : OpCode as rs) (w : ChunkWriter) :
    (emitOpCode c w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (opCodeBytes c)) := by
  have hlt : (opTagAndPayload c).1 < 256 := Nat.lt_trans (opTagAndPayload_bounds c).1 (by decide)
  simp only [emitOpCode, opCodeBytes]
  rw [toChunk_emitOpPayload, toChunk_emitRawByte hlt w, ByteChunk.append_assoc,
    ByteChunk.ofBytes_append]

/-- Decode one `OpCode` from `ba` at `pos`. -/
@[expose] public def decodeOpCode (ba : ByteArray) (pos : Nat) : Option (AnyOpCode × Nat) := do
  let (b, pos1) ← readByte ba pos
  let k ← tagPayloadKind b.toNat
  let (payload, pos2) ← decodeOpPayload k ba pos1
  let op ← buildOpFromPayload b.toNat payload
  some (op, pos2)

private theorem decodeOpCode_spec {as rs : List Ty} (c : OpCode as rs)
    (ba : ByteArray) (pref suf : List UInt8)
    (hba : ba.data.toList = pref ++ opCodeBytes c ++ suf) :
    decodeOpCode ba pref.length = some (⟨as, rs, c⟩, pref.length + (opCodeBytes c).length) := by
  have ⟨hlt, hkind, hbuild⟩ := opTagAndPayload_bounds c
  unfold opCodeBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeOpCode
  rw [decodes_byte_seq (opTagAndPayload c).1 _ ba pref suf hba]; dsimp only
  have hbt : (UInt8.ofNat (opTagAndPayload c).1).toNat = (opTagAndPayload c).1 :=
    u8_toNat_ofNat_lt (by omega)
  rw [hbt, hkind]; dsimp only [bind, Option.bind]
  have hpay := decodeOpPayload_spec (opTagAndPayload c).2 ba
    (pref ++ [UInt8.ofNat (opTagAndPayload c).1]) suf (hba_shift hba)
  rw [hpay]; dsimp only [bind, Option.bind]
  rw [hbuild]
  simp only [List.length_append, List.length_singleton, Nat.add_assoc]

public def opBytes {rs : List Ty} (op : Op K rs) : List UInt8 :=
  opCodeBytes op.code ++ argsBytes op.args

public def opSigmaBytes (p : (rs : List Ty) × Op K rs) : List UInt8 :=
  opBytes p.2

@[expose] public def emitOp {rs : List Ty} (op : Op K rs) (w : ChunkWriter) : ChunkWriter :=
  emitArgs op.args (emitOpCode op.code w)

private theorem toChunk_emitOp {rs : List Ty} (op : Op K rs) (w : ChunkWriter) :
    (emitOp op w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (opBytes op)) := by
  unfold emitOp opBytes
  rw [toChunk_emitArgs, toChunk_emitOpCode, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

/-- Decode `(rs : List Ty) × Op K rs`. -/
@[expose] public def decodeOp (ba : ByteArray) (pos : Nat) :
    Option (((rs : List Ty) × Op K rs) × Nat) := do
  let (⟨as, rs, code⟩, pos1) ← decodeOpCode ba pos
  let (args, pos2) ← decodeArgs as ba pos1
  some (⟨rs, ⟨code, args⟩⟩, pos2)

private theorem decodeOp_decodes : Decodes decodeOp opSigmaBytes := by
  intro ⟨rs, op⟩ ba pref suf hba
  rcases op with ⟨code, args⟩
  unfold opSigmaBytes opBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeOp
  have hba1 : ba.data.toList = pref ++ opCodeBytes code ++ (argsBytes args ++ suf) := by
    simpa [List.append_assoc] using hba
  rw [decodeOpCode_spec code ba pref _ hba1]; dsimp only [bind, Option.bind]
  have ht := decodes_tail (decodeArgs_decodes _) args ba (pref ++ opCodeBytes code) suf
    (hba_shift hba)
  rw [List.length_append] at ht
  rw [ht]
  simp only [List.length_append, Nat.add_assoc]

/-! ## 2. `TFlat`, `TBlocks`, `FlatFn`, and `FlatModule` Codecs -/

public def symListBytes (ss : List Sym) : List UInt8 :=
  varNatBytes ss.length ++ (ss.map symBytes).flatten

@[expose] public def emitSymListElems : List Sym → ChunkWriter → ChunkWriter
  | [], w => w
  | s :: rest, w => emitSymListElems rest (emitSym s w)

@[expose] public def emitSymList (ss : List Sym) (w : ChunkWriter) : ChunkWriter :=
  emitSymListElems ss (emitVarNat ss.length w)

private theorem toChunk_emitSymListElems (ss : List Sym) (w : ChunkWriter) :
    (emitSymListElems ss w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (ss.map symBytes).flatten) := by
  induction ss generalizing w with
  | nil =>
    simp only [emitSymListElems, List.map_nil, List.flatten_nil, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons s rest ih =>
    simp only [emitSymListElems, List.map_cons, List.flatten_cons]
    rw [ih (emitSym s w), toChunk_emitSym, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

private theorem toChunk_emitSymList (ss : List Sym) (w : ChunkWriter) :
    (emitSymList ss w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (symListBytes ss)) := by
  unfold emitSymList symListBytes
  rw [toChunk_emitSymListElems, toChunk_emitVarNat,
    ByteChunk.append_assoc, ByteChunk.ofBytes_append]

@[expose] public def decodeSymListAux : Nat → ByteArray → Nat → List Sym → Option (List Sym × Nat)
  | 0, _, pos, acc => some (acc.reverse, pos)
  | k + 1, ba, pos, acc => do
    let (s, pos1) ← decodeSym ba pos
    decodeSymListAux k ba pos1 (s :: acc)

@[expose] public def decodeSymList (ba : ByteArray) (pos : Nat) : Option (List Sym × Nat) := do
  let (len, pos1) ← decodeVarNat ba pos
  decodeSymListAux len ba pos1 []

private theorem decodeSymListAux_spec :
    ∀ (ss acc : List Sym) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ (ss.map symBytes).flatten ++ suf →
      decodeSymListAux ss.length ba pref.length acc =
        some (acc.reverse ++ ss, pref.length + (ss.map symBytes).flatten.length)
  | [], acc, ba, pref, suf, _ => by simp [decodeSymListAux]
  | s :: rest, acc, ba, pref, suf, hba => by
    simp only [List.length_cons, List.map_cons, List.flatten_cons] at hba ⊢
    unfold decodeSymListAux
    rw [decodes_seq decodeSym_decodes s _ ba pref suf hba]; dsimp only
    have hrec := decodeSymListAux_spec rest (s :: acc) ba (pref ++ symBytes s) suf (hba_shift hba)
    rw [hrec]
    simp only [List.length_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc]

private theorem decodeSymList_decodes : Decodes decodeSymList symListBytes := by
  intro ss ba pref suf hba
  unfold symListBytes at hba ⊢; unfold decodeSymList
  rw [decodes_seq decodeVarNat_decodes ss.length _ ba pref suf hba]; dsimp only
  have hrec := decodeSymListAux_spec ss [] ba (pref ++ varNatBytes ss.length) suf (hba_shift hba)
  rw [hrec]
  simp only [List.reverse_nil, List.nil_append, List.length_append, Nat.add_assoc]

@[expose] public def inlineHintToNat : InlineHint → Nat
  | .auto => 0
  | .inline => 1
  | .noinline => 2
  | .alwaysInline => 3

@[expose] public def decodeInlineHintNat : Nat → Option InlineHint
  | 0 => some .auto
  | 1 => some .inline
  | 2 => some .noinline
  | 3 => some .alwaysInline
  | _ => none

public def inlineHintBytes (h : InlineHint) : List UInt8 :=
  [UInt8.ofNat (inlineHintToNat h)]

@[expose] public def emitInlineHint (h : InlineHint) (w : ChunkWriter) : ChunkWriter :=
  w.emitRawByte (inlineHintToNat h)

private theorem toChunk_emitInlineHint (h : InlineHint) (w : ChunkWriter) :
    (emitInlineHint h w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (inlineHintBytes h)) := by
  have hlt : inlineHintToNat h < 256 := by cases h <;> decide
  exact toChunk_emitRawByte hlt w

@[expose] public def decodeInlineHint (ba : ByteArray) (pos : Nat) : Option (InlineHint × Nat) := do
  let (b, pos1) ← readByte ba pos
  let h ← decodeInlineHintNat b.toNat
  some (h, pos1)

private theorem decodeInlineHint_decodes : Decodes decodeInlineHint inlineHintBytes := by
  intro h ba pref suf hba
  unfold inlineHintBytes at hba ⊢; unfold decodeInlineHint
  rw [readByte_eq hba]; dsimp only [bind, Option.bind]
  cases h <;> rfl

mutual
public def tflatBytes {rs : List Ty} : TFlat rs → List UInt8
  | .let_ op k => [UInt8.ofNat 0] ++ (opBytes op ++ tflatBytes k)
  | .roAddr sym k => [UInt8.ofNat 11] ++ (symBytes sym ++ tflatBytes k)
  | .fnAddr sym k => [UInt8.ofNat 13] ++ (symBytes sym ++ tflatBytes k)
  | .load t a k => [UInt8.ofNat 1] ++ (tyBytes t ++ (argBytes a ++ tflatBytes k))
  | .store (t := t) v a k =>
    [UInt8.ofNat 2] ++ (tyBytes t ++ (argBytes v ++ (argBytes a ++ tflatBytes k)))
  | .call f (as := as) bs (hint := hint) args k =>
    [UInt8.ofNat 3] ++
      (symBytes f ++ (tyListBytes as ++ (tyListBytes bs ++
        (inlineHintBytes hint ++ (argsBytes args ++ tflatBytes k)))))
  | .callTable tbl (as := as) bs idx args k =>
    [UInt8.ofNat 10] ++
      (symBytes tbl.name ++ (symListBytes tbl.targets ++
        (tyListBytes as ++ (tyListBytes bs ++ (argBytes idx ++ (argsBytes args ++ tflatBytes k))))))
  | .callInd fn (as := as) bs args k =>
    [UInt8.ofNat 14] ++
      (tyListBytes as ++ (tyListBytes bs ++ (argBytes fn ++ (argsBytes args ++ tflatBytes k))))
  | .stackalloc size align ts body k =>
    [UInt8.ofNat 12] ++
      (varNatBytes size ++ (varNatBytes align ++
        (tyListBytes ts ++ (tflatBytes body ++ tflatBytes k))))
  | .jnz c t e => [UInt8.ofNat 4] ++ (argBytes c ++ (tflatBytes t ++ tflatBytes e))
  | .jump (ts := ts) j args =>
    [UInt8.ofNat 5] ++ (tyListBytes ts ++ (varNatBytes j ++ argsBytes args))
  | .ret vs => [UInt8.ofNat 6] ++ argsBytes vs
  | .exit f (as := as) args => [UInt8.ofNat 7] ++ (symBytes f ++ (tyListBytes as ++ argsBytes args))
  | .hlt => [UInt8.ofNat 8]
  | .group bodies k => [UInt8.ofNat 9] ++ (tblocksBytes bodies ++ tflatBytes k)

public def tblocksBytes {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → List UInt8
  | [], .nil => [UInt8.ofNat 0]
  | ts :: _, .cons b bs => [UInt8.ofNat 1] ++ (tyListBytes ts ++ (tflatBytes b ++ tblocksBytes bs))
end

mutual
@[expose] public def emitTFlat {rs : List Ty} : TFlat rs → ChunkWriter → ChunkWriter
  | .let_ op k, w => emitTFlat k (emitOp op (w.emitRawByte 0))
  | .roAddr sym k, w => emitTFlat k (emitSym sym (w.emitRawByte 11))
  | .fnAddr sym k, w => emitTFlat k (emitSym sym (w.emitRawByte 13))
  | .load t a k, w => emitTFlat k (emitArg a (emitTy t (w.emitRawByte 1)))
  | .store (t := t) v a k, w => emitTFlat k (emitArg a (emitArg v (emitTy t (w.emitRawByte 2))))
  | .call f (as := as) bs (hint := hint) args k, w =>
    emitTFlat k (emitArgs args (emitInlineHint hint
      (emitTyList bs (emitTyList as (emitSym f (w.emitRawByte 3))))))
  | .callTable tbl (as := as) bs idx args k, w =>
    emitTFlat k (emitArgs args (emitArg idx (emitTyList bs (emitTyList as
      (emitSymList tbl.targets (emitSym tbl.name (w.emitRawByte 10)))))))
  | .callInd fn (as := as) bs args k, w =>
    emitTFlat k (emitArgs args (emitArg fn (emitTyList bs (emitTyList as (w.emitRawByte 14)))))
  | .stackalloc size align ts body k, w =>
    emitTFlat k (emitTFlat body (emitTyList ts (emitVarNat align (emitVarNat size
      (w.emitRawByte 12)))))
  | .jnz c t e, w => emitTFlat e (emitTFlat t (emitArg c (w.emitRawByte 4)))
  | .jump (ts := ts) j args, w => emitArgs args (emitVarNat j (emitTyList ts (w.emitRawByte 5)))
  | .ret vs, w => emitArgs vs (w.emitRawByte 6)
  | .exit f (as := as) args, w => emitArgs args (emitTyList as (emitSym f (w.emitRawByte 7)))
  | .hlt, w => w.emitRawByte 8
  | .group bodies k, w => emitTFlat k (emitTBlocks bodies (w.emitRawByte 9))

@[expose] public def emitTBlocks {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → ChunkWriter → ChunkWriter
  | [], .nil, w => w.emitRawByte 0
  | ts :: _, .cons b bs, w => emitTBlocks bs (emitTFlat b (emitTyList ts (w.emitRawByte 1)))
end

mutual
private theorem toChunk_emitTFlat {rs : List Ty} :
    ∀ (tf : TFlat rs) (w : ChunkWriter),
      (emitTFlat tf w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (tflatBytes tf))
  | .let_ op k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitOp, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .roAddr sym k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitSym, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .fnAddr sym k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitSym, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .load t a k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitArg, toChunk_emitTy, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .store (t := t) v a k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitArg, toChunk_emitArg, toChunk_emitTy,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .call f (as := as) bs (hint := hint) args k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitArgs, toChunk_emitInlineHint hint,
      toChunk_emitTyList bs, toChunk_emitTyList as, toChunk_emitSym,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .callTable tbl (as := as) bs idx args k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitArgs, toChunk_emitArg, toChunk_emitTyList bs,
      toChunk_emitTyList as, toChunk_emitSymList, toChunk_emitSym,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .callInd fn (as := as) bs args k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitArgs, toChunk_emitArg, toChunk_emitTyList bs,
      toChunk_emitTyList as, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .stackalloc size align ts body k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitTFlat body, toChunk_emitTyList ts,
      toChunk_emitVarNat, toChunk_emitVarNat, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .jnz c t e, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat e, toChunk_emitTFlat t, toChunk_emitArg,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .jump (ts := ts) j args, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitArgs, toChunk_emitVarNat, toChunk_emitTyList ts,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .ret vs, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitArgs, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append]
  | .exit f (as := as) args, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitArgs, toChunk_emitTyList as, toChunk_emitSym, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
  | .hlt, w => by
    simp only [emitTFlat, tflatBytes]
    exact toChunk_emitRawByte (by decide) w
  | .group bodies k, w => by
    simp only [emitTFlat, tflatBytes]
    rw [toChunk_emitTFlat k, toChunk_emitTBlocks bodies, toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]

private theorem toChunk_emitTBlocks {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (w : ChunkWriter),
      (emitTBlocks bs w).toChunk = ByteChunk.append w.toChunk (ByteChunk.ofBytes (tblocksBytes bs))
  | [], .nil, w => by
    simp only [emitTBlocks, tblocksBytes]
    exact toChunk_emitRawByte (by decide) w
  | ts :: _, .cons b bs, w => by
    simp only [emitTBlocks, tblocksBytes]
    rw [toChunk_emitTBlocks bs, toChunk_emitTFlat b, toChunk_emitTyList ts,
      toChunk_emitRawByte (by decide) w]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
end

mutual
@[expose] public def decodeTFlatFuel :
    Nat → (rs : List Ty) → ByteArray → Nat → Option (TFlat rs × Nat)
  | 0, _, _, _ => none
  | fuel + 1, rs, ba, pos => do
    let (tag, pos1) ← readByte ba pos
    match tag.toNat with
    | 0 =>
      let (⟨_ts, op⟩, pos2) ← decodeOp ba pos1
      let (k, pos3) ← decodeTFlatFuel fuel rs ba pos2
      some (.let_ op k, pos3)
    | 1 =>
      let (t, pos2) ← decodeTy ba pos1
      let (a, pos3) ← decodeArg i64 ba pos2
      let (k, pos4) ← decodeTFlatFuel fuel rs ba pos3
      some (.load t a k, pos4)
    | 2 =>
      let (t, pos2) ← decodeTy ba pos1
      let (v, pos3) ← decodeArg t ba pos2
      let (a, pos4) ← decodeArg i64 ba pos3
      let (k, pos5) ← decodeTFlatFuel fuel rs ba pos4
      some (.store v a k, pos5)
    | 3 =>
      let (f, pos2) ← decodeSym ba pos1
      let (as, pos3) ← decodeTyList ba pos2
      let (bs, pos4) ← decodeTyList ba pos3
      let (hint, pos5) ← decodeInlineHint ba pos4
      let (args, pos6) ← decodeArgs as ba pos5
      let (k, pos7) ← decodeTFlatFuel fuel rs ba pos6
      some (.call f bs (hint := hint) args k, pos7)
    | 4 =>
      let (c, pos2) ← decodeArg .bool ba pos1
      let (t, pos3) ← decodeTFlatFuel fuel rs ba pos2
      let (e, pos4) ← decodeTFlatFuel fuel rs ba pos3
      some (.jnz c t e, pos4)
    | 5 =>
      let (ts, pos2) ← decodeTyList ba pos1
      let (j, pos3) ← decodeVarNat ba pos2
      let (args, pos4) ← decodeArgs ts ba pos3
      some (.jump j args, pos4)
    | 6 =>
      let (vs, pos2) ← decodeArgs rs ba pos1
      some (.ret vs, pos2)
    | 7 =>
      let (f, pos2) ← decodeSym ba pos1
      let (as, pos3) ← decodeTyList ba pos2
      let (args, pos4) ← decodeArgs as ba pos3
      some (.exit f args, pos4)
    | 8 => some (.hlt, pos1)
    | 9 =>
      let (⟨_sig, bodies⟩, pos2) ← decodeTBlocksFuel fuel rs ba pos1
      let (k, pos3) ← decodeTFlatFuel fuel rs ba pos2
      some (.group bodies k, pos3)
    | 10 =>
      let (tname, pos2) ← decodeSym ba pos1
      let (tgts, pos3) ← decodeSymList ba pos2
      let (as, pos4) ← decodeTyList ba pos3
      let (bs, pos5) ← decodeTyList ba pos4
      let (idx, pos6) ← decodeArg i32 ba pos5
      let (args, pos7) ← decodeArgs as ba pos6
      let (k, pos8) ← decodeTFlatFuel fuel rs ba pos7
      some (.callTable ⟨tname, tgts⟩ bs idx args k, pos8)
    | 11 =>
      let (sym, pos2) ← decodeSym ba pos1
      let (k, pos3) ← decodeTFlatFuel fuel rs ba pos2
      some (.roAddr sym k, pos3)
    | 12 =>
      let (size, pos2) ← decodeVarNat ba pos1
      let (align, pos3) ← decodeVarNat ba pos2
      let (ts, pos4) ← decodeTyList ba pos3
      let (body, pos5) ← decodeTFlatFuel fuel rs ba pos4
      let (k, pos6) ← decodeTFlatFuel fuel rs ba pos5
      some (.stackalloc size align ts body k, pos6)
    | 13 =>
      let (sym, pos2) ← decodeSym ba pos1
      let (k, pos3) ← decodeTFlatFuel fuel rs ba pos2
      some (.fnAddr sym k, pos3)
    | 14 =>
      let (as, pos2) ← decodeTyList ba pos1
      let (bs, pos3) ← decodeTyList ba pos2
      let (fn, pos4) ← decodeArg i64 ba pos3
      let (args, pos5) ← decodeArgs as ba pos4
      let (k, pos6) ← decodeTFlatFuel fuel rs ba pos5
      some (.callInd fn bs args k, pos6)
    | _ => none

@[expose] public def decodeTBlocksFuel :
    Nat → (rs : List Ty) → ByteArray → Nat →
    Option (((sig : List (List Ty)) × TBlocks rs sig) × Nat)
  | 0, _, _, _ => none
  | fuel + 1, rs, ba, pos => do
    let (tag, pos1) ← readByte ba pos
    match tag.toNat with
    | 0 => some (⟨[], .nil⟩, pos1)
    | 1 =>
      let (ts, pos2) ← decodeTyList ba pos1
      let (b, pos3) ← decodeTFlatFuel fuel rs ba pos2
      let (⟨sig, bs⟩, pos4) ← decodeTBlocksFuel fuel rs ba pos3
      some (⟨ts :: sig, .cons b bs⟩, pos4)
    | _ => none
end

private theorem tflatBytes_pos {rs : List Ty} (tf : TFlat rs) : 0 < (tflatBytes tf).length := by
  cases tf <;> simp [tflatBytes]

private theorem tblocksBytes_pos {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig) :
    0 < (tblocksBytes bs).length := by
  cases bs <;> simp [tblocksBytes]

private meta def mkCodecHypLoc (nm : Lean.Name) :
    Lean.TSyntax [`Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.locationHyp] :=
  ⟨Lean.Syntax.node .none ``Lean.Parser.Tactic.locationHyp
    #[Lean.Syntax.node .none `null #[(Lean.mkIdent nm).raw]]⟩

local syntax "codec_tag " num " in " ident : tactic
macro_rules
  | `(tactic| codec_tag $n:num in $unfoldNm:ident) => do
    let locHle := mkCodecHypLoc `hle
    let hbaId := Lean.mkIdent `hba
    let baId := Lean.mkIdent `ba
    let prefId := Lean.mkIdent `pref
    let sufId := Lean.mkIdent `suf
    `(tactic| (
      unfold $unfoldNm:ident at $hbaId ⊢
      try (unfold $unfoldNm:ident at $locHle
           simp only [List.length_cons, List.length_append] at $locHle)
      rw [decodes_byte_seq $n _ $baId $prefId $sufId $hbaId]; dsimp only
      rw [u8_toNat_ofNat_lt (by decide)]; simp only))

local syntax "codec_field " ident " := " ident " with " term ", " term : tactic
macro_rules
  | `(tactic| codec_field $hnew:ident := $hprev:ident with $dec:term, $val:term) => do
    let baId := Lean.mkIdent `ba
    let sufId := Lean.mkIdent `suf
    `(tactic| (
      let $hnew:ident := hba_shift $hprev
      rw [decodes_seq $dec $val _ $baId _ $sufId $hnew]; dsimp only))

mutual
private theorem decodeTFlatFuel_spec :
    ∀ (fuel : Nat) {rs : List Ty} (tf : TFlat rs) (ba : ByteArray) (pref suf : List UInt8),
      (tflatBytes tf).length ≤ fuel →
      ba.data.toList = pref ++ tflatBytes tf ++ suf →
      decodeTFlatFuel fuel rs ba pref.length =
        some (tf, pref.length + (tflatBytes tf).length)
  | 0, _, tf, _, _, _, hle, _ => by have := tflatBytes_pos tf; omega
  | fuel + 1, rs, tf, ba, pref, suf, hle, hba => by
    unfold decodeTFlatFuel
    cases tf with
    | let_ op k =>
      codec_tag 0 in tflatBytes
      codec_field h1 := hba with decodeOp_decodes, ⟨_, op⟩
      have h2 := decodeTFlatFuel_spec fuel k ba ((pref ++ [UInt8.ofNat 0]) ++ opSigmaBytes ⟨_, op⟩)
        suf (by omega) (hba_shift h1)
      rw [h2]
      simp only [bind, Option.bind, opSigmaBytes, List.length_append, List.length_singleton,
        Nat.add_assoc]
    | roAddr sym k =>
      codec_tag 11 in tflatBytes
      codec_field h1 := hba with decodeSym_decodes, sym
      have h2 := decodeTFlatFuel_spec fuel k ba ((pref ++ [UInt8.ofNat 11]) ++ symBytes sym)
        suf (by omega) (hba_shift h1)
      rw [h2]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | fnAddr sym k =>
      codec_tag 13 in tflatBytes
      codec_field h1 := hba with decodeSym_decodes, sym
      have h2 := decodeTFlatFuel_spec fuel k ba ((pref ++ [UInt8.ofNat 13]) ++ symBytes sym)
        suf (by omega) (hba_shift h1)
      rw [h2]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | load t a k =>
      codec_tag 1 in tflatBytes
      codec_field h1 := hba with decodeTy_decodes, t
      codec_field h2 := h1 with decodeArg_decodes i64, a
      have h3 := decodeTFlatFuel_spec fuel k ba
        (((pref ++ [UInt8.ofNat 1]) ++ tyBytes t) ++ argBytes a) suf (by omega) (hba_shift h2)
      rw [h3]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | @store t v a k =>
      codec_tag 2 in tflatBytes
      codec_field h1 := hba with decodeTy_decodes, t
      codec_field h2 := h1 with decodeArg_decodes t, v
      codec_field h3 := h2 with decodeArg_decodes i64, a
      have h4 := decodeTFlatFuel_spec fuel k ba
        ((((pref ++ [UInt8.ofNat 2]) ++ tyBytes t) ++ argBytes v) ++ argBytes a)
        suf (by omega) (hba_shift h3)
      rw [h4]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | @call f as bs args k hint =>
      codec_tag 3 in tflatBytes
      codec_field h1 := hba with decodeSym_decodes, f
      codec_field h2 := h1 with decodeTyList_decodes, as
      codec_field h3 := h2 with decodeTyList_decodes, bs
      codec_field h4 := h3 with decodeInlineHint_decodes, hint
      codec_field h5 := h4 with decodeArgs_decodes as, args
      have h6 := decodeTFlatFuel_spec fuel k ba
        ((((((pref ++ [UInt8.ofNat 3]) ++ symBytes f) ++ tyListBytes as) ++
          tyListBytes bs) ++ inlineHintBytes hint) ++ argsBytes args)
        suf (by omega) (hba_shift h5)
      rw [h6]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | @callTable tbl as bs idx args k =>
      codec_tag 10 in tflatBytes
      codec_field h1 := hba with decodeSym_decodes, tbl.name
      codec_field h2 := h1 with decodeSymList_decodes, tbl.targets
      codec_field h3 := h2 with decodeTyList_decodes, as
      codec_field h4 := h3 with decodeTyList_decodes, bs
      codec_field h5 := h4 with decodeArg_decodes i32, idx
      codec_field h6 := h5 with decodeArgs_decodes as, args
      have h7 := decodeTFlatFuel_spec fuel k ba
        (((((((pref ++ [UInt8.ofNat 10]) ++ symBytes tbl.name) ++ symListBytes tbl.targets) ++
          tyListBytes as) ++ tyListBytes bs) ++ argBytes idx) ++ argsBytes args)
        suf (by omega) (hba_shift h6)
      rw [h7]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | @callInd fn as bs args k =>
      codec_tag 14 in tflatBytes
      codec_field h1 := hba with decodeTyList_decodes, as
      codec_field h2 := h1 with decodeTyList_decodes, bs
      codec_field h3 := h2 with decodeArg_decodes i64, fn
      codec_field h4 := h3 with decodeArgs_decodes as, args
      have h5 := decodeTFlatFuel_spec fuel k ba
        (((((pref ++ [UInt8.ofNat 14]) ++ tyListBytes as) ++
          tyListBytes bs) ++ argBytes fn) ++ argsBytes args)
        suf (by omega) (hba_shift h4)
      rw [h5]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | stackalloc size align ts body k =>
      codec_tag 12 in tflatBytes
      codec_field h1 := hba with decodeVarNat_decodes, size
      codec_field h2 := h1 with decodeVarNat_decodes, align
      codec_field h3 := h2 with decodeTyList_decodes, ts
      let h4 := hba_shift h3
      have hb : ba.data.toList = ((((pref ++ [UInt8.ofNat 12]) ++ varNatBytes size) ++
          varNatBytes align) ++ tyListBytes ts) ++ tflatBytes body ++ (tflatBytes k ++ suf) := by
        simpa [List.append_assoc] using h4
      have h5 := decodeTFlatFuel_spec fuel body ba
        ((((pref ++ [UInt8.ofNat 12]) ++ varNatBytes size) ++ varNatBytes align) ++ tyListBytes ts)
        (tflatBytes k ++ suf) (by omega) hb
      rw [h5]; dsimp only [bind, Option.bind]
      have hk : ba.data.toList = (((((pref ++ [UInt8.ofNat 12]) ++ varNatBytes size) ++
          varNatBytes align) ++ tyListBytes ts) ++ tflatBytes body) ++ tflatBytes k ++ suf := by
        simpa [List.append_assoc] using hb
      have h6 := decodeTFlatFuel_spec fuel k ba
        (((((pref ++ [UInt8.ofNat 12]) ++ varNatBytes size) ++ varNatBytes align) ++
          tyListBytes ts) ++ tflatBytes body) suf (by omega) hk
      rw [← List.length_append, h6]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]
    | jnz c t e =>
      codec_tag 4 in tflatBytes
      codec_field h1 := hba with decodeArg_decodes .bool, c
      let h2 := hba_shift h1
      have ht : ba.data.toList = ((pref ++ [UInt8.ofNat 4]) ++ argBytes c) ++ tflatBytes t ++
          (tflatBytes e ++ suf) := by simpa [List.append_assoc] using h2
      have h3 := decodeTFlatFuel_spec fuel t ba ((pref ++ [UInt8.ofNat 4]) ++ argBytes c)
        (tflatBytes e ++ suf) (by omega) ht
      rw [h3]; dsimp only [bind, Option.bind]
      have h4 := decodeTFlatFuel_spec fuel e ba
        (((pref ++ [UInt8.ofNat 4]) ++ argBytes c) ++ tflatBytes t) suf (by omega) (hba_shift h2)
      rw [List.length_append] at h4
      rw [h4]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]
    | @jump ts j args =>
      codec_tag 5 in tflatBytes
      codec_field h1 := hba with decodeTyList_decodes, ts
      codec_field h2 := h1 with decodeVarNat_decodes, j
      rw [decodes_tail (decodeArgs_decodes ts) args ba _ suf (hba_shift h2)]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | ret vs =>
      codec_tag 6 in tflatBytes
      rw [decodes_tail (decodeArgs_decodes rs) vs ba _ suf (hba_shift hba)]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | @exit f as args =>
      codec_tag 7 in tflatBytes
      codec_field h1 := hba with decodeSym_decodes, f
      codec_field h2 := h1 with decodeTyList_decodes, as
      rw [decodes_tail (decodeArgs_decodes as) args ba _ suf (hba_shift h2)]
      simp only [bind, Option.bind, List.length_append, List.length_singleton, Nat.add_assoc]
    | hlt =>
      unfold tflatBytes at hba ⊢; rw [readByte_eq hba]; rfl
    | group bodies k =>
      codec_tag 9 in tflatBytes
      let h1 := hba_shift hba
      have hb : ba.data.toList = (pref ++ [UInt8.ofNat 9]) ++ tblocksBytes bodies ++
          (tflatBytes k ++ suf) := by simpa [List.append_assoc] using h1
      have h2 := decodeTBlocksFuel_spec fuel bodies ba (pref ++ [UInt8.ofNat 9])
        (tflatBytes k ++ suf) (by omega) hb
      rw [h2]; dsimp only [bind, Option.bind]
      have h3 := decodeTFlatFuel_spec fuel k ba
        ((pref ++ [UInt8.ofNat 9]) ++ tblocksBytes bodies) suf (by omega) (hba_shift h1)
      rw [List.length_append] at h3
      rw [h3]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]

private theorem decodeTBlocksFuel_spec :
    ∀ (fuel : Nat) {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig)
      (ba : ByteArray) (pref suf : List UInt8),
      (tblocksBytes bs).length ≤ fuel →
      ba.data.toList = pref ++ tblocksBytes bs ++ suf →
      decodeTBlocksFuel fuel rs ba pref.length =
        some (⟨sig, bs⟩, pref.length + (tblocksBytes bs).length)
  | 0, _, _, bs, _, _, _, hle, _ => by have := tblocksBytes_pos bs; omega
  | fuel + 1, rs, sig, bs, ba, pref, suf, hle, hba => by
    unfold decodeTBlocksFuel
    cases bs with
    | nil => unfold tblocksBytes at hba ⊢; rw [readByte_eq hba]; rfl
    | @cons ts sig' b rest =>
      codec_tag 1 in tblocksBytes
      codec_field h1 := hba with decodeTyList_decodes, ts
      let h2 := hba_shift h1
      have hb : ba.data.toList = ((pref ++ [UInt8.ofNat 1]) ++ tyListBytes ts) ++
          tflatBytes b ++ (tblocksBytes rest ++ suf) := by simpa [List.append_assoc] using h2
      have h3 := decodeTFlatFuel_spec fuel b ba ((pref ++ [UInt8.ofNat 1]) ++ tyListBytes ts)
        (tblocksBytes rest ++ suf) (by omega) hb
      rw [h3]; dsimp only [bind, Option.bind]
      have h4 := decodeTBlocksFuel_spec fuel rest ba
        (((pref ++ [UInt8.ofNat 1]) ++ tyListBytes ts) ++ tflatBytes b)
        suf (by omega) (hba_shift h2)
      rw [List.length_append] at h4
      rw [h4]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]
end

public def flatFnBytes (fn : FlatFn) : List UInt8 :=
  symBytes fn.name ++ (tyListBytes fn.as ++ (tyListBytes fn.rs ++ tflatBytes fn.body))

/-- Emit one `FlatFn`. -/
@[expose] public def emitFlatFn (fn : FlatFn) (w : ChunkWriter) : ChunkWriter :=
  emitTFlat fn.body (emitTyList fn.rs (emitTyList fn.as (emitSym fn.name w)))

/-- Encode one `FlatFn` directly into a standalone `ByteChunk`. -/
@[expose] public def encodeFlatFnChunk (fn : FlatFn) : ByteChunk :=
  (emitFlatFn fn ChunkWriter.empty).toChunk

private theorem toChunk_emitFlatFn (fn : FlatFn) (w : ChunkWriter) :
    (emitFlatFn fn w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (flatFnBytes fn)) := by
  unfold emitFlatFn flatFnBytes
  rw [toChunk_emitTFlat, toChunk_emitTyList fn.rs, toChunk_emitTyList fn.as, toChunk_emitSym]
  simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]

private theorem encodeFlatFnChunk_eq (fn : FlatFn) :
    encodeFlatFnChunk fn = ByteChunk.ofBytes (flatFnBytes fn) := by
  unfold encodeFlatFnChunk
  rw [toChunk_emitFlatFn]
  exact ByteChunk.empty_append _

/-- Decode one `FlatFn`. -/
@[expose] public def decodeFlatFn (ba : ByteArray) (pos : Nat) : Option (FlatFn × Nat) := do
  let (name, pos1) ← decodeSym ba pos
  let (as, pos2) ← decodeTyList ba pos1
  let (rs, pos3) ← decodeTyList ba pos2
  let (body, pos4) ← decodeTFlatFuel (ba.size - pos3 + 1) rs ba pos3
  some (⟨name, as, rs, body⟩, pos4)

private theorem decodeFlatFn_decodes : Decodes decodeFlatFn flatFnBytes := by
  intro ⟨name, as, rs, body⟩ ba pref suf hba
  unfold flatFnBytes at hba ⊢; dsimp only at hba ⊢; unfold decodeFlatFn
  rw [decodes_seq decodeSym_decodes name _ ba pref suf hba]; dsimp only
  let h1 := hba_shift hba
  rw [decodes_seq decodeTyList_decodes as _ ba _ suf h1]; dsimp only
  let h2 := hba_shift h1
  rw [decodes_seq decodeTyList_decodes rs _ ba _ suf h2]; dsimp only
  have hlen := ba_size_of_eq (hba_shift h2)
  simp only [List.length_append] at hlen
  have h4 := decodeTFlatFuel_spec
    (ba.size - (((pref ++ symBytes name) ++ tyListBytes as) ++ tyListBytes rs).length + 1)
    body ba (((pref ++ symBytes name) ++ tyListBytes as) ++ tyListBytes rs) suf
    (by simp only [List.length_append]; omega) (hba_shift h2)
  rw [h4]
  simp only [bind, Option.bind, List.length_append, Nat.add_assoc]

/-! ## 3. Whole-Module & Sharded `FlatModule` Binary Codec (`encodeModuleToNat`) -/

public def flatFnListBytes (fns : List FlatFn) : List UInt8 :=
  varNatBytes fns.length ++ (fns.map flatFnBytes).flatten

/-- Emit a slice of `FlatFn`s into `ChunkWriter`. -/
@[expose] public def emitFlatFnElems : List FlatFn → ChunkWriter → ChunkWriter
  | [], w => w
  | fn :: rest, w => emitFlatFnElems rest (emitFlatFn fn w)

/-- Encode a slice of PHOAS `Fn`s into one `ByteChunk` (for PR-4 parallel shards). -/
@[expose] public def encodeFnSliceChunk (fns : List Fn) : ByteChunk :=
  (mergeChunkList (fns.map fun fn => encodeFlatFnChunk (FlatFn.ofFn fn)) ChunkWriter.empty).toChunk

/-- Assemble pre-encoded `Fn`-slice chunks and total count `n` into a `FlatModule` wire `Nat`. -/
@[expose] public def combineFnSliceChunks (totalFns : Nat) (chunks : List ByteChunk) : Nat :=
  let w0 := emitVarNat totalFns ChunkWriter.empty
  (mergeChunkList chunks w0).finish

/-- Encode `fns : List FlatFn` into a single length-sentineled `Nat`. -/
@[expose] public def encodeFlatFnList (fns : List FlatFn) : Nat :=
  let w0 := emitVarNat fns.length ChunkWriter.empty
  (emitFlatFnElems fns w0).finish

/-- Encode a `FlatModule` into a single length-sentineled `Nat` (`decodeBytes` format). -/
@[expose] public def encodeFlatModule (fm : FlatModule) : Nat :=
  encodeFlatFnList fm.fns.toList

/-- Encode a PHOAS `Module` directly into a `FlatModule` `Nat` without allocating `HashMap`. -/
@[expose] public def encodeModuleToNat (M : Module) : Nat :=
  encodeFlatFnList (M.fns.map FlatFn.ofFn)

private theorem toChunk_emitFlatFnElems (fns : List FlatFn) (w : ChunkWriter) :
    (emitFlatFnElems fns w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (fns.map flatFnBytes).flatten) := by
  induction fns generalizing w with
  | nil =>
    simp only [emitFlatFnElems, List.map_nil, List.flatten_nil, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons fn rest ih =>
    simp only [emitFlatFnElems, List.map_cons, List.flatten_cons]
    rw [ih (emitFlatFn fn w), toChunk_emitFlatFn, ByteChunk.append_assoc, ByteChunk.ofBytes_append]

private theorem encodeFlatFnList_eq_encodeBytes (fns : List FlatFn) :
    encodeFlatFnList fns = encodeBytes (flatFnListBytes fns) := by
  unfold encodeFlatFnList ChunkWriter.finish flatFnListBytes
  dsimp only
  rw [toChunk_emitFlatFnElems, toChunk_emitVarNat]
  change (ByteChunk.append (ByteChunk.append ChunkWriter.empty.toChunk _) _).finish = _
  have he : ChunkWriter.empty.toChunk = ByteChunk.empty := rfl
  rw [he, ByteChunk.empty_append, ByteChunk.ofBytes_append, ByteChunk.finish_ofBytes]

public theorem encodeModuleToNat_eq (M : Module) :
    encodeModuleToNat M = encodeFlatModule (FlatModule.ofModule M) := by
  unfold encodeModuleToNat encodeFlatModule FlatModule.ofModule
  rfl

private theorem encodeFnSliceChunk_eq (fns : List Fn) :
    encodeFnSliceChunk fns =
      ByteChunk.ofBytes ((fns.map (fun fn => flatFnBytes (FlatFn.ofFn fn))).flatten) := by
  unfold encodeFnSliceChunk
  rw [toChunk_mergeChunkList]
  have he : ChunkWriter.empty.toChunk = ByteChunk.empty := rfl
  rw [he, ByteChunk.empty_append]
  induction fns with
  | nil => rfl
  | cons fn rest ih =>
    simp only [List.map_cons, List.foldl_cons, ByteChunk.empty_append, List.flatten_cons]
    rw [foldl_append_eq, ih, encodeFlatFnChunk_eq, ByteChunk.ofBytes_append]

private theorem flatten_map_flatten {α : Type _} {β : Type _} (f : α → β) (xs : List (List α)) :
    (xs.flatten.map f) = (xs.map fun x => x.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatten_cons, List.map_append, ih]

public theorem combineFnSliceChunks_eq (slices : List (List Fn)) :
    combineFnSliceChunks slices.flatten.length (slices.map encodeFnSliceChunk) =
      encodeModuleToNat { fns := slices.flatten, externs := [], exits := [] } := by
  unfold combineFnSliceChunks encodeModuleToNat ChunkWriter.finish
  dsimp only
  rw [encodeFlatFnList_eq_encodeBytes]
  simp only [flatFnListBytes, List.length_map]
  rw [toChunk_mergeChunkList, toChunk_emitVarNat]
  change (ByteChunk.append (ByteChunk.append ChunkWriter.empty.toChunk _) _).finish = _
  have he : ChunkWriter.empty.toChunk = ByteChunk.empty := rfl
  rw [he, ByteChunk.empty_append]
  have hmerge : (slices.map encodeFnSliceChunk).foldl ByteChunk.append ByteChunk.empty =
      ByteChunk.ofBytes ((slices.flatten.map FlatFn.ofFn).map flatFnBytes).flatten := by
    have hfl1 : slices.flatten.map FlatFn.ofFn =
        (slices.map fun x => x.map FlatFn.ofFn).flatten :=
      flatten_map_flatten FlatFn.ofFn slices
    have hfl2 : ((slices.map fun x => x.map FlatFn.ofFn).flatten).map flatFnBytes =
        ((slices.map fun x => x.map FlatFn.ofFn).map fun y => y.map flatFnBytes).flatten :=
      flatten_map_flatten flatFnBytes (slices.map fun x => x.map FlatFn.ofFn)
    rw [hfl1, hfl2]
    clear hfl1 hfl2
    simp only [List.map_map, Function.comp_def, List.flatten_flatten]
    induction slices with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.map_cons, List.foldl_cons, ByteChunk.empty_append, List.flatten_cons]
      rw [foldl_append_eq, ih, encodeFnSliceChunk_eq, ByteChunk.ofBytes_append]
  rw [hmerge, ByteChunk.ofBytes_append, ByteChunk.finish_ofBytes]

@[expose] public def decodeFlatFnListAux :
    Nat → ByteArray → Nat → Array FlatFn → Option (Array FlatFn × Nat)
  | 0, _, pos, acc => some (acc, pos)
  | k + 1, ba, pos, acc => do
    let (fn, pos1) ← decodeFlatFn ba pos
    decodeFlatFnListAux k ba pos1 (acc.push fn)

/-- Decode a sentineled `Nat` into a `FlatModule` (rebuilding `HashMap` index). -/
@[expose] public def decodeFlatModule (n : Nat) : Option FlatModule := do
  let ba := decodeByteArray n
  let (len, pos1) ← decodeVarNat ba 0
  let (fns, pos2) ← decodeFlatFnListAux len ba pos1 (Array.emptyWithCapacity len)
  if pos2 == ba.size then
    some ⟨fns, buildFnIndex fns, rfl⟩
  else
    none

private theorem decodeFlatFnListAux_spec :
    ∀ (fns : List FlatFn) (acc : Array FlatFn) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ (fns.map flatFnBytes).flatten ++ suf →
      decodeFlatFnListAux fns.length ba pref.length acc =
        some (acc ++ fns.toArray, pref.length + (fns.map flatFnBytes).flatten.length)
  | [], acc, ba, pref, suf, _ => by simp [decodeFlatFnListAux]
  | fn :: rest, acc, ba, pref, suf, hba => by
    simp only [List.length_cons, List.map_cons, List.flatten_cons] at hba ⊢
    unfold decodeFlatFnListAux
    rw [decodes_seq decodeFlatFn_decodes fn _ ba pref suf hba]; dsimp only
    have hrec := decodeFlatFnListAux_spec rest (acc.push fn) ba
      (pref ++ flatFnBytes fn) suf (hba_shift hba)
    rw [hrec]
    congr 2
    · apply Array.ext'
      simp [Array.toList_append]
    · simp only [List.length_append, Nat.add_assoc]

/-- Verified roundtrip: decoding `encodeFlatFnList fns` recovers `fns.toArray`. -/
private theorem decodeFlatModule_encodeFlatFnList (fns : List FlatFn) :
    decodeFlatModule (encodeFlatFnList fns) =
      some ⟨fns.toArray, buildFnIndex fns.toArray, rfl⟩ := by
  unfold decodeFlatModule
  rw [encodeFlatFnList_eq_encodeBytes]
  have hba : (decodeByteArray (encodeBytes (flatFnListBytes fns))).data.toList =
      flatFnListBytes fns := by
    rw [decodeByteArray_data_toList, decodeBytes_encodeBytes]
  have hba1 : (decodeByteArray (encodeBytes (flatFnListBytes fns))).data.toList =
      [] ++ varNatBytes fns.length ++ ((fns.map flatFnBytes).flatten ++ []) := by
    simpa [flatFnListBytes, List.append_assoc] using hba
  have hdec0 := decodeVarNat_decodes fns.length _ [] _ hba1
  rw [List.length_nil, Nat.zero_add] at hdec0
  dsimp only
  rw [hdec0]; dsimp only [bind, Option.bind]
  have hba2 : (decodeByteArray (encodeBytes (flatFnListBytes fns))).data.toList =
      varNatBytes fns.length ++ (fns.map flatFnBytes).flatten ++ [] := by
    simpa [flatFnListBytes] using hba
  have hrec := decodeFlatFnListAux_spec fns (Array.emptyWithCapacity fns.length) _
    (varNatBytes fns.length) [] hba2
  rw [hrec]; dsimp only
  have hsz : (decodeByteArray (encodeBytes (flatFnListBytes fns))).size =
      (varNatBytes fns.length).length + (fns.map flatFnBytes).flatten.length := by
    have h1 := ba_size_of_eq hba
    simp only [flatFnListBytes, List.length_append] at h1
    exact h1
  have heq_pos :
      (((varNatBytes fns.length).length + (fns.map flatFnBytes).flatten.length) ==
        (decodeByteArray (encodeBytes (flatFnListBytes fns))).size) = true := by
    rw [hsz]
    exact beq_self_eq_true _
  rw [codec_ite_true_of heq_pos]
  simp [Array.emptyWithCapacity]

/-- Proved binary codec inverse for every `FlatModule`. -/
public theorem decodeFlatModule_encodeFlatModule (fm : FlatModule) :
    decodeFlatModule (encodeFlatModule fm) = some fm := by
  cases fm with
  | mk fns index index_eq =>
    unfold encodeFlatModule
    rw [decodeFlatModule_encodeFlatFnList]
    subst index_eq
    simp

/-- Proved binary codec inverse directly from source PHOAS `Module`. -/
public theorem decodeFlatModule_encodeModuleToNat (M : Module) :
    decodeFlatModule (encodeModuleToNat M) = some (FlatModule.ofModule M) := by
  rw [encodeModuleToNat_eq]
  exact decodeFlatModule_encodeFlatModule (FlatModule.ofModule M)

/-! ## 4. `InterpRealization`: Optional Pre-Serialized Certificate & Sharded Constructors -/

/-- Optional pre-serialized certificate for giant modules (e.g. 485-fn `bvSolveUnit`). -/
public structure InterpRealization (U : QbeUnit) where
  flatNat : Nat
  noExterns : U.mod.externs = []
  refines : ∃ fm, decodeFlatModule flatNat = some fm ∧ fm.Refines U.mod

/-- Direct constructor for arbitrary `QbeUnit` with zero externs. -/
@[expose] public def InterpRealization.ofUnit (U : QbeUnit) (hext : U.mod.externs = []) :
    InterpRealization U where
  flatNat := encodeModuleToNat U.mod
  noExterns := hext
  refines := ⟨FlatModule.ofModule U.mod, decodeFlatModule_encodeModuleToNat U.mod,
    FlatModule.ofModule_refines U.mod⟩

/-- Pre-reduced literal constructor when `flatNat = encodeModuleToNat U.mod` is proved by `rfl`. -/
@[expose] public def InterpRealization.ofEncodedNat (U : QbeUnit) (flatNat : Nat)
    (hext : U.mod.externs = []) (hflat : flatNat = encodeModuleToNat U.mod) :
    InterpRealization U where
  flatNat := flatNat
  noExterns := hext
  refines := ⟨FlatModule.ofModule U.mod, hflat ▸ decodeFlatModule_encodeModuleToNat U.mod,
    FlatModule.ofModule_refines U.mod⟩

/-- Sharded constructor assembling pre-encoded `Fn`-slice `ByteChunk`s (used by PR-4 `BvSolve`). -/
@[expose] public def InterpRealization.ofFnChunks (U : QbeUnit) (flatNat : Nat)
    (hext : U.mod.externs = []) (chunks : List (List Fn × ByteChunk))
    (hpart : (chunks.map Prod.fst).flatten = U.mod.fns)
    (hslices : ∀ p ∈ chunks, encodeFnSliceChunk p.1 = p.2)
    (hflat : flatNat = combineFnSliceChunks U.mod.fns.length (chunks.map Prod.snd)) :
    InterpRealization U where
  flatNat := flatNat
  noExterns := hext
  refines := by
    have hcmap : chunks.map Prod.snd = (chunks.map Prod.fst).map encodeFnSliceChunk := by
      clear hflat hpart
      induction chunks with
      | nil => rfl
      | cons p rest ih =>
        have hp : encodeFnSliceChunk p.1 = p.2 := hslices p (by simp)
        have hrest : ∀ q ∈ rest, encodeFnSliceChunk q.1 = q.2 :=
          fun q hq => hslices q (by simp [hq])
        simp [hp, ih hrest]
    have heq : flatNat = encodeModuleToNat U.mod := by
      rw [hflat, hcmap, ← hpart, combineFnSliceChunks_eq]
      simp only [encodeModuleToNat, hpart]
    exact ⟨FlatModule.ofModule U.mod, heq ▸ decodeFlatModule_encodeModuleToNat U.mod,
      FlatModule.ofModule_refines U.mod⟩

/-- Decoded-`FlatModule` interpreter observation evaluated by `runExec` in `.interp` mode. -/
@[expose] public def interpFlatNatResult (flatNat : Nat) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (fuel : Nat) : InterpCallResult :=
  match decodeFlatModule flatNat with
  | some fm => (interpFlatCallBA fm fn abi (inputsToByteArrays ins) fuel).toCallResult
  | none => .badAbi

/-- **Soundness of interpreter minting.** Any decoded `FlatModule` observation of a valid
`InterpRealization` on an admitted input yields `P.Returns ins obs` in the kernel. -/
public theorem InterpRealization.returns {P : NativeProc} (ir : InterpRealization P.unit)
    {ins : NativeInputs} {fuel : Nat} {obs : NativeObs} (hdom : P.dom ins = true)
    (hrun : interpFlatNatResult ir.flatNat P.fn P.abi ins fuel = .ok obs) :
    P.Returns ins obs := by
  obtain ⟨fm, hdec, href⟩ := ir.refines
  unfold interpFlatNatResult at hrun
  rw [hdec] at hrun
  exact interpFlatCall_returns ir.noExterns hdom
    ((interpFlatCallBA_eq_interpFlatCall fm P.fn P.abi ins fuel).symm.trans hrun) href

end LeanQbe.T.Native
