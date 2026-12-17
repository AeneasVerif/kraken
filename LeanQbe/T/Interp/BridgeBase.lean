module

public import LeanQbe.T.Interp.Spec
public import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Wire-Codec & Linear Arena Equivalence Helpers (`LeanQbe.T.Interp.BridgeBase`)

Sections 1–2 (wire-codec roundtrips and `SpecArena.toArenaMem` simulation) supporting
`LeanQbe.T.Interp.Bridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

namespace InterpBridgeBase
end InterpBridgeBase
open InterpBridgeBase
/-! ## 1. Wire-Codec Equivalence & Roundtrip Proofs -/

private theorem hasBytePrefix_append (p rest : List UInt8) :
    hasBytePrefix p (p ++ rest) = true := by
  induction p with
  | nil => rfl
  | cons b ps ih => simp [hasBytePrefix, ih]

private theorem stripLqb0Header_append (payload : List UInt8) :
    stripLqb0Header (lqb0Magic ++ payload) = some payload := by
  unfold stripLqb0Header
  rw [hasBytePrefix_append]
  simp [lqb0Magic]

private theorem byteArray_mk_toList_eq_decodeByteArray {prog : SizedBytes} (hval : prog.Valid) :
    ByteArray.mk prog.toList.toArray = decodeByteArray prog.n := by
  have h1 : prog.toByteArray = decodeByteArray prog.n :=
    SizedBytes.toByteArray_eq_decodeByteArray hval
  rw [← h1]
  cases htb : prog.toByteArray with
  | mk arr =>
    have hlist : arr.toList = prog.toList := by
      have h := SizedBytes.toByteArray_data_toList prog
      rw [htb] at h; exact h
    congr 1; apply Array.ext'; simpa using hlist.symm

/-- Exact correspondence: whenever `InterpCodec.decodeFlatModule prog.n = some fm` on a valid
`SizedBytes`, `decodeFlatBytes prog = some ⟨fm.fns.toList, []⟩`. -/
public theorem decodeFlatBytes_of_decodeFlatModule {prog : SizedBytes} (hval : prog.Valid)
    {fm : FlatModule} (hdec : decodeFlatModule prog.n = some fm) :
    decodeFlatBytes prog = some ⟨fm.fns.toList, []⟩ := by
  have hvalid : prog.valid = true := (SizedBytes.valid_iff prog).mpr hval
  unfold decodeFlatModule at hdec
  unfold decodeFlatBytes decodeFlatModuleBytes
  rw [ite_true_of hvalid, byteArray_mk_toList_eq_decodeByteArray hval]
  dsimp only [bind, Option.bind] at hdec ⊢
  cases h1 : decodeVarNat (decodeByteArray prog.n) 0 with
  | none => rw [h1] at hdec; cases hdec
  | some p1 =>
    rcases p1 with ⟨len, pos1⟩
    rw [h1] at hdec; dsimp only at hdec ⊢
    cases h2 : decodeFlatFnListAux len (decodeByteArray prog.n) pos1
        (Array.emptyWithCapacity len) with
    | none => rw [h2] at hdec; cases hdec
    | some p2 =>
      rcases p2 with ⟨fns, pos2⟩
      rw [h2] at hdec; dsimp only at hdec ⊢
      by_cases hsz : (pos2 == (decodeByteArray prog.n).size) = true
      · rw [ite_true_of hsz] at hdec
        unfold decodeRodataSection; rw [ite_true_of hsz]; cases hdec; rfl
      · rw [ite_false_of hsz] at hdec; cases hdec

private def ByteChunkValid (c : ByteChunk) : Prop :=
  c.val < 2 ^ (8 * c.len)

private theorem byteChunkValid_ofBytes (bs : List UInt8) : ByteChunkValid (ByteChunk.ofBytes bs) :=
  littleEndian_lt bs

private theorem byteChunkValid_empty : ByteChunkValid ByteChunk.empty := by
  simp [ByteChunkValid, ByteChunk.empty]

private theorem byteChunkValid_append {a b : ByteChunk} (ha : ByteChunkValid a)
    (hb : ByteChunkValid b) : ByteChunkValid (ByteChunk.append a b) := by
  unfold ByteChunkValid at ha hb ⊢
  simp only [ByteChunk.append, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add]
  have h1 : b.val * 2 ^ (8 * a.len) + 2 ^ (8 * a.len) ≤ 2 ^ (8 * b.len) * 2 ^ (8 * a.len) := by
    calc b.val * 2 ^ (8 * a.len) + 2 ^ (8 * a.len)
        = (b.val + 1) * 2 ^ (8 * a.len) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (8 * b.len) * 2 ^ (8 * a.len) := Nat.mul_le_mul_right _ hb
  rw [Nat.mul_comm (2 ^ (8 * a.len)) (2 ^ (8 * b.len))]
  omega

private theorem byteChunkValid_finish {c : ByteChunk} (hc : ByteChunkValid c) :
    (SizedBytes.mk c.len c.finish).Valid := by
  unfold ByteChunkValid at hc
  unfold SizedBytes.Valid ByteChunk.finish
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
    Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc]

private theorem byteChunkValid_app {w : ChunkWriter} (hw : ByteChunkValid w.toChunk)
    {bs : List UInt8} : ByteChunkValid (ByteChunk.append w.toChunk (ByteChunk.ofBytes bs)) :=
  byteChunkValid_append hw (byteChunkValid_ofBytes bs)

private theorem byteChunkValid_raw {b : Nat} (hb : b < 256) {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (w.emitRawByte b).toChunk :=
  toChunk_emitRawByte hb w ▸ byteChunkValid_app hw

private theorem byteChunkValid_varNat {n : Nat} {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitVarNat n w).toChunk :=
  toChunk_emitVarNat n w ▸ byteChunkValid_app hw

private theorem byteChunkValid_ty {t : Ty} {w : ChunkWriter} (hw : ByteChunkValid w.toChunk) :
    ByteChunkValid (emitTy t w).toChunk := toChunk_emitTy t w ▸ byteChunkValid_app hw

private theorem byteChunkValid_fmt {f : Fmt} {w : ChunkWriter} (hw : ByteChunkValid w.toChunk) :
    ByteChunkValid (emitFmt f w).toChunk := toChunk_emitFmt f w ▸ byteChunkValid_app hw

private theorem byteChunkValid_sym {s : Sym} {w : ChunkWriter} (hw : ByteChunkValid w.toChunk) :
    ByteChunkValid (emitSym s w).toChunk := toChunk_emitSym s w ▸ byteChunkValid_app hw

private theorem byteChunkValid_arg {t : Ty} {a : Arg K t} {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitArg a w).toChunk :=
  toChunk_emitArg a w ▸ byteChunkValid_app hw

private theorem byteChunkValid_args {ts : List Ty} {as : Tup (Arg K) ts} {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitArgs as w).toChunk :=
  toChunk_emitArgs as w ▸ byteChunkValid_app hw

private theorem byteChunkValid_tyList {ts : List Ty} {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitTyList ts w).toChunk :=
  toChunk_emitTyList ts w ▸ byteChunkValid_app hw

private theorem byteChunkValid_rawBytes {bs : List UInt8} {w : ChunkWriter}
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitRawBytes bs w).toChunk :=
  toChunk_emitRawBytes bs w ▸ byteChunkValid_app hw

private theorem byteChunkValid_emitOpPayload (p : OpPayload) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitOpPayload p w).toChunk := by
  cases p with
  | none => exact hw
  | ty _ => exact byteChunkValid_ty hw
  | tyImm _ imm => exact byteChunkValid_raw imm.isLt (byteChunkValid_ty hw)
  | nat1 _ => exact byteChunkValid_varNat hw
  | nat2 _ _ => exact byteChunkValid_varNat (byteChunkValid_varNat hw)
  | ty2 _ _ => exact byteChunkValid_ty (byteChunkValid_ty hw)
  | cmp o _ => exact byteChunkValid_ty (byteChunkValid_raw (by cases o <;> decide) hw)
  | fcmp o _ => exact byteChunkValid_ty (byteChunkValid_raw (by cases o <;> decide) hw)
  | fpNat _ _ => exact byteChunkValid_varNat (byteChunkValid_fmt hw)
  | natFp _ _ => exact byteChunkValid_fmt (byteChunkValid_varNat hw)
  | fcvt _ _ => exact byteChunkValid_fmt (byteChunkValid_fmt hw)
  | ty2Nat _ _ _ => exact byteChunkValid_varNat (byteChunkValid_ty (byteChunkValid_ty hw))

private theorem byteChunkValid_emitOpCode {as rs : List Ty} (c : OpCode as rs) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitOpCode c w).toChunk := by
  have htag : (opTagAndPayload c).1 < 256 := by
    cases c with
    | prefetch h => cases h <;> (dsimp only [opTagAndPayload]; decide)
    | _ => dsimp only [opTagAndPayload]; decide
  exact byteChunkValid_emitOpPayload _ _ (byteChunkValid_raw htag hw)

private theorem byteChunkValid_emitOp {rs : List Ty} (op : Op K rs) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitOp op w).toChunk :=
  byteChunkValid_args (byteChunkValid_emitOpCode op.code w hw)

private theorem byteChunkValid_emitSymListElems (ss : List Sym) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitSymListElems ss w).toChunk := by
  induction ss generalizing w with
  | nil => exact hw
  | cons _ _ ih => exact ih _ (byteChunkValid_sym hw)

private theorem byteChunkValid_emitSymList (ss : List Sym) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitSymList ss w).toChunk :=
  byteChunkValid_emitSymListElems ss _ (byteChunkValid_varNat hw)

private theorem byteChunkValid_emitInlineHint (h : InlineHint) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitInlineHint h w).toChunk :=
  byteChunkValid_raw (by cases h <;> decide) hw

mutual
private theorem byteChunkValid_emitTFlat {rs : List Ty} :
    ∀ (tf : TFlat rs) (w : ChunkWriter),
      ByteChunkValid w.toChunk → ByteChunkValid (emitTFlat tf w).toChunk
  | .let_ op k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_emitOp op _ (byteChunkValid_raw (by decide) hw))
  | .roAddr _ k, _, hw | .fnAddr _ k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_sym (byteChunkValid_raw (by decide) hw))
  | .load _ _ k, _, hw =>
    byteChunkValid_emitTFlat k _
      (byteChunkValid_arg (byteChunkValid_ty (byteChunkValid_raw (by decide) hw)))
  | .store _ _ k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_arg (byteChunkValid_arg
      (byteChunkValid_ty (byteChunkValid_raw (by decide) hw))))
  | .call _ _ _ k hint, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_args (byteChunkValid_emitInlineHint hint _
      (byteChunkValid_tyList (byteChunkValid_tyList
        (byteChunkValid_sym (byteChunkValid_raw (by decide) hw))))))
  | .callTable _ _ _ _ k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_args (byteChunkValid_arg (byteChunkValid_tyList
      (byteChunkValid_tyList (byteChunkValid_emitSymList _ _
        (byteChunkValid_sym (byteChunkValid_raw (by decide) hw)))))))
  | .callInd _ _ _ k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_args (byteChunkValid_arg (byteChunkValid_tyList
      (byteChunkValid_tyList (byteChunkValid_raw (by decide) hw)))))
  | .stackalloc _ _ _ body k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_emitTFlat body _ (byteChunkValid_tyList
      (byteChunkValid_varNat (byteChunkValid_varNat (byteChunkValid_raw (by decide) hw)))))
  | .jnz _ t e, _, hw =>
    byteChunkValid_emitTFlat e _ (byteChunkValid_emitTFlat t _
      (byteChunkValid_arg (byteChunkValid_raw (by decide) hw)))
  | .jump _ _, _, hw =>
    byteChunkValid_args (byteChunkValid_varNat
      (byteChunkValid_tyList (byteChunkValid_raw (by decide) hw)))
  | .ret _, _, hw => byteChunkValid_args (byteChunkValid_raw (by decide) hw)
  | .exit _ _, _, hw =>
    byteChunkValid_args (byteChunkValid_tyList
      (byteChunkValid_sym (byteChunkValid_raw (by decide) hw)))
  | .hlt, _, hw => byteChunkValid_raw (by decide) hw
  | .group bodies k, _, hw =>
    byteChunkValid_emitTFlat k _ (byteChunkValid_emitTBlocks bodies _
      (byteChunkValid_raw (by decide) hw))

private theorem byteChunkValid_emitTBlocks {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (w : ChunkWriter),
      ByteChunkValid w.toChunk → ByteChunkValid (emitTBlocks bs w).toChunk
  | [], .nil, _, hw => byteChunkValid_raw (by decide) hw
  | _ :: _, .cons b bs, _, hw =>
    byteChunkValid_emitTBlocks bs _ (byteChunkValid_emitTFlat b _
      (byteChunkValid_tyList (byteChunkValid_raw (by decide) hw)))
end

private theorem byteChunkValid_emitFlatFn (fn : FlatFn) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitFlatFn fn w).toChunk :=
  byteChunkValid_emitTFlat fn.body _
    (byteChunkValid_tyList (byteChunkValid_tyList (byteChunkValid_sym hw)))

private theorem byteChunkValid_emitFlatFnElems (fns : List FlatFn) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitFlatFnElems fns w).toChunk := by
  induction fns generalizing w with
  | nil => exact hw
  | cons fn _ ih => exact ih _ (byteChunkValid_emitFlatFn fn w hw)

private theorem byteChunkValid_emitRodataElems (ro : List SpecRodataEntry) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitRodataElems ro w).toChunk := by
  induction ro generalizing w with
  | nil => exact hw
  | cons _ _ ih =>
    exact ih _ (byteChunkValid_rawBytes (byteChunkValid_varNat (byteChunkValid_sym hw)))

private theorem byteChunkValid_emitOptionalRodata (ro : List SpecRodataEntry) (w : ChunkWriter)
    (hw : ByteChunkValid w.toChunk) : ByteChunkValid (emitOptionalRodata ro w).toChunk := by
  cases ro with
  | nil => exact hw
  | cons _ _ =>
    exact byteChunkValid_emitRodataElems _ _
      (byteChunkValid_varNat (byteChunkValid_raw (by decide) hw))

private theorem encodeFlatModuleChunk_valid (fns : List FlatFn)
    (ro : List SpecRodataEntry) : ByteChunkValid (encodeFlatModuleChunk fns ro) :=
  byteChunkValid_emitOptionalRodata ro _
    (byteChunkValid_emitFlatFnElems fns _ (byteChunkValid_varNat byteChunkValid_empty))

/-- Canonical `encodeFlatFnListSized` produces a valid `SizedBytes` literal. -/
private theorem encodeFlatFnListSized_valid (fns : List FlatFn) :
    (encodeFlatFnListSized fns).Valid :=
  byteChunkValid_finish (encodeFlatModuleChunk_valid fns [])

/-- Canonical `encodeModuleToSizedBytes` produces a valid `SizedBytes` literal. -/
public theorem encodeModuleToSizedBytes_valid (M : Module) :
    (encodeModuleToSizedBytes M).Valid := by
  unfold encodeModuleToSizedBytes; split
  · exact SizedBytes.ofList_valid []
  · exact byteChunkValid_finish (encodeFlatModuleChunk_valid _ _)

/-- Canonical `encodeLqb0FlatModule` produces a valid `SizedBytes` literal. -/
private theorem encodeLqb0FlatModule_valid (fns : List FlatFn)
    (ro : List SpecRodataEntry := []) : (encodeLqb0FlatModule fns ro).Valid :=
  byteChunkValid_finish
    (byteChunkValid_append (byteChunkValid_ofBytes lqb0Magic) (encodeFlatModuleChunk_valid fns ro))

/-- Canonical `encodeLqb0Module` produces a valid `SizedBytes` literal. -/
public theorem encodeLqb0Module_valid (M : Module) : (encodeLqb0Module M).Valid := by
  unfold encodeLqb0Module; split
  · exact SizedBytes.ofList_valid lqb0Magic
  · exact encodeLqb0FlatModule_valid _ _

/-- Exact decode roundtrip for `encodeFlatFnListSized`. -/
public theorem decodeFlatBytes_encodeFlatFnListSized (fns : List FlatFn) :
    decodeFlatBytes (encodeFlatFnListSized fns) = some ⟨fns, []⟩ := by
  have hfm : decodeFlatModule (encodeFlatFnListSized fns).n =
      some ⟨fns.toArray, buildFnIndex fns.toArray, rfl⟩ := by
    have hnat : (encodeFlatFnListSized fns).n =
        encodeFlatModule ⟨fns.toArray, buildFnIndex fns.toArray, rfl⟩ := rfl
    rw [hnat, decodeFlatModule_encodeFlatModule]
  simpa using decodeFlatBytes_of_decodeFlatModule (encodeFlatFnListSized_valid fns) hfm

/-- Exact decode roundtrip for `encodeModuleToSizedBytes` when `M.rodata = []`. -/
public theorem decodeFlatBytes_encodeModuleToSizedBytes (M : Module) (hro : M.rodata = []) :
    decodeFlatBytes (encodeModuleToSizedBytes M) = some ⟨M.fns.map FlatFn.ofFn, []⟩ := by
  have heq : encodeModuleToSizedBytes M = encodeFlatFnListSized (M.fns.map FlatFn.ofFn) := by
    unfold encodeModuleToSizedBytes encodeFlatFnListSized encodeFlatFnListChunk moduleRodataEntries
    rw [hro]; rfl
  rw [heq]; exact decodeFlatBytes_encodeFlatFnListSized (M.fns.map FlatFn.ofFn)

private theorem sizedBytes_toList_append_chunk {a b : ByteChunk}
    (ha : ByteChunkValid a) (hb : ByteChunkValid b) :
    (SizedBytes.mk (ByteChunk.append a b).len (ByteChunk.append a b).finish).toList =
      (SizedBytes.mk a.len a.finish).toList ++ (SizedBytes.mk b.len b.finish).toList := by
  have hle_a : littleEndian (SizedBytes.mk a.len a.finish).toList = a.val := by
    rw [SizedBytes.littleEndian_toList]; unfold SizedBytes.toNat ByteChunk.finish
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hle_b : littleEndian (SizedBytes.mk b.len b.finish).toList = b.val := by
    rw [SizedBytes.littleEndian_toList]; unfold SizedBytes.toNat ByteChunk.finish
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hle_ab : littleEndian (SizedBytes.mk (ByteChunk.append a b).len
      (ByteChunk.append a b).finish).toList = (ByteChunk.append a b).val := by
    rw [SizedBytes.littleEndian_toList]; unfold SizedBytes.toNat ByteChunk.finish
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_mod_right,
      Nat.mod_eq_of_lt (byteChunkValid_append ha hb)]
  apply encodeBytes_injective
  unfold encodeBytes
  rw [List.length_append, SizedBytes.toList_length, SizedBytes.toList_length,
    SizedBytes.toList_length, littleEndian_append, SizedBytes.toList_length, hle_a, hle_b, hle_ab]
  simp only [ByteChunk.append, Nat.shiftLeft_eq, Nat.mul_comm]

/-- Exact byte-level relation between `encodeLqb0FlatModule` and raw `encodeFlatModuleChunk`. -/
public theorem encodeLqb0FlatModule_toList (fns : List FlatFn)
    (ro : List SpecRodataEntry := []) :
    (encodeLqb0FlatModule fns ro).toList =
      lqb0Magic ++
        (SizedBytes.mk (encodeFlatModuleChunk fns ro).len
          (encodeFlatModuleChunk fns ro).finish).toList := by
  have h1 := sizedBytes_toList_append_chunk (byteChunkValid_ofBytes lqb0Magic)
    (encodeFlatModuleChunk_valid fns ro)
  have hmag : (SizedBytes.mk (ByteChunk.ofBytes lqb0Magic).len
      (ByteChunk.ofBytes lqb0Magic).finish).toList = lqb0Magic := by
    have heq : SizedBytes.mk (ByteChunk.ofBytes lqb0Magic).len
        (ByteChunk.ofBytes lqb0Magic).finish = SizedBytes.ofList lqb0Magic := by
      unfold SizedBytes.ofList; rw [ByteChunk.finish_ofBytes]; rfl
    rw [heq, SizedBytes.toList_ofList]
  simpa only [encodeLqb0FlatModule, hmag] using h1

/-- Exact byte-level relation: `encodeLqb0Module M` prepends `lqb0Magic` to
`encodeModuleToSizedBytes M` (with or without `.rodata`). -/
public theorem encodeLqb0Module_toList (M : Module) :
    (encodeLqb0Module M).toList = lqb0Magic ++ (encodeModuleToSizedBytes M).toList := by
  unfold encodeLqb0Module encodeModuleToSizedBytes; split
  · simp [SizedBytes.toList_ofList]
  · exact encodeLqb0FlatModule_toList (M.fns.map FlatFn.ofFn) (moduleRodataEntries M)

/-- Decoding an `LQB0\x01`-framed `SizedBytes` matches decoding its raw `FlatModule` payload. -/
public theorem decodeLqb0FlatBytes_eq_raw {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) :
    decodeLqb0FlatBytes prog = decodeFlatBytes raw := by
  unfold decodeLqb0FlatBytes decodeFlatBytes
  rw [ite_true_of ((SizedBytes.valid_iff _).mpr hvalP),
    ite_true_of ((SizedBytes.valid_iff _).mpr hvalR), hlist, stripLqb0Header_append]

/-- Exact decode roundtrip for `encodeLqb0FlatFnList`. -/
public theorem decodeLqb0FlatBytes_encodeLqb0FlatFnList (fns : List FlatFn) :
    decodeLqb0FlatBytes (encodeLqb0FlatFnList fns) = some ⟨fns, []⟩ := by
  unfold encodeLqb0FlatFnList
  rw [decodeLqb0FlatBytes_eq_raw (encodeLqb0FlatModule_valid fns [])
    (encodeFlatFnListSized_valid fns) (encodeLqb0FlatModule_toList fns [])]
  exact decodeFlatBytes_encodeFlatFnListSized fns

/-- Exact decode roundtrip for `encodeLqb0Module` when `M.rodata = []`. -/
public theorem decodeLqb0FlatBytes_encodeLqb0Module (M : Module) (hro : M.rodata = []) :
    decodeLqb0FlatBytes (encodeLqb0Module M) = some ⟨M.fns.map FlatFn.ofFn, []⟩ := by
  rw [decodeLqb0FlatBytes_eq_raw (encodeLqb0Module_valid M)
    (encodeModuleToSizedBytes_valid M) (encodeLqb0Module_toList M)]
  exact decodeFlatBytes_encodeModuleToSizedBytes M hro

/-- Wire byte encoding of a single `.rodata` entry `(sym, bytes)`. -/
public def rodataEntryBytes (e : SpecRodataEntry) : List UInt8 :=
  symBytes e.1 ++ (varNatBytes e.2.length ++ e.2)

/-- Wire byte encoding of a `.rodata` entry list. -/
public def rodataListBytes (ro : List SpecRodataEntry) : List UInt8 :=
  (ro.map rodataEntryBytes).flatten

/-- Wire byte encoding of an optional trailing `.rodata` section (`[]` encodes to `[]`). -/
public def optionalRodataBytes : List SpecRodataEntry → List UInt8
  | [] => []
  | ro@(_ :: _) => [rodataSectionTag] ++ varNatBytes ro.length ++ rodataListBytes ro

private theorem toChunk_emitRodataEntry (e : SpecRodataEntry) (w : ChunkWriter) :
    (emitRodataEntry e w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (rodataEntryBytes e)) := by
  unfold emitRodataEntry rodataEntryBytes
  rw [toChunk_emitRawBytes, toChunk_emitVarNat, toChunk_emitSym]
  simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]

private theorem toChunk_emitRodataElems (ro : List SpecRodataEntry) (w : ChunkWriter) :
    (emitRodataElems ro w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (rodataListBytes ro)) := by
  induction ro generalizing w with
  | nil =>
    simp only [emitRodataElems, rodataListBytes, List.map_nil, List.flatten_nil,
      ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons e rest ih =>
    simp only [emitRodataElems]
    rw [ih (emitRodataEntry e w), toChunk_emitRodataEntry, ByteChunk.append_assoc,
      ByteChunk.ofBytes_append]
    simp only [rodataListBytes, List.map_cons, List.flatten_cons]

private theorem toChunk_emitOptionalRodata (ro : List SpecRodataEntry) (w : ChunkWriter) :
    (emitOptionalRodata ro w).toChunk =
      ByteChunk.append w.toChunk (ByteChunk.ofBytes (optionalRodataBytes ro)) := by
  cases ro with
  | nil =>
    simp only [emitOptionalRodata, optionalRodataBytes, ByteChunk.ofBytes_nil]
    exact (ByteChunk.append_empty w.toChunk).symm
  | cons e rest =>
    simp only [emitOptionalRodata, optionalRodataBytes]
    rw [toChunk_emitRodataElems, toChunk_emitVarNat, toChunk_emitRawByte (by decide)]
    simp only [ByteChunk.append_assoc, ByteChunk.ofBytes_append, List.append_assoc]
    rfl

private theorem readRawBytesAux_spec :
    ∀ (bs acc : List UInt8) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ bs ++ suf →
      readRawBytesAux bs.length ba pref.length acc =
        some (acc.reverse ++ bs, pref.length + bs.length)
  | [], acc, _, _, _, _ => by simp [readRawBytesAux]
  | b :: rest, acc, ba, pref, suf, hba => by
    simp only [List.length_cons]
    unfold readRawBytesAux
    have hba1 : ba.data.toList = pref ++ [b] ++ (rest ++ suf) := by
      simpa [List.append_assoc] using hba
    rw [readByte_eq hba1]; dsimp only
    have hrec := readRawBytesAux_spec rest (b :: acc) ba (pref ++ [b]) suf
      (by simpa [List.append_assoc] using hba)
    simpa [List.length_append, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 rest.length]
      using hrec

/-- Unconditional exact decode roundtrip of `decodeRodataListAux` over encoded `.rodata` entries
for arbitrary `ro : List SpecRodataEntry`. -/
public theorem decodeRodataListAux_emitRodataElems :
    ∀ (ro acc : List SpecRodataEntry) (ba : ByteArray) (pref suf : List UInt8),
      ba.data.toList = pref ++ rodataListBytes ro ++ suf →
      decodeRodataListAux ro.length ba pref.length acc =
        some (acc.reverse ++ ro, pref.length + (rodataListBytes ro).length)
  | [], acc, _, _, _, _ => by simp [decodeRodataListAux, rodataListBytes]
  | (name, bs) :: rest, acc, ba, pref, suf, hba => by
    simp only [List.length_cons, rodataListBytes, rodataEntryBytes, List.map_cons,
      List.flatten_cons] at hba ⊢
    unfold decodeRodataListAux
    have hba1 : ba.data.toList =
        pref ++ (symBytes name ++ (varNatBytes bs.length ++
          (bs ++ (rest.map rodataEntryBytes).flatten))) ++ suf := by
      simpa [List.append_assoc] using hba
    rw [decodes_seq decodeSym_decodes name _ ba pref suf hba1]; dsimp only
    have hba2 : ba.data.toList =
        (pref ++ symBytes name) ++ (varNatBytes bs.length ++
          (bs ++ (rest.map rodataEntryBytes).flatten)) ++ suf := hba_shift hba1
    rw [decodes_seq decodeVarNat_decodes bs.length _ ba _ suf hba2]; dsimp only
    have hba3 : ba.data.toList =
        ((pref ++ symBytes name) ++ varNatBytes bs.length) ++ bs ++
          ((rest.map rodataEntryBytes).flatten ++ suf) := by
      simpa [List.append_assoc] using hba2
    rw [readRawBytesAux_spec bs [] ba _ _ hba3]
    dsimp only [bind, Option.bind, List.reverse_nil, List.nil_append]
    have hba4 : ba.data.toList =
        (((pref ++ symBytes name) ++ varNatBytes bs.length) ++ bs) ++
          rodataListBytes rest ++ suf := by
      simpa [rodataListBytes, List.append_assoc] using hba3
    have hpos :
        ((pref ++ symBytes name) ++ varNatBytes bs.length).length + bs.length =
          (((pref ++ symBytes name) ++ varNatBytes bs.length) ++ bs).length :=
      List.length_append.symm
    rw [hpos, decodeRodataListAux_emitRodataElems rest ((name, bs) :: acc) ba _ suf hba4]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_append, Nat.add_assoc, rodataListBytes]

/-- Unconditional exact decode roundtrip of `decodeRodataSection` over `optionalRodataBytes ro`
for arbitrary `ro : List SpecRodataEntry` (both `ro = []` and `ro ≠ []`). -/
public theorem decodeRodataSection_bytes (ro : List SpecRodataEntry) (ba : ByteArray)
    (pref : List UInt8) (hba : ba.data.toList = pref ++ optionalRodataBytes ro) :
    decodeRodataSection ba pref.length = some ro := by
  unfold decodeRodataSection
  cases ro with
  | nil =>
    have hsz : ba.size = pref.length := by simpa [optionalRodataBytes] using ba_size_of_eq hba
    rw [ite_true_of (by rw [hsz]; exact beq_self_eq_true _)]
  | cons e rest =>
    have hsz : ba.size = pref.length + 1 + (varNatBytes (e :: rest).length).length +
        (rodataListBytes (e :: rest)).length := by
      have := ba_size_of_eq hba
      simp only [optionalRodataBytes, List.length_append, List.length_singleton] at this; omega
    rw [ite_false_of (fun heq => by have := beq_iff_eq.mp heq; omega)]
    have hba1 : ba.data.toList = pref ++ [rodataSectionTag] ++
        (varNatBytes (e :: rest).length ++ rodataListBytes (e :: rest)) := by
      simpa [optionalRodataBytes, List.append_assoc] using hba
    rw [readByte_eq hba1]; dsimp only; rw [ite_true_of (beq_self_eq_true rodataSectionTag)]
    have hba2 : ba.data.toList = (pref ++ [rodataSectionTag]) ++ varNatBytes (e :: rest).length ++
        rodataListBytes (e :: rest) := by simpa [List.append_assoc] using hba1
    have hvn := decodeVarNat_decodes (e :: rest).length ba (pref ++ [rodataSectionTag])
      (rodataListBytes (e :: rest)) hba2
    simp only [List.length_append, List.length_singleton] at hvn; rw [hvn]; dsimp only
    have hba3 : ba.data.toList = ((pref ++ [rodataSectionTag]) ++ varNatBytes (e :: rest).length) ++
        rodataListBytes (e :: rest) ++ [] := by simpa [List.append_assoc] using hba2
    have hro := decodeRodataListAux_emitRodataElems (e :: rest) [] ba _ [] hba3
    simp only [List.length_append, List.length_singleton, List.reverse_nil, List.nil_append] at hro
    rw [hro]; dsimp only; rw [ite_true_of (by rw [hsz]; exact beq_self_eq_true _)]

/-- Unconditional exact decode roundtrip of `emitOptionalRodata` through `decodeRodataSection`
for arbitrary `ro : List SpecRodataEntry` appended to any `ChunkWriter` prefix `pref`. -/
public theorem decodeRodataSection_emitOptionalRodata (ro : List SpecRodataEntry)
    (w : ChunkWriter) (pref : List UInt8) (hw : w.toChunk = ByteChunk.ofBytes pref) :
    let c := (emitOptionalRodata ro w).toChunk
    decodeRodataSection (SizedBytes.mk c.len c.finish).toByteArray pref.length = some ro := by
  dsimp only
  have hc : (emitOptionalRodata ro w).toChunk =
      ByteChunk.ofBytes (pref ++ optionalRodataBytes ro) := by
    rw [toChunk_emitOptionalRodata, hw, ByteChunk.ofBytes_append]
  refine decodeRodataSection_bytes ro _ pref ?_
  rw [SizedBytes.toByteArray_data_toList, hc]
  have heq : SizedBytes.mk (ByteChunk.ofBytes (pref ++ optionalRodataBytes ro)).len
      (ByteChunk.ofBytes (pref ++ optionalRodataBytes ro)).finish =
      SizedBytes.ofList (pref ++ optionalRodataBytes ro) := by
    unfold SizedBytes.ofList; rw [ByteChunk.finish_ofBytes]; rfl
  rw [heq, SizedBytes.toList_ofList]

/-! ## 2. `SpecArena` ↔ `ArenaMem` ↔ `Kraken.Mem 64` Equivalence -/

/-- Lift a pure list-based `SpecArena` to its `ByteArray`-backed `ArenaMem` mirror. -/
@[expose] public def SpecArena.toArenaMem (sa : SpecArena) : ArenaMem :=
  ⟨(sa.regions.map fun r => (r.1, ByteArray.mk r.2.toArray)).toArray⟩

/-- Predicate identifying plain arenas with no `.rodata` or active `.stackalloc` frames. -/
@[expose] public def SpecArena.IsPlain (sa : SpecArena) : Prop :=
  sa.roRegions = [] ∧ sa.stackRegions = []

private theorem listTakeExact_eq : ∀ (bs : List UInt8) (len : Nat),
    listTakeExact bs len = if len ≤ bs.length then some (bs.take len) else none
  | _, 0 => by simp [listTakeExact]
  | [], _ + 1 => by simp [listTakeExact]
  | _ :: rest, len + 1 => by
    simp only [listTakeExact, List.length_cons, listTakeExact_eq rest len]
    by_cases h : len ≤ rest.length <;>
      simp [h, show (len + 1 ≤ rest.length + 1) ↔ len ≤ rest.length by omega]

private theorem listReadSlice_eq : ∀ (bs : List UInt8) (off len : Nat),
    listReadSlice bs off len =
      if off + len ≤ bs.length then some ((bs.drop off).take len) else none
  | bs, 0, len => by simp [listReadSlice, listTakeExact_eq]
  | [], off + 1, len => by simp [listReadSlice, show ¬ (off + 1 + len ≤ 0) by omega]
  | _ :: rest, off + 1, len => by
    simp only [listReadSlice, List.length_cons, List.drop_succ_cons, listReadSlice_eq rest off len]
    by_cases h : off + len ≤ rest.length <;>
      simp [h, show (off + 1 + len ≤ rest.length + 1) ↔ off + len ≤ rest.length by omega]

private theorem nat_toBytes_succ_eq (k raw : Nat) :
    Nat.toBytes (k + 1) raw = UInt8.ofNat (raw % 256) :: Nat.toBytes k (raw / 256) := by
  simp only [Nat.toBytes, Nat.take]

private theorem listOverwriteLE_eq : ∀ (bs : List UInt8) (len raw : Nat),
    listOverwriteLE bs len raw =
      if len ≤ bs.length then some (Nat.toBytes len raw ++ bs.drop len) else none
  | bs, 0, raw => by simp [listOverwriteLE, Nat.toBytes]
  | [], _ + 1, _ => by simp [listOverwriteLE]
  | _ :: rest, len + 1, raw => by
    simp only [listOverwriteLE, List.length_cons, List.drop_succ_cons,
      listOverwriteLE_eq rest len (raw / 256)]
    by_cases h : len ≤ rest.length <;>
      simp [h, nat_toBytes_succ_eq, show (len + 1 ≤ rest.length + 1) ↔ len ≤ rest.length by omega]

private theorem listWriteSlice_eq : ∀ (bs : List UInt8) (off len raw : Nat),
    listWriteSlice bs off len raw =
      if off + len ≤ bs.length then
        some (bs.take off ++ Nat.toBytes len raw ++ bs.drop (off + len))
      else none
  | bs, 0, len, raw => by simp [listWriteSlice, listOverwriteLE_eq]
  | [], off + 1, len, raw => by
    have h : ¬ (off + 1 + len ≤ 0) := by omega
    simp [listWriteSlice, h]
  | b :: rest, off + 1, len, raw => by
    simp only [listWriteSlice, List.length_cons, listWriteSlice_eq rest off len raw]
    by_cases h : off + len ≤ rest.length
    · have h' : off + 1 + len ≤ rest.length + 1 := by omega
      have hdrop : (b :: rest).drop (off + 1 + len) = rest.drop (off + len) := by
        rw [show off + 1 + len = (off + len) + 1 by omega, List.drop_succ_cons]
      simp [h, h', hdrop, List.take_succ_cons, List.cons_append]
    · have h' : ¬ (off + 1 + len ≤ rest.length + 1) := by omega
      simp [h, h']

private theorem littleEndian_eq_natOfBytes : ∀ (bs : List UInt8),
    littleEndian bs = Nat.ofBytes bs
  | [] => rfl
  | b :: rest => by
    have ih := littleEndian_eq_natOfBytes rest
    simp only [littleEndian, Nat.ofBytes, List.foldr_cons] at ih ⊢
    omega

private theorem initRegions_eq_loop (ins : List (List UInt8)) (i : Nat) (hi : i ≤ ins.length)
    (cursor : Nat) (acc : Array (UInt64 × ByteArray)) :
    let bas := inputsToByteArrays ins.toArray
    (initInputsLoop bas i cursor acc).1 = (initInputRegions cursor (ins.drop i)).1 ∧
    (initInputsLoop bas i cursor acc).2.toList =
      acc.toList ++ ((initInputRegions cursor (ins.drop i)).2.map
        fun r => (r.1, ByteArray.mk r.2.toArray)) := by
  intro bas
  have hbas_sz : bas.size = ins.length := by simp [bas, inputsToByteArrays]
  by_cases hilt : i < ins.length
  · rw [initInputsLoop.eq_def, dite_true_of (by omega : i < bas.size),
      List.drop_eq_getElem_cons hilt, initInputRegions]; dsimp only
    rw [show bas[i]'(by omega) = ByteArray.mk ins[i].toArray by simp [bas, inputsToByteArrays],
      show (ByteArray.mk ins[i].toArray).size = ins[i].length by simp [ByteArray.size]]
    simpa [bas, Array.toList_push, List.append_assoc] using initRegions_eq_loop ins (i + 1)
      (by omega) (cursor + arenaStride ins[i].length)
      (acc.push (UInt64.ofNat cursor, ByteArray.mk ins[i].toArray))
  · have heq : i = ins.length := by omega
    subst heq; rw [initInputsLoop.eq_def, dite_false_of (by omega : ¬ ins.length < bas.size),
      List.drop_length, initInputRegions]; simp
termination_by ins.length - i

private theorem initScratch_eq_loop (scratch : List Nat) (j : Nat) (hj : j ≤ scratch.length)
    (cursor : Nat) (acc : Array (UInt64 × ByteArray)) :
    (initScratchLoop scratch.toArray j cursor acc).2.toList =
      acc.toList ++ ((initScratchRegions cursor (scratch.drop j)).2.map
        fun r => (r.1, ByteArray.mk r.2.toArray)) := by
  by_cases hjlt : j < scratch.length
  · rw [initScratchLoop.eq_def, dite_true_of (by simpa using hjlt : j < scratch.toArray.size),
      List.drop_eq_getElem_cons hjlt, initScratchRegions]; dsimp only
    rw [show scratch.toArray[j]'(by simpa using hjlt) = scratch[j] by simp]
    simpa [Array.toList_push, List.append_assoc] using initScratch_eq_loop scratch (j + 1)
      (by omega) (cursor + arenaStride scratch[j])
      (acc.push (UInt64.ofNat cursor, ByteArray.mk (List.replicate scratch[j] 0).toArray))
  · have heq : j = scratch.length := by omega
    subst heq; rw [initScratchLoop.eq_def,
      dite_false_of (by simp [hjlt] : ¬ scratch.length < scratch.toArray.size),
      List.drop_length, initScratchRegions]; simp
termination_by scratch.length - j

/-- `SpecArena.init` lifts identically to `ArenaMem.init`. -/
public theorem specArenaInit_toArenaMem (ins : NativeInputs) (scratch : ScratchSpec) :
    (SpecArena.init ins.toList scratch.toList []).toArenaMem =
      ArenaMem.init (inputsToByteArrays ins) scratch := by
  unfold SpecArena.init SpecArena.toArenaMem ArenaMem.init
  congr 1; apply Array.ext'; simp only [List.map_append]
  let e : Array (UInt64 × ByteArray) :=
    Array.emptyWithCapacity ((inputsToByteArrays ins).size + scratch.size)
  have h1 := initRegions_eq_loop ins.toList 0 (Nat.zero_le _) arenaBaseAddr e
  have h2 := initScratch_eq_loop scratch.toList 0 (Nat.zero_le _)
    (initInputsLoop (inputsToByteArrays ins) 0 arenaBaseAddr e).1
    (initInputsLoop (inputsToByteArrays ins) 0 arenaBaseAddr e).2
  simp only [List.drop_zero, Array.toArray_toList] at h1 h2
  rw [h2, h1.2, h1.1]; simp [e]

private theorem specArena_toArenaMem_getElem (sa : SpecArena) (i : Nat)
    (hi : i < sa.regions.length) :
    sa.toArenaMem.regions[i]'(by simp [SpecArena.toArenaMem]; exact hi) =
      (sa.regions[i].1, ByteArray.mk sa.regions[i].2.toArray) := by simp [SpecArena.toArenaMem]

private theorem specArena_toArenaMem_size (sa : SpecArena) :
    sa.toArenaMem.regions.size = sa.regions.length := by simp [SpecArena.toArenaMem]

private theorem findRegionAux_some_props (rs : Array (UInt64 × ByteArray)) (addr : UInt64)
    (lo hi : Nat) (hhi : hi ≤ rs.size) {idx off : Nat}
    (hres : findRegionAux rs addr lo hi hhi = some (idx, off)) :
    ∃ hidx : idx < rs.size, lo ≤ idx ∧ idx < hi ∧
      rs[idx].1 ≤ addr ∧ off = (addr - rs[idx].1).toNat ∧ off < rs[idx].2.size := by
  by_cases hlt : lo < hi
  · rw [findRegionAux.eq_def, dite_true_of hlt] at hres; dsimp only at hres
    let mid := (lo + hi) / 2
    have hmid : mid < rs.size := by omega
    by_cases h1 : addr < rs[mid].1
    · rw [ite_true_of h1] at hres
      obtain ⟨hidx, hlo, _, hle, hoff, hofflt⟩ :=
        findRegionAux_some_props rs addr lo mid (by omega) hres
      exact ⟨hidx, hlo, by omega, hle, hoff, hofflt⟩
    · rw [ite_false_of h1] at hres
      by_cases h2 : (addr - rs[mid].1).toNat < rs[mid].2.size
      · rw [ite_true_of h2, Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        exact ⟨hmid, by omega, by omega, UInt64.not_lt.mp h1, rfl, h2⟩
      · rw [ite_false_of h2] at hres
        obtain ⟨hidx, _, hhi', hle, hoff, hofflt⟩ :=
          findRegionAux_some_props rs addr (mid + 1) hi hhi hres
        exact ⟨hidx, by omega, hhi', hle, hoff, hofflt⟩
  · rw [findRegionAux.eq_def, dite_false_of hlt] at hres; cases hres
termination_by hi - lo

private theorem findRegionAux_none_props (rs : Array (UInt64 × ByteArray))
    (hgap : ArenaMem.Gapped ⟨rs⟩) (hnw : ArenaMem.NoWrap ⟨rs⟩) (addr : UInt64)
    (lo hi : Nat) (hlohi : lo ≤ hi) (hhi : hi ≤ rs.size)
    (hlo_out : ∀ k (hk : k < lo), ¬ (rs[k]'(by omega)).1 ≤ addr ∨
      (rs[k]'(by omega)).2.size ≤ (addr - (rs[k]'(by omega)).1).toNat)
    (hhi_out : ∀ k (hk : k < rs.size), hi ≤ k → ¬ rs[k].1 ≤ addr)
    (hres : findRegionAux rs addr lo hi hhi = none) :
    ∀ k (hk : k < rs.size), ¬ (rs[k].1 ≤ addr ∧ (addr - rs[k].1).toNat < rs[k].2.size) := by
  by_cases hlt : lo < hi
  · rw [findRegionAux.eq_def, dite_true_of hlt] at hres; dsimp only at hres
    let mid := (lo + hi) / 2
    have hmid : mid < rs.size := by omega
    by_cases h1 : addr < rs[mid].1
    · rw [ite_true_of h1] at hres
      refine findRegionAux_none_props rs hgap hnw addr lo mid (by omega) (by omega) hlo_out
        (fun k hk hge => ?_) hres
      by_cases hkm : k = mid
      · subst hkm; exact UInt64.not_le.mpr h1
      · by_cases hkhi : hi ≤ k
        · exact hhi_out k hk hkhi
        · have hg : rs[mid].1.toNat + rs[mid].2.size < rs[k].1.toNat :=
            hgap mid k hmid hk (by omega)
          intro hle; have h1' : addr.toNat < rs[mid].1.toNat := h1
          have hle' : rs[k].1.toNat ≤ addr.toNat := hle; omega
    · rw [ite_false_of h1] at hres
      by_cases h2 : (addr - rs[mid].1).toNat < rs[mid].2.size
      · rw [ite_true_of h2] at hres; cases hres
      · rw [ite_false_of h2] at hres
        refine findRegionAux_none_props rs hgap hnw addr (mid + 1) hi (by omega) hhi
          (fun k hk => ?_) hhi_out hres
        by_cases hklo : k < lo
        · exact hlo_out k hklo
        · by_cases hkm : k = mid
          · subst hkm; exact Or.inr (Nat.le_of_not_lt h2)
          · have hklt : k < rs.size := by omega
            have hg : rs[k].1.toNat + rs[k].2.size < rs[mid].1.toNat :=
              hgap k mid hklt hmid (by omega)
            have hle_mid : rs[mid].1.toNat ≤ addr.toNat := UInt64.not_lt.mp h1
            by_cases hlek : rs[k].1 ≤ addr
            · right; have hsub := UInt64.toNat_sub_of_le _ _ hlek
              have hlek' : rs[k].1.toNat ≤ addr.toNat := hlek; omega
            · exact Or.inl hlek
  · intro k hk ⟨hle, hoff⟩
    by_cases hklo : k < lo
    · cases hlo_out k hklo with | inl hnot => exact hnot hle | inr hge => omega
    · exact hhi_out k hk (by omega) hle
termination_by hi - lo

private theorem gapped_region_unique {rs : Array (UInt64 × ByteArray)}
    (hgap : ArenaMem.Gapped ⟨rs⟩) {i j : Nat} (hi : i < rs.size) (hj : j < rs.size)
    {addr : UInt64}
    (h1 : rs[i].1 ≤ addr ∧ (addr - rs[i].1).toNat < rs[i].2.size)
    (h2 : rs[j].1 ≤ addr ∧ (addr - rs[j].1).toNat < rs[j].2.size) : i = j := by
  have h1le : rs[i].1.toNat ≤ addr.toNat := h1.1
  have h2le : rs[j].1.toNat ≤ addr.toNat := h2.1
  have h1lt : addr.toNat - rs[i].1.toNat < rs[i].2.size := UInt64.toNat_sub_of_le _ _ h1.1 ▸ h1.2
  have h2lt : addr.toNat - rs[j].1.toNat < rs[j].2.size := UInt64.toNat_sub_of_le _ _ h2.1 ▸ h2.2
  by_cases hij : i < j
  · have hg : rs[i].1.toNat + rs[i].2.size < rs[j].1.toNat := hgap i j hi hj hij; omega
  · by_cases hji : j < i
    · have hg : rs[j].1.toNat + rs[j].2.size < rs[i].1.toNat := hgap j i hj hi hji; omega
    · omega

private theorem loadBytesRegions_none_of_forall :
    ∀ (regs : List SpecRegion) (addr : UInt64) (nb : Nat),
      (∀ r ∈ regs, ¬ (r.1 ≤ addr ∧ (addr - r.1).toNat < r.2.length)) →
      loadBytesRegions regs addr nb = none
  | [], _, _, _ => rfl
  | (base, bs) :: rest, addr, nb, hall => by
    unfold loadBytesRegions
    have ih := loadBytesRegions_none_of_forall rest addr nb
      (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    by_cases hle : base ≤ addr
    · rw [ite_true_of hle, ite_false_of (fun h => hall (base, bs) List.mem_cons_self ⟨hle, h⟩), ih]
    · rw [ite_false_of hle, ih]

private theorem loadBytesRegions_hit :
    ∀ (regs : List SpecRegion) (addr : UInt64) (nb idx : Nat) (hidx : idx < regs.length),
      (∀ k (hk : k < idx),
        ¬ ((regs[k]'(by omega)).1 ≤ addr ∧
          (addr - (regs[k]'(by omega)).1).toNat < (regs[k]'(by omega)).2.length)) →
      regs[idx].1 ≤ addr → (addr - regs[idx].1).toNat < regs[idx].2.length →
      loadBytesRegions regs addr nb = listReadSlice regs[idx].2 (addr - regs[idx].1).toNat nb
  | [], _, _, _, hidx, _, _, _ => nomatch hidx
  | (base, bs) :: rest, addr, nb, 0, _, _, hle, hoff => by
    dsimp only [List.getElem_cons_zero] at hle hoff ⊢
    unfold loadBytesRegions; rw [ite_true_of hle, ite_true_of hoff]
  | (base, bs) :: rest, addr, nb, idx + 1, hidx, hprev, hle, hoff => by
    unfold loadBytesRegions
    have h0 := hprev 0 (Nat.zero_lt_succ idx); dsimp only [List.getElem_cons_zero] at h0
    have ih := loadBytesRegions_hit rest addr nb idx (Nat.lt_of_succ_lt_succ hidx)
      (fun k hk => hprev (k + 1) (Nat.succ_lt_succ hk)) hle hoff
    by_cases hle0 : base ≤ addr
    · rw [ite_true_of hle0, ite_false_of (fun h => h0 ⟨hle0, h⟩)]; exact ih
    · rw [ite_false_of hle0]; exact ih

private theorem storeBytesRegions_none_of_forall :
    ∀ (regs : List SpecRegion) (addr : UInt64) (nb raw : Nat),
      (∀ r ∈ regs, ¬ (r.1 ≤ addr ∧ (addr - r.1).toNat < r.2.length)) →
      storeBytesRegions regs addr nb raw = none
  | [], _, _, _, _ => rfl
  | (base, bs) :: rest, addr, nb, raw, hall => by
    unfold storeBytesRegions
    have ih := storeBytesRegions_none_of_forall rest addr nb raw
      (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    by_cases hle : base ≤ addr
    · rw [ite_true_of hle, ite_false_of (fun h => hall (base, bs) List.mem_cons_self ⟨hle, h⟩), ih]
      rfl
    · rw [ite_false_of hle, ih]; rfl

private theorem option_map_cons_set (x : SpecRegion) (rest : List SpecRegion) (idx : Nat)
    (o : Option (List UInt8)) (p : UInt64) :
    ((o.map fun bs' => rest.set idx (p, bs')).map fun rest' => x :: rest') =
      o.map fun bs' => (x :: rest).set (idx + 1) (p, bs') := by cases o <;> rfl

private theorem storeBytesRegions_hit :
    ∀ (regs : List SpecRegion) (addr : UInt64) (nb raw idx : Nat) (hidx : idx < regs.length),
      (∀ k (hk : k < idx),
        ¬ ((regs[k]'(by omega)).1 ≤ addr ∧
          (addr - (regs[k]'(by omega)).1).toNat < (regs[k]'(by omega)).2.length)) →
      regs[idx].1 ≤ addr → (addr - regs[idx].1).toNat < regs[idx].2.length →
      storeBytesRegions regs addr nb raw =
        (listWriteSlice regs[idx].2 (addr - regs[idx].1).toNat nb raw).map
          (fun bs' => regs.set idx (regs[idx].1, bs'))
  | [], _, _, _, _, hidx, _, _, _ => nomatch hidx
  | (base, bs) :: rest, addr, nb, raw, 0, _, _, hle, hoff => by
    dsimp only [List.getElem_cons_zero] at hle hoff ⊢
    unfold storeBytesRegions; rw [ite_true_of hle, ite_true_of hoff]; rfl
  | (base, bs) :: rest, addr, nb, raw, idx + 1, hidx, hprev, hle, hoff => by
    unfold storeBytesRegions
    have h0 := hprev 0 (Nat.zero_lt_succ idx); dsimp only [List.getElem_cons_zero] at h0
    have ih := storeBytesRegions_hit rest addr nb raw idx (Nat.lt_of_succ_lt_succ hidx)
      (fun k hk => hprev (k + 1) (Nat.succ_lt_succ hk)) hle hoff
    by_cases hle0 : base ≤ addr
    · rw [ite_true_of hle0, ite_false_of (fun h => h0 ⟨hle0, h⟩), ih]
      exact option_map_cons_set (base, bs) rest idx _ _
    · rw [ite_false_of hle0, ih]; exact option_map_cons_set (base, bs) rest idx _ _

private theorem specArena_loadBytes_plain {sa : SpecArena} (hplain : sa.IsPlain)
    (addr : UInt64) (nb : Nat) : sa.loadBytes addr nb = loadBytesRegions sa.regions addr nb := by
  unfold SpecArena.loadBytes; rw [hplain.1, hplain.2]
  cases loadBytesRegions sa.regions addr nb <;> rfl

private theorem findRegion_none_forall_regions {sa : SpecArena}
    (hnw : sa.toArenaMem.NoWrap) (hgap : sa.toArenaMem.Gapped) (addr : UInt64)
    (hfind : findRegion sa.toArenaMem.regions addr = none) :
    ∀ r ∈ sa.regions, ¬ (r.1 ≤ addr ∧ (addr - r.1).toNat < r.2.length) := by
  have hnone := findRegionAux_none_props sa.toArenaMem.regions hgap hnw addr 0
    sa.toArenaMem.regions.size (Nat.zero_le _) (Nat.le_refl _) (fun _ hk => nomatch hk)
    (fun _ _ h => by omega) hfind
  intro r hr; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have h1 := hnone k (by rw [specArena_toArenaMem_size]; exact hk)
  rw [specArena_toArenaMem_getElem sa k hk] at h1; simpa [ByteArray.size] using h1

private theorem findRegion_some_region_props {sa : SpecArena} (hgap : sa.toArenaMem.Gapped)
    (addr : UInt64) {idx off : Nat}
    (hfind : findRegion sa.toArenaMem.regions addr = some (idx, off)) :
    ∃ (hidx : idx < sa.regions.length) (_hidx_am : idx < sa.toArenaMem.regions.size),
      sa.regions[idx].1 ≤ addr ∧ off = (addr - sa.regions[idx].1).toNat ∧
      (addr - sa.regions[idx].1).toNat < sa.regions[idx].2.length ∧
      ∀ k (hk : k < idx),
        ¬ ((sa.regions[k]'(by omega)).1 ≤ addr ∧
          (addr - (sa.regions[k]'(by omega)).1).toNat < (sa.regions[k]'(by omega)).2.length) := by
  obtain ⟨hidx_am, _, _, hle_am, hoff_eq, hoff_lt⟩ := findRegionAux_some_props
    sa.toArenaMem.regions addr 0 sa.toArenaMem.regions.size (Nat.le_refl _) hfind
  have hidx : idx < sa.regions.length := by rw [← specArena_toArenaMem_size]; exact hidx_am
  rw [specArena_toArenaMem_getElem sa idx hidx] at hle_am hoff_eq hoff_lt
  dsimp only at hle_am hoff_eq hoff_lt
  have hoff_lt' : (addr - sa.regions[idx].1).toNat < sa.regions[idx].2.length := by
    rw [← hoff_eq]; simpa [ByteArray.size] using hoff_lt
  refine ⟨hidx, hidx_am, hle_am, hoff_eq, hoff_lt', fun k hk ⟨h1, h2⟩ => ?_⟩
  have hk' : k < sa.toArenaMem.regions.size := by rw [specArena_toArenaMem_size]; omega
  have h1' : sa.toArenaMem.regions[k].1 ≤ addr ∧
      (addr - sa.toArenaMem.regions[k].1).toNat < sa.toArenaMem.regions[k].2.size := by
    rw [specArena_toArenaMem_getElem sa k (by omega)]
    exact ⟨h1, by simpa [ByteArray.size] using h2⟩
  have h2' : sa.toArenaMem.regions[idx].1 ≤ addr ∧
      (addr - sa.toArenaMem.regions[idx].1).toNat < sa.toArenaMem.regions[idx].2.size := by
    rw [specArena_toArenaMem_getElem sa idx hidx]
    exact ⟨hle_am, by simpa [ByteArray.size] using hoff_lt'⟩
  have := gapped_region_unique hgap hk' hidx_am h1' h2'; omega

/-- `SpecArena.loadVal` matches `ArenaMem.loadVal` identically on any valid plain gapped arena. -/
public theorem specArena_loadVal_eq_arenaMem {sa : SpecArena} (hplain : sa.IsPlain)
    (hnw : sa.toArenaMem.NoWrap) (hgap : sa.toArenaMem.Gapped) (t : Ty) (addr : BitVec 64) :
    sa.loadVal t addr = sa.toArenaMem.loadVal t addr := by
  unfold SpecArena.loadVal ArenaMem.loadVal
  by_cases hzero : (t.bytes == 0) = true
  · rw [ite_true_of hzero, ite_true_of hzero]; rfl
  · rw [ite_false_of hzero, ite_false_of hzero, specArena_loadBytes_plain hplain]
    cases hfind : findRegion sa.toArenaMem.regions (UInt64.ofBitVec addr) with
    | none =>
      rw [loadBytesRegions_none_of_forall sa.regions _ _
        (findRegion_none_forall_regions hnw hgap _ hfind)]
    | some p =>
      rcases p with ⟨idx, off⟩
      obtain ⟨hidx, hidx_am, hle_am, hoff_eq, hoff_lt', hprev⟩ :=
        findRegion_some_region_props hgap _ hfind
      rw [loadBytesRegions_hit sa.regions (UInt64.ofBitVec addr) t.bytes idx hidx hprev hle_am
        hoff_lt', ← hoff_eq, listReadSlice_eq]
      dsimp only
      rw [getElem!_pos sa.toArenaMem.regions idx hidx_am, specArena_toArenaMem_getElem sa idx hidx]
      dsimp only
      have hbasz : (ByteArray.mk sa.regions[idx].2.toArray).size = sa.regions[idx].2.length := by
        simp [ByteArray.size]
      rw [hbasz]
      by_cases hfit : off + t.bytes ≤ sa.regions[idx].2.length
      · rw [ite_true_of hfit, ite_true_of hfit]
        have hle_eq : littleEndian ((sa.regions[idx].2.drop off).take t.bytes) =
            readBytesNatIn (ByteArray.mk sa.regions[idx].2.toArray) off t.bytes := by
          rw [readBytesNatIn_eq, baSlice_eq_drop_take _ off t.bytes (by rw [hbasz]; exact hfit),
            littleEndian_eq_natOfBytes]
        cases t with
        | bool =>
          have hlen1 : Ty.bool.bytes = 1 := rfl
          have hoff1 : off < sa.regions[idx].2.length := by rw [hlen1] at hfit; omega
          have hdrop1 : (sa.regions[idx].2.drop off).take 1 = [sa.regions[idx].2[off]'hoff1] := by
            rw [List.drop_eq_getElem_cons hoff1, List.take_succ_cons, List.take_zero]
          have hgetb : (ByteArray.mk sa.regions[idx].2.toArray).get! off =
              sa.regions[idx].2[off]'hoff1 := by
            rw [ba_get!_eq _ off (by simpa [ByteArray.size] using hoff1)]; rfl
          dsimp only; rw [hlen1, hdrop1, hgetb]
        | bits _ | float _ | pair _ _ => dsimp only; rw [hle_eq]
      · rw [ite_false_of hfit, ite_false_of hfit]

private theorem specArena_toArenaMem_set_swapAt (sa : SpecArena) {idx : Nat}
    (hidx : idx < sa.regions.length) (hidx_am : idx < sa.toArenaMem.regions.size)
    (bs' : List UInt8) (ba' : ByteArray) (hba : ByteArray.mk bs'.toArray = ba') :
    let sw := sa.toArenaMem.regions.swapAt idx (0, ByteArray.empty) hidx_am
    ({ sa with regions := sa.regions.set idx (sa.regions[idx].1, bs') }).toArenaMem =
      ⟨sw.2.set idx (sw.1.1, ba') (by rw [Array.size_swapAt]; exact hidx_am)⟩ := by
  intro sw
  have hsw := Array.swapAt_def (xs := sa.toArenaMem.regions) (i := idx)
    (v := (0, ByteArray.empty)) (hi := hidx_am)
  have hsz_sw : sw.2.size = sa.toArenaMem.regions.size := Array.size_swapAt hidx_am
  unfold SpecArena.toArenaMem; congr 1
  apply Array.ext
  · simp [hsz_sw, specArena_toArenaMem_size]
  · intro j _ hj2
    have hj_am : j < sa.toArenaMem.regions.size := by rw [Array.size_set, hsz_sw] at hj2; exact hj2
    have hj : j < sa.regions.length := by rw [← specArena_toArenaMem_size]; exact hj_am
    rw [Array.getElem_set]; split
    · rename_i hij; subst hij
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_set_self]
      rw [congrArg Prod.fst hsw, specArena_toArenaMem_getElem sa idx hidx, hba]
    · rename_i hij
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_set_ne hij]
      have hrhs : sw.2[j]'(by rw [hsz_sw]; exact hj_am) = sa.toArenaMem.regions[j] := by
        rw [← getElem!_pos _ j (by rw [hsz_sw]; exact hj_am), congrArg Prod.snd hsw,
          getElem!_pos _ j (by rw [Array.size_set]; exact hj_am), Array.getElem_set_ne (h := hij)]
      exact (hrhs.trans (specArena_toArenaMem_getElem sa j hj)).symm

/-- `SpecArena.storeMem` commutes identically with `SpecArena.toArenaMem` and preserves `IsPlain`
on any valid plain gapped arena. -/
public theorem specArena_storeMem_eq_arenaMem {sa : SpecArena} (hplain : sa.IsPlain)
    (hnw : sa.toArenaMem.NoWrap) (hgap : sa.toArenaMem.Gapped)
    (t : Ty) (addr : BitVec 64) (v : Val t) :
    (sa.storeMem t addr v).map SpecArena.toArenaMem = sa.toArenaMem.storeMem t addr v ∧
    ∀ sa', sa.storeMem t addr v = some sa' → sa'.IsPlain := by
  have hplain_pres : ∀ sa', sa.storeMem t addr v = some sa' → sa'.IsPlain := by
    intro sa' hst; unfold SpecArena.storeMem at hst
    by_cases hz : (t.bytes == 0) = true
    · rw [ite_true_of hz] at hst; cases hst; exact hplain
    · rw [ite_false_of hz] at hst; dsimp only at hst
      cases h1 : storeBytesRegions sa.regions (UInt64.ofBitVec addr) t.bytes (toBits t v).toNat
      with
      | some _ => rw [h1] at hst; cases hst; exact hplain
      | none => rw [h1, hplain.2] at hst; cases hst
  refine ⟨?_, hplain_pres⟩; unfold SpecArena.storeMem ArenaMem.storeMem
  by_cases hzero : (t.bytes == 0) = true
  · rw [ite_true_of hzero, ite_true_of hzero]; rfl
  · rw [ite_false_of hzero, ite_false_of hzero]; dsimp only
    cases hfind : findRegion sa.toArenaMem.regions (UInt64.ofBitVec addr) with
    | none =>
      rw [storeBytesRegions_none_of_forall sa.regions _ _ _
        (findRegion_none_forall_regions hnw hgap _ hfind), hplain.2]; rfl
    | some p =>
      rcases p with ⟨idx, off⟩
      obtain ⟨hidx, hidx_am, hle_am, hoff_eq, hoff_lt', hprev⟩ :=
        findRegion_some_region_props hgap _ hfind
      rw [storeBytesRegions_hit sa.regions (UInt64.ofBitVec addr) t.bytes (toBits t v).toNat idx
        hidx hprev hle_am hoff_lt', ← hoff_eq, listWriteSlice_eq]; dsimp only
      rw [dite_true_of hidx_am]
      have hbasz : sa.toArenaMem.regions[idx].2.size = sa.regions[idx].2.length := by
        rw [specArena_toArenaMem_getElem sa idx hidx]; simp [ByteArray.size]
      rw [hbasz]
      by_cases hfit : off + t.bytes ≤ sa.regions[idx].2.length
      · rw [ite_true_of hfit, ite_true_of hfit]; dsimp only [Option.map]; congr 1
        have hsw1 : (sa.toArenaMem.regions.swapAt idx (0, ByteArray.empty) hidx_am).1 =
            (sa.regions[idx].1, ByteArray.mk sa.regions[idx].2.toArray) := by
          rw [congrArg Prod.fst (Array.swapAt_def (xs := sa.toArenaMem.regions) (i := idx)
            (v := (0, ByteArray.empty)) (hi := hidx_am)), specArena_toArenaMem_getElem sa idx hidx]
        have hba_eq : ByteArray.mk (sa.regions[idx].2.take off ++
            Nat.toBytes t.bytes (toBits t v).toNat ++
            sa.regions[idx].2.drop (off + t.bytes)).toArray =
            writeBytesNatIn (sa.toArenaMem.regions.swapAt idx (0, ByteArray.empty) hidx_am).1.2
              off t.bytes (toBits t v).toNat := by
          rw [hsw1]; dsimp only
          have hwl := writeBytesNatIn_data_toList (ByteArray.mk sa.regions[idx].2.toArray)
            off t.bytes (toBits t v).toNat (by simpa [ByteArray.size] using hfit)
          cases hw : writeBytesNatIn (ByteArray.mk sa.regions[idx].2.toArray) off t.bytes
            (toBits t v).toNat with
          | mk arr =>
            rw [hw] at hwl; dsimp only at hwl; congr 1; apply Array.ext'; simpa using hwl.symm
        exact specArena_toArenaMem_set_swapAt sa hidx hidx_am _ _ hba_eq
      · rw [ite_false_of hfit, ite_false_of hfit, hplain.2]; rfl

public theorem InterpBridgeBase.listGet?_eq_getElem?_local {α : Type} :
    ∀ (l : List α) (i : Nat), listGet? l i = l[i]?
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: rest, i + 1 => listGet?_eq_getElem?_local rest i

/-- `SpecArena.evalNativeArg` matches `ArenaMem.evalNativeArg`. -/
private theorem specArena_evalNativeArg_eq (sa : SpecArena) (numInputs : Nat) (arg : NativeArg) :
    sa.evalNativeArg numInputs arg = sa.toArenaMem.evalNativeArg numInputs arg := by
  have hget : ∀ k, sa.toArenaMem.regions[k]? =
      (listGet? sa.regions k).map fun r => (r.1, ByteArray.mk r.2.toArray) := by
    intro k; rw [listGet?_eq_getElem?_local]; simp [SpecArena.toArenaMem]
  cases arg with
  | imm _ => rfl
  | ptr i | len i =>
    dsimp only [SpecArena.evalNativeArg, ArenaMem.evalNativeArg]; rw [hget i]
    by_cases hi : i < numInputs
    · rw [ite_true_of hi, ite_true_of hi]
      cases listGet? sa.regions i <;> simp [ByteArray.size]
    · rw [ite_false_of hi, ite_false_of hi]
  | scratchPtr j | scratchLen j =>
    dsimp only [SpecArena.evalNativeArg, ArenaMem.evalNativeArg]; rw [hget (numInputs + j)]
    cases listGet? sa.regions (numInputs + j) <;> simp [ByteArray.size]

/-- `SpecArena.evalNativeArgs` matches `evalNativeArgsArena`. -/
public theorem InterpBridgeBase.specArena_evalNativeArgs_eq (sa : SpecArena) (numInputs : Nat) :
    ∀ (args : List NativeArg),
      sa.evalNativeArgs numInputs args = evalNativeArgsArena sa.toArenaMem numInputs args
  | [] => rfl
  | a :: rest => by
    dsimp only [SpecArena.evalNativeArgs, evalNativeArgsArena]
    rw [specArena_evalNativeArg_eq, specArena_evalNativeArgs_eq]

private theorem specArena_readOutsLoop_eq (sa : SpecArena) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) (i : Nat) (hi : i ≤ outsSpec.size) (acc : NativeOutputs) :
    readOutsLoop sa.toArenaMem numInputs outsSpec i acc =
      (sa.readOutsList numInputs (outsSpec.toList.drop i)).map fun xs => acc ++ xs.toArray := by
  by_cases hilt : i < outsSpec.size
  · rw [readOutsLoop.eq_def, dite_true_of hilt,
      show outsSpec.toList.drop i = outsSpec[i] :: outsSpec.toList.drop (i + 1) by
        rw [← Array.getElem_toList hilt]; exact List.drop_eq_getElem_cons (by simpa using hilt),
      SpecArena.readOutsList]; dsimp only
    rw [show sa.toArenaMem.regions[numInputs + outsSpec[i].1]? =
      (listGet? sa.regions (numInputs + outsSpec[i].1)).map
        fun r => (r.1, ByteArray.mk r.2.toArray) by
      rw [listGet?_eq_getElem?_local]; simp [SpecArena.toArenaMem]]
    cases listGet? sa.regions (numInputs + outsSpec[i].1) with
    | none => rfl
    | some r =>
      rcases r with ⟨_, bs⟩; dsimp only [Option.map]
      rw [listTakeExact_eq, show (ByteArray.mk bs.toArray).size = bs.length by
        simp [ByteArray.size]]
      by_cases hlen : outsSpec[i].2 ≤ bs.length
      · rw [ite_true_of hlen, ite_true_of hlen]
        have hbs_eq : (if outsSpec[i].2 == 0 then []
            else ((ByteArray.mk bs.toArray).extract 0 outsSpec[i].2).data.toList) =
            bs.take outsSpec[i].2 := by
          by_cases hz : (outsSpec[i].2 == 0) = true
          · rw [ite_true_of hz, beq_iff_eq.mp hz, List.take_zero]
          · rw [ite_false_of hz]
            simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty,
              Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]; simp
        rw [hbs_eq, specArena_readOutsLoop_eq sa numInputs outsSpec (i + 1) (by omega)]
        cases sa.readOutsList numInputs (outsSpec.toList.drop (i + 1)) with
        | none => rfl
        | some xs => dsimp only [Option.map]; congr 1; apply Array.ext'; simp [Array.toList_append]
      · rw [ite_false_of hlen, ite_false_of hlen]
  · have heq : i = outsSpec.size := by omega
    subst heq; rw [readOutsLoop.eq_def, dite_false_of hilt, ← Array.length_toList, List.drop_length,
      SpecArena.readOutsList]; simp
termination_by outsSpec.size - i

/-- `SpecArena.readOuts` matches `ArenaMem.readOuts` identically. -/
public theorem InterpBridgeBase.specArena_readOuts_eq (sa : SpecArena) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) :
    sa.readOuts numInputs outsSpec = sa.toArenaMem.readOuts numInputs outsSpec := by
  unfold SpecArena.readOuts ArenaMem.readOuts
  rw [specArena_readOutsLoop_eq sa numInputs outsSpec 0 (Nat.zero_le _)]
  simp [Array.emptyWithCapacity]

private theorem lookupFnList_drop_eq (fns : Array FlatFn) (i : Nat) (hi : i ≤ fns.size)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinearLoop fns i f as bs = lookupFnList (fns.toList.drop i) f as bs := by
  by_cases hilt : i < fns.size
  · rw [lookupFnLinearLoop.eq_def, dite_true_of hilt,
      show fns.toList.drop i = fns[i] :: fns.toList.drop (i + 1) by
        rw [← Array.getElem_toList hilt]; exact List.drop_eq_getElem_cons (by simpa using hilt),
      lookupFnList]
    by_cases hnm : (fns[i].name == f) = true
    · rw [ite_true_of hnm, ite_true_of hnm]; rfl
    · rw [ite_false_of hnm, ite_false_of hnm]
      exact lookupFnList_drop_eq fns (i + 1) (by omega) f as bs
  · have heq : i = fns.size := by omega
    subst heq; rw [lookupFnLinearLoop.eq_def, dite_false_of hilt, ← Array.length_toList,
      List.drop_length, lookupFnList]
termination_by fns.size - i

/-- Pure structural `lookupFnList` agrees identically with `lookupFnLinear`. -/
public theorem InterpBridgeBase.lookupFnList_eq_lookupFnLinear
    (fm : FlatModule) (f : Sym) (as bs : List Ty) :
    lookupFnList fm.fns.toList f as bs = lookupFnLinear fm f as bs := by
  unfold lookupFnLinear; rw [lookupFnList_drop_eq fm.fns 0 (Nat.zero_le _), List.drop_zero]


end LeanQbe.T.Interp
