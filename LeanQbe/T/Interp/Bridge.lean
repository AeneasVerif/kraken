module

public import LeanQbe.T.Interp.Spec
public import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `ByteSem` (`LeanQbe.T.Interp.Bridge`)

Tier-0 (`<= std3`, `0` ISA imports, `0` `FastInterp`/`LeanQbeNative` imports, `0` `unsafe`)
equivalence and soundness bridge connecting `LeanQbe.T.Interp.Spec` to LeanQbe's existing
verification infrastructure with **zero re-proofs**:

1. **Wire Codec & Linear Arena Equivalence:**
   - `decodeFlatBytes_of_decodeFlatModule`: exact correspondence between `decodeFlatBytes` and
     `Native.InterpCodec.decodeFlatModule` on valid `SizedBytes`.
   - `decodeFlatBytes_encodeFlatFnListSized`, `decodeFlatBytes_encodeModuleToSizedBytes`
     (`M.rodata = []`), `decodeLqb0FlatBytes_encodeLqb0FlatFnList`, &
     `decodeLqb0FlatBytes_encodeLqb0Module` (`M.rodata = []`): unconditional full-module roundtrips
     on plain (`M.rodata = []`) modules; `decodeRodataListAux_emitRodataElems` &
     `decodeRodataSection_emitOptionalRodata` prove unconditional roundtrips of the trailing `0x52`
     `.rodata` section table for arbitrary `ro : List SpecRodataEntry`.
   - `SpecArena.toArenaMem`: exact simulation between pure structurally-recursive `SpecArena`
     (in plain `roRegions = [] ∧ stackRegions = []` state) and `ArenaMem` / `Kraken.Mem 64`.
2. **Bidirectional `interpBackedge` ↔ `specInterpFlat` ↔ `interpFlatNatResult` (Plain Subset):**
   - `interpFlatBytesBackedge_of_interpFlatNatResult` (exact same `fuel`, unconditional on plain
     `M.rodata = []` blobs).
   - `interpFlatNatResult_exists_of_interpFlatBytesBackedge` &
     `interpFlatBytesBackedge_iff_interpFlatNatResult` (on plain `M.rodata = []`,
     `ModuleNoStackAlloc` modules).
3. **Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `FlatInterpDet.wp_terminates`:**
   - Covers the plain (`M.rodata = []`, `ModuleNoStackAlloc M`) subset for BOTH raw `FlatModule`
     wire (`returns_of_runVerifiedFlatNat`, `post_of_runVerifiedFlatNat`,
     `returns_of_runSafeFlatNat`, `post_of_runSafeFlatNat`, `flatCallSafe_of_interpRealization`,
     `flatCallSafe_of_wp_terminates`) and `LQB0\x01`-framed wire (`interpLqb0BytesBackedge_eq_raw`,
     `runSafeLqb0Nat_eq_raw`, `returns_of_runVerifiedLqb0Nat`, `post_of_runVerifiedLqb0Nat`,
     `returns_of_runSafeLqb0Nat`, `post_of_runSafeLqb0Nat`, `lqb0CallSafe_of_interpRealization`).
   - `.rodata` SLRO and guard-gapped `.stackalloc` are executed and proven monotone +
     Mode-S→V-consistent in `Spec.lean`; full `ByteSemRo`/`.stackalloc` semantic bridges are scoped
     to `LK-2`/`LK-4`.
4. **Operational `ByteSem` Step-Upper-Bound Bridge Contract (`JitStepUbRefines`):**
   - `JitStatus` (with `trapped (kind : SfiTrapKind)`), `JitObs`, `JitStepUbRefines`,
     `JitSfiStepUbRefines` (certifying both `.ok` and `.trapped kind`),
     `jit_bytesem_implies_interpSpec`, `jit_bytesem_implies_runVerifiedFlatNat`,
     `jit_bytesem_implies_runSafeFlatNat`, `jit_bytesem_implies_runSafeFlatNat_trapped`, and
     `jit_bytesem_implies_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Wire-Codec Equivalence & Roundtrip Proofs -/

private theorem hasBytePrefix_append (p rest : List UInt8) :
    hasBytePrefix p (p ++ rest) = true := by
  induction p with
  | nil => rfl
  | cons b ps ih => simp [hasBytePrefix, ih]

public theorem stripLqb0Header_append (payload : List UInt8) :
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
public theorem encodeFlatFnListSized_valid (fns : List FlatFn) :
    (encodeFlatFnListSized fns).Valid :=
  byteChunkValid_finish (encodeFlatModuleChunk_valid fns [])

/-- Canonical `encodeModuleToSizedBytes` produces a valid `SizedBytes` literal. -/
public theorem encodeModuleToSizedBytes_valid (M : Module) :
    (encodeModuleToSizedBytes M).Valid := by
  unfold encodeModuleToSizedBytes; split
  · exact SizedBytes.ofList_valid []
  · exact byteChunkValid_finish (encodeFlatModuleChunk_valid _ _)

/-- Canonical `encodeLqb0FlatModule` produces a valid `SizedBytes` literal. -/
public theorem encodeLqb0FlatModule_valid (fns : List FlatFn)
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

private theorem listGet?_eq_getElem?_local {α : Type} :
    ∀ (l : List α) (i : Nat), listGet? l i = l[i]?
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: rest, i + 1 => listGet?_eq_getElem?_local rest i

/-- `SpecArena.evalNativeArg` matches `ArenaMem.evalNativeArg`. -/
public theorem specArena_evalNativeArg_eq (sa : SpecArena) (numInputs : Nat) (arg : NativeArg) :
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
public theorem specArena_evalNativeArgs_eq (sa : SpecArena) (numInputs : Nat) :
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
public theorem specArena_readOuts_eq (sa : SpecArena) (numInputs : Nat)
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
public theorem lookupFnList_eq_lookupFnLinear (fm : FlatModule) (f : Sym) (as bs : List Ty) :
    lookupFnList fm.fns.toList f as bs = lookupFnLinear fm f as bs := by
  unfold lookupFnLinear; rw [lookupFnList_drop_eq fm.fns 0 (Nat.zero_le _), List.drop_zero]

/-! ## 3. Bidirectional `interpBackedge` ↔ `specInterpFlat` ↔ `interpFlatNatResult` -/

/-- Simulation relation between `BackedgeResult` (over plain `SpecArena`) and `InterpResult`
(over `Kraken.Mem 64`), mediated by `MemInv base sa.toArenaMem m ∧ sa.IsPlain`. -/
@[expose] public def BackedgeResult.Refines (base : ArenaMem) {rs : List Ty} :
    BackedgeResult rs → InterpResult rs → Prop
  | .ok res sa, .ok res' m' => res = res' ∧ MemInv base sa.toArenaMem m' ∧ sa.IsPlain
  | .outOfFuel, .outOfFuel => True
  | .ub, .ub => True
  | .exit f (as := as) args sa, .exit f' (as := as') args' m' =>
    ∃ (_hf : f = f') (has : as = as'),
      (has ▸ args) = args' ∧ MemInv base sa.toArenaMem m' ∧ sa.IsPlain
  | _, _ => False

/-- Predicate asserting that every function in `fm` is free of `.stackalloc` nodes. -/
@[expose] public def FlatModuleNoStackAlloc (fm : FlatModule) : Prop :=
  ∀ fn ∈ fm.fns.toList, fn.body.noStackAlloc = true

private theorem flatModuleNoStackAlloc_of_refines {fm : FlatModule} {M : Module}
    [hnoM : ModuleNoStackAlloc M] (href : fm.Refines M) : FlatModuleNoStackAlloc fm := by
  intro fn hmem; rw [href, List.mem_map] at hmem; rcases hmem with ⟨f, hf, rfl⟩
  exact hnoM.fn_noStackAlloc hf

private theorem lookupFnLinear_noStackAlloc {fm : FlatModule} (hno : FlatModuleNoStackAlloc fm)
    {f : Sym} {as bs : List Ty} {body : TFlat bs}
    (hlook : lookupFnLinear fm f as bs = some body) : body.noStackAlloc = true := by
  rw [← lookupFnList_eq_lookupFnLinear] at hlook
  have haux : ∀ (fns : List FlatFn), (∀ fn ∈ fns, fn.body.noStackAlloc = true) →
      lookupFnList fns f as bs = some body → body.noStackAlloc = true := by
    intro fns hall hl
    induction fns with
    | nil => cases hl
    | cons fn rest ih =>
      unfold lookupFnList at hl
      by_cases hnm : (fn.name == f) = true
      · rw [ite_true_of hnm] at hl
        by_cases hsig : (Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true
        · rw [ite_true_of hsig] at hl
          cases hdec : listTyDecEq fn.rs bs with
          | isFalse _ => rw [hdec] at hl; cases hl
          | isTrue hrs => rw [hdec] at hl; cases hl; subst hrs; exact hall fn List.mem_cons_self
        · rw [ite_false_of hsig] at hl; cases hl
      · rw [ite_false_of hnm] at hl; exact ih (fun g hg => hall g (List.mem_cons_of_mem _ hg)) hl
  exact haux fm.fns.toList hno hlook

private theorem specInterpFlat_mono_local (fm : FlatModule) :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
        (tf : TFlat rs) (m : Mem 64),
        specInterpFlat fm fuel₁ ls vs tf m ≠ .outOfFuel →
        specInterpFlat fm fuel₂ ls vs tf m = specInterpFlat fm fuel₁ ls vs tf m
  | 0, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, 0, hle, _, _, _, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, hle, _, ls, vs, tf, m, hne => by
    have hf : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
    have hcall : ∀ {as bs rs' : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs')
        (ls' : List (GroupFrame rs')) (vs' : List ((t : Ty) × Val t)),
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₁ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) ≠ .outOfFuel →
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₂ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₂ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) =
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm fuel₁ ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
      intro as bs rs' f vargs k ls' vs' hcne
      cases hl : lookupFnLinear fm f as bs with
      | none => rfl
      | some calleeTf =>
        rw [hl] at hcne; dsimp only at hcne ⊢
        cases hc : specInterpFlat fm fuel₁ [] (pushTup vargs []) calleeTf m with
        | outOfFuel => rw [hc] at hcne; exact False.elim (hcne rfl)
        | ub | exit _ _ _ =>
          rw [specInterpFlat_mono_local fm hf [] _ calleeTf m (by rw [hc]; intro h; cases h), hc]
        | ok rets m' =>
          rw [hc] at hcne
          rw [specInterpFlat_mono_local fm hf [] _ calleeTf m (by rw [hc]; intro h; cases h), hc]
          exact specInterpFlat_mono_local fm hf ls' _ k m' hcne
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases h : specEvalOp vs op with
      | none => rfl
      | some r => rw [h] at hne; exact specInterpFlat_mono_local fm hf ls _ k m hne
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | ret _ | exit _ _ | hlt => rfl
    | load t a k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArg vs a with
      | none => rfl
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : loadVal m t av with
        | none => rfl
        | some v => rw [hl] at hne; exact specInterpFlat_mono_local fm hf ls _ k m hne
    | @store t v a k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hv : specEvalArg vs v with
      | none => rfl
      | some vv =>
        cases ha : specEvalArg vs a with
        | none => rfl
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          cases hl : m.loadInt av _ with
          | none => rfl
          | some _ => rw [hl] at hne; exact specInterpFlat_mono_local fm hf ls vs k _ hne
    | @call f as bs args k _ =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs => rw [ha] at hne; exact hcall f vargs k ls vs hne
    | @callTable tbl as bs idx args k =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hi : specEvalArg vs idx with
      | none => rfl
      | some vidx =>
        cases ha : specEvalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f => rw [htgt] at hne; exact hcall f vargs k ls vs hne
    | stackalloc _ _ _ _ _ => dsimp only [specInterpFlat] at hne; exact False.elim (hne rfl)
    | jnz c t e =>
      dsimp only [specInterpFlat] at hne ⊢
      cases hc : specEvalArg vs c with
      | none => rfl
      | some b => rw [hc] at hne; cases b <;> exact specInterpFlat_mono_local fm hf ls vs _ m hne
    | @jump ts j args =>
      dsimp only [specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : specLookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hdec : listTyDecEq ts' _ with
          | isFalse _ => rfl
          | isTrue hts =>
            rw [hdec] at hne; dsimp only at hne ⊢
            exact specInterpFlat_mono_local fm hf ls_tgt _ b m hne
    | group bodies k =>
      dsimp only [specInterpFlat] at hne ⊢
      exact specInterpFlat_mono_local fm hf (specGroupFrame bodies vs :: ls) vs k m hne

/-- Every block body stored in lexical frames `ls` is free of `.stackalloc` nodes. -/
@[expose] public def FramesNoStackAlloc {rs : List Ty} (ls : List (GroupFrame rs)) : Prop :=
  ∀ fr ∈ ls, ∀ e ∈ fr.entries, e.2.noStackAlloc = true

private theorem specPushTBlocks_noStackAlloc {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bodies : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      bodies.noStackAlloc = true → (∀ e ∈ acc, e.2.noStackAlloc = true) →
      ∀ e ∈ specPushTBlocks bodies acc, e.2.noStackAlloc = true
  | [], .nil, _, _, hacc, e, he => hacc e he
  | _ :: _, .cons b bs, acc, hno, hacc, e, he => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact specPushTBlocks_noStackAlloc bs _ hno.2
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hno.1
        · exact hacc x hx') e he

private theorem specLookupLabel_noStackAlloc {rs : List Ty} :
    ∀ (ls : List (GroupFrame rs)) (j : Nat) {ts : List Ty} {b : TFlat rs}
      {vs_tgt : List ((t : Ty) × Val t)} {ls_tgt : List (GroupFrame rs)},
      FramesNoStackAlloc ls →
      specLookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      b.noStackAlloc = true ∧ FramesNoStackAlloc ls_tgt
  | [], _, _, _, _, _, _, h => by cases h
  | fr :: rest, j, ts, b, vs_tgt, ls_tgt, hno, h => by
    unfold specLookupLabel at h
    by_cases hj : j < fr.entries.length
    · rw [ite_true_of hj] at h
      cases hg : listGet? fr.entries j with
      | none => rw [hg] at h; cases h
      | some e =>
        rw [hg] at h; cases h
        rw [listGet?_eq_getElem?_local] at hg
        exact ⟨hno fr List.mem_cons_self _ (List.mem_of_getElem? hg), hno⟩
    · rw [ite_false_of hj] at h
      exact specLookupLabel_noStackAlloc rest (j - fr.entries.length)
        (fun f hf => hno f (List.mem_cons_of_mem _ hf)) h

private theorem call_to_specInterpFlat (fm : FlatModule) (base : ArenaMem) {rs : List Ty}
    {as bs : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs) (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (sa : SpecArena) (m : Mem 64)
    {onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs}
    {onCall : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hk : ∀ (rets : Tup Val bs) sa' m', MemInv base sa'.toArenaMem m' → sa'.IsPlain →
      evalStraight onJump onCall none ls (pushTup rets vs) sa' k ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls (pushTup rets vs) k m' ≠ .outOfFuel ∧
        (evalStraight onJump onCall none ls (pushTup rets vs) sa' k).Refines base
          (specInterpFlat fm sf ls (pushTup rets vs) k m'))
    (hCall : onCall f as bs vargs sa ≠ .outOfFuel →
      match lookupFnLinear fm f as bs with
      | some calleeTf =>
        ∃ sf, specInterpFlat fm sf [] (pushTup vargs []) calleeTf m ≠ .outOfFuel ∧
          (onCall f as bs vargs sa).Refines base
            (specInterpFlat fm sf [] (pushTup vargs []) calleeTf m)
      | none => onCall f as bs vargs sa = .ub)
    (hne : (match onCall f as bs vargs sa with
      | .ok rets arena' => evalStraight onJump onCall none ls (pushTup rets vs) arena' k
      | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
      | .exit sym eargs arena' => .exit sym eargs arena') ≠ .outOfFuel) :
    ∃ sf,
      (match lookupFnLinear fm f as bs with
       | some calleeTf =>
         match specInterpFlat fm sf [] (pushTup vargs []) calleeTf m with
         | .ok rets m' => specInterpFlat fm sf ls (pushTup rets vs) k m'
         | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
       | none => .ub) ≠ .outOfFuel ∧
      (match onCall f as bs vargs sa with
       | .ok rets arena' => evalStraight onJump onCall none ls (pushTup rets vs) arena' k
       | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
       | .exit sym eargs arena' => .exit sym eargs arena').Refines base
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm sf [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm sf ls (pushTup rets vs) k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
  have hne_c : onCall f as bs vargs sa ≠ .outOfFuel := by intro hof; rw [hof] at hne; exact hne rfl
  have hc := hCall hne_c
  cases hlook : lookupFnLinear fm f as bs with
  | none => rw [hlook] at hc; refine ⟨0, by simp, ?_⟩; simp [hc, BackedgeResult.Refines]
  | some calleeTf =>
    rw [hlook] at hc; obtain ⟨sfc, _, hrefc⟩ := hc
    cases hrc : onCall f as bs vargs sa with
    | outOfFuel => exact False.elim (hne_c hrc)
    | done _ _ _ =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m <;>
        rw [hrc, hsc] at hrefc <;> exact False.elim hrefc
    | ub =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | ub => refine ⟨sfc, by simp [hsc], by simp [hsc, BackedgeResult.Refines]⟩
      | outOfFuel | ok _ _ | exit _ _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc
    | exit sym eargs sa' =>
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | exit _ _ _ =>
        rw [hrc, hsc] at hrefc
        refine ⟨sfc, by simp [hsc], ?_⟩
        dsimp only [BackedgeResult.Refines] at hrefc ⊢
        simpa [hsc] using hrefc
      | outOfFuel | ub | ok _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc
    | ok rets sa' =>
      rw [hrc] at hne
      cases hsc : specInterpFlat fm sfc [] (pushTup vargs []) calleeTf m with
      | ok rets' m' =>
        rw [hrc, hsc] at hrefc; rcases hrefc with ⟨rfl, hmem', hpl'⟩
        obtain ⟨sfk, hsfk, hrefk⟩ := hk rets sa' m' hmem' hpl' hne
        have hsc_m := specInterpFlat_mono_local fm (Nat.le_max_left sfc sfk) []
          (pushTup vargs []) calleeTf m (by rw [hsc]; intro h; cases h)
        have hsk_m := specInterpFlat_mono_local fm (Nat.le_max_right sfc sfk) ls
          (pushTup rets vs) k m' hsfk
        exact ⟨max sfc sfk, by simp [hsc_m, hsc, hsk_m, hsfk], by simp [hsc_m, hsc, hsk_m, hrefk]⟩
      | outOfFuel | ub | exit _ _ _ => rw [hrc, hsc] at hrefc; exact False.elim hrefc

private theorem evalStraight_to_specInterpFlat (fm : FlatModule) (base : ArenaMem) {rs : List Ty}
    {onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs}
    {onCall : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hJump : ∀ ls vs b sa m, FramesNoStackAlloc ls → b.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain → onJump none ls vs b sa ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs b m ≠ .outOfFuel ∧
        (onJump none ls vs b sa).Refines base (specInterpFlat fm sf ls vs b m))
    (hCall : ∀ f as bs vargs sa m, MemInv base sa.toArenaMem m → sa.IsPlain →
      onCall f as bs vargs sa ≠ .outOfFuel →
      match lookupFnLinear fm f as bs with
      | some calleeTf =>
        ∃ sf, specInterpFlat fm sf [] (pushTup vargs []) calleeTf m ≠ .outOfFuel ∧
          (onCall f as bs vargs sa).Refines base
            (specInterpFlat fm sf [] (pushTup vargs []) calleeTf m)
      | none => onCall f as bs vargs sa = .ub) :
    ∀ (tf : TFlat rs) (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (sa : SpecArena) (m : Mem 64),
      FramesNoStackAlloc ls → tf.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain →
      evalStraight onJump onCall none ls vs sa tf ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs tf m ≠ .outOfFuel ∧
        (evalStraight onJump onCall none ls vs sa tf).Refines base
          (specInterpFlat fm sf ls vs tf m)
  | .let_ op k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases h : specEvalOp vs op with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, h, BackedgeResult.Refines]
    | some r =>
      rw [h] at hne
      obtain ⟨sf, hsf, href⟩ :=
        evalStraight_to_specInterpFlat fm base hJump hCall k ls _ sa m hls hno hmem hpl hne
      refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, h, hsf, href]
  | .roAddr sym k, ls, vs, sa, m, _, _, _, hpl, _ => by
    have hro : sa.lookupRoAddr sym = none := by unfold SpecArena.lookupRoAddr; rw [hpl.1]; rfl
    refine ⟨1, by simp [specInterpFlat], ?_⟩
    simp [evalStraight, hro, specInterpFlat, BackedgeResult.Refines]
  | .load t a k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArg vs a with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some av =>
      rw [ha] at hne; dsimp only at hne ⊢
      have hld_eq : sa.loadVal t av = loadVal m t av := by
        rw [specArena_loadVal_eq_arenaMem hpl hmem.1.1 hmem.1.2.1, arenaLoad_eq hmem.1]
      rw [hld_eq] at hne ⊢
      cases hl : loadVal m t av with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, BackedgeResult.Refines]
      | some v =>
        rw [hl] at hne
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall k ls _ sa m hls hno hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hsf, href]
  | .store (t := t) v a k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hv : specEvalArg vs v with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, BackedgeResult.Refines]
    | some vv =>
      cases ha : specEvalArg vs a with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, BackedgeResult.Refines]
      | some av =>
        rw [hv, ha] at hne; dsimp only at hne ⊢
        have hst_am := arenaStore_eq hmem.1 t av vv
        obtain ⟨hst_sa, hpl_pres⟩ :=
          specArena_storeMem_eq_arenaMem hpl hmem.1.1 hmem.1.2.1 t av vv
        cases hs : sa.storeMem t av vv with
        | none =>
          have ham_none : sa.toArenaMem.storeMem t av vv = none := by rw [← hst_sa, hs]; rfl
          have hnotok : ¬ storeOk m t av := by rw [← hst_am.1, ham_none]; simp
          cases hli : m.loadInt av t.bytes with
          | none =>
            refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, hli, BackedgeResult.Refines]
          | some i => exact absurd ⟨i, hli⟩ hnotok
        | some sa' =>
          rw [hs] at hne
          have ham_some : sa.toArenaMem.storeMem t av vv = some sa'.toArenaMem := by
            rw [← hst_sa, hs]; rfl
          obtain ⟨i, hli⟩ := hst_am.1.mp (by rw [ham_some]; rfl)
          obtain ⟨href', hsb'⟩ := hst_am.2 sa'.toArenaMem ham_some
          have hmem' : MemInv base sa'.toArenaMem (storeMem m t av vv) :=
            ⟨href', ArenaSameBases.trans hmem.2 hsb'⟩
          obtain ⟨sf, hsf, href⟩ := evalStraight_to_specInterpFlat fm base hJump hCall k ls vs sa' _
            hls hno hmem' (hpl_pres sa' hs) hne
          refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hv, ha, hli, hsf, href]
  | .call f (as := as) bs args k _, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      obtain ⟨sf, hsf, href⟩ := call_to_specInterpFlat fm base f vargs k ls vs sa m
        (fun rets sa' m' hm' hpl' hne' =>
          evalStraight_to_specInterpFlat fm base hJump hCall k ls (pushTup rets vs) sa' m'
            hls hno hm' hpl' hne')
        (hCall f as bs vargs sa m hmem hpl) hne
      exact ⟨sf + 1,
        by dsimp only [specInterpFlat]; rw [ha]; exact hsf,
        by dsimp only [specInterpFlat]; rw [ha]; exact href⟩
  | .callTable tbl (as := as) bs idx args k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hi : specEvalArg vs idx with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, BackedgeResult.Refines]
    | some vidx =>
      cases ha : specEvalArgs vs args with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, ha, BackedgeResult.Refines]
      | some vargs =>
        rw [hi, ha] at hne; dsimp only at hne ⊢; rw [listGet?_eq_getElem?_local] at hne ⊢
        cases htgt : tbl.targets[vidx.toNat]? with
        | none =>
          refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hi, ha, htgt, BackedgeResult.Refines]
        | some f =>
          rw [htgt] at hne; dsimp only at hne ⊢
          obtain ⟨sf, hsf, href⟩ := call_to_specInterpFlat fm base f vargs k ls vs sa m
            (fun rets sa' m' hm' hpl' hne' =>
              evalStraight_to_specInterpFlat fm base hJump hCall k ls (pushTup rets vs) sa' m'
                hls hno hm' hpl' hne')
            (hCall f as bs vargs sa m hmem hpl) hne
          exact ⟨sf + 1,
            by dsimp only [specInterpFlat]; rw [hi, ha]; dsimp only; rw [htgt]; exact hsf,
            by dsimp only [specInterpFlat]; rw [hi, ha]; dsimp only; rw [htgt]; exact href⟩
  | .stackalloc _ _ _ _ _, _, _, _, _, _, hno, _, _, _ => by cases hno
  | .jnz c t e, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno; dsimp only [evalStraight] at hne ⊢
    cases hc : specEvalArg vs c with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, BackedgeResult.Refines]
    | some b =>
      rw [hc] at hne
      cases b with
      | true =>
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall t ls vs sa m hls hno.1 hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, hsf, href]
      | false =>
        obtain ⟨sf, hsf, href⟩ :=
          evalStraight_to_specInterpFlat fm base hJump hCall e ls vs sa m hls hno.2 hmem hpl hne
        refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hc, hsf, href]
  | .jump (ts := ts) j args, ls, vs, sa, m, hls, _, hmem, hpl, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : specLookupLabel ls j with
      | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, BackedgeResult.Refines]
      | some entry =>
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩; rw [hl] at hne; dsimp only at hne ⊢
        obtain ⟨hno_b, hls_tgt⟩ := specLookupLabel_noStackAlloc ls j hls hl
        cases hdec : listTyDecEq ts' ts with
        | isFalse _ =>
          refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hdec, BackedgeResult.Refines]
        | isTrue hts =>
          rw [hdec] at hne; dsimp only at hne ⊢
          obtain ⟨sf, hsf, href⟩ :=
            hJump ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b sa m hls_tgt hno_b hmem hpl hne
          refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, hl, hdec, hsf, href]
  | .ret vs', ls, vs, sa, m, _, _, hmem, hpl, _ => by
    dsimp only [evalStraight]
    cases ha : specEvalArgs vs vs' with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some _ =>
      refine ⟨1, by simp [specInterpFlat, ha],
        by simp [specInterpFlat, ha, BackedgeResult.Refines, hmem, hpl]⟩
  | .exit _ args, ls, vs, sa, m, _, _, hmem, hpl, _ => by
    dsimp only [evalStraight]
    cases ha : specEvalArgs vs args with
    | none => refine ⟨1, ?_, ?_⟩ <;> simp [specInterpFlat, ha, BackedgeResult.Refines]
    | some _ =>
      refine ⟨1, by simp [specInterpFlat, ha], ?_⟩
      dsimp only [specInterpFlat]; rw [ha]; exact ⟨rfl, rfl, rfl, hmem, hpl⟩
  | .hlt, _, _, _, _, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _, _, _, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _ =>
    ⟨1, by simp [specInterpFlat], by simp [evalStraight, specInterpFlat, BackedgeResult.Refines]⟩
  | .group bodies k, ls, vs, sa, m, hls, hno, hmem, hpl, hne => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno; dsimp only [evalStraight] at hne ⊢
    have hls' : FramesNoStackAlloc (specGroupFrame bodies vs :: ls) := fun fr hfr => by
      rcases List.mem_cons.mp hfr with rfl | hrest
      · exact specPushTBlocks_noStackAlloc bodies [] hno.1 (fun _ hx => nomatch hx)
      · exact hls fr hrest
    obtain ⟨sf, hsf, href⟩ := evalStraight_to_specInterpFlat fm base hJump hCall k
      (specGroupFrame bodies vs :: ls) vs sa m hls' hno.2 hmem hpl hne
    refine ⟨sf + 1, ?_, ?_⟩ <;> simp [specInterpFlat, hsf, href]

/-- Forward simulation: any non-`.outOfFuel` backedge-fuelled run on a plain `noStackAlloc`
module yields a matching step-fuelled `specInterpFlat` run at some finite step fuel `sf`. -/
public theorem interpBackedge_to_specInterpFlat (fm : FlatModule) (hnoM : FlatModuleNoStackAlloc fm)
    (base : ArenaMem) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (sa : SpecArena) (m : Mem 64),
      FramesNoStackAlloc ls → tf.noStackAlloc = true →
      MemInv base sa.toArenaMem m → sa.IsPlain →
      interpBackedge fm.fns.toList fuel none ls vs tf sa ≠ .outOfFuel →
      ∃ sf, specInterpFlat fm sf ls vs tf m ≠ .outOfFuel ∧
        (interpBackedge fm.fns.toList fuel none ls vs tf sa).Refines base
          (specInterpFlat fm sf ls vs tf m)
  | 0, _, ls, vs, tf, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [interpBackedge] at hne ⊢
    exact evalStraight_to_specInterpFlat fm base
      (fun _ _ _ _ _ _ _ _ _ h => False.elim (h rfl))
      (fun _ _ _ _ _ _ _ _ h => False.elim (h rfl)) tf ls vs sa m hls hno hmem hpl hne
  | fuel + 1, _, ls, vs, tf, sa, m, hls, hno, hmem, hpl, hne => by
    dsimp only [interpBackedge] at hne ⊢
    refine evalStraight_to_specInterpFlat fm base
      (fun ls' vs' b' sa' m' hls' hno' hm' hpl' h =>
        interpBackedge_to_specInterpFlat fm hnoM base fuel ls' vs' b' sa' m' hls' hno' hm' hpl' h)
      (fun f as bs vargs sa' m' hm' hpl' h => ?_) tf ls vs sa m hls hno hmem hpl hne
    rw [lookupFnList_eq_lookupFnLinear] at h ⊢
    cases hl : lookupFnLinear fm f as bs with
    | none => rfl
    | some calleeTf =>
      rw [hl] at h
      exact interpBackedge_to_specInterpFlat fm hnoM base fuel [] (pushTup vargs []) calleeTf
        sa' m' (fun _ hx => nomatch hx) (lookupFnLinear_noStackAlloc hnoM hl) hm' hpl' h

/-- Backward simulation: any non-`.outOfFuel` step-fuelled `specInterpFlat` run at `stepFuel`
is simulated identically by `interpBackedge` at the EXACT SAME `stepFuel` (unconditional!). -/
public theorem specInterpFlat_to_interpBackedge (fm : FlatModule) (base : ArenaMem) :
    ∀ (stepFuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (sa : SpecArena) (m : Mem 64),
      MemInv base sa.toArenaMem m → sa.IsPlain →
      specInterpFlat fm stepFuel ls vs tf m ≠ .outOfFuel →
      (interpBackedge fm.fns.toList stepFuel none ls vs tf sa).Refines base
        (specInterpFlat fm stepFuel ls vs tf m)
  | 0, _, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | stepFuel + 1, _, ls, vs, tf, sa, m, hmem, hpl, hne => by
    have hstep_mono : ∀ {rs' : List Ty} (ls' : List (GroupFrame rs'))
        (vs' : List ((t : Ty) × Val t)) (tf' : TFlat rs') (sa' : SpecArena) (m' : Mem 64),
        MemInv base sa'.toArenaMem m' → sa'.IsPlain →
        specInterpFlat fm stepFuel ls' vs' tf' m' ≠ .outOfFuel →
        (interpBackedge fm.fns.toList (stepFuel + 1) none ls' vs' tf' sa').Refines base
          (specInterpFlat fm stepFuel ls' vs' tf' m') := by
      intro rs' ls' vs' tf' sa' m' hm' hpl' hne'
      have ih := specInterpFlat_to_interpBackedge fm base stepFuel ls' vs' tf' sa' m' hm' hpl' hne'
      have hne_be : interpBackedge fm.fns.toList stepFuel none ls' vs' tf' sa' ≠ .outOfFuel := by
        intro hof; rw [hof] at ih
        cases hs : specInterpFlat fm stepFuel ls' vs' tf' m' with
        | outOfFuel => exact hne' hs
        | ok _ _ | ub | exit _ _ _ => rw [hs] at ih; exact ih
      rw [interpBackedge_mono fm.fns.toList (Nat.le_succ stepFuel) none ls' vs' tf' sa' hne_be]
      exact ih
    have hcall_case : ∀ {as bs rs' : List Ty} (f : Sym) (vargs : Tup Val as) (k : TFlat rs')
        (ls' : List (GroupFrame rs')) (vs' : List ((t : Ty) × Val t)),
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm stepFuel ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) ≠ .outOfFuel →
        (match match lookupFnList fm.fns.toList f as bs with
          | some calleeTf =>
            interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
          | none => .ub with
         | .ok rets a' =>
           evalStraight
             (fun d' l' v' b' a'' => interpBackedge fm.fns.toList stepFuel d' l' v' b' a'')
             (fun f' a b va a'' => match lookupFnList fm.fns.toList f' a b with
               | some ct => interpBackedge fm.fns.toList stepFuel none [] (pushTup va []) ct a''
               | none => .ub)
             none ls' (pushTup rets vs') a' k
         | .done _ _ _ => .ub | .outOfFuel => .outOfFuel | .ub => .ub
         | .exit sym eargs a' => .exit sym eargs a').Refines base
        (match lookupFnLinear fm f as bs with
         | some calleeTf =>
           match specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
           | .ok rets m' => specInterpFlat fm stepFuel ls' (pushTup rets vs') k m'
           | .outOfFuel => .outOfFuel | .ub => .ub | .exit sym eargs m' => .exit sym eargs m'
         | none => .ub) := by
      intro as bs rs' f vargs k ls' vs' hcne
      rw [lookupFnList_eq_lookupFnLinear]
      cases hl : lookupFnLinear fm f as bs with
      | none => trivial
      | some calleeTf =>
        rw [hl] at hcne; dsimp only at hcne ⊢
        cases hsc : specInterpFlat fm stepFuel [] (pushTup vargs []) calleeTf m with
        | outOfFuel => rw [hsc] at hcne; exact False.elim (hcne rfl)
        | ub =>
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
            <;> rw [hbc] at ihc <;> first | trivial | exact False.elim ihc
        | exit _ _ _ =>
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
            <;> rw [hbc] at ihc <;> first | exact ihc | exact False.elim ihc
        | ok rets m' =>
          rw [hsc] at hcne
          have ihc := specInterpFlat_to_interpBackedge fm base stepFuel [] (pushTup vargs [])
            calleeTf sa m hmem hpl (by rw [hsc]; intro h; cases h)
          rw [hsc] at ihc
          cases hbc : interpBackedge fm.fns.toList stepFuel none [] (pushTup vargs []) calleeTf sa
          with
          | ok rets' sa' =>
            rw [hbc] at ihc; rcases ihc with ⟨rfl, hmem', hpl'⟩
            exact hstep_mono ls' (pushTup rets' vs') k sa' m' hmem' hpl' hcne
          | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hbc] at ihc; exact False.elim ihc
    cases tf with
    | let_ op k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases h : specEvalOp vs op with
      | none => trivial
      | some r => rw [h] at hne; exact hstep_mono ls (pushTup r vs) k sa m hmem hpl hne
    | roAddr sym _ =>
      have hro : sa.lookupRoAddr sym = none := by unfold SpecArena.lookupRoAddr; rw [hpl.1]; rfl
      simp [interpBackedge, evalStraight, hro, specInterpFlat, BackedgeResult.Refines]
    | fnAddr _ _ | callInd _ _ _ _ =>
      simp [interpBackedge, evalStraight, specInterpFlat, BackedgeResult.Refines]
    | load t a k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArg vs a with
      | none => trivial
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        rw [specArena_loadVal_eq_arenaMem hpl hmem.1.1 hmem.1.2.1, arenaLoad_eq hmem.1]
        cases hl : loadVal m t av with
        | none => trivial
        | some v => rw [hl] at hne; exact hstep_mono ls (⟨t, v⟩ :: vs) k sa m hmem hpl hne
    | @store t v a k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hv : specEvalArg vs v with
      | none => trivial
      | some vv =>
        cases ha : specEvalArg vs a with
        | none => trivial
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          have hst_am := arenaStore_eq hmem.1 t av vv
          obtain ⟨hst_sa, hpl_pres⟩ :=
            specArena_storeMem_eq_arenaMem hpl hmem.1.1 hmem.1.2.1 t av vv
          cases hs : sa.storeMem t av vv with
          | none =>
            have ham_none : sa.toArenaMem.storeMem t av vv = none := by rw [← hst_sa, hs]; rfl
            have hnotok : ¬ storeOk m t av := by rw [← hst_am.1, ham_none]; simp
            cases hli : m.loadInt av t.bytes with
            | none => trivial
            | some i => exact absurd ⟨i, hli⟩ hnotok
          | some sa' =>
            have ham_some : sa.toArenaMem.storeMem t av vv = some sa'.toArenaMem := by
              rw [← hst_sa, hs]; rfl
            obtain ⟨i, hli⟩ := hst_am.1.mp (by rw [ham_some]; rfl)
            obtain ⟨href', hsb'⟩ := hst_am.2 sa'.toArenaMem ham_some
            rw [hli] at hne ⊢
            exact hstep_mono ls vs k sa' (storeMem m t av vv)
              ⟨href', ArenaSameBases.trans hmem.2 hsb'⟩ (hpl_pres sa' hs) hne
    | @call f as bs args k _ =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some vargs => rw [ha] at hne; exact hcall_case f vargs k ls vs hne
    | @callTable tbl as bs idx args k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hi : specEvalArg vs idx with
      | none => trivial
      | some vidx =>
        cases ha : specEvalArgs vs args with
        | none => trivial
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢; rw [listGet?_eq_getElem?_local]
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => trivial
          | some f => rw [htgt] at hne; exact hcall_case f vargs k ls vs hne
    | stackalloc _ _ _ _ _ => dsimp only [specInterpFlat] at hne; exact False.elim (hne rfl)
    | jnz c t e =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases hc : specEvalArg vs c with
      | none => trivial
      | some b => rw [hc] at hne; cases b <;> exact hstep_mono ls vs _ sa m hmem hpl hne
    | @jump ts j args =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : specLookupLabel ls j with
        | none => trivial
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hdec : listTyDecEq ts' ts with
          | isFalse _ => trivial
          | isTrue hts =>
            rw [hdec] at hne; dsimp only at hne ⊢
            exact specInterpFlat_to_interpBackedge fm base stepFuel ls_tgt
              (pushTup (hts ▸ vargs) vs_tgt) b sa m hmem hpl hne
    | ret vs' =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat]
      cases ha : specEvalArgs vs vs' with
      | none => trivial
      | some _ => exact ⟨rfl, hmem, hpl⟩
    | exit _ args =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat]
      cases ha : specEvalArgs vs args with
      | none => trivial
      | some _ => exact ⟨rfl, rfl, rfl, hmem, hpl⟩
    | hlt => trivial
    | group bodies k =>
      dsimp only [interpBackedge, evalStraight, specInterpFlat] at hne ⊢
      exact hstep_mono (specGroupFrame bodies vs :: ls) vs k sa m hmem hpl hne

private theorem sizedInputs_toList_eq (ins : Array SizedBytes) :
    (ins.toList.map SizedBytes.toList).toArray = sizedInputs ins := by
  apply Array.ext'; simp [sizedInputs]

private theorem arenaReadsOuts_of_sameBases_local {arena0 arena' : ArenaMem} {m' : Mem 64}
    {numInputs : Nat} {outsSpec : Array (Nat × Nat)} {outs : NativeOutputs}
    (hsb : ArenaSameBases arena0 arena')
    (hreads : ArenaReadsOuts m' (arena'.scrBufs numInputs) outsSpec outs) :
    ArenaReadsOuts m' (arena0.scrBufs numInputs) outsSpec outs := by
  refine ⟨hreads.1, fun k hk => ?_⟩
  have hget := hreads.2 k hk; let j := outsSpec[k].1; obtain ⟨hsz, hsame⟩ := hsb
  by_cases hj : numInputs + j < arena0.regions.size
  · have hlen0 : j < (arena0.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hlen' : j < (arena'.scrBufs numInputs).length := by
      simp [ArenaMem.scrBufs, arenaMemRegionList]; omega
    have hfst : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen0, Option.getD_some]
      simp only [ArenaMem.scrBufs, arenaMemRegionList, List.getElem_map, List.getElem_drop,
        Array.getElem_toList]; rw [(hsame (numInputs + j) hj).1]
    rwa [hfst] at hget
  · have hnone0 : (arena0.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hnone' : (arena'.scrBufs numInputs)[j]? = none :=
      List.getElem?_eq_none (by simp [ArenaMem.scrBufs, arenaMemRegionList]; omega)
    have hfst : ((arena'.scrBufs numInputs).getD j (0#64, [])).1 =
        ((arena0.scrBufs numInputs).getD j (0#64, [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hnone', hnone0]
    rwa [hfst] at hget

private theorem arenaHasSizes_of_sameBases_local {arena0 arena' : ArenaMem}
    {inputs : Array ByteArray} {scratch : ScratchSpec}
    (hs0 : ArenaHasSizes arena0 inputs scratch) (hsb : ArenaSameBases arena0 arena') :
    ArenaHasSizes arena' inputs scratch := by
  obtain ⟨hsz, hsame⟩ := hsb
  refine ⟨hsz.trans hs0.size_eq,
    fun i hi => by
      have hi0 := hs0.size_eq ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
      rw [(hsame i hi0).2, hs0.in_size i hi],
    fun j hj => by
      have hj0 := hs0.size_eq ▸ Nat.add_lt_add_left hj _
      rw [(hsame (inputs.size + j) hj0).2, hs0.scr_size j hj]⟩

private theorem outsWellFormed_of_wf_local {abi : NativeAbi} {n : Nat}
    (h : abi.wellFormed n = true) : abi.outsWellFormed = true := by
  unfold NativeAbi.wellFormed at h; simp only [Bool.and_eq_true] at h; exact h.2.2

private theorem arenaFitsWithRodata_nil (ins : NativeInputs) (scratch : ScratchSpec) :
    arenaFitsWithRodata ins scratch [] = arenaFitsList ins scratch := rfl

private theorem plainArenaInitSetup (ins : Array SizedBytes) (scratch : ScratchSpec)
    (hfit : arenaFitsList (sizedInputs ins) scratch = true) (args : List NativeArg) :
    let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) scratch.toList []
    let am0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) scratch
    sa0.IsPlain ∧ sa0.toArenaMem = am0 ∧ ArenaRefines sa0.toArenaMem am0.toMem ∧
    ArenaHasSizes am0 (inputsToByteArrays (sizedInputs ins)) scratch ∧
    (ins.toList.map SizedBytes.toList).length = (sizedInputs ins).size ∧
    sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length args =
      nativeArgs (am0.inBufs (sizedInputs ins).size) (am0.scrBufs (sizedInputs ins).size) args := by
  intro sa0 am0
  have hfit' : arenaFits (inputsToByteArrays (sizedInputs ins)) scratch = true := by
    rw [arenaFits_inputsToByteArrays]; exact hfit
  have htoam : sa0.toArenaMem = am0 := by
    rw [show sa0 = SpecArena.init (sizedInputs ins).toList scratch.toList [] by
      simp [sa0, sizedInputs]]
    exact specArenaInit_toArenaMem (sizedInputs ins) scratch
  have hs0 := arenaInit_hasSizes (inputsToByteArrays (sizedInputs ins)) scratch
  have hlen : (ins.toList.map SizedBytes.toList).length = (sizedInputs ins).size := by
    simp [sizedInputs]
  refine ⟨⟨rfl, rfl⟩, htoam, htoam.symm ▸ arenaInit_refines _ _ hfit', hs0, hlen, ?_⟩
  rw [specArena_evalNativeArgs_eq, hlen, htoam]
  have heq := evalNativeArgsArena_eq am0 (inputsToByteArrays (sizedInputs ins)).size
    (by rw [hs0.size_eq]; exact Nat.le_add_right _ _) args
  rwa [inputsToByteArrays_size] at heq

/-- Call-level forward simulation on `noStackAlloc` plain modules. -/
public theorem interpFlatCall_exists_of_interpBackedgeCall {fm : FlatModule}
    (hnoM : FlatModuleNoStackAlloc fm) {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs}
    (h : interpBackedgeCall ⟨fm.fns.toList, []⟩ fn abi ins fuel = .ok obs) :
    ∃ stepFuel, interpFlatCall fm fn abi (sizedInputs ins) stepFuel = .ok obs := by
  unfold interpBackedgeCall at h; dsimp only at h
  rw [sizedInputs_toList_eq, arenaFitsWithRodata_nil] at h
  by_cases hguard : (abi.wellFormed (sizedInputs ins).size &&
      arenaFitsList (sizedInputs ins) abi.scratch) = true
  · have hguard' : abi.wellFormed (sizedInputs ins).size = true ∧
        arenaFitsList (sizedInputs ins) abi.scratch = true := by
      simpa only [Bool.and_eq_true] using hguard
    rw [ite_true_of hguard, lookupFnList_eq_lookupFnLinear] at h
    cases hlook : lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | none => rw [hlook] at h; cases h
    | some body =>
      rw [hlook] at h; dsimp only at h
      let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) abi.scratch.toList []
      obtain ⟨hpl0, htoam, href0, _, hlen_eq, hargs⟩ :=
        plainArenaInitSetup ins abi.scratch hguard'.2 abi.args.toList
      cases hrun : interpBackedge fm.fns.toList fuel none []
          (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
            [])
          body sa0 with
      | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hrun] at h; cases h
      | ok rets sa' =>
        rw [hrun] at h; dsimp only at h
        cases hro : sa'.readOuts (ins.toList.map SizedBytes.toList).length abi.outs with
        | none => rw [hro] at h; cases h
        | some outs =>
          rw [hro] at h; cases h
          obtain ⟨sf, _, href⟩ := interpBackedge_to_specInterpFlat fm hnoM sa0.toArenaMem fuel []
            (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
              [])
            body sa0 (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem
            (fun _ hx => nomatch hx) (lookupFnLinear_noStackAlloc hnoM hlook)
            ⟨href0, ArenaSameBases.refl _⟩ hpl0 (by rw [hrun]; intro h'; cases h')
          rw [hrun] at href
          cases hsp : specInterpFlat fm sf []
              (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length
                abi.args.toList) [])
              body (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem with
          | outOfFuel | ub | exit _ _ _ => rw [hsp] at href; exact False.elim href
          | ok rets_s m' =>
            rw [hsp] at href; rcases href with ⟨rfl, ⟨href', hsb'⟩, _⟩
            rw [specArena_readOuts_eq, hlen_eq] at hro
            have hreads0 := arenaReadsOuts_of_sameBases_local (htoam ▸ hsb')
              (arenaReadOuts_eq href' (sizedInputs ins).size abi.outs hro)
            refine ⟨sf, ?_⟩
            unfold interpFlatCall; rw [ite_true_of hguard, hlook]; dsimp only
            rw [← hargs, hsp]; dsimp only; rw [readOutsMem_of_arenaReadsOuts hreads0]
  · rw [ite_false_of hguard] at h; cases h

/-- Call-level backward simulation: `interpFlatCall = .ok obs` at `fuel` implies
`interpBackedgeCall = .ok obs` at the EXACT SAME `fuel` (unconditional!). -/
public theorem interpBackedgeCall_of_interpFlatCall {fm : FlatModule} {fn : Sym}
    {abi : NativeAbi} {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : interpFlatCall fm fn abi (sizedInputs ins) fuel = .ok obs) :
    interpBackedgeCall ⟨fm.fns.toList, []⟩ fn abi ins fuel = .ok obs := by
  unfold interpFlatCall at h; unfold interpBackedgeCall; dsimp only at h ⊢
  rw [sizedInputs_toList_eq, arenaFitsWithRodata_nil]
  by_cases hguard : (abi.wellFormed (sizedInputs ins).size &&
      arenaFitsList (sizedInputs ins) abi.scratch) = true
  · rw [ite_true_of hguard] at h
    rw [ite_true_of hguard, lookupFnList_eq_lookupFnLinear]
    cases hlook : lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | none => rw [hlook] at h; cases h
    | some body =>
      rw [hlook] at h; dsimp only at h ⊢
      have hguard' : abi.wellFormed (sizedInputs ins).size = true ∧
          arenaFitsList (sizedInputs ins) abi.scratch = true := by
        simpa only [Bool.and_eq_true] using hguard
      let sa0 := SpecArena.init (ins.toList.map SizedBytes.toList) abi.scratch.toList []
      obtain ⟨hpl0, htoam, href0, hs0, hlen_eq, hargs⟩ :=
        plainArenaInitSetup ins abi.scratch hguard'.2 abi.args.toList
      cases hsp : specInterpFlat fm fuel []
          (pushTup (nativeArgs
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).inBufs
              (sizedInputs ins).size)
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).scrBufs
              (sizedInputs ins).size)
            abi.args.toList) [])
          body (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem with
      | outOfFuel | ub | exit _ _ _ => rw [hsp] at h; cases h
      | ok rets m' =>
        rw [hsp] at h; dsimp only at h
        cases hro : readOutsMem m'
            ((ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).scrBufs
              (sizedInputs ins).size) abi.outs with
        | none => rw [hro] at h; cases h
        | some outs =>
          rw [hro] at h; cases h; rw [← hargs] at hsp
          have hsim := specInterpFlat_to_interpBackedge fm sa0.toArenaMem fuel []
            (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length abi.args.toList)
              [])
            body sa0 (ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch).toMem
            ⟨href0, ArenaSameBases.refl _⟩ hpl0 (by rw [hsp]; intro h'; cases h')
          rw [hsp] at hsim
          cases hbe : interpBackedge fm.fns.toList fuel none []
              (pushTup (sa0.evalNativeArgs (ins.toList.map SizedBytes.toList).length
                abi.args.toList) [])
              body sa0 with
          | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hbe] at hsim; exact False.elim hsim
          | ok rets' sa' =>
            rw [hbe] at hsim; rcases hsim with ⟨rfl, ⟨href', hsb'⟩, _⟩; dsimp only
            rw [specArena_readOuts_eq, hlen_eq]
            rcases arenaReadOuts_some_of_wf sa'.toArenaMem (inputsToByteArrays (sizedInputs ins))
              abi (arenaHasSizes_of_sameBases_local hs0 (htoam ▸ hsb'))
              (outsWellFormed_of_wf_local hguard'.1) with ⟨outs', houts'⟩
            rw [inputsToByteArrays_size] at houts'; rw [houts']
            have hreads0 := arenaReadsOuts_of_sameBases_local (htoam ▸ hsb')
              (arenaReadOuts_eq href' (sizedInputs ins).size abi.outs houts')
            rw [ArenaReadsOuts.unique hreads0 (readOutsMem_spec hro)]
  · rw [ite_false_of hguard] at h; cases h

/-- Forward equivalence on a decoded `noStackAlloc` `FlatModule`: `interpFlatBytesBackedge = .ok`
implies `∃ stepFuel, interpFlatNatResult prog.n ... stepFuel = .ok obs`. -/
public theorem interpFlatNatResult_exists_of_interpFlatBytesBackedge
    {prog : SizedBytes} {fm : FlatModule} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some fm) (hnoM : FlatModuleNoStackAlloc fm)
    {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : interpFlatBytesBackedge prog fn abi ins fuel = .ok obs) :
    ∃ stepFuel, interpFlatNatResult prog.n fn abi (sizedInputs ins) stepFuel = .ok obs := by
  unfold interpFlatBytesBackedge at h; rw [decodeFlatBytes_of_decodeFlatModule hval hdec] at h
  obtain ⟨sf, hsf⟩ := interpFlatCall_exists_of_interpBackedgeCall hnoM h
  refine ⟨sf, ?_⟩
  unfold interpFlatNatResult; rw [hdec]; dsimp only; rw [interpFlatCallBA_eq_interpFlatCall, hsf]

/-- Backward equivalence (unconditional!): `interpFlatNatResult prog.n ... fuel = .ok obs` implies
`interpFlatBytesBackedge prog ... fuel = .ok obs` at the EXACT SAME `fuel`. -/
public theorem interpFlatBytesBackedge_of_interpFlatNatResult
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs} (hval : prog.Valid)
    (h : interpFlatNatResult prog.n fn abi (sizedInputs ins) fuel = .ok obs) :
    interpFlatBytesBackedge prog fn abi ins fuel = .ok obs := by
  unfold interpFlatNatResult at h; unfold interpFlatBytesBackedge
  cases hdec : decodeFlatModule prog.n with
  | none => rw [hdec] at h; cases h
  | some fm =>
    rw [hdec] at h; dsimp only at h
    rw [decodeFlatBytes_of_decodeFlatModule hval hdec]
    rw [interpFlatCallBA_eq_interpFlatCall] at h; exact interpBackedgeCall_of_interpFlatCall h

/-- Exact bidirectional equivalence between backedge/call-fuelled `interpFlatBytesBackedge` and
step-fuelled `Native.InterpCodec.interpFlatNatResult`. -/
public theorem interpFlatBytesBackedge_iff_interpFlatNatResult
    {prog : SizedBytes} {fm : FlatModule} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some fm) (hnoM : FlatModuleNoStackAlloc fm)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (obs : NativeObs) :
    (∃ fuel, interpFlatBytesBackedge prog fn abi ins fuel = .ok obs) ↔
      (∃ stepFuel, interpFlatNatResult prog.n fn abi (sizedInputs ins) stepFuel = .ok obs) :=
  ⟨fun ⟨_, h⟩ => interpFlatNatResult_exists_of_interpFlatBytesBackedge hval hdec hnoM h,
   fun ⟨f, h⟩ => ⟨f, interpFlatBytesBackedge_of_interpFlatNatResult hval h⟩⟩

/-! ## 4. Zero-Reproof Bridge to `InterpRealization`, `QbeCallSpec`, & `wp_terminates` -/

/-- Package an `InterpRealization`'s `flatNat` as a canonical `SizedBytes`. -/
@[expose] public def sizedBytesOfInterpRealization {U : QbeUnit} (ir : InterpRealization U)
    (len : Nat) : SizedBytes := ⟨len, ir.flatNat⟩

public theorem sizedBytesOfInterpRealization_valid {U : QbeUnit} (ir : InterpRealization U)
    {len : Nat} (hshift : ir.flatNat >>> (8 * len) = 1) :
    (sizedBytesOfInterpRealization ir len).Valid := hshift

/-- **Zero-Reproof Mode V Soundness (`returns_of_runVerifiedFlatNat`):**
Any `.ok obs` evaluation of `runVerifiedFlatNat` on an `InterpRealization` lifts directly to
`P.Returns (sizedInputs ins) obs` with ZERO re-proofs for all existing `QbeUnit` checkers! -/
public theorem returns_of_runVerifiedFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : FlatCallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedFlatNat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  obtain ⟨fm, hdec, href⟩ := ir.refines
  obtain ⟨sf, hsf⟩ := interpFlatNatResult_exists_of_interpFlatBytesBackedge hval (hnat ▸ hdec)
    (flatModuleNoStackAlloc_of_refines href) hrun
  rw [hnat] at hsf; exact ir.returns hdom hsf

/-- Direct postcondition extraction from `runVerifiedFlatNat` via `InterpRealization`. -/
public theorem post_of_runVerifiedFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : FlatCallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedFlatNat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runVerifiedFlatNat ir hval hnat hdom hSafe hrun)

/-- Zero-reproof Mode S soundness: any `.ok obs` from `runSafeFlatNat` lifts to `P.Returns`. -/
public theorem returns_of_runSafeFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeFlatNat prog P.fn P.abi ins fuel = .ok obs) :
    P.Returns (sizedInputs ins) obs :=
  returns_of_runVerifiedFlatNat ir hval hnat hdom (flatCallSafe_of_runSafeFlatNat_ok hrun)
    (runSafeFlatNat_ok_implies_backedge hrun)

/-- Zero-reproof Mode S postcondition extraction via `InterpRealization`. -/
public theorem post_of_runSafeFlatNat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog : SizedBytes} (hval : prog.Valid)
    (hnat : prog.n = ir.flatNat) {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeFlatNat prog P.fn P.abi ins fuel = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runSafeFlatNat ir hval hnat hdom hrun)

/-- **Automatic Mode V UB-Freedom Discharge (`flatCallSafe_of_interpRealization`):**
Every verified `NativeProc` with `[ModuleNoStackAlloc P.unit.mod]` and `InterpRealization P.unit`
automatically discharges `FlatCallSafe` on every admitted input. -/
public theorem flatCallSafe_of_interpRealization {P : NativeProc}
    [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog : SizedBytes} (hval : prog.Valid) (hnat : prog.n = ir.flatNat)
    {ins : Array SizedBytes} (hdom : P.dom (sizedInputs ins) = true)
    (hfit : arenaFitsList (sizedInputs ins) P.abi.scratch = true) :
    FlatCallSafe prog P.fn P.abi ins := by
  obtain ⟨fm, hdec, href⟩ := ir.refines
  have hfm_eq : fm = FlatModule.ofModule P.unit.mod := by
    cases fm with
    | mk fns idx eq =>
      have hfns : fns = (FlatModule.ofModule P.unit.mod).fns := Array.ext' href
      subst hfns; subst eq; rfl
  subst hfm_eq
  obtain ⟨fuel, obs, hcall, _, _⟩ := interpFlatCallBA_exists_of_dom ir.noExterns hdom hfit
  exact ⟨fuel, obs, interpFlatBytesBackedge_of_interpFlatNatResult hval
    (by unfold interpFlatNatResult; rw [hnat, hdec]; exact hcall)⟩

/-- `LQB0\x01`-framed Mode V execution agrees identically with raw `interpFlatBytesBackedge`. -/
public theorem interpLqb0BytesBackedge_eq_raw {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid) (hlist : prog.toList = lqb0Magic ++ raw.toList)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (fuel : Nat) :
    interpLqb0BytesBackedge prog fn abi ins fuel = interpFlatBytesBackedge raw fn abi ins fuel := by
  unfold interpLqb0BytesBackedge interpFlatBytesBackedge
  rw [decodeLqb0FlatBytes_eq_raw hvalP hvalR hlist]

/-- `LQB0\x01`-framed Mode S execution agrees identically with raw `runSafeFlatNat`. -/
public theorem runSafeLqb0Nat_eq_raw {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid) (hlist : prog.toList = lqb0Magic ++ raw.toList)
    (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes) (fuel : Nat) :
    runSafeLqb0Nat prog fn abi ins fuel = runSafeFlatNat raw fn abi ins fuel := by
  unfold runSafeLqb0Nat runSafeFlatNat interpLqb0BytesSfiBackedge interpFlatBytesSfiBackedge
  rw [decodeLqb0FlatBytes_eq_raw hvalP hvalR hlist]

/-- Zero-reproof `LQB0\x01` Mode V soundness: any `.ok obs` lifts to `P.Returns`. -/
public theorem returns_of_runVerifiedLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : Lqb0CallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedLqb0Nat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  have hraw : interpFlatBytesBackedge raw P.fn P.abi ins fuel = .ok obs := by
    rwa [← interpLqb0BytesBackedge_eq_raw hvalP hvalR hlist]
  exact returns_of_runVerifiedFlatNat ir hvalR hnat hdom ⟨fuel, obs, hraw⟩ hraw

/-- Zero-reproof `LQB0\x01` Mode V postcondition extraction via `InterpRealization`. -/
public theorem post_of_runVerifiedLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true) (hSafe : Lqb0CallSafe prog P.fn P.abi ins)
    (hrun : runVerifiedLqb0Nat prog P.fn P.abi ins fuel hSafe = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns
    (returns_of_runVerifiedLqb0Nat ir hvalP hvalR hlist hnat hdom hSafe hrun)

/-- Zero-reproof `LQB0\x01` Mode S soundness: any `.ok obs` lifts to `P.Returns`. -/
public theorem returns_of_runSafeLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeLqb0Nat prog P.fn P.abi ins fuel = .ok obs) :
    P.Returns (sizedInputs ins) obs := by
  rw [runSafeLqb0Nat_eq_raw hvalP hvalR hlist] at hrun
  exact returns_of_runSafeFlatNat ir hvalR hnat hdom hrun

/-- Zero-reproof `LQB0\x01` Mode S postcondition extraction via `InterpRealization`. -/
public theorem post_of_runSafeLqb0Nat {P : NativeProc} [ModuleNoStackAlloc P.unit.mod]
    (ir : InterpRealization P.unit) {prog raw : SizedBytes}
    (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (hdom : P.dom (sizedInputs ins) = true)
    (hrun : runSafeLqb0Nat prog P.fn P.abi ins fuel = .ok obs) :
    P.post (sizedInputs ins) obs :=
  NativeProc.post_of_returns (returns_of_runSafeLqb0Nat ir hvalP hvalR hlist hnat hdom hrun)

/-- Automatic `LQB0\x01` Mode V UB-freedom discharge (`Lqb0CallSafe`) from `InterpRealization`. -/
public theorem lqb0CallSafe_of_interpRealization {P : NativeProc}
    [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog raw : SizedBytes} (hvalP : prog.Valid) (hvalR : raw.Valid)
    (hlist : prog.toList = lqb0Magic ++ raw.toList) (hnat : raw.n = ir.flatNat)
    {ins : Array SizedBytes} (hdom : P.dom (sizedInputs ins) = true)
    (hfit : arenaFitsList (sizedInputs ins) P.abi.scratch = true) :
    Lqb0CallSafe prog P.fn P.abi ins := by
  obtain ⟨k, obs, hk⟩ := flatCallSafe_of_interpRealization ir hvalR hnat hdom hfit
  exact ⟨k, obs, by rwa [interpLqb0BytesBackedge_eq_raw hvalP hvalR hlist]⟩

private theorem lookupFnLinear_ofModule_eq_lookupFn {M : Module} (hnd : M.namesNodup)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinear (FlatModule.ofModule M) f as bs = (lookupFn M f as bs).map reifyFunc := by
  unfold lookupFn
  cases hfind : M.fns.find?
      (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
  | none =>
    rw [← lookupFnList_eq_lookupFnLinear]; simp only [FlatModule.ofModule, List.toList_toArray]
    have hnone : ∀ (fns : List Fn),
        (fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs)) = none →
        lookupFnList (fns.map FlatFn.ofFn) f as bs = none := by
      intro fns hf
      induction fns with
      | nil => rfl
      | cons fn rest ih =>
        dsimp only [List.map, lookupFnList, FlatFn.ofFn]; rw [List.find?_cons] at hf
        by_cases hnm : (fn.name == f) = true
        · rw [ite_true_of hnm]
          by_cases hsig : (Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true
          · rw [show (fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = true by
              simp [hnm, hsig]] at hf; cases hf
          · rw [ite_false_of hsig]
        · rw [ite_false_of hnm]
          rw [show (fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = false by
            simp [Bool.eq_false_iff.mpr hnm]] at hf; exact ih hf
    exact hnone M.fns hfind
  | some fn =>
    have hpred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨hnm, has_b⟩, hrs_b⟩
    have has := Ty.listBeq_iff_eq.mp has_b; have hrs := Ty.listBeq_iff_eq.mp hrs_b
    subst hnm has hrs
    rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hnd (List.mem_of_find?_eq_some hfind)]
    dsimp only
    cases listTyDecEq fn.as fn.as with
    | isFalse hne => exact absurd rfl hne
    | isTrue _ =>
      cases listTyDecEq fn.rs fn.rs with | isFalse hne => exact absurd rfl hne | isTrue _ => rfl

private theorem specPushTBlocks_eq_pushTBlocks {rs : List Ty} :
    ∀ {sig : List (List Ty)} (b : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      specPushTBlocks b acc = pushTBlocks b acc
  | [], .nil, _ => rfl
  | _ :: _, .cons _ bs, _ => specPushTBlocks_eq_pushTBlocks bs _

private theorem specInterpFlat_eq_interpFlat {M : Module} (hnd : M.namesNodup) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m : Mem 64),
      specInterpFlat (FlatModule.ofModule M) fuel ls vs tf m = interpFlat M fuel ls vs tf m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, rs, ls, vs, tf, m => by
    have hevalArg : ∀ {t} (a : Arg K t), specEvalArg vs a = evalArg vs a := fun _ => rfl
    have hevalArgs : ∀ {ts} (args : Tup (Arg K) ts), specEvalArgs vs args = evalArgs vs args := by
      intro ts args
      induction ts with
      | nil => cases args; rfl
      | cons _ _ ih => rcases args with ⟨a, as⟩; simp [specEvalArgs, evalArgs, hevalArg, ih]
    have hevalOp : ∀ {rs'} (op : Op K rs'), specEvalOp vs op = evalOp vs op := by
      intro rs' op; unfold specEvalOp evalOp; rw [hevalArgs]
    have hlookLbl : ∀ (j : Nat), specLookupLabel ls j = lookupLabel ls j := by
      intro j
      induction ls generalizing j with
      | nil => rfl
      | cons fr rest ih =>
        dsimp only [specLookupLabel, lookupLabel]
        by_cases hj : j < fr.entries.length
        · rw [ite_true_of hj, ite_true_of hj]; rfl
        · rw [ite_false_of hj, ite_false_of hj, ih]
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalOp]
      cases evalOp vs op with
      | none => rfl | some r => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup r vs) k m
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => rfl
    | load t a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg]
      cases evalArg vs a with
      | none => rfl
      | some av =>
        dsimp only; cases loadVal m t av with
        | none => rfl | some v => exact specInterpFlat_eq_interpFlat hnd fuel ls (⟨t, v⟩ :: vs) k m
    | @store t v a k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg, hevalArg]
      cases evalArg vs v with
      | none => rfl
      | some vv =>
        cases evalArg vs a with
        | none => rfl
        | some av =>
          dsimp only; cases m.loadInt av t.bytes with
          | none => rfl
          | some _ => exact specInterpFlat_eq_interpFlat hnd fuel ls vs k (storeMem m t av vv)
    | @call f as bs args k _ =>
      dsimp only [specInterpFlat, interpFlat]
      rw [hevalArgs, lookupFnLinear_ofModule_eq_lookupFn hnd]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; cases lookupFn M f as bs with
        | none => rfl
        | some callee =>
          dsimp only [Option.map]
          rw [specInterpFlat_eq_interpFlat hnd fuel [] (pushTup vargs []) (reifyFunc callee) m]
          cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc callee) m with
          | ok rets m' => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
          | outOfFuel | ub | exit _ _ _ => rfl
    | @callTable tbl as bs idx args k =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg, hevalArgs]
      cases evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases evalArgs vs args with
        | none => rfl
        | some vargs =>
          dsimp only; cases tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            dsimp only; rw [lookupFnLinear_ofModule_eq_lookupFn hnd]
            cases lookupFn M f as bs with
            | none => rfl
            | some callee =>
              dsimp only [Option.map]
              rw [specInterpFlat_eq_interpFlat hnd fuel [] (pushTup vargs []) (reifyFunc callee) m]
              cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc callee) m with
              | ok rets m' => exact specInterpFlat_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
              | outOfFuel | ub | exit _ _ _ => rfl
    | jnz c t e =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArg]
      cases evalArg vs c with
      | none => rfl | some b => cases b <;> exact specInterpFlat_eq_interpFlat hnd fuel ls vs _ m
    | @jump ts j args =>
      dsimp only [specInterpFlat, interpFlat]; rw [hevalArgs, hlookLbl]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only; cases lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩; dsimp only
          cases listTyDecEq ts' ts with
          | isFalse _ => rfl
          | isTrue hts =>
            exact specInterpFlat_eq_interpFlat hnd fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m
    | ret vs' | exit _ vs' => dsimp only [specInterpFlat, interpFlat]; rw [hevalArgs]; rfl
    | group bodies k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [show specGroupFrame bodies vs = GroupFrame.ofTBlocks bodies vs from by
        unfold specGroupFrame GroupFrame.ofTBlocks; rw [specPushTBlocks_eq_pushTBlocks]]
      exact specInterpFlat_eq_interpFlat hnd fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m

/-- **Direct `FlatInterpDet.wp_terminates` Discharge of Mode V UB-Freedom (`FlatCallSafe`):**
Any `ModuleOk` entry function satisfying `Func.wp` on the initial page-strided arena terminates
cleanly by `FlatInterpDet.wp_terminates` (`interpFn_terminates_of_wp`), discharging `FlatCallSafe`
directly! -/
public theorem flatCallSafe_of_wp_terminates {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {prog : SizedBytes} (hval : prog.Valid)
    (hdec : decodeFlatModule prog.n = some (FlatModule.ofModule M))
    {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    (hwf_abi : abi.wellFormed (sizedInputs ins).size = true)
    (hfit : arenaFitsList (sizedInputs ins) abi.scratch = true)
    {body : Func (nativeSig abi.args.toList) [i64]}
    (hmem : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ M.fns)
    (hwp : let arena0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch
      Func.wp (Env.ofModule M Γ) body
        (nativeArgs (arena0.inBufs (sizedInputs ins).size)
          (arena0.scrBufs (sizedInputs ins).size) abi.args.toList)
        arena0.toMem
        (fun _ m' => ∃ outs : NativeOutputs,
          ArenaReadsOuts m' (arena0.scrBufs (sizedInputs ins).size) abi.outs outs)
        (fun _ _ _ _ => False)) :
    FlatCallSafe prog fn abi ins := by
  let arena0 := ArenaMem.init (inputsToByteArrays (sizedInputs ins)) abi.scratch
  obtain ⟨fuel, rets, m', hfn_ok, ⟨outs, hreads⟩⟩ :=
    interpFn_terminates_of_wp hM hext (fn := ⟨fn, nativeSig abi.args.toList, [i64], body⟩)
      hmem hwp
  have hsp : specInterpFlat (FlatModule.ofModule M) fuel []
      (pushTup (nativeArgs (arena0.inBufs (sizedInputs ins).size)
        (arena0.scrBufs (sizedInputs ins).size) abi.args.toList) [])
      (reifyFunc body) arena0.toMem = .ok rets m' := by
    rw [specInterpFlat_eq_interpFlat hM.nodup]; exact hfn_ok
  have hcall : interpFlatCall (FlatModule.ofModule M) fn abi (sizedInputs ins) fuel =
      .ok ⟨rets.1, outs⟩ := by
    unfold interpFlatCall
    rw [ite_true_of (by simp [hwf_abi, hfit] :
      (abi.wellFormed (sizedInputs ins).size && arenaFitsList (sizedInputs ins) abi.scratch) =
        true)]
    rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines M) hM.nodup hmem]
    dsimp only; rw [hsp]; dsimp only; rw [readOutsMem_of_arenaReadsOuts hreads]
  have hnat_run :
      interpFlatNatResult prog.n fn abi (sizedInputs ins) fuel = .ok ⟨rets.1, outs⟩ := by
    unfold interpFlatNatResult; rw [hdec]; dsimp only
    rw [interpFlatCallBA_eq_interpFlatCall, hcall]
  exact ⟨fuel, ⟨rets.1, outs⟩, interpFlatBytesBackedge_of_interpFlatNatResult hval hnat_run⟩

/-! ## 5. Operational `ByteSem` Step-Upper-Bound Bridge Contract (`JitStepUbRefines`) -/

/-- Execution status returned by an instrumented JIT-compiled native image (`LK-4..LK-6`). -/
public inductive JitStatus where
  | ok
  | trapped (kind : SfiTrapKind)
  | outOfFuel
  | err
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decoded observation of an instrumented JIT invocation carrying its runtime `stepUb` counter
(upper-bounding backedge jumps + function calls executed by native code). -/
public structure JitObs where
  status : JitStatus
  stepUb : Nat
  obs : NativeObs
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **Mode V Operational `ByteSem` Step-Upper-Bound Contract (`JitStepUbRefines`):**
A compiled `CodeImage` under `sem : NativeSem` (`Amd64.Native.byteSem` / `Arm64.Native.byteSem`)
refines `interpFlatBytesBackedge` when every domain-valid run decoding to `status = .ok` at step
upper-bound `stepUb` matches `interpFlatBytesBackedge` at fuel `stepUb`. -/
@[expose] public def JitStepUbRefines (sem : NativeSem) (img : CodeImage)
    (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (domOk : NativeDom) (abiStep : NativeAbi) (decodeObs : NativeObs → JitObs) : Prop :=
  img.Spec sem domOk fn abiStep fun ins rawObs =>
    let j := decodeObs rawObs
    j.status = .ok →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        interpFlatBytesBackedge prog fn abi sins j.stepUb = .ok j.obs

/-- **Mode S Operational `ByteSem` Step-Upper-Bound Contract (`JitSfiStepUbRefines`):**
SFI counterpart certifying BOTH `.ok` outcomes AND exact `.trapped kind` outcomes against
`runSafeFlatNat` at fuel `stepUb`. -/
@[expose] public def JitSfiStepUbRefines (sem : NativeSem) (img : CodeImage)
    (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (domOk : NativeDom) (abiStep : NativeAbi) (decodeObs : NativeObs → JitObs) : Prop :=
  img.Spec sem domOk fn abiStep fun ins rawObs =>
    let j := decodeObs rawObs
    (j.status = .ok →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        runSafeFlatNat prog fn abi sins j.stepUb = .ok j.obs) ∧
    (∀ kind, j.status = .trapped kind →
      ∀ (sins : Array SizedBytes), sizedInputs sins = ins →
        runSafeFlatNat prog fn abi sins j.stepUb = .trapped kind)

/-- **Layer 3 Step 3b (Mode V):** Any operational `ByteSem` return with `status = .ok` and
`stepUb ≤ fuel` implies `interpFlatBytesBackedge prog fn abi ins fuel = .ok j.obs`. -/
public theorem jit_bytesem_implies_interpSpec {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    interpFlatBytesBackedge prog fn abi ins fuel = .ok (decodeObs rawObs).obs := by
  have hat := CodeImage.post_of_returns href hdom hret hok ins rfl
  rw [interpFlatBytesBackedge_mono hle (by rw [hat]; intro h; cases h), hat]

/-- Mode V `runVerifiedFlatNat` corollary of `jit_bytesem_implies_interpSpec`. -/
public theorem jit_bytesem_implies_runVerifiedFlatNat {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel)
    (hSafe : FlatCallSafe prog fn abi ins) :
    runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok (decodeObs rawObs).obs :=
  jit_bytesem_implies_interpSpec href hdom hret hok hle

/-- **Layer 3 Step 3b (Mode S, `.ok`):** Any operational `ByteSem` return of a Mode S SFI image
with `status = .ok` and `stepUb ≤ fuel` implies `runSafeFlatNat ... = .ok j.obs`. -/
public theorem jit_bytesem_implies_runSafeFlatNat {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    runSafeFlatNat prog fn abi ins fuel = .ok (decodeObs rawObs).obs := by
  have hat := (CodeImage.post_of_returns href hdom hret).1 hok ins rfl
  exact runSafeFlatNat_mono hle (by intro h; cases h) hat

/-- **Layer 3 Step 3b (Mode S, `.trapped`):** Any operational `ByteSem` return of a Mode S SFI
image with `status = .trapped kind` and `stepUb ≤ fuel` implies
`runSafeFlatNat prog fn abi ins fuel = .trapped kind`. -/
public theorem jit_bytesem_implies_runSafeFlatNat_trapped {sem : NativeSem} {img : CodeImage}
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs} {kind : SfiTrapKind}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (htrap : (decodeObs rawObs).status = .trapped kind)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    runSafeFlatNat prog fn abi ins fuel = .trapped kind := by
  have hat := (CodeImage.post_of_returns href hdom hret).2 kind htrap ins rfl
  exact runSafeFlatNat_mono hle (by intro h; cases h) hat

/-- Composing `JitStepUbRefines` with `InterpRealization` lifts an operational `ByteSem` return
directly into `P.Returns` and `P.post`. -/
public theorem jit_bytesem_implies_returns {sem : NativeSem} {img : CodeImage}
    {P : NativeProc} [ModuleNoStackAlloc P.unit.mod] (ir : InterpRealization P.unit)
    {prog : SizedBytes} (hval : prog.Valid) (hnat : prog.n = ir.flatNat)
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog P.fn P.abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdomJit : domOk (sizedInputs ins) = true)
    (hdomP : P.dom (sizedInputs ins) = true)
    (hret : img.Returns sem P.fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    P.Returns (sizedInputs ins) (decodeObs rawObs).obs ∧
    P.post (sizedInputs ins) (decodeObs rawObs).obs := by
  have hev := jit_bytesem_implies_interpSpec href hdomJit hret hok hle
  have hSafe : FlatCallSafe prog P.fn P.abi ins := ⟨fuel, (decodeObs rawObs).obs, hev⟩
  have hP := returns_of_runVerifiedFlatNat ir hval hnat hdomP hSafe hev
  exact ⟨hP, NativeProc.post_of_returns hP⟩

end LeanQbe.T.Interp
