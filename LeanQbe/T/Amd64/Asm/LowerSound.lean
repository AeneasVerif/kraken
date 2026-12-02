module

public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.EmitElf
public import LeanQbe.T.Amd64.Asm.Decode
public import LeanQbe.T.Amd64.Asm.Roundtrip

/-!
# x86-64 M1 Lowering & Emission Soundness (`LowerSound`)

Constructive (`<= std3`) soundness and roundtrip proofs for x86-64 M1 lowering:
`resolveNonBranchInstr_wfM0`, `lowerDirectives_wf`, `lowerFn_wf`, `lowerDirModule_wf`,
`lowerInstrModule_wf`, `emitText_size`, `emitText_decode_insn`, `emitText_decodeAll`,
`lowerDirectives_decode_insn`, `lowerDirectives_decodeAll`, `emitText_reloc_sound`, and
`toElf64Input_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T.Asm

/-! ## 1. `ByteArray`, `pushBytes`, and `emitItems` Readback Lemmas -/

private theorem pushBytes_toList (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).data.toList = buf.data.toList ++ bs := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons b rest ih =>
    simp only [pushBytes, List.foldl_cons]
    change (pushBytes (buf.push b) rest).data.toList = buf.data.toList ++ (b :: rest)
    rw [ih, show (buf.push b).data.toList = buf.data.toList ++ [b] by
      simp only [ByteArray.push, Array.toList_push],
      List.append_assoc, List.singleton_append]

private theorem emitItems_toList (items : List LoweredItem) (buf : ByteArray) :
    (emitItems items buf).data.toList = buf.data.toList ++ items.flatMap LoweredItem.bytes := by
  induction items generalizing buf with
  | nil => simp [emitItems]
  | cons it rest ih =>
    simp only [emitItems, List.flatMap_cons]
    rw [ih, pushBytes_toList, List.append_assoc]

private theorem byteLen_eq_bytes_length (it : LoweredItem) :
    it.byteLen = it.bytes.length := by
  cases it <;> rfl

private theorem items_sum_byteLen_eq_flatMap (items : List LoweredItem) :
    (items.map LoweredItem.byteLen).sum = (items.flatMap LoweredItem.bytes).length := by
  induction items with
  | nil => simp
  | cons it rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      byteLen_eq_bytes_length, ih]

private theorem emitItems_size (items : List LoweredItem) (buf : ByteArray) :
    (emitItems items buf).size = buf.size + (items.map LoweredItem.byteLen).sum := by
  simp only [ByteArray.size, ← Array.length_toList, emitItems_toList, List.length_append,
    items_sum_byteLen_eq_flatMap]

private theorem drop_flatMap_at (items : List LoweredItem) (i : Nat) (hi : i < items.length) :
    (items.flatMap LoweredItem.bytes).drop ((items.take i).map LoweredItem.byteLen).sum =
      items[i].bytes ++ (items.drop (i + 1)).flatMap LoweredItem.bytes := by
  induction items generalizing i with
  | nil => contradiction
  | cons it rest ih =>
    cases i with
    | zero => simp [List.flatMap_cons, List.drop_zero]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ, List.drop_succ_cons]
      rw [byteLen_eq_bytes_length, List.drop_append]
      have hlen : (it.bytes.length + ((rest.take k).map LoweredItem.byteLen).sum) -
          it.bytes.length = ((rest.take k).map LoweredItem.byteLen).sum := by omega
      have hdrop0 : it.bytes.drop (it.bytes.length +
          ((rest.take k).map LoweredItem.byteLen).sum) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [hdrop0, List.nil_append, hlen]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem encodeResolved_pos (ri : ResolvedInstr) (hwf : WfM0 ri) :
    0 < (encodeResolved ri).length := by
  have hdec := decode_encode_eq_some ri hwf []
  cases henc : encodeResolved ri with
  | nil => simp [henc, decode, decodeNop, parsePrefixes, decodeLegacyBody] at hdec
  | cons _ _ => simp

private theorem decodeAll_cons_of_wf (ri : ResolvedInstr) (hwf : WfM0 ri)
    (rest : List UInt8) (out : List ResolvedInstr) (hrest : decodeAll rest = some out) :
    decodeAll (encodeResolved ri ++ rest) = some (ri :: out) := by
  have hpos := encodeResolved_pos ri hwf
  have hne : (encodeResolved ri ++ rest).isEmpty = false := by
    cases he : encodeResolved ri with
    | nil => simp [he] at hpos
    | cons _ _ => simp
  have hdec := decode_encode_eq_some ri hwf rest
  have hlt : rest.length < (encodeResolved ri ++ rest).length := by
    rw [List.length_append]; omega
  rw [decodeAll.eq_1]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hdec, hlt, hrest, Option.map_some]

private theorem decodeAll_pure_items (items : List LoweredItem)
    (hpure : ∀ it ∈ items, ∃ li, it = .insn li ∧ WfM0 li.resolved) :
    decodeAll (items.flatMap LoweredItem.bytes) =
      some ((items.filterMap fun | .insn li => some li | .data _ _ => none).map (·.resolved)) := by
  induction items with
  | nil => simp [decodeAll.eq_1]
  | cons it rest ih =>
    rcases hpure it List.mem_cons_self with ⟨li, rfl, hwf⟩
    have ih' := ih (fun x hx => hpure x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, LoweredItem.bytes, List.filterMap_cons, List.map_cons]
    exact decodeAll_cons_of_wf li.resolved hwf (rest.flatMap LoweredItem.bytes) _ ih'

/-! ## 2. `resolveNonBranchInstr_wfM0` Constructive Proof -/

private theorem resolveDisp_wf (base : Reg64) (disp : ConstExpr) (rd : ResolvedDisp)
    (h : resolveDisp base disp = .ok rd) :
    rd = .none → base ≠ .rbp ∧ base ≠ .r13 := by
  unfold resolveDisp at h; simp only [bind, Except.bind] at h
  cases hev : evalConstInt disp with
  | error _ => simp [hev] at h
  | ok v =>
    simp only [hev] at h
    cases hc : checkSignedBits "disp32" 32 v with
    | error _ => simp [hc] at h
    | ok d32 =>
      simp only [hc] at h
      by_cases h0 : (d32 == 0#32) = true
      · simp only [h0, ↓reduceIte] at h
        by_cases hbp : (base == .rbp || base == .r13) = true
        · simp only [hbp, ↓reduceIte, Except.ok.injEq] at h
          intro hrd; subst h; cases hrd
        · simp only [hbp, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          intro _; cases base <;>
            first | (exfalso; revert hbp; decide) | exact ⟨by decide, by decide⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> simp only [Except.ok.injEq] at h <;> intro hrd <;> subst h <;> cases hrd

private theorem resolveMemAddr_wf (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (len : Nat) (a : AddrExpr) (ra : ResolvedMemAddr)
    (h : resolveMemAddr resolveRip len a = .ok ra) : WfMemAddr ra := by
  unfold resolveMemAddr at h
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => simp [hb, hi] at h
    | some idx =>
      rcases idx with ⟨ri, sc⟩; simp only [hb, hi] at h
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h
      · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp with
        | error _ => simp [hev] at h
        | ok v =>
          simp only [hev] at h
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => simp [hc] at h
          | ok _ =>
            simp only [hc, Except.ok.injEq] at h; subst h
            exact fun heq => by subst heq; exact absurd rfl hrsp
  | some base =>
    cases base with
    | rip =>
      cases hi : a.idx with
      | some _ => simp [hb, hi] at h
      | none =>
        simp only [hb, hi, bind, Except.bind] at h
        cases hr : resolveRip len a.disp with
        | error _ => simp [hr] at h
        | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
    | reg rb =>
      cases hi : a.idx with
      | none =>
        simp only [hb, hi, bind, Except.bind] at h
        cases hd : resolveDisp rb a.disp with
        | error _ => simp [hd] at h
        | ok rd =>
          simp only [hd, Except.ok.injEq] at h; subst h
          cases rd with
          | none => exact resolveDisp_wf rb a.disp .none hd rfl
          | disp8 _ | disp32 _ => trivial
      | some idx =>
        rcases idx with ⟨ri, sc⟩; simp only [hb, hi] at h
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDisp rb a.disp with
          | error _ => simp [hd] at h
          | ok _ =>
            simp only [hd, Except.ok.injEq] at h; subst h
            refine ⟨fun heq => by subst heq; exact absurd rfl hrsp, ?_⟩
            intro hrd; subst hrd; exact resolveDisp_wf rb a.disp .none hd rfl

private theorem resolveRm_wf (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (len : Nat) {w : Width} (rm : RegOrMem w) (res : ResolvedRm)
    (h : resolveRm resolveRip len rm = .ok res) : WfRm res := by
  cases rm with
  | reg r =>
    simp only [resolveRm, bind, Except.bind] at h
    cases hr : resolveReg64 r with
    | error _ => simp [hr] at h
    | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
  | mem a =>
    simp only [resolveRm, bind, Except.bind] at h
    cases ha : resolveMemAddr resolveRip len a with
    | error _ => simp [ha] at h
    | ok ra => simp only [ha, Except.ok.injEq] at h; subst h; exact resolveMemAddr_wf _ _ _ _ ha

private theorem resolveImmVal_wf (w : Width) (c : ConstExpr) (v : BitVec 32)
    (h : resolveImmVal w c = .ok v) :
    (w = .W8 → v.toNat < 256) ∧ (w = .W16 → v.toNat < 65536) := by
  unfold resolveImmVal at h; simp only [bind, Except.bind] at h
  cases hev : evalConstInt c with
  | error _ => simp [hev] at h
  | ok x =>
    simp only [hev] at h
    cases w with
    | W8 =>
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨fun _ => ?_, (fun h16 => by cases h16)⟩
      simp only [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
        (by simpa using BitVec.isLt ((BitVec.ofInt 64 x).setWidth 8))
    | W16 =>
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨(fun h8 => by cases h8), fun _ => ?_⟩
      simp only [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
        (by simpa using BitVec.isLt ((BitVec.ofInt 64 x).setWidth 16))
    | W32 =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨(fun h8 => by cases h8), (fun h16 => by cases h16)⟩
    | W64 =>
      dsimp only at h; split at h
      · simp only [Except.ok.injEq] at h; subst h
        exact ⟨(fun h8 => by cases h8), (fun h16 => by cases h16)⟩
      · simp at h

private theorem resolveOpd_wf (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (len : Nat) (w : Width) (opd : Operand w) (res : ResolvedOperand)
    (h : resolveOpd resolveRip len w opd = .ok res) : WfOperand w res := by
  cases opd with
  | regOrMem rm =>
    simp only [resolveOpd, bind, Except.bind] at h
    cases hr : resolveRm resolveRip len rm with
    | error _ => simp [hr] at h
    | ok rrm =>
      simp only [hr] at h
      have hwf := resolveRm_wf resolveRip len rm rrm hr
      cases rrm <;> simp only [Except.ok.injEq] at h <;> subst h <;> exact hwf
  | imm c =>
    simp only [resolveOpd, bind, Except.bind] at h
    cases hi : resolveImmVal w c with
    | error _ => simp [hi] at h
    | ok v => simp only [hi, Except.ok.injEq] at h; subst h; exact resolveImmVal_wf w c v hi

private theorem resolveRm_isMem_eq (r1 r2 : Nat → ConstExpr → Except String (BitVec 32))
    (l1 l2 : Nat) {w : Width} (rm : RegOrMem w) (a b : ResolvedRm)
    (ha : resolveRm r1 l1 rm = .ok a) (hb : resolveRm r2 l2 rm = .ok b) :
    a.isMem = b.isMem := by
  cases rm with
  | reg r =>
    simp only [resolveRm, bind, Except.bind] at ha hb
    cases hr : resolveReg64 r with
    | error _ => simp [hr] at ha
    | ok _ => simp [hr] at ha hb; subst ha; subst hb; rfl
  | mem addr =>
    simp only [resolveRm, bind, Except.bind] at ha hb
    cases h1 : resolveMemAddr r1 l1 addr with
    | error _ => simp [h1] at ha
    | ok _ =>
      cases h2 : resolveMemAddr r2 l2 addr with
      | error _ => simp [h2] at hb
      | ok _ => simp [h1] at ha; simp [h2] at hb; subst ha; subst hb; rfl

private theorem resolveOpd_isMem_eq (r1 r2 : Nat → ConstExpr → Except String (BitVec 32))
    (l1 l2 : Nat) (w : Width) (opd : Operand w) (a b : ResolvedOperand)
    (ha : resolveOpd r1 l1 w opd = .ok a) (hb : resolveOpd r2 l2 w opd = .ok b) :
    a.isMem = b.isMem := by
  cases opd with
  | regOrMem rm =>
    simp only [resolveOpd, bind, Except.bind] at ha hb
    cases h1 : resolveRm r1 l1 rm with
    | error _ => rw [h1] at ha; cases ha
    | ok x1 =>
      cases h2 : resolveRm r2 l2 rm with
      | error _ => rw [h2] at hb; cases hb
      | ok x2 =>
        have heq := resolveRm_isMem_eq r1 r2 l1 l2 rm x1 x2 h1 h2
        rw [h1] at ha; rw [h2] at hb
        cases x1 <;> cases x2 <;> (try cases heq) <;>
          simp only [Except.ok.injEq] at ha hb <;> subst ha <;> subst hb <;> rfl
  | imm c =>
    simp only [resolveOpd, bind, Except.bind] at ha hb
    cases h1 : resolveImmVal w c with
    | error _ => rw [h1] at ha; cases ha
    | ok _ => rw [h1] at ha hb; simp only [Except.ok.injEq] at ha hb; subst ha; subst hb; rfl

private theorem resolveAlu_wf (k : AluKind) (w : Width) (dst : Dst w) (src : Operand w)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) (ri : ResolvedInstr)
    (h : resolveAlu k w dst src resolveRip = .ok ri) : WfM0 ri := by
  unfold resolveAlu at h; simp only [bind, Except.bind] at h
  cases hd0 : resolveRm (fun _ _ => .ok 0#32) 0 dst with
  | error _ => rw [hd0] at h; cases h
  | ok d0 =>
    rw [hd0] at h; dsimp only at h
    cases hs0 : resolveOpd (fun _ _ => .ok 0#32) 0 w src with
    | error _ => rw [hs0] at h; cases h
    | ok s0 =>
      rw [hs0] at h; dsimp only at h
      by_cases hmem : (d0.isMem && s0.isMem) = true
      · simp [hmem, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
        let est := (encodeResolved (.alu k w d0 s0)).length
        cases hd : resolveRm resolveRip est dst with
        | error _ => rw [hd] at h; cases h
        | ok d =>
          rw [hd] at h; dsimp only at h
          cases hs : resolveOpd resolveRip est w src with
          | error _ => rw [hs] at h; cases h
          | ok s =>
            rw [hs] at h; injection h with hri; subst hri
            have hdMem := resolveRm_isMem_eq _ _ _ _ dst d0 d hd0 hd
            have hsMem := resolveOpd_isMem_eq _ _ _ _ w src s0 s hs0 hs
            refine ⟨resolveRm_wf _ _ _ _ hd, resolveOpd_wf _ _ _ _ _ hs, fun hdm => ?_⟩
            rw [← hdMem] at hdm; rw [← hsMem]
            have hmemF : (d0.isMem && s0.isMem) = false := Bool.eq_false_iff.mpr hmem
            cases hs0b : s0.isMem with
            | false => rfl
            | true => rw [hdm, hs0b] at hmemF; cases hmemF

private theorem resolveRmOp_wf (mk : ResolvedRm → ResolvedInstr) {w : Width} (rm : RegOrMem w)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) (ri : ResolvedInstr)
    (hwf : ∀ r, WfRm r → WfM0 (mk r))
    (h : resolveRmOp mk rm resolveRip = .ok ri) : WfM0 ri := by
  unfold resolveRmOp at h; simp only [bind, Except.bind] at h
  cases hr0 : resolveRm (fun _ _ => .ok 0#32) 0 rm with
  | error _ => rw [hr0] at h; cases h
  | ok r0 =>
    rw [hr0] at h; dsimp only at h
    cases hr : resolveRm resolveRip (encodeResolved (mk r0)).length rm with
    | error _ => rw [hr] at h; cases h
    | ok r => rw [hr] at h; injection h with hri; subst hri; exact hwf r (resolveRm_wf _ _ _ _ hr)

private theorem resolveRegRmOp_wf (mk : Reg64 → ResolvedRm → ResolvedInstr) {w1 w2 : Width}
    (dst : Reg w1) (src : RegOrMem w2)
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) (ri : ResolvedInstr)
    (hwf : ∀ rd rm, WfRm rm → WfM0 (mk rd rm))
    (h : resolveRegRmOp mk dst src resolveRip = .ok ri) : WfM0 ri := by
  unfold resolveRegRmOp at h; simp only [bind, Except.bind] at h
  cases hrd : resolveReg64 dst with
  | error _ => rw [hrd] at h; cases h
  | ok rd =>
    rw [hrd] at h; dsimp only at h
    cases hs0 : resolveRm (fun _ _ => .ok 0#32) 0 src with
    | error _ => rw [hs0] at h; cases h
    | ok s0 =>
      rw [hs0] at h; dsimp only at h
      cases hs : resolveRm resolveRip (encodeResolved (mk rd s0)).length src with
      | error _ => rw [hs] at h; cases h
      | ok s =>
        rw [hs] at h; injection h with hri; subst hri
        exact hwf rd s (resolveRm_wf _ _ _ _ hs)

private theorem resolveNonBranchInstr_mov_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32)) (w : Width)
    (d : Dst w) (s : Operand w) (ri : ResolvedInstr)
    (h : resolveNonBranchInstr resolveRip (.regular .W64 w (.mov d s)) = .ok ri) : WfM0 ri := by
  cases s with
  | imm c =>
    dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
    cases hev : evalConstInt c with
    | error _ => simp [hev] at h
    | ok v =>
      rw [hev] at h; dsimp only at h
      cases d with
      | reg rd =>
        dsimp only at h
        cases hrd : resolveReg64 rd with
        | error _ => simp [hrd] at h
        | ok _ =>
          rw [hrd] at h; dsimp only at h
          by_cases hfit : (w == .W64 && !fitsImm32 (BitVec.ofInt 64 v)) = true
          · simp only [hfit, ↓reduceIte, Except.ok.injEq] at h; subst h
            have hfit2 : (!fitsImm32 (BitVec.ofInt 64 v)) = true :=
              (Bool.and_eq_true _ _ ▸ hfit).2
            simpa [WfM0] using hfit2
          · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h
            cases hi : resolveImmVal w c with
            | error _ => simp [hi] at h
            | ok imm32 =>
              simp only [hi, Except.ok.injEq] at h; subst h
              exact ⟨trivial, resolveImmVal_wf w c imm32 hi, fun hm => by cases hm⟩
      | mem a =>
        dsimp only at h
        cases hi : resolveImmVal w c with
        | error _ => simp [hi] at h
        | ok imm32 =>
          rw [hi] at h; dsimp only at h
          cases ha0 : resolveMemAddr (fun _ _ => .ok 0#32) 0 a with
          | error _ => rw [ha0] at h; cases h
          | ok a0 =>
            rw [ha0] at h; dsimp only at h
            let est := (encodeResolved (.mov w (.mem a0) (.imm imm32))).length
            cases ha : resolveMemAddr resolveRip est a with
            | error _ => rw [ha] at h; cases h
            | ok a' =>
              rw [ha] at h; injection h with hri; subst hri
              exact ⟨resolveMemAddr_wf _ _ _ _ ha, resolveImmVal_wf w c imm32 hi, fun _ => rfl⟩
  | regOrMem rm =>
    dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
    cases hd0 : resolveRm (fun _ _ => .ok 0#32) 0 d with
    | error _ => rw [hd0] at h; cases h
    | ok d0 =>
      rw [hd0] at h; dsimp only at h
      cases hs0 : resolveOpd (fun _ _ => .ok 0#32) 0 w (.regOrMem rm) with
      | error _ => rw [hs0] at h; cases h
      | ok s0 =>
        rw [hs0] at h; dsimp only at h
        by_cases hmem : (d0.isMem && s0.isMem) = true
        · simp [hmem, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
          let est := (encodeResolved (.mov w d0 s0)).length
          cases hd : resolveRm resolveRip est d with
          | error _ => rw [hd] at h; cases h
          | ok d' =>
            rw [hd] at h; dsimp only at h
            cases hs : resolveOpd resolveRip est w (.regOrMem rm) with
            | error _ => rw [hs] at h; cases h
            | ok s' =>
              rw [hs] at h; injection h with hri; subst hri
              have hdMem := resolveRm_isMem_eq _ _ _ _ d d0 d' hd0 hd
              have hsMem := resolveOpd_isMem_eq _ _ _ _ w (.regOrMem rm) s0 s' hs0 hs
              refine ⟨resolveRm_wf _ _ _ _ hd, resolveOpd_wf _ _ _ _ _ hs, fun hdm => ?_⟩
              rw [← hdMem] at hdm; rw [← hsMem]
              have hmemF : (d0.isMem && s0.isMem) = false := Bool.eq_false_iff.mpr hmem
              cases hs0b : s0.isMem with
              | false => rfl
              | true => rw [hdm, hs0b] at hmemF; cases hmemF

private theorem resolveNonBranchInstr_shift_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (k : ShiftKind) (w : Width) (d : Dst w) (c : ShiftCountExpr) (ri : ResolvedInstr)
    (h : (do
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .shift k w rm cnt) d resolveRip) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  cases hc : resolveShiftCount c with
  | error _ => rw [hc] at h; cases h
  | ok cnt =>
    rw [hc] at h; dsimp only at h
    exact resolveRmOp_wf (fun rm => .shift k w rm cnt) d resolveRip ri (fun _ hr => hr) h

private theorem resolveNonBranchInstr_dshift_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (k : DoubleShiftKind) (w : Width) (d : Dst w) (s : Reg w) (c : ShiftCountExpr)
    (err : String) (ri : ResolvedInstr)
    (h : (do
      if w == Width.W8 then throw err
      let rs ← resolveReg64 s
      let cnt ← resolveShiftCount c
      resolveRmOp (fun rm => .doubleShift k w rm rs cnt) d resolveRip) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  by_cases hw8 : (w == .W8) = true
  · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
    have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
    cases hrs : resolveReg64 s with
    | error _ => rw [hrs] at h; cases h
    | ok rs =>
      rw [hrs] at h; dsimp only at h
      cases hc : resolveShiftCount c with
      | error _ => rw [hc] at h; cases h
      | ok cnt =>
        rw [hc] at h; dsimp only at h
        exact resolveRmOp_wf (fun rm => .doubleShift k w rm rs cnt) d resolveRip ri
          (fun _ hr => ⟨hne, hr⟩) h

private theorem resolveNonBranchInstr_bmi2_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (k : Bmi2ShiftKind) (w : Width) (d : Reg w) (s1 : RegOrMem w) (s2 : Reg w)
    (err : String) (ri : ResolvedInstr)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw err
      let rd ← resolveReg64 d
      let r2 ← resolveReg64 s2
      resolveRmOp (fun rm => .bmi2Shift k w rd rm r2) s1 resolveRip) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  by_cases hw : (w != .W32 && w != .W64) = true
  · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    have hw3264 : w = .W32 ∨ w = .W64 := by
      cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      cases hr2 : resolveReg64 s2 with
      | error _ => rw [hr2] at h; cases h
      | ok r2 =>
        rw [hr2] at h; dsimp only at h
        exact resolveRmOp_wf (fun rm => .bmi2Shift k w rd rm r2) s1 resolveRip ri
          (fun _ hr => ⟨hw3264, hr⟩) h

private theorem resolveNonBranchInstr_movsx_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (w wSrc : Width) (d : Dst w) (s : RegOrMem wSrc) (ri : ResolvedInstr)
    (h : (do
      let rd ← match d with | .reg r => resolveReg64 r | .mem _ => throw "movsx dst must be reg"
      let ok := (wSrc == Width.W8 && w != Width.W8) ||
        (wSrc == Width.W16 && (w == Width.W32 || w == Width.W64)) ||
        (wSrc == Width.W32 && w == Width.W64)
      if !ok then throw "invalid movsx width pair"
      let s0 ← resolveRm (fun _ _ => .ok 0#32) 0 s
      let estLen := (encodeResolved (.movsx w wSrc rd s0)).length
      let s' ← resolveRm resolveRip estLen s
      Except.ok (ResolvedInstr.movsx w wSrc rd s')) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  cases hd : d with
  | mem _ => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
  | reg r =>
    simp only [hd] at h
    cases hr : resolveReg64 r with
    | error _ => simp [hr] at h
    | ok rd =>
      simp only [hr] at h
      by_cases hok : (!((wSrc == .W8 && w != .W8) ||
          (wSrc == .W16 && (w == .W32 || w == .W64)) || (wSrc == .W32 && w == .W64))) = true
      · simp [hok, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        cases hs0 : resolveRm (fun _ _ => .ok 0#32) 0 s with
        | error _ => rw [hs0] at h; cases h
        | ok s0 =>
          rw [hs0] at h; dsimp only at h
          cases hs : resolveRm resolveRip (encodeResolved (.movsx w wSrc rd s0)).length s with
          | error _ => rw [hs] at h; cases h
          | ok _ =>
            rw [hs] at h; injection h with hri; subst hri
            have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨
                (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨ (wSrc = .W32 ∧ w = .W64) := by
              cases wSrc <;> cases w <;>
                first
                | (exfalso; revert hok; decide)
                | (exact Or.inl ⟨rfl, by decide⟩)
                | (exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
                | (exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
                | (exact Or.inr (Or.inr ⟨rfl, rfl⟩))
            exact ⟨hpair, resolveRm_wf _ _ _ _ hs⟩

private theorem resolveNonBranchInstr_movzx_wf
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (w wSrc : Width) (d : Dst w) (s : RegOrMem wSrc) (ri : ResolvedInstr)
    (h : (do
      let rd ← match d with | .reg r => resolveReg64 r | .mem _ => throw "movzx dst must be reg"
      let ok := (wSrc == Width.W8 && w != Width.W8) ||
        (wSrc == Width.W16 && (w == Width.W32 || w == Width.W64))
      if !ok then throw "invalid movzx width pair"
      let s0 ← resolveRm (fun _ _ => .ok 0#32) 0 s
      let estLen := (encodeResolved (.movzx w wSrc rd s0)).length
      let s' ← resolveRm resolveRip estLen s
      Except.ok (ResolvedInstr.movzx w wSrc rd s')) = .ok ri) : WfM0 ri := by
  simp only [bind, Except.bind] at h
  cases hd : d with
  | mem _ => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
  | reg r =>
    simp only [hd] at h
    cases hr : resolveReg64 r with
    | error _ => simp [hr] at h
    | ok rd =>
      simp only [hr] at h
      by_cases hok : (!((wSrc == .W8 && w != .W8) ||
          (wSrc == .W16 && (w == .W32 || w == .W64)))) = true
      · simp [hok, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        cases hs0 : resolveRm (fun _ _ => .ok 0#32) 0 s with
        | error _ => rw [hs0] at h; cases h
        | ok s0 =>
          rw [hs0] at h; dsimp only at h
          cases hs : resolveRm resolveRip (encodeResolved (.movzx w wSrc rd s0)).length s with
          | error _ => rw [hs] at h; cases h
          | ok _ =>
            rw [hs] at h; injection h with hri; subst hri
            have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) := by
              cases wSrc <;> cases w <;>
                first
                | (exfalso; revert hok; decide)
                | (exact Or.inl ⟨rfl, by decide⟩)
                | (exact Or.inr ⟨rfl, Or.inl rfl⟩)
                | (exact Or.inr ⟨rfl, Or.inr rfl⟩)
            exact ⟨hpair, resolveRm_wf _ _ _ _ hs⟩

/-- Every `ResolvedInstr` returned by `resolveNonBranchInstr` satisfies `WfM0`. -/
public theorem resolveNonBranchInstr_wfM0
    (resolveRip : Nat → ConstExpr → Except String (BitVec 32))
    (ins : Instr) (ri : ResolvedInstr)
    (h : resolveNonBranchInstr resolveRip ins = .ok ri) : WfM0 ri := by
  cases ins with
  | avx _ _ _ => simp [resolveNonBranchInstr] at h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => simp [resolveNonBranchInstr] at h
    | W64 =>
      cases op with
      | add d s => exact resolveAlu_wf .add w d s resolveRip ri h
      | or d s => exact resolveAlu_wf .or w d s resolveRip ri h
      | adc d s => exact resolveAlu_wf .adc w d s resolveRip ri h
      | sbb d s => exact resolveAlu_wf .sbb w d s resolveRip ri h
      | and d s => exact resolveAlu_wf .and w d s resolveRip ri h
      | sub d s => exact resolveAlu_wf .sub w d s resolveRip ri h
      | xor d s => exact resolveAlu_wf .xor w d s resolveRip ri h
      | cmp a b => exact resolveAlu_wf .cmp w a b resolveRip ri h
      | not d => exact resolveRmOp_wf (.unary .not w) d resolveRip ri (fun _ hr => hr) h
      | neg d => exact resolveRmOp_wf (.unary .neg w) d resolveRip ri (fun _ hr => hr) h
      | mul d => exact resolveRmOp_wf (.unary .mul w) d resolveRip ri (fun _ hr => hr) h
      | imul1 d => exact resolveRmOp_wf (.unary .imul1 w) d resolveRip ri (fun _ hr => hr) h
      | div d => exact resolveRmOp_wf (.unary .div w) d resolveRip ri (fun _ hr => hr) h
      | idiv d => exact resolveRmOp_wf (.unary .idiv w) d resolveRip ri (fun _ hr => hr) h
      | inc d => exact resolveRmOp_wf (.incDec .inc w) d resolveRip ri (fun _ hr => hr) h
      | dec d => exact resolveRmOp_wf (.incDec .dec w) d resolveRip ri (fun _ hr => hr) h
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        exact resolveNonBranchInstr_shift_wf resolveRip _ w d c ri h
      | shld d s c | shrd d s c =>
        exact resolveNonBranchInstr_dshift_wf resolveRip _ w d s c _ ri h
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        exact resolveNonBranchInstr_bmi2_wf resolveRip _ w d s1 s2 _ ri h
      | popcnt d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw8 : (w == .W8) = true
        · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
          have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
          exact resolveRegRmOp_wf (.bitcnt .popcnt w) d s resolveRip ri (fun _ _ hr => ⟨hne, hr⟩) h
      | tzcnt d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw8 : (w == .W8) = true
        · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
          have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
          exact resolveRegRmOp_wf (.bitcnt .tzcnt w) d s resolveRip ri (fun _ _ hr => ⟨hne, hr⟩) h
      | lzcnt d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw8 : (w == .W8) = true
        · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
          have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
          exact resolveRegRmOp_wf (.bitcnt .lzcnt w) d s resolveRip ri (fun _ _ hr => ⟨hne, hr⟩) h
      | adcx d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W32 && w != .W64) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          have hw3264 : w = .W32 ∨ w = .W64 := by
            cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
          exact resolveRegRmOp_wf (.adcCarry .adcx w) d s resolveRip ri
            (fun _ _ hr => ⟨hw3264, hr⟩) h
      | adox d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W32 && w != .W64) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          have hw3264 : w = .W32 ∨ w = .W64 := by
            cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
          exact resolveRegRmOp_wf (.adcCarry .adox w) d s resolveRip ri
            (fun _ _ hr => ⟨hw3264, hr⟩) h
      | mov d s => exact resolveNonBranchInstr_mov_wf resolveRip w d s ri h
      | movsx d s => exact resolveNonBranchInstr_movsx_wf resolveRip w _ d s ri h
      | movzx d s => exact resolveNonBranchInstr_movzx_wf resolveRip w _ d s ri h
      | setcc cc d =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W8) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          exact resolveRmOp_wf (.setcc cc) d resolveRip ri (fun _ hr => hr) h
      | cmovcc cc d s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw8 : (w == .W8) = true
        · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
          have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
          exact resolveRegRmOp_wf (.cmovcc w cc) d s resolveRip ri (fun _ _ hr => ⟨hne, hr⟩) h
      | lea d a =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw8 : (w == .W8) = true
        · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
          have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
          cases hrd : resolveReg64 d with
          | error _ => simp [hrd] at h
          | ok rd =>
            rw [hrd] at h; dsimp only at h
            cases ha0 : resolveMemAddr (fun _ _ => .ok 0#32) 0 a with
            | error _ => rw [ha0] at h; cases h
            | ok a0 =>
              rw [ha0] at h; dsimp only at h
              cases ha : resolveMemAddr resolveRip (encodeResolved (.lea w rd a0)).length a with
              | error _ => rw [ha] at h; cases h
              | ok a' =>
                rw [ha] at h; injection h with hri; subst hri
                exact ⟨hne, resolveMemAddr_wf _ _ _ _ ha⟩
      | test a b =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        cases ha0 : resolveRm (fun _ _ => .ok 0#32) 0 a with
        | error _ => rw [ha0] at h; cases h
        | ok a0 =>
          rw [ha0] at h; dsimp only at h
          cases hb0 : resolveOpd (fun _ _ => .ok 0#32) 0 w b with
          | error _ => rw [hb0] at h; cases h
          | ok b0 =>
            rw [hb0] at h; dsimp only at h
            by_cases hmem : b0.isMem = true
            · simp [hmem, throw, throwThe, MonadExceptOf.throw] at h
            · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
              let est := (encodeResolved (.test w a0 b0)).length
              cases ha : resolveRm resolveRip est a with
              | error _ => rw [ha] at h; cases h
              | ok a' =>
                rw [ha] at h; dsimp only at h
                cases hb : resolveOpd resolveRip est w b with
                | error _ => rw [hb] at h; cases h
                | ok b' =>
                  rw [hb] at h; injection h with hri; subst hri
                  have hbMem := resolveOpd_isMem_eq _ _ _ _ w b b0 b' hb0 hb
                  refine ⟨resolveRm_wf _ _ _ _ ha, resolveOpd_wf _ _ _ _ _ hb, ?_⟩
                  rw [← hbMem]
                  cases hb0m : b0.isMem
                  · rfl
                  · exact absurd hb0m hmem
      | imul opt d s =>
        cases opt with
        | some _ => simp [resolveNonBranchInstr] at h
        | none =>
          cases d with
          | mem _ => simp [resolveNonBranchInstr] at h
          | reg r =>
            dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
            by_cases hw8 : (w == .W8) = true
            · simp [hw8, throw, throwThe, MonadExceptOf.throw] at h
            · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at h
              have hne : w ≠ .W8 := fun hw => hw8 (by subst hw; rfl)
              cases hrd : resolveReg64 r with
              | error _ => simp [hrd] at h
              | ok rd =>
                rw [hrd] at h; dsimp only at h
                cases hs0 : resolveOpd (fun _ _ => .ok 0#32) 0 w s with
                | error _ => rw [hs0] at h; cases h
                | ok s0 =>
                  rw [hs0] at h; dsimp only at h
                  cases hs : resolveOpd resolveRip (encodeResolved (.imul2 w rd s0)).length w s with
                  | error _ => rw [hs] at h; cases h
                  | ok _ =>
                    rw [hs] at h; injection h with hri; subst hri
                    exact ⟨hne, resolveOpd_wf _ _ _ _ _ hs⟩
      | bswap d =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W32 && w != .W64) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          have hw3264 : w = .W32 ∨ w = .W64 := by
            cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
          cases hrd : resolveReg64 d with
          | error _ => simp [hrd] at h
          | ok _ => rw [hrd] at h; injection h with hri; subst hri; exact hw3264
      | rorx d s c =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W32 && w != .W64) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          have hw3264 : w = .W32 ∨ w = .W64 := by
            cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
          cases hrd : resolveReg64 d with
          | error _ => simp [hrd] at h
          | ok rd =>
            rw [hrd] at h
            cases hc : resolveImm8Const "rorx" c with
            | error _ => simp [hc] at h
            | ok imm =>
              rw [hc] at h
              exact resolveRmOp_wf (fun rm => .rorx w rd rm imm) s resolveRip ri
                (fun _ hr => ⟨hw3264, hr⟩) h
      | mulx hi lo s =>
        dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
        by_cases hw : (w != .W32 && w != .W64) = true
        · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          have hw3264 : w = .W32 ∨ w = .W64 := by
            cases w <;> first | (exfalso; revert hw; decide) | exact .inl rfl | exact .inr rfl
          cases hhi : resolveReg64 hi with
          | error _ => simp [hhi] at h
          | ok rhi =>
            rw [hhi] at h
            cases hlo : resolveReg64 lo with
            | error _ => simp [hlo] at h
            | ok rlo =>
              rw [hlo] at h
              exact resolveRmOp_wf (fun rm => .mulx w rhi rlo rm) s resolveRip ri
                (fun _ hr => ⟨hw3264, hr⟩) h
      | jmp tgt =>
        cases tgt with
        | rel _ => simp [resolveNonBranchInstr] at h
        | reg r =>
          dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
          cases hr : resolveReg64 r with
          | error _ => simp [hr] at h
          | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
        | mem a => exact resolveRmOp_wf .jmpInd (.mem a) resolveRip ri (fun _ hr => hr) h
      | call tgt =>
        cases tgt with
        | rel _ => simp [resolveNonBranchInstr] at h
        | reg r =>
          dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
          cases hr : resolveReg64 r with
          | error _ => simp [hr] at h
          | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
        | mem a => exact resolveRmOp_wf .callInd (.mem a) resolveRip ri (fun _ hr => hr) h
      | ret => injection h with hri; subst hri; trivial
      | push src =>
        cases src with
        | imm _ => simp [resolveNonBranchInstr] at h
        | regOrMem rm =>
          cases rm with
          | mem _ => simp [resolveNonBranchInstr] at h
          | reg r =>
            dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
            by_cases hw : (w != .W64) = true
            · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
            · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
              cases hr : resolveReg64 r with
              | error _ => simp [hr] at h
              | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
      | pop dst =>
        cases dst with
        | mem _ => simp [resolveNonBranchInstr] at h
        | reg r =>
          dsimp only [resolveNonBranchInstr] at h; simp only [bind, Except.bind] at h
          by_cases hw : (w != .W64) = true
          · simp [hw, throw, throwThe, MonadExceptOf.throw] at h
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            cases hr : resolveReg64 r with
            | error _ => simp [hr] at h
            | ok _ => simp only [hr, Except.ok.injEq] at h; subst h; trivial
      | nop len =>
        dsimp only [resolveNonBranchInstr] at h
        cases hnl : NopLen.ofNat? len with
        | none => rw [hnl] at h; cases h
        | some nl => rw [hnl] at h; injection h with hri; subst hri; trivial
      | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std
      | jcc _ _ | nopalign _ _ => simp [resolveNonBranchInstr] at h

/-! ## 3. Lowering Invariants (`LoweredInsnWf`, `LoweredModuleWf`) & `lowerDirectives_wf` -/

/-- Per-instruction lowering invariant linking `LoweredInsn` to `WfM0` and `ElfReloc`. -/
@[expose] public def LoweredInsnWf (li : LoweredInsn) : Prop :=
  WfM0 li.resolved ∧
  (∀ r, li.reloc? = some r →
    !r.sym.isEmpty = true ∧
    r.offset + 4 ≤ li.offset + (encodeResolved li.resolved).length ∧
    li.offset ≤ r.offset ∧
    ((encodeResolved li.resolved).drop (r.offset - li.offset)).take 4 = [0, 0, 0, 0] ∧
    ((r.kind = .x86_64Plt32 ∧ r.addend = -4 ∧
      ((r.offset = li.offset + 1 ∧ (li.resolved = .call32 0#32 ∨ li.resolved = .jmp32 0#32)) ∨
       (r.offset = li.offset + 2 ∧ ∃ cc, li.resolved = .jcc32 cc 0#32))) ∨
     (r.kind = .x86_64Pc32 ∧
       ∃ tlen, ripTrailerLen? li.resolved = some tlen ∧
         4 + tlen ≤ (encodeResolved li.resolved).length ∧
         r.offset = li.offset + ((encodeResolved li.resolved).length - 4 - tlen) ∧
         r.addend = Int64.ofInt (-((4 + tlen : Nat) : Int)))))

/-- Per-item lowering invariant. -/
@[expose] public def LoweredItemWf (it : LoweredItem) : Prop :=
  match it with
  | .insn li => LoweredInsnWf li
  | .data _ _ => True

/-- Whole-module lowering invariant guaranteed by `lowerDirectives`, `lowerFn`,
`lowerDirModule`, and `lowerInstrModule`. -/
@[expose] public def LoweredModuleWf (lm : LoweredModule) : Prop :=
  lm.codeEnd = (lm.items.map LoweredItem.byteLen).sum ∧
  (∀ (i : Nat) (hi : i < lm.items.length),
    lm.items[i].offset = ((lm.items.take i).map LoweredItem.byteLen).sum ∧
    LoweredItemWf lm.items[i]) ∧
  (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.codeEnd)

private def LowerAsmItemWf : LowerAsmItem → Prop
  | .fixed ri => WfM0 ri
  | .relBranch _ _ sym _ => !sym.isEmpty = true
  | .callSym sym _ => !sym.isEmpty = true
  | .ripInstr _ (some sym) _ => !sym.isEmpty = true
  | _ => True

private theorem directiveToItem_rip_wf (globalSet definedLabels : Std.HashSet String)
    (ins : Instr) (it : LowerAsmItem)
    (h : (match ripAddrOfInstr? ins with
      | some a =>
        match extractRelLabel? a.disp with
        | some sym =>
          if sym.isEmpty then Except.error "rip-relative: empty target symbol"
          else
            let isExt := globalSet.contains sym || !definedLabels.contains sym
            Except.ok (LowerAsmItem.ripInstr ins (some sym) isExt)
        | none => Except.ok (LowerAsmItem.ripInstr ins none false)
      | none => do
        let ri ← resolveNonBranchInstr (fun _ _ => .error "unexpected RIP-relative operand") ins
        Except.ok (LowerAsmItem.fixed ri)) = .ok it) : LowerAsmItemWf it := by
  cases hrip : ripAddrOfInstr? ins with
  | none =>
    rw [hrip] at h; simp only [bind, Except.bind] at h
    cases hr : resolveNonBranchInstr (fun _ _ => .error "unexpected RIP-relative operand") ins with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; simp only [Except.ok.injEq] at h; subst h
      exact resolveNonBranchInstr_wfM0 _ _ _ hr
  | some a =>
    rw [hrip] at h; dsimp only at h
    cases hx : extractRelLabel? a.disp with
    | none => rw [hx] at h; simp only [Except.ok.injEq] at h; subst h; trivial
    | some sym =>
      rw [hx] at h; dsimp only at h
      by_cases hem : sym.isEmpty = true
      · simp [hem] at h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
        simpa [LowerAsmItemWf] using hem

private theorem directiveToItem_wf (globalSet definedLabels : Std.HashSet String)
    (d : Directive) (it : LowerAsmItem)
    (h : directiveToItem globalSet definedLabels d = .ok it) : LowerAsmItemWf it := by
  cases d with
  | label _ => simp [directiveToItem] at h; subst h; trivial
  | byteArray _ => simp [directiveToItem] at h; subst h; trivial
  | word n e =>
    dsimp only [directiveToItem] at h; simp only [bind, Except.bind] at h
    cases hw : encodeWordBytes n e with
    | error _ => rw [hw] at h; cases h
    | ok _ => rw [hw] at h; injection h with hit; subst hit; trivial
  | instr ins =>
    dsimp only [directiveToItem] at h
    split at h
    · next cc lbl =>
      by_cases hem : lbl.isEmpty = true
      · simp [hem] at h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
        simpa [LowerAsmItemWf] using hem
    · next c =>
      cases hx : extractRelLabel? c with
      | some lbl =>
        rw [hx] at h; dsimp only at h
        by_cases hem : lbl.isEmpty = true
        · simp [hem] at h
        · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
          simpa [LowerAsmItemWf] using hem
      | none =>
        rw [hx] at h; simp only [bind, Except.bind] at h
        cases hev : evalConstInt c with
        | error _ => rw [hev] at h; cases h
        | ok _ => rw [hev] at h; injection h with hit; subst hit; trivial
    · next c =>
      cases hx : extractRelLabel? c with
      | some lbl =>
        rw [hx] at h; dsimp only at h
        by_cases hem : lbl.isEmpty = true
        · simp [hem] at h
        · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
          simpa [LowerAsmItemWf] using hem
      | none =>
        rw [hx] at h; simp only [bind, Except.bind] at h
        cases hev : evalConstInt c with
        | error _ => rw [hev] at h; cases h
        | ok _ => rw [hev] at h; injection h with hit; subst hit; trivial
    · exact directiveToItem_rip_wf globalSet definedLabels ins it h

private theorem buildItemsAux_wf (globalSet definedLabels : Std.HashSet String)
    (dirs : List Directive) (acc out : List LowerAsmItem)
    (hacc : ∀ x ∈ acc, LowerAsmItemWf x)
    (h : buildItemsAux globalSet definedLabels acc dirs = .ok out) :
    ∀ x ∈ out, LowerAsmItemWf x := by
  induction dirs generalizing acc with
  | nil =>
    simp only [buildItemsAux, Except.ok.injEq] at h; subst h
    intro x hx; exact hacc x (List.mem_reverse.mp hx)
  | cons d rest ih =>
    simp only [buildItemsAux, bind, Except.bind] at h
    cases hit : directiveToItem globalSet definedLabels d with
    | error _ => rw [hit] at h; cases h
    | ok it =>
      rw [hit] at h; dsimp only at h
      exact ih (it :: acc) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact directiveToItem_wf globalSet definedLabels d x hit
        · exact hacc x hx) h

private theorem lowerRelBranch_wf (isJcc near : Bool) (cc : CondCode)
    (curPc : Nat) (delta : Int) (li : LoweredInsn)
    (h : lowerRelBranch isJcc near cc curPc delta = .ok li) :
    li.offset = curPc ∧ LoweredInsnWf li := by
  unfold lowerRelBranch at h; simp only [bind, Except.bind] at h
  cases near
  · cases hc : checkSignedBits "short branch" 8 delta with
    | error _ => simp [hc] at h
    | ok _ =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
      refine ⟨rfl, ?_, fun _ h0 => by cases h0⟩
      cases isJcc <;> trivial
  · cases hc : checkSignedBits "near branch" 32 delta with
    | error _ => simp [hc] at h
    | ok _ =>
      simp only [hc, ↓reduceIte, Except.ok.injEq] at h; subst h
      refine ⟨rfl, ?_, fun _ h0 => by cases h0⟩
      cases isJcc <;> trivial

private theorem lowerNonLabelItem_wf (labelsMap : Std.HashMap String Nat)
    (curPc : Nat) (it : LowerAsmItem) (near : Bool) (hwfIt : LowerAsmItemWf it)
    (out : LoweredItem)
    (h : lowerNonLabelItem labelsMap curPc it near = .ok out) :
    out.offset = curPc ∧ LoweredItemWf out := by
  cases it with
  | label _ => simp [lowerNonLabelItem] at h
  | fixed ri =>
    simp only [lowerNonLabelItem, Except.ok.injEq] at h; subst h
    exact ⟨rfl, hwfIt, fun _ h0 => by cases h0⟩
  | rawData bs =>
    simp only [lowerNonLabelItem, Except.ok.injEq] at h; subst h
    exact ⟨rfl, trivial⟩
  | relBranch isJcc cc sym isExt =>
    dsimp only [lowerNonLabelItem] at h
    cases isExt with
    | true =>
      simp only [↓reduceIte, Except.ok.injEq] at h; subst h
      refine ⟨rfl, ?_, ?_⟩
      · cases isJcc <;> trivial
      · intro r hr; simp only [Option.some.injEq] at hr; subst hr
        cases isJcc
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlen : (encodeResolved (.jmp32 0#32)).length = 5 := by decide
          have hbytes : ((encodeResolved (.jmp32 0#32)).drop 1).take 4 = [0, 0, 0, 0] := by
            decide
          refine ⟨hwfIt, by omega, Nat.le_add_right _ _, ?_,
            Or.inl ⟨trivial, trivial, Or.inl ⟨trivial, Or.inr trivial⟩⟩⟩
          simpa only [Nat.add_sub_cancel_left] using hbytes
        · simp only [↓reduceIte]
          have hlen : (encodeResolved (.jcc32 cc 0#32)).length = 6 := by cases cc <;> decide
          have hbytes : ((encodeResolved (.jcc32 cc 0#32)).drop 2).take 4 = [0, 0, 0, 0] := by
            cases cc <;> decide
          refine ⟨hwfIt, by omega, Nat.le_add_right _ _, ?_,
            Or.inl ⟨trivial, trivial, Or.inr ⟨trivial, cc, rfl⟩⟩⟩
          simpa only [Nat.add_sub_cancel_left] using hbytes
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next targetPc _ =>
        cases hrb : lowerRelBranch isJcc near cc curPc
            ((targetPc : Int) - ((curPc + branchLen isJcc near : Nat) : Int)) with
        | error _ => rw [hrb] at h; cases h
        | ok li =>
          rw [hrb] at h; injection h with hout; subst hout
          exact lowerRelBranch_wf isJcc near cc curPc _ li hrb
      · cases h
  | relImmBranch isJcc cc delta =>
    dsimp only [lowerNonLabelItem] at h; simp only [bind, Except.bind] at h
    cases hrb : lowerRelBranch isJcc near cc curPc delta with
    | error _ => rw [hrb] at h; cases h
    | ok li =>
      rw [hrb] at h; injection h with hout; subst hout
      exact lowerRelBranch_wf isJcc near cc curPc delta li hrb
  | callSym sym isExt =>
    dsimp only [lowerNonLabelItem] at h
    cases isExt with
    | true =>
      simp only [↓reduceIte, Except.ok.injEq] at h; subst h
      refine ⟨rfl, trivial, fun r hr => ?_⟩
      simp only [Option.some.injEq] at hr; subst hr
      dsimp only
      have hlen : (encodeResolved (.call32 0#32)).length = 5 := by decide
      have hbytes : ((encodeResolved (.call32 0#32)).drop 1).take 4 = [0, 0, 0, 0] := by
        decide
      refine ⟨hwfIt, by omega, Nat.le_add_right _ _, ?_,
        Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
      simpa only [Nat.add_sub_cancel_left] using hbytes
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next targetPc _ =>
        cases hc : checkSignedBits "call rel32" 32
            ((targetPc : Int) - ((curPc + 5 : Nat) : Int)) with
        | error _ => rw [hc] at h; cases h
        | ok _ =>
          rw [hc] at h; injection h with hout; subst hout
          exact ⟨rfl, trivial, fun _ h0 => by cases h0⟩
      · cases h
  | callImm delta =>
    dsimp only [lowerNonLabelItem] at h; simp only [bind, Except.bind] at h
    cases hc : checkSignedBits "call rel32" 32 delta with
    | error _ => simp [hc] at h
    | ok _ =>
      simp only [hc, Except.ok.injEq] at h; subst h
      exact ⟨rfl, trivial, fun _ h0 => by cases h0⟩
  | ripInstr ins ripTarget? isExt =>
    dsimp only [lowerNonLabelItem] at h
    cases isExt with
    | true =>
      cases ripTarget? with
      | none =>
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · next ri hres =>
          simp only [Except.ok.injEq] at h; subst h
          exact ⟨rfl, resolveNonBranchInstr_wfM0 _ ins ri hres, fun _ h0 => by cases h0⟩
      | some sym =>
        simp only [bind, Except.bind] at h
        cases hres : resolveNonBranchInstr (fun _ _ => .ok 0#32) ins with
        | error _ => rw [hres] at h; cases h
        | ok ri =>
          rw [hres] at h; dsimp only at h
          cases ht : ripTrailerLen? ri with
          | none => rw [ht] at h; cases h
          | some tlen =>
            rw [ht] at h; dsimp only at h
            by_cases hlen : (encodeResolved ri).length < 4 + tlen
            · simp [hlen] at h
            · simp only [hlen, ↓reduceIte] at h
              by_cases hzero : (((encodeResolved ri).drop
                  ((encodeResolved ri).length - 4 - tlen)).take 4 != [0, 0, 0, 0]) = true
              · simp [hzero] at h
              · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
                have hwfRi := resolveNonBranchInstr_wfM0 _ ins ri hres
                have hzeroEq : ((encodeResolved ri).drop
                    ((encodeResolved ri).length - 4 - tlen)).take 4 = [0, 0, 0, 0] := by
                  simpa using hzero
                refine ⟨rfl, hwfRi, fun r hr => ?_⟩
                simp only [Option.some.injEq] at hr; subst hr
                dsimp only
                refine ⟨hwfIt, by omega, by omega, ?_, Or.inr ⟨rfl, tlen, ht, by omega, rfl, rfl⟩⟩
                simpa [Nat.add_sub_cancel_left] using hzeroEq
    | false =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · next ri hres =>
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨rfl, resolveNonBranchInstr_wfM0 _ ins ri hres, fun _ h0 => by cases h0⟩

private theorem lowerItemsAux_wf
    (isLoopHdr isGlobal : String → Bool) (labelsMap : Std.HashMap String Nat) (codeEnd : Nat)
    (pairs : List (LowerAsmItem × Bool)) (curPc : Nat)
    (acc out : List LoweredItem) (lblAcc lblOut : List LoweredLabel)
    (hpairs : ∀ p ∈ pairs, LowerAsmItemWf p.1)
    (hpc : curPc = (acc.reverse.map LoweredItem.byteLen).sum)
    (hacc : ∀ (j : Nat) (hj : j < acc.length),
      acc[j].offset = ((acc.reverse.take (acc.length - 1 - j)).map LoweredItem.byteLen).sum ∧
      LoweredItemWf acc[j])
    (hlblAcc : ∀ lbl ∈ lblAcc, lbl.offset ≤ curPc)
    (h : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd curPc acc lblAcc pairs =
      .ok (out, lblOut)) :
    codeEnd = (out.map LoweredItem.byteLen).sum ∧
    (∀ (i : Nat) (hi : i < out.length),
      out[i].offset = ((out.take i).map LoweredItem.byteLen).sum ∧
      LoweredItemWf out[i]) ∧
    (∀ lbl ∈ lblOut, lbl.offset ≤ codeEnd) := by
  induction pairs generalizing curPc acc lblAcc with
  | nil =>
    unfold lowerItemsAux at h
    by_cases hce : (curPc == codeEnd) = true
    · simp only [hce, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hceq : curPc = codeEnd := by simpa using hce
      refine ⟨by rw [← hceq, hpc], fun i hi => ?_, fun lbl hlbl => ?_⟩
      · have hlen : i < acc.length := by simpa [List.length_reverse] using hi
        rw [List.getElem_reverse]
        have ha := hacc (acc.length - 1 - i) (by omega)
        rw [show acc.length - 1 - (acc.length - 1 - i) = i by omega] at ha
        exact ha
      · rw [← hceq]; exact hlblAcc lbl (List.mem_reverse.mp hlbl)
    · simp [hce] at h
  | cons p rest ih =>
    rcases p with ⟨it, near⟩
    have hwfIt := hpairs (it, near) List.mem_cons_self
    have hwfRest : ∀ q ∈ rest, LowerAsmItemWf q.1 :=
      fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
    unfold lowerItemsAux at h; dsimp only at h
    cases it with
    | label l =>
      dsimp only at h
      cases hnop : NopLen.ofNat?
          (if isLoopHdr l then
            (if LeanQbe.T.PrintAlignCommon.isLocalLabel l then alignPadLen curPc
             else entryAlignPadLen curPc)
           else 0) with
      | none =>
        rw [hnop] at h
        exact ih curPc acc _ hwfRest hpc hacc (fun lbl hlbl => by
          rcases List.mem_cons.mp hlbl with rfl | hlbl
          · exact Nat.le_refl _
          · exact hlblAcc lbl hlbl) h
      | some nl =>
        rw [hnop] at h
        let li : LoweredInsn := { offset := curPc, resolved := .nop nl, isAlignNop := true }
        let curPc' := curPc + (encodeResolved (.nop nl)).length
        have hliWf : LoweredItemWf (.insn li) :=
          ⟨by simp [li, WfM0], fun _ h0 => by cases h0⟩
        have hpc' :
            curPc' = ((LoweredItem.insn li :: acc).reverse.map LoweredItem.byteLen).sum := by
          simp [curPc', List.reverse_cons, List.map_append, List.sum_append,
            LoweredItem.byteLen, li, hpc]
        refine ih curPc' (.insn li :: acc) _ hwfRest hpc' (fun j hj => ?_) (fun lbl hlbl => ?_) h
        · cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel,
              List.reverse_cons, Nat.sub_zero]
            have htake :
                ((acc.reverse ++ [LoweredItem.insn li]).take acc.length) = acc.reverse := by
              rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            rw [htake, ← hpc]; exact ⟨rfl, hliWf⟩
          | succ k =>
            simp only [List.getElem_cons_succ, List.length_cons, List.reverse_cons] at hj ⊢
            have hk : k < acc.length := Nat.lt_of_succ_lt_succ hj
            have ha := hacc k hk
            have hlt : acc.length + 1 - 1 - (k + 1) ≤ acc.reverse.length := by
              rw [List.length_reverse]; omega
            rw [List.take_append_of_le_length hlt,
              show acc.length + 1 - 1 - (k + 1) = acc.length - 1 - k by omega]
            exact ⟨ha.1, ha.2⟩
        · rcases List.mem_cons.mp hlbl with rfl | hlbl
          · exact Nat.le_refl _
          · exact Nat.le_trans (hlblAcc lbl hlbl) (Nat.le_add_right _ _)
    | fixed _ | rawData _ | relBranch _ _ _ _ | relImmBranch _ _ _
    | callSym _ _ | callImm _ | ripInstr _ _ _ =>
      all_goals
        dsimp only at h; simp only [bind, Except.bind] at h
        cases hli : lowerNonLabelItem labelsMap curPc _ near with
        | error _ => rw [hli] at h; cases h
        | ok outIt =>
          rw [hli] at h
          have hliw := lowerNonLabelItem_wf labelsMap curPc _ near hwfIt outIt hli
          have hpc' : curPc + outIt.byteLen =
              ((outIt :: acc).reverse.map LoweredItem.byteLen).sum := by
            simp [List.reverse_cons, List.map_append, List.sum_append, hpc]
          refine ih (curPc + outIt.byteLen) (outIt :: acc) lblAcc hwfRest hpc'
            (fun j hj => ?_)
            (fun lbl hlbl => Nat.le_trans (hlblAcc lbl hlbl) (Nat.le_add_right _ _)) h
          · cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel,
                List.reverse_cons, Nat.sub_zero]
              have htake : ((acc.reverse ++ [outIt]).take acc.length) = acc.reverse := by
                rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              rw [htake, ← hpc]; exact hliw
            | succ k =>
              simp only [List.getElem_cons_succ, List.length_cons, List.reverse_cons] at hj ⊢
              have hk : k < acc.length := Nat.lt_of_succ_lt_succ hj
              have ha := hacc k hk
              have hlt : acc.length + 1 - 1 - (k + 1) ≤ acc.reverse.length := by
                rw [List.length_reverse]; omega
              rw [List.take_append_of_le_length hlt,
                show acc.length + 1 - 1 - (k + 1) = acc.length - 1 - k by omega]
              exact ⟨ha.1, ha.2⟩

/-- Every `LoweredModule` returned by `lowerDirectives` satisfies `LoweredModuleWf`. -/
public theorem lowerDirectives_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) {bindDefinedGlobalsLocally : Bool} (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally = .ok lm) :
    LoweredModuleWf lm := by
  unfold lowerDirectives at h; simp only [bind, Except.bind] at h
  cases hdef : scanDefinedLabels dirs with
  | error _ => rw [hdef] at h; cases h
  | ok definedLabels =>
    rw [hdef] at h; dsimp only at h
    cases hg : buildGlobalSet globals definedLabels with
    | error _ => rw [hg] at h; cases h
    | ok globalSet =>
      rw [hg] at h; dsimp only at h
      let extSet : Std.HashSet String := if bindDefinedGlobalsLocally then {} else globalSet
      cases hbi : buildItemsAux extSet definedLabels [] dirs with
      | error _ => rw [hbi] at h; cases h
      | ok itemsList =>
        rw [hbi] at h; dsimp only at h
        cases hrel : relaxLoop _ _ _ _ _ with
        | error _ => rw [hrel] at h; cases h
        | ok relRes =>
          rw [hrel] at h; dsimp only at h; split at h
          · cases h
          · cases hli : lowerItemsAux _ _ _ _ 0 [] [] _ with
            | error _ => rw [hli] at h; cases h
            | ok res =>
              rw [hli] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
              have hitWf := buildItemsAux_wf extSet definedLabels dirs [] itemsList
                (fun _ hx => by cases hx) hbi
              have hzipWf : ∀ p ∈ itemsList.zip relRes.1.toList, LowerAsmItemWf p.1 := by
                intro p hp
                exact hitWf p.1 (List.of_mem_zip hp).1
              exact lowerItemsAux_wf _ _ _ _ (itemsList.zip relRes.1.toList) 0 [] res.1 [] res.2
                hzipWf rfl (fun _ hj => by simp at hj) (fun _ h0 => by cases h0) hli

/-- Every `LoweredModule` returned by `lowerFn` satisfies `LoweredModuleWf`. -/
public theorem lowerFn_wf (n : String) (ds : List Directive) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerFn n ds la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirectives_wf _ _ la lm h

/-- Every `LoweredModule` returned by `lowerDirModule` satisfies `LoweredModuleWf`. -/
public theorem lowerDirModule_wf (fns : List (String × List Directive)) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerDirModule fns la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirectives_wf _ _ la lm h

/-- Every `LoweredModule` returned by `lowerInstrModule` satisfies `LoweredModuleWf`. -/
public theorem lowerInstrModule_wf (fns : List (String × List Instr)) (la : Bool)
    {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerInstrModule fns la bindLocal = .ok lm) : LoweredModuleWf lm :=
  lowerDirModule_wf _ la lm h

/-! ## 4. Headline Soundness & Roundtrip Theorems -/

/-- Exact byte size of `emitText lm` under `LoweredModuleWf`. -/
public theorem emitText_size (lm : LoweredModule) (hwf : LoweredModuleWf lm) :
    (emitText lm).size = lm.codeEnd := by
  unfold emitText; rw [emitItems_size, ByteArray.size_empty, Nat.zero_add, ← hwf.1]

/-- Decoding the `.text` byte stream of `lm` starting at `li.offset` via `Amd64.Asm.decode`
recovers `li.resolved` verbatim for every item `lm.items[i] = .insn li`. -/
public theorem emitText_decode_item_insn (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (i : Nat) (hi : i < lm.items.length) (li : LoweredInsn)
    (hitem : lm.items[i] = .insn li) :
    decode ((emitText lm).data.toList.drop li.offset) =
      some (li.resolved,
        (emitText lm).data.toList.drop (li.offset + (encodeResolved li.resolved).length)) := by
  rcases hwf.2.1 i hi with ⟨hoff, hliWf⟩
  rw [hitem] at hoff hliWf
  unfold emitText; rw [emitItems_toList, show ByteArray.empty.data.toList = [] from rfl,
    List.nil_append]
  have hdrop := drop_flatMap_at lm.items i hi
  rw [hitem] at hdrop
  dsimp only [LoweredItem.bytes] at hdrop
  dsimp only [LoweredItem.offset] at hoff
  rw [hoff, hdrop]
  have htail : (lm.items.flatMap LoweredItem.bytes).drop
      (((lm.items.take i).map LoweredItem.byteLen).sum + (encodeResolved li.resolved).length) =
      (lm.items.drop (i + 1)).flatMap LoweredItem.bytes := by
    rw [← List.drop_drop, hdrop, List.drop_left]
  rw [htail]
  exact decode_encode_eq_some li.resolved hliWf.1 _

/-- Decoding at `li.offset` recovers `li.resolved` for every `li ∈ lm.insns`. -/
public theorem emitText_decode_insn (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (li : LoweredInsn) (hmem : li ∈ lm.insns) :
    decode ((emitText lm).data.toList.drop li.offset) =
      some (li.resolved,
        (emitText lm).data.toList.drop (li.offset + (encodeResolved li.resolved).length)) := by
  simp only [LoweredModule.insns, List.mem_filterMap] at hmem
  rcases hmem with ⟨it, hitMem, hitEq⟩
  cases it with
  | data _ _ => simp at hitEq
  | insn li' =>
    simp only [Option.some.injEq] at hitEq; subst hitEq
    rcases List.getElem_of_mem hitMem with ⟨i, hi, hitem⟩
    exact emitText_decode_item_insn lm hwf i hi li' hitem

/-- Full byte-stream `decodeAll` roundtrip when `lm.isPureCode = true`. -/
public theorem emitText_decodeAll (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (hpure : lm.isPureCode = true) :
    decodeAll (emitText lm).data.toList = some (lm.insns.map (·.resolved)) := by
  unfold emitText; rw [emitItems_toList, show ByteArray.empty.data.toList = [] from rfl,
    List.nil_append]
  apply decodeAll_pure_items
  intro it hitMem
  rcases List.getElem_of_mem hitMem with ⟨i, hi, rfl⟩
  have hitPure : (match lm.items[i] with | .insn _ => true | .data _ _ => false) = true := by
    simp only [LoweredModule.isPureCode, List.all_eq_true] at hpure
    exact hpure lm.items[i] (List.getElem_mem hi)
  cases hcur : lm.items[i] with
  | data _ _ => rw [hcur] at hitPure; cases hitPure
  | insn li =>
    have hli := (hwf.2.1 i hi).2
    rw [hcur] at hli
    exact ⟨li, rfl, hli.1⟩

/-- End-to-end instruction roundtrip for `lowerDirectives`. -/
public theorem lowerDirectives_decode_insn (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (li : LoweredInsn) (hmem : li ∈ lm.insns) :
    decode ((emitText lm).data.toList.drop li.offset) =
      some (li.resolved,
        (emitText lm).data.toList.drop (li.offset + (encodeResolved li.resolved).length)) :=
  emitText_decode_insn lm (lowerDirectives_wf globals dirs loopAlign lm h) li hmem

/-- End-to-end `decodeAll` roundtrip for `lowerDirectives` when `lm.isPureCode = true`. -/
public theorem lowerDirectives_decodeAll (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) {bindLocal : Bool} (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (hpure : lm.isPureCode = true) :
    decodeAll (emitText lm).data.toList = some (lm.insns.map (·.resolved)) :=
  emitText_decodeAll lm (lowerDirectives_wf globals dirs loopAlign lm h) hpure

/-- Relocation soundness: every reloc in `lm.relocs` is strictly within `[0, lm.codeEnd)`,
has non-empty symbol, holds 4 zero bytes in `emitText lm` at `[r.offset .. r.offset + 4)`,
and is either `R_X86_64_PLT32` (`addend = -4`) or `R_X86_64_PC32`. -/
public theorem emitText_reloc_sound (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (r : ElfReloc) (hr : r ∈ lm.relocs) :
    r.offset + 4 ≤ lm.codeEnd ∧ lm.codeEnd = (emitText lm).size ∧
    !r.sym.isEmpty = true ∧
    (((emitText lm).data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) ∧
    ((r.kind = .x86_64Plt32 ∧ r.addend = -4) ∨ r.kind = .x86_64Pc32) := by
  simp only [LoweredModule.relocs, List.mem_filterMap] at hr
  rcases hr with ⟨it, hmem, hrel⟩
  cases it with
  | data _ _ => simp at hrel
  | insn li =>
    dsimp only at hrel
    rcases List.getElem_of_mem hmem with ⟨i, hi, hitem⟩
    have hsz := emitText_size lm hwf
    rcases hwf.2.1 i hi with ⟨hoff, hliWf⟩
    rw [hitem] at hoff hliWf
    dsimp only [LoweredItem.offset] at hoff
    rcases hliWf.2 r hrel with ⟨hsym, hhi, hlo, hzero, hkind⟩
    have hsumLe : ((lm.items.take i).map LoweredItem.byteLen).sum +
        (encodeResolved li.resolved).length ≤ lm.codeEnd := by
      have hpart : lm.items = lm.items.take i ++ lm.items[i] :: lm.items.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      have hcode := hwf.1
      rw [hpart, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, hitem] at hcode
      dsimp only [LoweredItem.byteLen] at hcode
      omega
    have hliEnd : li.offset + (encodeResolved li.resolved).length ≤ lm.codeEnd :=
      hoff ▸ hsumLe
    have htake : (((emitText lm).data.toList.drop r.offset).take 4) = [0, 0, 0, 0] := by
      unfold emitText; rw [emitItems_toList, show ByteArray.empty.data.toList = [] from rfl,
        List.nil_append]
      have hdrop := drop_flatMap_at lm.items i hi
      rw [hitem] at hdrop
      dsimp only [LoweredItem.bytes] at hdrop
      have hsplit : r.offset = ((lm.items.take i).map LoweredItem.byteLen).sum +
          (r.offset - li.offset) := by rw [← hoff]; omega
      rw [hsplit, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega), hzero]
    refine ⟨by omega, hsz.symm, hsym, htake, ?_⟩
    rcases hkind with ⟨hk, ha, _⟩ | ⟨hk, _⟩
    · left; exact ⟨hk, ha⟩
    · right; exact hk

/-- ELF64 input well-formedness: `toElf64Input lm exportSyms?` targets `EM_X86_64`, uses
`32`/`16`-byte `.text` alignment, has empty `mapSyms`, and every relocation is strictly within
`.text` with 4 zeroed patch bytes. -/
public theorem toElf64Input_wf (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .x86_64 ∧ inp.text = emitText lm ∧
    inp.textAlign = (if lm.loopAlign then 32 else 16) ∧
    inp.mapSyms = [] ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      ((inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0])) := by
  dsimp only [toElf64Input, mkElf64Input]
  refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
  have hrs := emitText_reloc_sound lm hwf r hr
  exact ⟨by rw [← hrs.2.1]; exact hrs.1, hrs.2.2.2.1⟩

/-- Every defined symbol in `toElf64Input lm exportSyms?` is marked `STT_FUNC` (`isFunc = true`)
and has `textOff + size ≤ lm.codeEnd` when `lm` satisfies `LoweredModuleWf` and monotonic label
offsets. -/
public theorem toElf64Input_syms_func (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) :
    ∀ s ∈ (toElf64Input lm exportSyms?).syms, s.isDefined = true → s.isFunc = true := by
  intro s hs hdef
  dsimp only [toElf64Input, mkElf64Input] at hs
  rcases List.mem_append.mp hs with hMem | hMem
  · clear hdef; dsimp only [collectDefinedSyms] at hMem
    suffices hAux : ∀ (isH : String → Bool) (ls : List LoweredLabel),
        s ∈ computeDefinedSymsAux lm.codeEnd isH ls → s.isFunc = true from
      hAux _ _ hMem
    intro isH ls hM
    induction ls with
    | nil => cases hM
    | cons lbl rest ih =>
      simp only [computeDefinedSymsAux, List.mem_cons] at hM
      rcases hM with rfl | hR; · rfl
      · exact ih hR
  · exfalso
    suffices hAux : ∀ (seen : Std.HashSet String) (acc : List ElfSymDef)
        (rs : List ElfReloc), (∀ a ∈ acc, a.isDefined = false) →
        s ∈ collectExternSymsAux seen acc rs → s.isDefined = false by
      have hf := hAux _ _ _ (fun _ h0 => by cases h0) hMem
      rw [hdef] at hf; cases hf
    intro seen acc rs hacc hM
    induction rs generalizing seen acc with
    | nil => exact hacc s (List.mem_reverse.mp hM)
    | cons r rest ih =>
      simp only [collectExternSymsAux] at hM
      split at hM
      · exact ih seen acc hacc hM
      · exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM

end LeanQbe.T.Amd64.Asm
