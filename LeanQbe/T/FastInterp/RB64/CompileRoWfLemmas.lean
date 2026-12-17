/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.CompileRo
public import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64.WfLemmasOp
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FlatDirectLemmas

/-!
# Unified SLRO + `fnAddr` + `callInd` + `stackalloc` Well-Formedness (`RB64.CompileRoWfLemmas`)

Proves structural layout, `.rodata` symbol-offset table, `RoCodeMap.ofModule` sentinel-handle
equivalence, stack slab bounds, well-formedness, closure, and contiguous function range invariants
for `QbeToRB64.compileModuleRo` (`<= std3`, A7-clean):
* `rb64_emitRo_length`, `rb64_sizeRo_pos`, `reqSlotsTFlatRo_ge_depth`, `RB64CodeAtRo` helpers.
* `tflatMaxStackBytes_ge`, `stackAlignUp_ge`, `stackAlignUp_dvd`, `fnStackSlabBytes_ge`,
  `fnStackSlabBytes_mod16`, `prefixStackBytes_mono`.
* `alignOk_dvd_4096`, `buildRoTable_spec`, `buildRoTable_eq_packRodataAddrsAux`,
  `lookupFnNameIdx_of_contains`, `roCodeMap_ofModule_addrOfSym`, `roCodeMap_ofModule_symOfAddr`.
* `compileModuleRo_wf`, `compileModuleRo_fn_info`, `compileModuleRo_stackActive`,
  `compileModuleRo_roBase`, `compileModuleRo_spInit`, `compileModuleRo_withLayout`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. `RB64CodeAtRo`, Exact Emission Length, and Stack-Slab Bounds -/

/-- Compiled unified `TFlat rs` term `tf` sits at `pc` under `ctx : RoCtx` in `R.code`. -/
@[expose] public def RB64CodeAtRo (R : RB64.Prog) (pc : Nat) (ctx : RoCtx) {rs : List Ty}
    (tf : TFlat rs) : Prop :=
  RB64.CodeSliceAt R.code pc (QbeToRB64.emitRo pc ctx tf)

public theorem roCtx_pushDepth_toDepth (ctx : RoCtx) (k : Nat) :
    (ctx.pushDepth k).toDepth = ctx.toDepth.pushDepth k := rfl

public theorem rb64_collectGroupLblsRo_append {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    QbeToRB64.collectGroupLblsRo dctx' savedDepth bodies pc acc =
      QbeToRB64.collectGroupLblsRo dctx' savedDepth bodies pc [] ++ acc
  | _, .nil, _, _ => rfl
  | _, .cons (ts := ts) b bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLblsRo]
    rw [rb64_collectGroupLblsRo_append dctx' savedDepth bs
        (pc + QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b)
        (⟨pc, savedDepth, ts.length⟩ :: acc),
      rb64_collectGroupLblsRo_append dctx' savedDepth bs
        (pc + QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b)
        [⟨pc, savedDepth, ts.length⟩]]
    simp [List.append_assoc]

private theorem rb64_collectGroupLblsRo_map_savedDepth {rs : List Ty} (dctx' : DepthCtx)
    (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (QbeToRB64.collectGroupLblsRo dctx' savedDepth bodies pc acc).map (·.savedDepth) =
      pushGroupDepths savedDepth sig (acc.map (·.savedDepth))
  | _, .nil, _, _ => rfl
  | _, .cons _ bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLblsRo, pushGroupDepths]
    exact rb64_collectGroupLblsRo_map_savedDepth dctx' savedDepth bs _ _

public theorem rb64_collectGroupLblsRo_length {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (QbeToRB64.collectGroupLblsRo dctx' savedDepth bodies pc acc).length = sig.length + acc.length
  | _, .nil, _, acc => (Nat.zero_add acc.length).symm
  | _, .cons _ bs, pc, acc => by
    dsimp only [QbeToRB64.collectGroupLblsRo]
    rw [rb64_collectGroupLblsRo_length dctx' savedDepth bs _ _]
    simp; omega

mutual
public theorem rb64_emitRo_length (base : Nat) (ctx : RoCtx) {rs : List Ty} :
    (tf : TFlat rs) →
    (QbeToRB64.emitRo base ctx tf).length = QbeToRB64.sizeRo ctx.toDepth tf
  | .let_ op k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    rw [List.length_append, rb64_emitOp_length, rb64_emitRo_length _ (ctx.pushDepth _) k]
    rfl
  | .roAddr _ k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    rw [List.length_append, List.length_singleton, rb64_emitRo_length _ (ctx.pushDepth 1) k]
    rfl
  | .fnAddr _ k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    rw [List.length_append, List.length_singleton, rb64_emitRo_length _ (ctx.pushDepth 1) k]
    rfl
  | .load t a k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    rw [List.length_append, rb64_emitLoad_length, rb64_emitRo_length _ (ctx.pushDepth 1) k]
    rfl
  | .store v a k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    rw [List.length_append, rb64_emitStore_length, rb64_emitRo_length _ ctx k]
  | .call _ bs args k _ => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length]
    rw [rb64_emitRo_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .callTable _ bs idx args k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length,
      rb64_materializeArg_length]
    rw [rb64_emitRo_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .callInd fn bs args k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    simp only [List.length_append, List.length_singleton, rb64_emitArgsTo_length,
      rb64_materializeArg_length]
    rw [rb64_emitRo_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .stackalloc size align ts body k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    simp only [List.length_append, List.length_singleton]
    rw [rb64_emitRo_length _ _ body, rb64_emitRo_length _ (ctx.pushDepth ts.length) k]
    rfl
  | .jnz (.imm true) t _ => rb64_emitRo_length base ctx t
  | .jnz (.imm false) _ e => rb64_emitRo_length base ctx e
  | .jnz (.var _) t e => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo]
    simp only [List.length_append, List.length_singleton]
    rw [rb64_emitRo_length _ ctx e, rb64_emitRo_length _ ctx t]
  | .jump j args => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo, RoCtx.toDepth]
    rw [listNatGet?_map_savedDepth]
    cases listLblGet? ctx.lbls j with
    | none => rfl
    | some info => exact rb64_emitJumpMoves_length _ _ _ args
  | .ret vs => rb64_emitRet_length ctx.depth vs
  | .exit _ _ => rfl
  | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [QbeToRB64.emitRo, QbeToRB64.sizeRo, RoCtx.toDepth]
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let lbls' :=
      QbeToRB64.collectGroupLblsRo dctx' ctx.depth bodies (base + QbeToRB64.sizeRo dctx' k) ctx.lbls
    let ctx' : RoCtx := { ctx with lbls := lbls' }
    have hto : ctx'.toDepth = dctx' := by
      dsimp only [RoCtx.toDepth, ctx', lbls']
      rw [rb64_collectGroupLblsRo_map_savedDepth]
    rw [List.length_append, rb64_emitRo_length _ ctx' k,
      rb64_emitBlocksRo_length _ ctx' bodies, hto]

private theorem rb64_emitBlocksRo_length (base : Nat) (ctx : RoCtx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (QbeToRB64.emitBlocksRo base ctx bodies).length =
      QbeToRB64.sizeBlocksRo ctx.toDepth bodies
  | _, .nil => rfl
  | _, .cons (ts := ts) b bs => by
    dsimp only [QbeToRB64.emitBlocksRo, QbeToRB64.sizeBlocksRo]
    rw [List.length_append, rb64_emitRo_length _ (ctx.pushDepth ts.length) b,
      rb64_emitBlocksRo_length _ ctx bs]
    rfl
end

public theorem rb64_sizeRo_pos (dctx : DepthCtx) {rs : List Ty} :
    (tf : TFlat rs) → 0 < QbeToRB64.sizeRo dctx tf
  | .let_ (ts := ts) _ k => by
    dsimp only [QbeToRB64.sizeRo]; have := rb64_sizeRo_pos (dctx.pushDepth ts.length) k; omega
  | .roAddr _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .fnAddr _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .load t a _ => by
    dsimp only [QbeToRB64.sizeRo]; have := rb64_sizeLoad_pos t a; omega
  | .store v a _ => by
    dsimp only [QbeToRB64.sizeRo]; have := rb64_sizeStore_pos v a; omega
  | .call _ _ _ _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .callTable _ _ _ _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .callInd _ _ _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .stackalloc _ _ _ _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .jnz (.imm true) t _ => rb64_sizeRo_pos dctx t
  | .jnz (.imm false) _ e => rb64_sizeRo_pos dctx e
  | .jnz (.var _) _ _ => by dsimp only [QbeToRB64.sizeRo]; omega
  | .jump j args => by
    dsimp only [QbeToRB64.sizeRo]
    cases listNatGet? dctx.lbls j with
    | none => exact Nat.zero_lt_one
    | some sd => exact sizeJumpMoves_pos dctx.depth sd args
  | .ret vs => sizeRet_pos vs
  | .exit _ _ => Nat.zero_lt_one
  | .hlt => Nat.zero_lt_one
  | .group (sig := sig) _ k => by
    dsimp only [QbeToRB64.sizeRo]
    have := rb64_sizeRo_pos
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k
    omega

public theorem reqSlotsTFlatRo_ge_depth (dctx : DepthCtx) {rs : List Ty} :
    (tf : TFlat rs) → dctx.depth ≤ QbeToRB64.reqSlotsTFlatRo dctx tf
  | .let_ op _ =>
    Nat.le_trans (opReqSlots_ge_depth dctx.depth op) (Nat.le_max_left _ _)
  | .roAddr _ _ | .fnAddr _ _ | .load _ _ _ | .store _ _ _
  | .call _ _ _ _ _ | .callTable _ _ _ _ _ | .callInd _ _ _ _
  | .stackalloc _ _ _ _ _ => by dsimp only [QbeToRB64.reqSlotsTFlatRo]; omega
  | .jnz (.imm true) t _ => reqSlotsTFlatRo_ge_depth dctx t
  | .jnz (.imm false) _ e => reqSlotsTFlatRo_ge_depth dctx e
  | .jnz (.var _) _ _ => by dsimp only [QbeToRB64.reqSlotsTFlatRo]; omega
  | .jump j _ => by
    dsimp only [QbeToRB64.reqSlotsTFlatRo]
    cases listNatGet? dctx.lbls j <;> dsimp only <;> omega
  | .ret _ => by dsimp only [QbeToRB64.reqSlotsTFlatRo]; omega
  | .exit _ _ => Nat.le_refl _
  | .hlt => Nat.le_refl _
  | .group (sig := sig) _ k => by
    dsimp only [QbeToRB64.reqSlotsTFlatRo]
    exact Nat.le_trans (reqSlotsTFlatRo_ge_depth
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k)
      (Nat.le_max_left _ _)

public theorem pushTBlocks_mem_reqSlotsRo (dctx : DepthCtx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) → (bound : Nat) →
    QbeToRB64.reqSlotsTBlocksRo dctx bodies ≤ bound →
    (∀ e ∈ acc, QbeToRB64.reqSlotsTFlatRo (dctx.pushDepth e.1.length) e.2 ≤ bound) →
    ∀ e ∈ pushTBlocks bodies acc,
      QbeToRB64.reqSlotsTFlatRo (dctx.pushDepth e.1.length) e.2 ≤ bound
  | _, .nil, _, _, _, hacc, e, he => hacc e he
  | _, .cons (ts := ts) b bs, acc, bound, hbd, hacc, e, he => by
    dsimp only [QbeToRB64.reqSlotsTBlocksRo] at hbd
    apply pushTBlocks_mem_reqSlotsRo dctx bs (⟨ts, b⟩ :: acc) bound
      (Nat.le_trans (Nat.le_max_right _ _) hbd) _ e he
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_left _ _) hbd
    · exact hacc x hx

public theorem stackAlignUp_ge (off align : Nat) (hal : 0 < align) :
    off ≤ stackAlignUp off align := by
  dsimp only [stackAlignUp]
  have hdiv := Nat.div_add_mod (off + align - 1) align
  have hmod := Nat.mod_lt (off + align - 1) hal
  rw [Nat.mul_comm]
  omega

public theorem stackAlignUp_dvd (off align : Nat) : align ∣ stackAlignUp off align := by
  dsimp only [stackAlignUp]
  exact Nat.dvd_mul_left align _

mutual
public theorem tflatMaxStackBytes_ge (spCur : Nat) {rs : List Ty} :
    (tf : TFlat rs) → spCur ≤ tflatMaxStackBytes spCur tf
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    tflatMaxStackBytes_ge spCur k
  | .stackalloc _ _ _ _ k =>
    Nat.le_trans (tflatMaxStackBytes_ge spCur k) (Nat.le_max_right _ _)
  | .jnz _ t _ => Nat.le_trans (tflatMaxStackBytes_ge spCur t) (Nat.le_max_left _ _)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => Nat.le_refl spCur
  | .group _ k => Nat.le_trans (tflatMaxStackBytes_ge spCur k) (Nat.le_max_right _ _)

private theorem tblocksMaxStackBytes_ge (spCur : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → spCur ≤ tblocksMaxStackBytes spCur bs
  | _, .nil => Nat.le_refl spCur
  | _, .cons _ bs => Nat.le_trans (tblocksMaxStackBytes_ge spCur bs) (Nat.le_max_right _ _)
end

public theorem fnStackSlabBytes_ge {rs : List Ty} (tf : TFlat rs) :
    tflatMaxStackBytes 0 tf ≤ fnStackSlabBytes tf :=
  stackAlignUp_ge _ 16 (by decide)

public theorem fnStackSlabBytes_mod16 {rs : List Ty} (tf : TFlat rs) :
    fnStackSlabBytes tf % 16 = 0 :=
  Nat.mod_eq_zero_of_dvd (stackAlignUp_dvd _ 16)

public theorem prefixStackBytes_mono (slabs : Array UInt32) :
    ∀ {a b : Nat}, a ≤ b → prefixStackBytes slabs a ≤ prefixStackBytes slabs b := by
  intro a b hle
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Nat.le_refl _
    · dsimp only [prefixStackBytes]
      have := ih (by omega)
      omega

private theorem pushTBlocks_mem_maxStackBytes (spCur : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) → (bound : Nat) →
    tblocksMaxStackBytes spCur bodies ≤ bound →
    (∀ e ∈ acc, tflatMaxStackBytes spCur e.2 ≤ bound) →
    ∀ e ∈ pushTBlocks bodies acc, tflatMaxStackBytes spCur e.2 ≤ bound
  | _, .nil, _, _, _, hacc, e, he => hacc e he
  | _, .cons (ts := ts) b bs, acc, bound, hbd, hacc, e, he => by
    dsimp only [tblocksMaxStackBytes] at hbd
    apply pushTBlocks_mem_maxStackBytes spCur bs (⟨ts, b⟩ :: acc) bound
      (Nat.le_trans (Nat.le_max_right _ _) hbd) _ e he
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_left _ _) hbd
    · exact hacc x hx

/-! ## 2. `RB64CodeAtRo` Decomposition Lemmas -/

public theorem rb64CodeAtRo_let {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} (h : RB64CodeAtRo R pc ctx (.let_ op k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitOp ctx.depth op) ∧
      RB64CodeAtRo R (pc + (QbeToRB64.emitOp ctx.depth op).length)
        (ctx.pushDepth ts.length) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  exact RB64.codeSliceAt_append.mp h

public theorem rb64CodeAtRo_roAddr {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} (h : RB64CodeAtRo R pc ctx (.roAddr sym k)) :
    let ins : RB64.Instr := match lookupRoOff ctx.roTable sym with
      | some off => .roAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat off)
      | none => .trap
    R.code[pc]? = some ins ∧ RB64CodeAtRo R (pc + 1) (ctx.pushDepth 1) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  rcases RB64.codeSliceAt_append.mp h with ⟨h1, h2⟩
  exact ⟨rb64CodeSliceAt_singleton_get h1, h2⟩

public theorem rb64CodeAtRo_fnAddr {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {sym : Sym} {k : TFlat rs} (h : RB64CodeAtRo R pc ctx (.fnAddr sym k)) :
    let ins : RB64.Instr := match lookupFnNameIdx ctx.fnTable sym with
      | some idx => .movi (UInt16.ofNat ctx.depth) (fnHandle (UInt32.ofNat idx))
      | none => .trap
    R.code[pc]? = some ins ∧ RB64CodeAtRo R (pc + 1) (ctx.pushDepth 1) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  rcases RB64.codeSliceAt_append.mp h with ⟨h1, h2⟩
  exact ⟨rb64CodeSliceAt_singleton_get h1, h2⟩

public theorem rb64CodeAtRo_load {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} (h : RB64CodeAtRo R pc ctx (.load t a k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitLoad ctx.depth t a) ∧
      RB64CodeAtRo R (pc + (QbeToRB64.emitLoad ctx.depth t a).length)
        (ctx.pushDepth 1) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  exact RB64.codeSliceAt_append.mp h

public theorem rb64CodeAtRo_store {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.store v a k)) :
    RB64.CodeSliceAt R.code pc (QbeToRB64.emitStore ctx.depth v a) ∧
      RB64CodeAtRo R (pc + (QbeToRB64.emitStore ctx.depth v a).length) ctx k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  exact RB64.codeSliceAt_append.mp h

public theorem rb64CodeAtRo_call {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {f : Sym} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.call f bs args k)) :
    let pre := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let callIns : RB64.Instr := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .bcall (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    RB64.CodeSliceAt R.code pc pre ∧
      R.code[pc + pre.length]? = some callIns ∧
      RB64CodeAtRo R (pc + pre.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  have h12 := rb64CodeSliceAt_append_left h
  have h3 := rb64CodeSliceAt_append_right h
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3
  exact ⟨h1, rb64CodeSliceAt_singleton_get h2, h3⟩

public theorem rb64CodeAtRo_callTable {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {tbl : CallTable} {as bs : List Ty} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.callTable tbl bs idx args k)) :
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns : RB64.Instr := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .bcallt (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    RB64.CodeSliceAt R.code pc preArgs ∧
      RB64.CodeSliceAt R.code (pc + preArgs.length) preIdx ∧
      R.code[pc + preArgs.length + preIdx.length]? = some callIns ∧
      RB64CodeAtRo R (pc + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  have h123 := rb64CodeSliceAt_append_left h
  have h4 := rb64CodeSliceAt_append_right h
  have h12 := rb64CodeSliceAt_append_left h123
  have h3 := rb64CodeSliceAt_append_right h123
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3 h4
  rw [← Nat.add_assoc] at h3
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h4
  exact ⟨h1, h2, rb64CodeSliceAt_singleton_get h3, h4⟩

public theorem rb64CodeAtRo_callInd {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {fn : Arg K i64} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.callInd fn bs args k)) :
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let (prePtr, ptrSlot, _) := QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) fn
    let callIns : RB64.Instr :=
      .bcalli ptrSlot (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
        (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
    RB64.CodeSliceAt R.code pc preArgs ∧
      RB64.CodeSliceAt R.code (pc + preArgs.length) prePtr ∧
      R.code[pc + preArgs.length + prePtr.length]? = some callIns ∧
      RB64CodeAtRo R (pc + preArgs.length + prePtr.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  have h123 := rb64CodeSliceAt_append_left h
  have h4 := rb64CodeSliceAt_append_right h
  have h12 := rb64CodeSliceAt_append_left h123
  have h3 := rb64CodeSliceAt_append_right h123
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3 h4
  rw [← Nat.add_assoc] at h3
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h4
  exact ⟨h1, h2, rb64CodeSliceAt_singleton_get h3, h4⟩

public theorem rb64CodeAtRo_stackalloc {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.stackalloc size align ts body k)) :
    let relOff := stackAlignUp ctx.stackOff align
    let spNext := relOff + size
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := pc + 1 + QbeToRB64.sizeRo bodyDctx body
    let bodyCtx : RoCtx :=
      { ctx with
        depth := ctx.depth + 1
        lbls := [⟨donePc, ctx.depth, ts.length⟩]
        stackOff := spNext }
    R.code[pc]? = some (.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)) ∧
      RB64CodeAtRo R (pc + 1) bodyCtx body ∧
      RB64CodeAtRo R donePc (ctx.pushDepth ts.length) k := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  have h12 := rb64CodeSliceAt_append_left h
  have h3 := rb64CodeSliceAt_append_right h
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, rb64_emitRo_length] at h3
  rw [← Nat.add_assoc] at h3
  simp only [List.length_singleton] at h2
  exact ⟨rb64CodeSliceAt_singleton_get h1, h2, h3⟩

public theorem rb64CodeAtRo_jnz_imm_true {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {t e : TFlat rs} (h : RB64CodeAtRo R pc ctx (.jnz (.imm true) t e)) :
    RB64CodeAtRo R pc ctx t := h

public theorem rb64CodeAtRo_jnz_imm_false {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {t e : TFlat rs} (h : RB64CodeAtRo R pc ctx (.jnz (.imm false) t e)) :
    RB64CodeAtRo R pc ctx e := h

public theorem rb64CodeAtRo_jnz_var {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {i : Nat} {t e : TFlat rs} (h : RB64CodeAtRo R pc ctx (.jnz (.var i) t e)) :
    let szE := QbeToRB64.sizeRo ctx.toDepth e
    R.code[pc]? = some (.bnez (slotOf ctx.depth i) (UInt32.ofNat (pc + 1 + szE))) ∧
      RB64CodeAtRo R (pc + 1) ctx e ∧
      RB64CodeAtRo R (pc + 1 + szE) ctx t := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h ⊢
  have h12 := rb64CodeSliceAt_append_left h
  have h3 := rb64CodeSliceAt_append_right h
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, rb64_emitRo_length] at h3
  rw [← Nat.add_assoc] at h3
  simp only [List.length_singleton] at h2
  exact ⟨rb64CodeSliceAt_singleton_get h1, h2, h3⟩

/-- Construct the inner `RoCtx` created by `QbeToRB64.emitRo` for `group bodies k` at `pc`. -/
@[expose] public def rb64GroupInnerCtxRo (pc : Nat) (ctx : RoCtx) {rs : List Ty}
    {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) : RoCtx :=
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  let kSize := QbeToRB64.sizeRo dctx' k
  { ctx with lbls := QbeToRB64.collectGroupLblsRo dctx' ctx.depth bodies (pc + kSize) ctx.lbls }

public theorem rb64GroupInnerCtxRo_toDepth (pc : Nat) (ctx : RoCtx) {rs : List Ty}
    {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) :
    (rb64GroupInnerCtxRo pc ctx bodies k).toDepth =
      { depth := ctx.depth
        lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) } := by
  dsimp only [rb64GroupInnerCtxRo, RoCtx.toDepth]
  rw [rb64_collectGroupLblsRo_map_savedDepth]

public theorem rb64CodeAtRo_group {R : RB64.Prog} {pc : Nat} {ctx : RoCtx} {rs : List Ty}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs}
    (h : RB64CodeAtRo R pc ctx (.group bodies k)) :
    let ctx' := rb64GroupInnerCtxRo pc ctx bodies k
    let kSize := QbeToRB64.sizeRo ctx'.toDepth k
    RB64CodeAtRo R pc ctx' k ∧
      RB64.CodeSliceAt R.code (pc + kSize)
        (QbeToRB64.emitBlocksRo (pc + kSize) ctx' bodies) := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at h
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hk : RB64CodeAtRo R pc (rb64GroupInnerCtxRo pc ctx bodies k) k :=
    rb64CodeSliceAt_append_left h
  have hb := rb64CodeSliceAt_append_right h
  change RB64.CodeSliceAt R.code
    (pc + (QbeToRB64.emitRo pc (rb64GroupInnerCtxRo pc ctx bodies k) k).length)
    (QbeToRB64.emitBlocksRo (pc + QbeToRB64.sizeRo dctx' k)
      (rb64GroupInnerCtxRo pc ctx bodies k) bodies) at hb
  have hto : (rb64GroupInnerCtxRo pc ctx bodies k).toDepth = dctx' :=
    rb64GroupInnerCtxRo_toDepth pc ctx bodies k
  rw [← hto, rb64_emitRo_length] at hb
  exact ⟨hk, hb⟩

public theorem rb64CodeSliceAt_blocksRo_lookup {R : RB64.Prog} {rs : List Ty} (ctx' : RoCtx)
    (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    RB64.CodeSliceAt R.code curPc (QbeToRB64.emitBlocksRo curPc ctx' bodies) →
    ∀ idx, idx < sig.length →
      match listGet? (pushTBlocks bodies []) idx,
            listLblGet?
              (QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth bodies curPc []) idx with
      | some ⟨ts, b⟩, some info =>
        info.savedDepth = savedDepth ∧
        info.arity = ts.length ∧
        curPc ≤ info.pc ∧
        info.pc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b ≤
          curPc + QbeToRB64.sizeBlocksRo ctx'.toDepth bodies ∧
        RB64CodeAtRo R info.pc (ctx'.pushDepth ts.length) b
      | _, _ => False
  | _, .nil, _, _, _, hlt => by simp at hlt
  | _, .cons (ts := ts) (sig := sig') b bs, curPc, hcode, idx, hlt => by
    dsimp only [QbeToRB64.emitBlocksRo] at hcode
    have hb := rb64CodeSliceAt_append_left hcode
    have hbs := rb64CodeSliceAt_append_right hcode
    rw [rb64_emitRo_length, roCtx_pushDepth_toDepth] at hbs
    have ih := rb64CodeSliceAt_blocksRo_lookup ctx' savedDepth bs
      (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b) hbs
    have hp : pushTBlocks (.cons (ts := ts) b bs) [] = pushTBlocks bs [] ++ [⟨ts, b⟩] := by
      change pushTBlocks bs [⟨ts, b⟩] = pushTBlocks bs [] ++ [⟨ts, b⟩]
      exact pushTBlocks_append bs [⟨ts, b⟩]
    have hc :
        QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth (.cons (ts := ts) b bs) curPc [] =
        QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth bs
          (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b) [] ++
          [⟨curPc, savedDepth, ts.length⟩] := by
      change QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b)
        [⟨curPc, savedDepth, ts.length⟩] = _
      exact rb64_collectGroupLblsRo_append _ savedDepth bs _ [⟨curPc, savedDepth, ts.length⟩]
    have hsb : QbeToRB64.sizeBlocksRo ctx'.toDepth (.cons (ts := ts) b bs) =
        QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b +
          QbeToRB64.sizeBlocksRo ctx'.toDepth bs := rfl
    rw [hp, hc, hsb, listGet?_eq_getElem?, listLblGet?_eq_getElem?]
    have hlen1 : (pushTBlocks bs []).length = sig'.length := pushTBlocks_length bs
    have hlen2 : (QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b) []).length =
        sig'.length := by
      simpa using rb64_collectGroupLblsRo_length ctx'.toDepth savedDepth bs
        (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b) []
    by_cases hidx : idx < sig'.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        ← listGet?_eq_getElem?, ← listLblGet?_eq_getElem?]
      have hih := ih idx hidx
      cases h1 : listGet? (pushTBlocks bs []) idx <;>
        cases h2 : listLblGet? (QbeToRB64.collectGroupLblsRo ctx'.toDepth savedDepth bs
          (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b) []) idx <;>
        rw [h1, h2] at hih
      · exact hih
      · exact hih
      · exact hih
      · rcases hih with ⟨hsd, har, hpc1, hpc2, hca⟩
        exact ⟨hsd, har, by omega, by omega, hca⟩
    · have heq : idx = sig'.length := by simp only [List.length_cons] at hlt; omega
      subst heq
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        hlen1, hlen2]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      have hsz : QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b =
          (QbeToRB64.emitRo curPc (ctx'.pushDepth ts.length) b).length := by
        rw [rb64_emitRo_length, roCtx_pushDepth_toDepth]
      exact ⟨trivial, trivial, Nat.le_refl _, by omega, hb⟩

/-! ## 3. `.rodata` Alignment, `buildRoTable`, `lookupFnNameIdx`, and `RoCodeMap.ofModule` -/

private theorem dvd_two_pow_of_and_pred_zero :
    ∀ (k a : Nat), 0 < a → a ≤ 2 ^ k → a &&& (a - 1) = 0 → a ∣ 2 ^ k
  | 0, a, hpos, hle, _ => by
    have ha1 : a = 1 := by omega
    subst ha1; exact Nat.dvd_refl 1
  | k + 1, a, hpos, hle, hand => by
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd _
    · by_cases heven : a % 2 = 0
      · have hbpos : 0 < a / 2 := by omega
        have haEq : a = 2 * (a / 2) := by omega
        have handB : (a / 2) &&& (a / 2 - 1) = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          have htb := congrArg (fun x => x.testBit (j + 1)) hand
          rw [Nat.testBit_and, Nat.zero_testBit] at htb ⊢
          have h1 : a.testBit (j + 1) = (a / 2).testBit j := by rw [Nat.testBit_succ]
          have h2 : (a - 1).testBit (j + 1) = (a / 2 - 1).testBit j := by
            rw [Nat.testBit_succ]; congr 1; omega
          rwa [h1, h2] at htb
        have hbdvd := dvd_two_pow_of_and_pred_zero k (a / 2) hbpos
          (by rw [Nat.pow_succ] at hle; omega) handB
        rw [haEq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        exact Nat.mul_dvd_mul_left 2 hbdvd
      · exfalso
        have hne0 : (a - 1) / 2 ≠ 0 := by omega
        obtain ⟨j, hj⟩ : ∃ j, ((a - 1) / 2).testBit j = true :=
          Classical.byContradiction fun hall => hne0 <| by
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.zero_testBit]
            cases hc : ((a - 1) / 2).testBit j
            · rfl
            · exact False.elim (hall ⟨j, hc⟩)
        have htb := congrArg (fun x => x.testBit (j + 1)) hand
        rw [Nat.testBit_and, Nat.zero_testBit] at htb
        have h1 : a.testBit (j + 1) = ((a - 1) / 2).testBit j := by
          rw [Nat.testBit_succ]; congr 1; omega
        have h2 : (a - 1).testBit (j + 1) = ((a - 1) / 2).testBit j := by
          rw [Nat.testBit_succ]
        rw [h1, h2, hj] at htb
        cases htb

/-- Any `RodataDef` passing `alignOk` has power-of-two alignment dividing `4096`. -/
private theorem alignOk_dvd_4096 {d : RodataDef} (h : d.alignOk = true) : d.align ∣ 4096 := by
  simp only [RodataDef.alignOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact dvd_two_pow_of_and_pred_zero 12 d.align h.1.1 (by show d.align ≤ 4096; exact h.2) h.1.2

private theorem alignUp_add_of_dvd {base cur align : Nat} (hdvd : align ∣ base) :
    alignUp (base + cur) align = base + alignUp cur align := by
  unfold alignUp
  by_cases ha0 : align = 0
  · subst ha0; simp
  · have hne : (align == 0) = false := beq_false_of_ne ha0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hmod : (base + cur) % align = cur % align := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_add_mod]
    rw [hmod]
    split <;> omega

private theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

public theorem buildRoTableAux_spec :
    ∀ (cur : Nat) (ds : List RodataDef) (tbl : List RoEntry) (endCur : Nat),
      buildRoTableAux cur ds = .ok (tbl, endCur) →
      cur ≤ endCur ∧
      (∀ d ∈ ds, d.alignOk = true) ∧
      tbl.map Prod.fst = ds.map RodataDef.name ∧
      (∀ sym off, lookupRoOff tbl sym = some off → cur ≤ off ∧ off ≤ endCur ∧ off < 2 ^ 32) ∧
      (∀ sym, (ds.map RodataDef.name).contains sym = true →
        ∃ off, lookupRoOff tbl sym = some off ∧ cur ≤ off ∧ off ≤ endCur ∧ off < 2 ^ 32)
  | cur, [], tbl, endCur, h => by
    simp only [buildRoTableAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Nat.le_refl _, (fun _ hm => by cases hm), rfl,
      (fun _ _ hl => by dsimp only [lookupRoOff, List.find?] at hl; cases hl),
      (fun _ hc => by simp at hc)⟩
  | cur, d :: ds, tbl, endCur, h => by
    unfold buildRoTableAux at h; dsimp only at h
    split at h; · cases h
    rename_i hal
    have hal' : d.alignOk = true := bool_eq_true_of_not_eq_false hal
    split at h; · cases h
    rename_i h32
    have h32' : alignUp cur d.align + d.byteSize < 2 ^ 32 :=
      of_decide_eq_true (bool_eq_true_of_not_eq_false h32)
    cases hrest : buildRoTableAux (alignUp cur d.align + d.byteSize) ds with
    | error _ => rw [hrest] at h; cases h
    | ok pair =>
      rcases pair with ⟨restTbl, endCur'⟩
      rw [hrest] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hge : cur ≤ alignUp cur d.align := by
        unfold alignUp; dsimp only; split; · omega
        · split <;> omega
      rcases buildRoTableAux_spec (alignUp cur d.align + d.byteSize) ds restTbl endCur' hrest with
        ⟨hleEnd, hallAl, hnames, hluSpec, hcontSpec⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hmem
        · exact hal'
        · exact hallAl d' hmem
      · simp only [List.map_cons, hnames]
      · intro sym off hlu
        dsimp only [lookupRoOff, List.find?] at hlu
        cases hbeq : (d.name == sym) with
        | true =>
          rw [hbeq] at hlu
          simp only [Option.some.injEq] at hlu; subst hlu
          exact ⟨hge, by omega, by omega⟩
        | false =>
          rw [hbeq] at hlu
          have hsub := hluSpec sym off (by dsimp only [lookupRoOff]; exact hlu)
          exact ⟨by omega, hsub.2.1, hsub.2.2⟩
      · intro sym hcont
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hcont
        by_cases hsd : d.name = sym
        · refine ⟨alignUp cur d.align, ?_, hge, by omega, by omega⟩
          dsimp only [lookupRoOff, List.find?]
          simp [hsd]
        · rcases hcont with hEq | hIn
          · cases hEq; exact absurd rfl hsd
          · rcases hcontSpec sym (by simpa using hIn) with ⟨off, hlu, h1, h2, h3⟩
            refine ⟨off, ?_, by omega, h2, h3⟩
            dsimp only [lookupRoOff, List.find?]
            have hne : (d.name == sym) = false := beq_false_of_ne hsd
            simp only [hne]
            exact hlu

private theorem buildRoTableAux_eq_packRodataAddrsAux (base : Nat) :
    ∀ (cur : Nat) (ds : List RodataDef) (tbl : List RoEntry) (endCur : Nat),
      buildRoTableAux cur ds = .ok (tbl, endCur) →
      (∀ d ∈ ds, d.align ∣ base) →
      base + endCur < 2 ^ 64 →
      ∃ roAddr,
        packRodataAddrsAux (base + cur) ds = .ok (roAddr, base + endCur) ∧
        ∀ sym, roAddr sym = (lookupRoOff tbl sym).map fun off => BitVec.ofNat 64 (base + off)
  | cur, [], tbl, endCur, h, _, _ => by
    simp only [buildRoTableAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => none, rfl, fun _ => rfl⟩
  | cur, d :: ds, tbl, endCur, h, hdvd, h64 => by
    unfold buildRoTableAux at h; dsimp only at h
    split at h; · cases h
    rename_i hal
    have hal' : d.alignOk = true := bool_eq_true_of_not_eq_false hal
    split at h; · cases h
    rename_i h32
    have h32' : alignUp cur d.align + d.byteSize < 2 ^ 32 :=
      of_decide_eq_true (bool_eq_true_of_not_eq_false h32)
    cases hrest : buildRoTableAux (alignUp cur d.align + d.byteSize) ds with
    | error _ => rw [hrest] at h; cases h
    | ok pair =>
      rcases pair with ⟨restTbl, endCur'⟩
      rw [hrest] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hspec := buildRoTableAux_spec (alignUp cur d.align + d.byteSize) ds restTbl endCur' hrest
      have hih := buildRoTableAux_eq_packRodataAddrsAux base (alignUp cur d.align + d.byteSize)
        ds restTbl endCur' hrest (fun d' hd' => hdvd d' (List.mem_cons_of_mem d hd')) h64
      rcases hih with ⟨restAddr, hpackRest, hagreeRest⟩
      have hdvdD : d.align ∣ base := hdvd d List.mem_cons_self
      have halAdd : alignUp (base + cur) d.align = base + alignUp cur d.align :=
        alignUp_add_of_dvd hdvdD
      have hlt64 : base + alignUp cur d.align + d.byteSize < 2 ^ 64 := by omega
      refine ⟨fun s => if s == d.name then some (BitVec.ofNat 64 (base + alignUp cur d.align))
          else restAddr s, ?_, ?_⟩
      · unfold packRodataAddrsAux; dsimp only
        simp only [hal', Bool.not_true, Bool.false_eq_true, ↓reduceIte, halAdd, hlt64, decide_true]
        rw [Nat.add_assoc, hpackRest]
      · intro sym
        dsimp only [lookupRoOff, List.find?]
        by_cases hsd : sym = d.name
        · subst hsd; simp
        · have hne1 : (sym == d.name) = false := beq_false_of_ne hsd
          have hne2 : (d.name == sym) = false := beq_false_of_ne (Ne.symm hsd)
          simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
          exact hagreeRest sym

public theorem buildRoTable_spec {ds : List RodataDef} {tbl : List RoEntry} {roSize : Nat}
    (h : buildRoTable ds = .ok (tbl, roSize)) :
    (ds.map RodataDef.name).Nodup ∧
    (∀ d ∈ ds, d.alignOk = true) ∧
    tbl.map Prod.fst = ds.map RodataDef.name ∧
    (∀ sym off, lookupRoOff tbl sym = some off → off ≤ roSize ∧ off < 2 ^ 32) ∧
    (∀ sym, (ds.map RodataDef.name).contains sym = true →
      ∃ off, lookupRoOff tbl sym = some off ∧ off ≤ roSize ∧ off < 2 ^ 32) := by
  unfold buildRoTable at h
  split at h; · cases h
  rename_i hnd
  have hnd' : (ds.map RodataDef.name).Nodup := listNodup_nodup (bool_eq_true_of_not_eq_false hnd)
  rcases buildRoTableAux_spec 0 ds tbl roSize h with ⟨_, hal, hnm, hlu, hct⟩
  exact ⟨hnd', hal, hnm, fun s o ho => ⟨(hlu s o ho).2.1, (hlu s o ho).2.2⟩,
    fun s hs => by
      rcases hct s hs with ⟨o, ho, _, h1, h2⟩
      exact ⟨o, ho, h1, h2⟩⟩

public theorem buildRoTable_eq_packRodataAddrsAux {ds : List RodataDef} {tbl : List RoEntry}
    {roSize : Nat} (h : buildRoTable ds = .ok (tbl, roSize))
    {base : Nat} (hdvd : ∀ d ∈ ds, d.align ∣ base) (h64 : base + roSize < 2 ^ 64) :
    ∃ roAddr,
      packRodataAddrsAux base ds = .ok (roAddr, base + roSize) ∧
      ∀ sym, roAddr sym = (lookupRoOff tbl sym).map fun off => BitVec.ofNat 64 (base + off) := by
  unfold buildRoTable at h
  split at h; · cases h
  simpa using buildRoTableAux_eq_packRodataAddrsAux base 0 ds tbl roSize h hdvd h64

/-- `0x8000_0000_0000_0000 ||| (idx <<< 3)` equals `fnHandle (UInt32.ofNat idx)` (`idx < 2^32`).
-/
private theorem fnHandle_eq_tag_or_shl {idx : Nat} (hlt : idx < 2 ^ 32) :
    ((0x8000000000000000 : UInt64) ||| (UInt64.ofNat idx <<< 3)) =
      fnHandle (UInt32.ofNat idx) := by
  unfold fnHandle fnHandleTag
  congr 2
  apply UInt64.toNat.inj
  rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]

private theorem find?_fnTableFrom_name (sym : Sym) :
    ∀ (k : Nat) (fns : List Fn),
      (fns.map Fn.name).contains sym = true →
      ∃ idx fn, k ≤ idx ∧ idx < k + fns.length ∧ fns[idx - k]? = some fn ∧
        fn.name = sym ∧
        lookupFnNameIdx (fnTableFrom k fns) sym = some idx
  | _, [], hc => by simp at hc
  | k, x :: xs, hc => by
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hc
    by_cases hEq : x.name = sym
    · refine ⟨k, x, Nat.le_refl _, by simp, by simp, hEq, ?_⟩
      dsimp only [lookupFnNameIdx, fnTableFrom, List.find?]
      simp [hEq]
    · rcases hc with h1 | h2
      · cases h1; exact absurd rfl hEq
      · rcases find?_fnTableFrom_name sym (k + 1) xs (by simpa using h2) with
          ⟨idx, fn, hk1, hlt, hget, hnm, hlu⟩
        refine ⟨idx, fn, by omega, by simp; omega, ?_, hnm, ?_⟩
        · rw [show idx - k = (idx - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
          exact hget
        · dsimp only [lookupFnNameIdx, fnTableFrom, List.find?]
          have hne : (x.name == sym) = false := beq_false_of_ne hEq
          simp only [hne]
          exact hlu

public theorem lookupFnNameIdx_of_contains (M : Module) (sym : Sym)
    (hcont : (M.fns.map Fn.name).contains sym = true) :
    ∃ idx fn, idx < M.fns.length ∧ M.fns[idx]? = some fn ∧ fn.name = sym ∧
      lookupFnNameIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) sym = some idx := by
  rcases find?_fnTableFrom_name sym 0 M.fns hcont with ⟨idx, fn, _, hlt, hget, hnm, hlu⟩
  rw [fnTable_eq]
  exact ⟨idx, fn, by omega, by simpa using hget, hnm, hlu⟩

private theorem lookupFnNameIdx_eq_of_getElem? {M : Module} (hnd : (M.fns.map Fn.name).Nodup)
    {idx : Nat} {fn : Fn} (hget : M.fns[idx]? = some fn) :
    lookupFnNameIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) fn.name =
      some idx := by
  have hmem : fn.name ∈ M.fns.map Fn.name :=
    List.mem_map.mpr ⟨fn, List.mem_of_getElem? hget, rfl⟩
  have hcont : (M.fns.map Fn.name).contains fn.name = true := by
    simp [List.contains_eq_mem, hmem]
  rcases lookupFnNameIdx_of_contains M fn.name hcont with ⟨idx', fn', _, hget', hnm', hlu⟩
  have hidxEq : idx = idx' := nodup_getElem?_inj hnd
    (by rw [List.getElem?_map, hget]; rfl)
    (by rw [List.getElem?_map, hget']; exact congrArg some hnm')
  rwa [hidxEq]

private theorem zipIdx_map_addrOfSym (sym : Sym) :
    ∀ (k : Nat) (fns : List Fn),
      k + fns.length ≤ 2 ^ 32 →
      (fns.map Fn.name).Nodup →
      ∀ (i : Nat) (fn : Fn), fns[i]? = some fn → fn.name = sym →
      ((((fns.zipIdx k).map fun (fn, idx) =>
          (fn.name, ((0x8000000000000000 : UInt64) ||| (UInt64.ofNat idx <<< 3)).toBitVec)).find?
        (·.1 == sym)).map Prod.snd) =
        some (fnHandle (UInt32.ofNat (k + i))).toBitVec
  | _, [], _, _, _, _, hget, _ => by simp at hget
  | k, x :: xs, h32, hnd, 0, fn, hget, hnm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; subst hnm
    simp only [List.zipIdx_cons, List.map_cons, List.find?, beq_self_eq_true, Option.map_some,
      Nat.add_zero]
    exact congrArg (fun u => some u.toBitVec)
      (fnHandle_eq_tag_or_shl (idx := k) (by simp at h32; omega))
  | k, x :: xs, h32, hnd, i + 1, fn, hget, hnm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hget
    have hmem : sym ∈ xs.map Fn.name := List.mem_map.mpr ⟨fn, List.mem_of_getElem? hget, hnm⟩
    have hne : x.name ≠ sym := fun he => hnd.1 (he ▸ hmem)
    have hbeq : (x.name == sym) = false := beq_false_of_ne hne
    simp only [List.zipIdx_cons, List.map_cons, List.find?, hbeq]
    have hih := zipIdx_map_addrOfSym sym (k + 1) xs (by simp at h32; omega) hnd.2 i fn hget hnm
    rwa [show k + 1 + i = k + (i + 1) by omega] at hih

private theorem zipIdx_map_symOfAddr (pc : BitVec 64) :
    ∀ (k : Nat) (fns : List Fn),
      k + fns.length ≤ 2 ^ 32 →
      ∀ (f : Sym),
      ((((fns.zipIdx k).map fun (fn, idx) =>
          (fn.name, ((0x8000000000000000 : UInt64) ||| (UInt64.ofNat idx <<< 3)).toBitVec)).find?
        (·.2 == pc)).map Prod.fst) = some f →
      ∃ i fn, i < fns.length ∧ fns[i]? = some fn ∧ fn.name = f ∧
        pc = (fnHandle (UInt32.ofNat (k + i))).toBitVec
  | _, [], _, _, h => by simp at h
  | k, x :: xs, h32, f, h => by
    simp only [List.zipIdx_cons, List.map_cons, List.find?] at h
    have hEqH := fnHandle_eq_tag_or_shl (idx := k) (by simp at h32; omega)
    cases hbeq : (((0x8000000000000000 : UInt64) ||| (UInt64.ofNat k <<< 3)).toBitVec == pc) with
    | true =>
      rw [hbeq] at h; simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hpc : ((0x8000000000000000 : UInt64) ||| (UInt64.ofNat k <<< 3)).toBitVec = pc :=
        beq_iff_eq.mp hbeq
      exact ⟨0, x, Nat.zero_lt_succ _, rfl, rfl, by rw [← hpc, hEqH, Nat.add_zero]⟩
    | false =>
      rw [hbeq] at h
      rcases zipIdx_map_symOfAddr pc (k + 1) xs (by simp at h32; omega) f h with
        ⟨i, fn, hi, hget, hnm, hpc⟩
      exact ⟨i + 1, fn, Nat.succ_lt_succ hi, hget, hnm, by
        rwa [show k + 1 + i = k + (i + 1) by omega] at hpc⟩

public theorem roCodeMap_ofModule_addrOfSym {M : Module} (h32 : M.fns.length < 2 ^ 32)
    (hnd : (M.fns.map Fn.name).Nodup) {idx : Nat} {fn : Fn} (hget : M.fns[idx]? = some fn) :
    (RoCodeMap.ofModule M).addrOfSym fn.name = some (fnHandle (UInt32.ofNat idx)).toBitVec := by
  dsimp only [RoCodeMap.ofModule]
  simpa using zipIdx_map_addrOfSym fn.name 0 M.fns (by omega) hnd idx fn hget rfl

public theorem roCodeMap_ofModule_symOfAddr {M : Module} (h32 : M.fns.length < 2 ^ 32)
    {pc : BitVec 64} {f : Sym} (h : (RoCodeMap.ofModule M).symOfAddr pc = some f) :
    ∃ idx fn, idx < M.fns.length ∧ M.fns[idx]? = some fn ∧ fn.name = f ∧
      pc = (fnHandle (UInt32.ofNat idx)).toBitVec := by
  dsimp only [RoCodeMap.ofModule] at h
  simpa using zipIdx_map_symOfAddr pc 0 M.fns (by omega) f h

/-! ## 4. `emitRo` Well-Formedness & Closure -/

private theorem collectGroupLblsRo_mem_bounds {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat)
    (lo hi : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) → (acc : List LblInfo) →
    lo ≤ curPc → curPc + QbeToRB64.sizeBlocksRo dctx' bodies ≤ hi →
    (∀ info ∈ acc, lo ≤ info.pc ∧ info.pc < hi) →
    ∀ info ∈ QbeToRB64.collectGroupLblsRo dctx' savedDepth bodies curPc acc,
      lo ≤ info.pc ∧ info.pc < hi
  | _, .nil, _, acc, _, _, hacc, info, hmem => hacc info hmem
  | _, .cons (ts := ts) b bs, curPc, acc, hlo, hhi, hacc, info, hmem => by
    dsimp only [QbeToRB64.collectGroupLblsRo] at hmem
    dsimp only [QbeToRB64.sizeBlocksRo] at hhi
    have hpos : 0 < QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b := rb64_sizeRo_pos _ b
    apply collectGroupLblsRo_mem_bounds dctx' savedDepth lo hi bs _ _
      (by omega) (by omega) _ info hmem
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only; exact ⟨hlo, by omega⟩
    · exact hacc x hx

private theorem pushTypes_len_ro {α : Type} :
    ∀ (ts acc : List α), (pushTypes ts acc).length = acc.length + ts.length
  | [], acc => by simp [pushTypes]
  | _ :: ts, acc => by
    dsimp only [pushTypes]; rw [pushTypes_len_ro ts _]; simp only [List.length_cons]; omega

private theorem slotOf_lt_ns_ro {depth i ns : Nat} (hi : i < depth) (hdp : depth ≤ ns)
    (h65 : ns < 65536) : (slotOf depth i).toNat < ns := by
  have := (slotOf_toNat hi (by omega)).2; omega

private theorem rb64_tgtInRange_ro {caller : RB64.FnInfo} {pc : Nat}
    (h1 : caller.entry.toNat ≤ pc) (h2 : pc < caller.entry.toNat + caller.codeLen.toNat)
    (h3 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    RB64.tgtInRange caller (UInt32.ofNat pc) = true := by
  dsimp only [RB64.tgtInRange, FastInterp.tgtInRange]
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

mutual
private theorem emitRo_wf (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fnTable : List FnEntry) (roTable : List RoEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    (base : Nat) → (ctx : RoCtx) → (Γ : List Ty) → (Δ : List (List Ty)) →
    (tf : TFlat rs) →
    ctx.fnTable = fnTable →
    ctx.roTable = roTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.sizeRo ctx.toDepth tf ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tflatFiRoSupported sigs fnNames roNames tf = true →
    tf.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTFlatRo ctx.toDepth tf ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emitRo base ctx tf)
  | base, ctx, Γ, Δ, .let_ (ts := ts) op k, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hop := emitOp_wf fns caller h65 ctx.depth op hsup.1
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenOp := rb64_emitOp_length ctx.depth op
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitOp ctx.depth op).length)
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ k hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) (by omega)
      (by rw [roCtx_pushDepth_toDepth, hlenOp]; omega) hlbls hsup.2 hwfc.2
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hop hih
  | base, ctx, Γ, Δ, .roAddr sym k, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hdep1 : ctx.depth + 1 ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hhd : AllWf fns caller [match lookupRoOff ctx.roTable sym with
        | some off => RB64.Instr.roAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat off)
        | none => RB64.Instr.trap] := by
      cases lookupRoOff ctx.roTable sym with
      | none => exact allWf_singleton rfl
      | some off =>
        have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          simp only [hu16, decide_eq_true_eq]; omega)
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + 1) (ctx.pushDepth 1) (i64 :: Γ) Δ k hft hrt
      (by simp [hlenG, RoCtx.pushDepth]) (by omega)
      (by rw [roCtx_pushDepth_toDepth]; omega) hlbls hsup.2 hwfc
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hhd hih
  | base, ctx, Γ, Δ, .fnAddr sym k, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hdep1 : ctx.depth + 1 ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hhd : AllWf fns caller [match lookupFnNameIdx ctx.fnTable sym with
        | some idx => RB64.Instr.movi (UInt16.ofNat ctx.depth) (fnHandle (UInt32.ofNat idx))
        | none => RB64.Instr.trap] := by
      cases lookupFnNameIdx ctx.fnTable sym with
      | none => exact allWf_singleton rfl
      | some idx =>
        have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          simp only [hu16, decide_eq_true_eq]; omega)
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + 1) (ctx.pushDepth 1) (i64 :: Γ) Δ k hft hrt
      (by simp [hlenG, RoCtx.pushDepth]) (by omega)
      (by rw [roCtx_pushDepth_toDepth]; omega) hlbls hsup.2 hwfc
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hhd hih
  | base, ctx, Γ, Δ, .load t a k, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hld := emitLoad_wf fns caller h65 ctx.depth t a
      (hlenG ▸ argInScope_of_checkArg hwfc.1) (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenLd := rb64_emitLoad_length ctx.depth t a
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitLoad ctx.depth t a).length)
      (ctx.pushDepth 1) (t :: Γ) Δ k hft hrt
      (by simp [hlenG, RoCtx.pushDepth]) (by omega)
      (by rw [roCtx_pushDepth_toDepth, hlenLd]; omega) hlbls hsup.2 hwfc.2
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hld hih
  | base, ctx, Γ, Δ, .store v a k, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hst := emitStore_wf fns caller h65 ctx.depth v a
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (hlenG ▸ argInScope_of_checkArg hwfc.1.2)
      (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenSt := rb64_emitStore_length ctx.depth v a
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitStore ctx.depth v a).length)
      ctx Γ Δ k hft hrt hlenG (by omega) (by rw [hlenSt]; omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hst hih
  | base, ctx, Γ, Δ, .call f (as := as) bs args k _,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hreqC : ctx.depth + max as.length bs.length ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpre := emitArgsTo_wf fns caller h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) (by omega) (by omega)
    rcases htbl f as bs hsup.1 with ⟨idx, callee, hidx, hidx32, hgetC, harC, hrcC⟩
    have hlenPre := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hcallOk : AllWf fns caller [match lookupFnIdx ctx.fnTable f as bs with
        | some i =>
          RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
        | none => RB64.Instr.trap] := by
      rw [hft, hidx]
      have hu32 : (UInt32.ofNat idx).toNat = idx := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
      have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
      exact allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        simp only [hu32, hgetC, hu16, harC, hrcC, Bool.and_eq_true, decide_eq_true_eq]
        omega)
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) (by omega)
      (by rw [roCtx_pushDepth_toDepth, hlenPre]; omega) hlbls hsup.2 hwfc.2
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append (allWf_append hpre hcallOk) hih
  | base, ctx, Γ, Δ, .callTable tbl (as := as) bs idx args k,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hreqC : ctx.depth + max (as.length + argImmCost idx) bs.length ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpreArgs := emitArgsTo_wf fns caller h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1.2) (by omega) (by omega)
    have hmat := materializeArg_wf_exact (fns := fns) h65 ctx.depth (ctx.depth + as.length) idx
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (by omega) (by omega)
    have hlenArgs := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hlenIdx := rb64_materializeArg_length ctx.depth (ctx.depth + as.length) idx
    let idxSlot := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).2.1
    have hcallOk : AllWf fns caller [match lookupCallTableIdx ctx.ctTable tbl as bs with
        | some tblIdx =>
          RB64.Instr.bcallt (UInt32.ofNat tblIdx) idxSlot
            (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
            (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
        | none => RB64.Instr.trap] := by
      cases lookupCallTableIdx ctx.ctTable tbl as bs with
      | none => exact allWf_singleton rfl
      | some tblIdx =>
        have hdU := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
        have haU := u16_toNat_ofNat_lt (by omega : as.length < 65536)
        have hbU := u16_toNat_ofNat_lt (by omega : bs.length < 65536)
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          simp only [hdU, haU, hbU, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hmat.2.1, by omega⟩, by omega⟩)
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length +
        (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).1.length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) (by omega)
      (by rw [roCtx_pushDepth_toDepth, hlenArgs, hlenIdx]; omega) hlbls hsup.2 hwfc.2
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append (allWf_append (allWf_append hpreArgs hmat.1) hcallOk) hih
  | base, ctx, Γ, Δ, .callInd fn (as := as) bs args k,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hreqC : ctx.depth + max (as.length + argImmCost fn) bs.length ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpreArgs := emitArgsTo_wf fns caller h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1.2) (by omega) (by omega)
    have hmat := materializeArg_wf_exact (fns := fns) h65 ctx.depth (ctx.depth + as.length) fn
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (by omega) (by omega)
    have hlenArgs := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hlenPtr := rb64_materializeArg_length ctx.depth (ctx.depth + as.length) fn
    let ptrSlot := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) fn).2.1
    have hdU := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
    have haU := u16_toNat_ofNat_lt (by omega : as.length < 65536)
    have hbU := u16_toNat_ofNat_lt (by omega : bs.length < 65536)
    have hcallOk : AllWf fns caller
        [RB64.Instr.bcalli ptrSlot (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)] :=
      allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        simp only [hdU, haU, hbU, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hmat.2.1, by omega⟩, by omega⟩)
    have hih := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length +
        (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) fn).1.length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) (by omega)
      (by rw [roCtx_pushDepth_toDepth, hlenArgs, hlenPtr]; omega) hlbls hsup.2 hwfc.2
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append (allWf_append (allWf_append hpreArgs hmat.1) hcallOk) hih
  | base, ctx, Γ, Δ, .stackalloc size align ts body k,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hdep1 : ctx.depth + 1 ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hreqBody : QbeToRB64.reqSlotsTFlatRo { depth := ctx.depth + 1, lbls := [ctx.depth] } body ≤
        caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hreqK : QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth ts.length) k ≤
        caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth ts.length) k
    let relOff := stackAlignUp ctx.stackOff align
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := base + 1 + QbeToRB64.sizeRo bodyDctx body
    let bodyCtx : RoCtx :=
      { ctx with
        depth := ctx.depth + 1
        lbls := [⟨donePc, ctx.depth, ts.length⟩]
        stackOff := relOff + size }
    have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
    have hhd : AllWf fns caller
        [RB64.Instr.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)] :=
      allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        simp only [hu16, decide_eq_true_eq]; omega)
    have hBody := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + 1) bodyCtx (i64 :: Γ) [ts] body hft hrt
      (by simp [hlenG, bodyCtx]) (by omega)
      (by
        dsimp only [RoCtx.toDepth] at hhi
        change base + 1 + QbeToRB64.sizeRo bodyDctx body ≤ _
        dsimp only [bodyDctx]; omega)
      (fun info hmem => by
        simp only [bodyCtx, List.mem_singleton] at hmem; subst hmem
        have hposK' : 0 < QbeToRB64.sizeRo
            (({ depth := ctx.depth, lbls := ctx.lbls.map (·.savedDepth) } : DepthCtx).pushDepth
              ts.length) k :=
          rb64_sizeRo_pos _ k
        dsimp only [RoCtx.toDepth] at hhi
        exact ⟨by dsimp only [donePc, bodyDctx]; omega, by dsimp only [donePc, bodyDctx]; omega⟩)
      hsup.1.2 hwfc.1 hreqBody
    have hK := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      donePc (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ k hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) (by dsimp only [donePc]; omega)
      (by
        rw [roCtx_pushDepth_toDepth]
        dsimp only [RoCtx.toDepth] at hhi ⊢
        dsimp only [donePc, bodyDctx]; omega)
      hlbls hsup.2 hwfc.2 (by rw [roCtx_pushDepth_toDepth]; exact hreqK)
    exact allWf_append (allWf_append hhd hBody) hK
  | base, ctx, Γ, Δ, .jnz (.imm true) t _, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl base ctx Γ Δ t
      hft hrt hlenG hlo hhi hlbls hsup.1 hwfc.1.2 hreq
  | base, ctx, Γ, Δ, .jnz (.imm false) _ e, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl base ctx Γ Δ e
      hft hrt hlenG hlo hhi hlbls hsup.2 hwfc.2 hreq
  | base, ctx, Γ, Δ, .jnz (.var i) t e, hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    have hdep : ctx.depth ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hreqE : QbeToRB64.reqSlotsTFlatRo ctx.toDepth e ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hreqT : QbeToRB64.reqSlotsTFlatRo ctx.toDepth t ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hposT := rb64_sizeRo_pos ctx.toDepth t
    have hi : i < ctx.depth := hlenG ▸ argInScope_of_checkArg hwfc.1.1
    have hsl := slotOf_lt_ns_ro hi hdep h65
    let szE := QbeToRB64.sizeRo ctx.toDepth e
    have htgt := rb64_tgtInRange_ro (caller := caller) (pc := base + 1 + szE)
      (by omega) (by omega) h32
    have hbrWf : (RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))).wf
        fns caller = true := by
      dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
      simp only [htgt, Bool.and_true, decide_eq_true_eq]
      exact hsl
    have hE := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + 1) ctx Γ Δ e hft hrt hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2 hreqE
    have hT := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + 1 + szE) ctx Γ Δ t hft hrt hlenG (by omega) (by omega) hlbls hsup.1 hwfc.1.2 hreqT
    exact allWf_append (allWf_append (allWf_singleton hbrWf) hE) hT
  | _, ctx, Γ, _, .jump j args, _, _, hlenG, _, _, hlbls, _, hwfc, hreq => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, RoCtx.toDepth] at hreq
    rw [listNatGet?_map_savedDepth] at hreq
    dsimp only [QbeToRB64.emitRo]
    cases hget : listLblGet? ctx.lbls j with
    | none => exact allWf_singleton rfl
    | some info =>
      rw [hget] at hreq; dsimp only [Option.map] at hreq
      rw [listLblGet?_eq_getElem?] at hget
      have hbd := hlbls info (List.mem_of_getElem? hget)
      exact emitJumpMoves_wf fns caller h65 ctx.depth info.savedDepth info.pc args
        (hlenG ▸ argsInScope_of_checkArgs hwfc.2) hreq
        (rb64_tgtInRange_ro hbd.1 hbd.2 h32)
  | _, ctx, Γ, _, .ret vs, _, _, hlenG, _, _, _, _, hwfc, hreq => by
    dsimp only [TFlat.wfCheck] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo] at hreq
    exact emitRet_wf fns caller h65 ctx.depth hrc vs (hlenG ▸ argsInScope_of_checkArgs hwfc) hreq
  | _, _, _, _, .exit _ _, _, _, _, _, _, _, _, _, _
  | _, _, _, _, .hlt, _, _, _, _, _, _, _, _, _ => allWf_singleton rfl
  | base, ctx, Γ, Δ, .group (sig := sig) bodies k,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiRoSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlatRo, QbeToRB64.sizeRo] at hreq hhi
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let ctx' := rb64GroupInnerCtxRo base ctx bodies k
    have hto : ctx'.toDepth = dctx' := rb64GroupInnerCtxRo_toDepth base ctx bodies k
    let kSize := QbeToRB64.sizeRo ctx'.toDepth k
    have hhi' : base + (kSize + QbeToRB64.sizeBlocksRo dctx' bodies) ≤
        caller.entry.toNat + caller.codeLen.toNat := by
      dsimp only [kSize]; rw [hto]; exact hhi
    have hlbls' : ∀ info ∈ ctx'.lbls,
        caller.entry.toNat ≤ info.pc ∧ info.pc < caller.entry.toNat + caller.codeLen.toNat := by
      have hkEq : QbeToRB64.sizeRo dctx' k = kSize := by dsimp only [kSize]; rw [hto]
      intro info hmem
      dsimp only [ctx', rb64GroupInnerCtxRo] at hmem
      exact collectGroupLblsRo_mem_bounds dctx' ctx.depth caller.entry.toNat
        (caller.entry.toNat + caller.codeLen.toNat) bodies (base + QbeToRB64.sizeRo dctx' k)
        ctx.lbls (by omega) (by rw [hkEq]; omega) hlbls info hmem
    have hK := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      base ctx' Γ (pushTypes sig Δ) k hft hrt hlenG hlo (by omega) hlbls' hsup.2 hwfc.2
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hB := emitBlocksRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + kSize) ctx' Γ (pushTypes sig Δ) bodies hft hrt hlenG (by omega)
      (by rw [hto]; omega) hlbls' hsup.1 hwfc.1
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hEmitEq : QbeToRB64.emitRo base ctx (.group bodies k) =
        QbeToRB64.emitRo base ctx' k ++ QbeToRB64.emitBlocksRo (base + kSize) ctx' bodies := by
      dsimp only [QbeToRB64.emitRo, kSize]; rw [hto]; rfl
    rw [hEmitEq]
    exact allWf_append hK hB

private theorem emitBlocksRo_wf (sigs : List SigEntry) (fnNames roNames : List Sym)
    (fnTable : List FnEntry) (roTable : List RoEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    {sig : List (List Ty)} → (base : Nat) → (ctx : RoCtx) →
    (Γ : List Ty) → (Δ : List (List Ty)) → (bodies : TBlocks rs sig) →
    ctx.fnTable = fnTable →
    ctx.roTable = roTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.sizeBlocksRo ctx.toDepth bodies ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tblocksFiRoSupported sigs fnNames roNames bodies = true →
    bodies.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTBlocksRo ctx.toDepth bodies ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emitBlocksRo base ctx bodies)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => allWf_nil
  | _, base, ctx, Γ, Δ, .cons (ts := ts) b bs,
      hft, hrt, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tblocksFiRoSupported, TBlocks.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTBlocksRo, QbeToRB64.sizeBlocksRo] at hreq hhi
    let szB := QbeToRB64.sizeRo (ctx.toDepth.pushDepth ts.length) b
    have hB := emitRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl base
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ b hft hrt
      (by rw [pushTypes_len_ro, hlenG]; rfl) hlo
      (by rw [roCtx_pushDepth_toDepth]; omega) hlbls hsup.1 hwfc.1
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenB : (QbeToRB64.emitRo base (ctx.pushDepth ts.length) b).length = szB := by
      rw [rb64_emitRo_length, roCtx_pushDepth_toDepth]
    have hBs := emitBlocksRo_wf sigs fnNames roNames fnTable roTable fns caller hrc h65 h32 htbl
      (base + szB) ctx Γ Δ bs hft hrt hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    dsimp only [QbeToRB64.emitBlocksRo]; rw [hlenB]
    exact allWf_append hB hBs
end

private theorem list_getLast?_append_right_ro {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_append,
    show xs.length + ys.length - 1 = xs.length + (ys.length - 1) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem rb64_emitJumpMoves_last_term_ro (depth dstBase tgtPc : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    QbeToRB64.emitJumpMoves depth dstBase tgtPc args ≠ [] ∧
      ∃ ins, (QbeToRB64.emitJumpMoves depth dstBase tgtPc args).getLast? = some ins ∧
        ins.isTerminator = true := by
  intro ts args
  dsimp only [QbeToRB64.emitJumpMoves]
  split <;> (
    refine ⟨by simp, RB64.Instr.jmp (UInt32.ofNat tgtPc), ?_, rfl⟩
    rw [list_getLast?_append_right_ro _ [RB64.Instr.jmp (UInt32.ofNat tgtPc)] (by simp)]; simp)

private theorem rb64_emitRet_last_term_ro (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) →
    QbeToRB64.emitRet depth vs ≠ [] ∧
      ∃ ins, (QbeToRB64.emitRet depth vs).getLast? = some ins ∧ ins.isTerminator = true
  | [], () => ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret 0, by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.var i, ()) =>
    ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (slotOf depth i),
      by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.imm _, ()) => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right_ro _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp
  | _ :: _ :: _, _ => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right_ro _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp

mutual
private theorem rb64_emitRo_last_isTerminator (base : Nat) (ctx : RoCtx) :
    {rs : List Ty} → (tf : TFlat rs) →
    QbeToRB64.emitRo base ctx tf ≠ [] ∧
      ∃ ins, (QbeToRB64.emitRo base ctx tf).getLast? = some ins ∧ ins.isTerminator = true
  | _, .let_ (ts := ts) op k => by
    have hk := rb64_emitRo_last_isTerminator
      (base + (QbeToRB64.emitOp ctx.depth op).length) (ctx.pushDepth ts.length) k
    refine ⟨by simp [QbeToRB64.emitRo, hk.1], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .roAddr _ k => by
    have hk := rb64_emitRo_last_isTerminator (base + 1) (ctx.pushDepth 1) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .fnAddr _ k => by
    have hk := rb64_emitRo_last_isTerminator (base + 1) (ctx.pushDepth 1) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .load t a k => by
    have hk := rb64_emitRo_last_isTerminator
      (base + (QbeToRB64.emitLoad ctx.depth t a).length) (ctx.pushDepth 1) k
    refine ⟨by simp [QbeToRB64.emitRo, hk.1], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .store v a k => by
    have hk := rb64_emitRo_last_isTerminator
      (base + (QbeToRB64.emitStore ctx.depth v a).length) ctx k
    refine ⟨by simp [QbeToRB64.emitRo, hk.1], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .call _ bs args k _ => by
    let pre := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    have hk := rb64_emitRo_last_isTerminator
      (base + pre.length + 1) (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .callTable _ (as := as) bs idx args k => by
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let preIdx := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).1
    have hk := rb64_emitRo_last_isTerminator
      (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .callInd fn (as := as) bs args k => by
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let prePtr := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) fn).1
    have hk := rb64_emitRo_last_isTerminator
      (base + preArgs.length + prePtr.length + 1) (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .stackalloc _ _ ts body k => by
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := base + 1 + QbeToRB64.sizeRo bodyDctx body
    have hk := rb64_emitRo_last_isTerminator donePc (ctx.pushDepth ts.length) k
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ hk.1]; exact hk.2
  | _, .jnz (.imm true) t _ => rb64_emitRo_last_isTerminator base ctx t
  | _, .jnz (.imm false) _ e => rb64_emitRo_last_isTerminator base ctx e
  | _, .jnz (.var _) t e => by
    have ht := rb64_emitRo_last_isTerminator (base + 1 + QbeToRB64.sizeRo ctx.toDepth e) ctx t
    refine ⟨by simp [QbeToRB64.emitRo], ?_⟩
    dsimp only [QbeToRB64.emitRo]; rw [list_getLast?_append_right_ro _ _ ht.1]; exact ht.2
  | _, .jump j args => by
    dsimp only [QbeToRB64.emitRo]
    cases listLblGet? ctx.lbls j with
    | none => exact ⟨by simp, .trap, by simp, rfl⟩
    | some info => exact rb64_emitJumpMoves_last_term_ro ctx.depth info.savedDepth info.pc args
  | _, .ret vs => rb64_emitRet_last_term_ro ctx.depth vs
  | _, .exit _ _ => ⟨by simp [QbeToRB64.emitRo], .trap, by simp [QbeToRB64.emitRo], rfl⟩
  | _, .hlt => ⟨by simp [QbeToRB64.emitRo], .trap, by simp [QbeToRB64.emitRo], rfl⟩
  | rs, .group (sig := sig) bodies k => by
    match sig, bodies with
    | [], .nil =>
      have hk := rb64_emitRo_last_isTerminator base
        (rb64GroupInnerCtxRo base ctx (TBlocks.nil (rs := rs)) k) k
      dsimp only [QbeToRB64.emitRo, QbeToRB64.emitBlocksRo]
      rw [List.append_nil]; exact hk
    | ts :: sig', .cons b bs =>
      let ctx' := rb64GroupInnerCtxRo base ctx (.cons (ts := ts) b bs) k
      let kSize := QbeToRB64.sizeRo ctx'.toDepth k
      have hb := rb64_emitBlocksRo_last_isTerminator (base + kSize) ctx'
        (.cons (ts := ts) b bs) (by simp)
      have hEmitEq : QbeToRB64.emitRo base ctx (.group (.cons (ts := ts) b bs) k) =
          QbeToRB64.emitRo base ctx' k ++
            QbeToRB64.emitBlocksRo (base + kSize) ctx' (.cons (ts := ts) b bs) := by
        dsimp only [QbeToRB64.emitRo, kSize]
        rw [rb64GroupInnerCtxRo_toDepth]; rfl
      rw [hEmitEq]
      refine ⟨fun h => absurd (List.append_eq_nil_iff.mp h).2 hb.1, ?_⟩
      rw [list_getLast?_append_right_ro _ _ hb.1]; exact hb.2

private theorem rb64_emitBlocksRo_last_isTerminator (base : Nat) (ctx : RoCtx) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) → sig ≠ [] →
    QbeToRB64.emitBlocksRo base ctx bodies ≠ [] ∧
      ∃ ins, (QbeToRB64.emitBlocksRo base ctx bodies).getLast? = some ins ∧
        ins.isTerminator = true
  | _, _, .nil, hne => absurd rfl hne
  | _, _, .cons (ts := ts) (sig := sig') b bs, _ => by
    let codeB := QbeToRB64.emitRo base (ctx.pushDepth ts.length) b
    have hb := rb64_emitRo_last_isTerminator base (ctx.pushDepth ts.length) b
    match sig', bs with
    | [], .nil => simpa [QbeToRB64.emitBlocksRo] using hb
    | ts2 :: sig2, .cons b2 bs2 =>
      have hrest := rb64_emitBlocksRo_last_isTerminator (base + codeB.length) ctx
        (.cons (ts := ts2) (sig := sig2) b2 bs2) (by simp)
      refine ⟨fun h => ?_, ?_⟩
      · dsimp only [QbeToRB64.emitBlocksRo] at h
        exact hb.1 (List.append_eq_nil_iff.mp h).1
      · rw [QbeToRB64.emitBlocksRo, list_getLast?_append_right_ro _ _ hrest.1]; exact hrest.2
end

/-! ## 5. Loop Specification, `compileModuleRo_wf`, `compileModuleRo_fn_info`, & `withLayout` -/

/-- Per-function compilation record produced by `QbeToRB64.compileModuleRo`. -/
private structure RB64CompiledRoFnSpec (R : RB64.Prog) (fnTable : List FnEntry)
    (roTable : List RoEntry)
    (ctTable : List CallTableKey) (idx : Nat) (fn : TFlatFn) (info : RB64.FnInfo) : Prop where
  getInfo : R.fns[idx]? = some info
  getName : R.fnNames[idx]? = some fn.name
  getSlab : R.fnStackBytes[idx]? = some (UInt32.ofNat (fnStackSlabBytes fn.body))
  slabLt32 : fnStackSlabBytes fn.body < 2 ^ 32
  codeLenPos : 0 < info.codeLen.toNat
  codeBounds : info.entry.toNat + info.codeLen.toNat ≤ R.code.size
  codeLt32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32
  arityEq : info.arity.toNat = fn.as.length
  retCountEq : info.retCount.toNat = fn.rs.length
  numSlotsEq : info.numSlots.toNat = QbeToRB64.fnReqSlotsRo fn
  arityLeSlots : info.arity.toNat ≤ info.numSlots.toNat
  reqSlotsLeSlots : QbeToRB64.reqSlotsTFlatRo { depth := fn.as.length, lbls := [] } fn.body ≤
    info.numSlots.toNat
  slotsLt65536 : info.numSlots.toNat < 65536
  codeAt : RB64CodeAtRo R info.entry.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable,
      roTable := roTable, stackOff := 0 } fn.body
  codeLenEq : info.codeLen.toNat =
    (QbeToRB64.emitRo info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable,
        roTable := roTable, stackOff := 0 } fn.body).length

private theorem getElem?_array_push_lt_ro {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  have hne : i ≠ arr.size := by omega
  simp [Array.getElem?_push, hne]

private theorem compileTFlatRoFnsLoop_spec (fnTable : List FnEntry) (roTable : List RoEntry)
    (ctTable : List CallTableKey) (callTables : Array (Array UInt32)) (roBase spInit : UInt64) :
    ∀ (rest : List TFlatFn) (codeAcc : Array RB64.Instr) (infoAcc : Array RB64.FnInfo)
      (nameAcc : Array String) (slabAcc : Array UInt32) {R : RB64.Prog},
    infoAcc.size = nameAcc.size →
    infoAcc.size = slabAcc.size →
    (∀ fn ∈ rest, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
    QbeToRB64.compileTFlatRoFnsLoop fnTable roTable ctTable callTables roBase spInit rest
      codeAcc infoAcc nameAcc slabAcc = .ok R →
    R.code.size < 2 ^ 32 ∧
    R.fns.size < 2 ^ 32 ∧
    R.callTables = callTables ∧
    R.callTables.size < 2 ^ 32 ∧
    R.roBase = roBase ∧
    R.spInit = spInit ∧
    R.fns.size = infoAcc.size + rest.length ∧
    R.fnNames.size = nameAcc.size + rest.length ∧
    R.fnStackBytes.size =
      (if infoAcc.size + rest.length = 0 then 0 else slabAcc.size + rest.length) ∧
    checkFnContigLoop R.fns infoAcc.size codeAcc.size = true ∧
    codeAcc.size ≤ R.code.size ∧
    (∀ i, i < codeAcc.size → R.code[i]? = codeAcc[i]?) ∧
    (∀ i, i < infoAcc.size →
      R.fns[i]? = infoAcc[i]? ∧ R.fnNames[i]? = nameAcc[i]? ∧ R.fnStackBytes[i]? = slabAcc[i]?) ∧
    (∀ j fn, j < rest.length → rest[j]? = some fn →
      ∃ info, RB64CompiledRoFnSpec R fnTable roTable ctTable (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, slabAcc, R, hszN, hszS, _, hloop => by
    dsimp only [QbeToRB64.compileTFlatRoFnsLoop] at hloop
    split at hloop; · cases hloop
    rename_i h32
    obtain rfl := Except.ok.inj hloop
    have h32' := bool_eq_true_of_not_eq_false h32
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h32'
    refine ⟨h32'.1.1, h32'.1.2, rfl, h32'.2, rfl, rfl, by simp, by simp, ?_, ?_,
      Nat.le_refl _, fun _ _ => rfl, ?_, fun j _ hj _ => by simp at hj⟩
    · by_cases h0 : infoAcc.size = 0
      · simp [h0, Array.isEmpty]
      · have hne : infoAcc.isEmpty = false := by simp [Array.isEmpty, h0]
        simp [h0, hne]
    · unfold checkFnContigLoop; simp
    · intro i hi
      have hne0 : infoAcc.size ≠ 0 := by omega
      have hne : infoAcc.isEmpty = false := by simp [Array.isEmpty, hne0]
      simp [hne]
  | fn :: rest, codeAcc, infoAcc, nameAcc, slabAcc, R, hszN, hszS, hlen65, hloop => by
    dsimp only [QbeToRB64.compileTFlatRoFnsLoop] at hloop
    have hfn65 := hlen65 fn List.mem_cons_self
    cases hstep : QbeToRB64.compileTFlatRoStep fnTable roTable codeAcc.size fn ctTable with
    | error e => rw [hstep] at hloop; cases hloop
    | ok res =>
      rw [hstep] at hloop
      rcases res with ⟨codeArr, info, nm, slb⟩
      dsimp only at hloop
      dsimp only [QbeToRB64.compileTFlatRoStep] at hstep
      split at hstep; · cases hstep
      rename_i hns
      split at hstep; · cases hstep
      rename_i hce
      cases hstep
      let numSlots := QbeToRB64.fnReqSlotsRo fn
      let slab := fnStackSlabBytes fn.body
      let ctx0 : RoCtx :=
        { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable,
          roTable := roTable, stackOff := 0 }
      let fnCode := QbeToRB64.emitRo codeAcc.size ctx0 fn.body
      have hns' : numSlots < 65536 := of_decide_eq_true (bool_eq_true_of_not_eq_false hns)
      have hceAll := bool_eq_true_of_not_eq_false hce
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hceAll
      have hce' : codeAcc.size + fnCode.length < 2 ^ 32 := hceAll.1
      have hslab32 : slab < 2 ^ 32 := hceAll.2
      let info0 : RB64.FnInfo := {
        entry := UInt32.ofNat codeAcc.size
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
      change QbeToRB64.compileTFlatRoFnsLoop fnTable roTable ctTable callTables roBase spInit rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name)
        (slabAcc.push (UInt32.ofNat slab)) = .ok R at hloop
      have hinfoEntry : info0.entry.toNat = codeAcc.size := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoLen : info0.codeLen.toNat = fnCode.length := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoArity : info0.arity.toNat = fn.as.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.1]
      have hinfoRet : info0.retCount.toNat = fn.rs.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.2]
      have hinfoSlots : info0.numSlots.toNat = numSlots := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hns']
      have hlenPos : 0 < fnCode.length := by
        change 0 < (QbeToRB64.emitRo codeAcc.size ctx0 fn.body).length
        rw [rb64_emitRo_length]; exact rb64_sizeRo_pos _ _
      have hih := compileTFlatRoFnsLoop_spec fnTable roTable ctTable callTables roBase spInit rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name)
        (slabAcc.push (UInt32.ofNat slab)) (by simp [hszN]) (by simp [hszS])
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hloop
      rcases hih with
        ⟨hc32, hf32, hctEq, hct32, hroEq, hspEq, hfLen, hnLen, hsLen, hcontigNext,
          hcodeLe, hcodeAt, hprev, hrest⟩
      have hszArr : (codeAcc ++ fnCode.toArray).size = codeAcc.size + fnCode.length := by simp
      have hidxInfo : infoAcc.size < (infoAcc.push info0).size := by simp
      have hpInfo : R.fns[infoAcc.size]? = some info0 := by
        rw [(hprev infoAcc.size hidxInfo).1, Array.getElem?_push_size]
      have hidxLtR : infoAcc.size < R.fns.size := by rw [hfLen, Array.size_push]; omega
      have hRfnEq : R.fns[infoAcc.size]'hidxLtR = info0 := by
        rw [Array.getElem?_eq_getElem hidxLtR] at hpInfo; exact Option.some.inj hpInfo
      have hcontigCur : checkFnContigLoop R.fns infoAcc.size codeAcc.size = true := by
        unfold checkFnContigLoop
        simp only [hidxLtR, ↓reduceDIte, hRfnEq, hinfoLen, hinfoEntry, hlenPos,
          beq_self_eq_true, Bool.true_and, decide_true]
        rw [Array.size_push] at hcontigNext
        rwa [hszArr] at hcontigNext
      refine ⟨hc32, hf32, hctEq, hct32, hroEq, hspEq,
        by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
        by rw [Array.size_push] at hnLen; simp only [List.length_cons]; omega,
        ?_, hcontigCur, by omega,
        fun i hi => by rw [hcodeAt i (by omega), Array.getElem?_append_left hi],
        fun i hi => by
          have hi' : i < (infoAcc.push info0).size := by rw [Array.size_push]; omega
          rcases hprev i hi' with ⟨h1, h2, h3⟩
          rw [getElem?_array_push_lt_ro _ _ hi] at h1
          rw [getElem?_array_push_lt_ro _ _ (hszN ▸ hi)] at h2
          rw [getElem?_array_push_lt_ro _ _ (hszS ▸ hi)] at h3
          exact ⟨h1, h2, h3⟩,
        fun j fn' hj hget => ?_⟩
      · simp only [Array.size_push] at hsLen
        have hne1 : ¬ (infoAcc.size + 1 + rest.length = 0) := by omega
        simp only [hne1, ↓reduceIte] at hsLen
        simp only [List.length_cons]
        rw [ite_eq_right (by omega)]; omega
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          have hpName : R.fnNames[infoAcc.size]? = some fn.name := by
            have hpn := (hprev infoAcc.size hidxInfo).2.1
            rw [hszN] at hpn; rw [hszN, hpn, Array.getElem?_push_size]
          have hpSlab : R.fnStackBytes[infoAcc.size]? = some (UInt32.ofNat slab) := by
            have hps := (hprev infoAcc.size hidxInfo).2.2
            rw [hszS] at hps; rw [hszS, hps, Array.getElem?_push_size]
          have hslice : RB64.CodeSliceAt R.code codeAcc.size fnCode := fun k hk => by
            rw [hcodeAt _ (by omega), Array.getElem?_append_right (Nat.le_add_right _ _)]
            simp [Nat.add_sub_cancel_left]
          refine ⟨info0, hpInfo, hpName, hpSlab, hslab32, by omega, by omega, by omega,
            hinfoArity, hinfoRet, hinfoSlots,
            by rw [hinfoArity, hinfoSlots]; exact Nat.le_max_left _ _,
            by rw [hinfoSlots]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
            by omega, ?_, ?_⟩
          · dsimp only [RB64CodeAtRo]; rw [hinfoEntry]; exact hslice
          · rw [hinfoEntry]; exact hinfoLen
        | succ j' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          simp only [List.getElem?_cons_succ] at hget
          rcases hrest j' fn' hj hget with ⟨info', hs'⟩
          have heq : (infoAcc.push info0).size + j' = infoAcc.size + (j' + 1) := by
            rw [Array.size_push]; omega
          rw [heq] at hs'
          exact ⟨info', hs'⟩

private theorem tflatFiRoSupported_of_checkTFlatRoErr (sigs : List SigEntry)
    (fnNames roNames : List Sym) (fnName : String) :
    {rs : List Ty} → (tf : TFlat rs) →
    checkTFlatRoErr sigs fnNames roNames fnName tf = .ok () →
    tflatFiRoSupported sigs fnNames roNames tf = true
  | _, .let_ _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .roAddr _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .fnAddr _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .load _ _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .store _ _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .call _ _ _ k _, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h
    · cases h
  | _, .callTable tbl (as := as) bs _ _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · cases h
    · rename_i hlen
      have hlen' : as.length < 65536 ∧ bs.length < 65536 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using bool_eq_true_of_not_eq_false hlen
      cases hfind : tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some f => rw [hfind] at h; cases h
      | none =>
        rw [hfind] at h
        have hall : tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) = true := by
          rw [List.all_eq_true]
          intro f hf
          have hne := List.find?_eq_none.mp hfind f hf
          simpa using hne
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hlen'.1, hlen'.2⟩, hall⟩,
          tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h⟩
  | _, .callInd _ (as := as) bs _ k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h
    · cases h
    · rename_i hlen
      have hlen' : as.length < 65536 ∧ bs.length < 65536 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using bool_eq_true_of_not_eq_false hlen
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlen'.1, hlen'.2⟩,
        tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h⟩
  | _, .stackalloc size align ts body k, h => by
    dsimp only [checkTFlatRoErr] at h; dsimp only [tflatFiRoSupported]
    split at h; · cases h
    rename_i hok
    split at h; · cases h
    rename_i hts
    dsimp only [bind, Except.bind] at h
    cases hb : checkTFlatRoErr sigs fnNames roNames fnName body with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h
      have hok' := bool_eq_true_of_not_eq_false hok
      have hts' := bool_eq_true_of_not_eq_false hts
      simp only [Bool.and_eq_true] at hts' ⊢
      exact ⟨⟨⟨⟨hok', hts'.1⟩, hts'.2⟩,
          tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName body hb⟩,
        tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h⟩
  | _, .jnz _ t e, h => by
    dsimp only [checkTFlatRoErr, bind, Except.bind] at h
    cases ht : checkTFlatRoErr sigs fnNames roNames fnName t with
    | error _ => rw [ht] at h; cases h
    | ok u =>
      cases u; rw [ht] at h; simp only [tflatFiRoSupported, Bool.and_eq_true]
      exact ⟨tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName t ht,
        tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName e h⟩
  | _, .jump _ _, _ | _, .ret _, _ | _, .hlt, _ | _, .exit _ _, _ => rfl
  | _, .group bodies k, h => by
    dsimp only [checkTFlatRoErr, bind, Except.bind] at h
    cases hb : checkTBlocksRoErr sigs fnNames roNames fnName bodies with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h; simp only [tflatFiRoSupported, Bool.and_eq_true]
      exact ⟨tblocksFiRoSupported_of_checkTBlocksRoErr sigs fnNames roNames fnName bodies hb,
        tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName k h⟩
where
  tblocksFiRoSupported_of_checkTBlocksRoErr (sigs : List SigEntry) (fnNames roNames : List Sym)
      (fnName : String) :
      {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
      checkTBlocksRoErr sigs fnNames roNames fnName bodies = .ok () →
      tblocksFiRoSupported sigs fnNames roNames bodies = true
    | _, _, .nil, _ => rfl
    | _, _, .cons b bs, h => by
      dsimp only [checkTBlocksRoErr, bind, Except.bind] at h
      cases hb : checkTFlatRoErr sigs fnNames roNames fnName b with
      | error _ => rw [hb] at h; cases h
      | ok u =>
        cases u; rw [hb] at h; simp only [tblocksFiRoSupported, Bool.and_eq_true]
        exact ⟨tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fnName b hb,
          tblocksFiRoSupported_of_checkTBlocksRoErr sigs fnNames roNames fnName bs h⟩

private theorem reifyCheckFnsRo_ok_iff (sigs : List SigEntry) (fnNames roNames : List Sym) :
    ∀ (fns : List Fn) (flatFns : List TFlatFn),
      reifyCheckFnsRo sigs fnNames roNames fns = .ok flatFns →
      flatFns = fns.map fnToTFlatFn ∧
      ∀ fn ∈ fns, fn.as.all tyFiSupported = true ∧
        fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiRoSupported sigs fnNames roNames (reifyFunc fn.body) = true
  | [], _, h => by
    dsimp only [reifyCheckFnsRo] at h; obtain rfl := Except.ok.inj h
    exact ⟨rfl, fun _ hm => by simp at hm⟩
  | fn :: rest, _, h => by
    dsimp only [reifyCheckFnsRo] at h
    cases h1 : reifyCheckFnRoErr sigs fnNames roNames fn with
    | error _ => rw [h1] at h; cases h
    | ok ff =>
      rw [h1] at h
      cases h2 : reifyCheckFnsRo sigs fnNames roNames rest with
      | error _ => rw [h2] at h; cases h
      | ok rest' =>
        rw [h2] at h; obtain rfl := Except.ok.inj h
        have hspec1 : ff = fnToTFlatFn fn ∧ fn.as.all tyFiSupported = true ∧
            fn.rs.all tyFiSupported = true ∧ fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
            (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
            tflatFiRoSupported sigs fnNames roNames (reifyFunc fn.body) = true := by
          dsimp only [reifyCheckFnRoErr] at h1
          cases hs : checkFnSigAndSlots fn.name fn.as fn.rs with
          | error _ => rw [hs] at h1; cases h1
          | ok u =>
            cases u; rw [hs] at h1; dsimp only at h1
            split at h1; · cases h1
            rename_i h3
            cases hchk : checkTFlatRoErr sigs fnNames roNames fn.name (reifyFunc fn.body) with
            | error _ => rw [hchk] at h1; cases h1
            | ok u' =>
              cases u'; rw [hchk] at h1; obtain rfl := Except.ok.inj h1
              dsimp only [checkFnSigAndSlots] at hs
              split at hs; · cases hs
              rename_i hs1
              split at hs; · cases hs
              rename_i hs2
              have hs1' := bool_eq_true_of_not_eq_false hs1
              have hs2' := bool_eq_true_of_not_eq_false hs2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1' hs2'
              exact ⟨rfl, hs1'.1, hs1'.2, hs2'.1, hs2'.2, bool_eq_true_of_not_eq_false h3,
                tflatFiRoSupported_of_checkTFlatRoErr sigs fnNames roNames fn.name _ hchk⟩
        obtain ⟨hEqRest, hSpecRest⟩ := reifyCheckFnsRo_ok_iff sigs fnNames roNames rest rest' h2
        refine ⟨by rw [hspec1.1, hEqRest, List.map_cons], fun g hg => ?_⟩
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hspec1.2
        · exact hSpecRest g hg

private theorem mapIdx_map_comp_ro {α β γ : Type _} (g : α → β) (f : Nat → β → γ) (xs : List α) :
    (xs.map g).mapIdx f = xs.mapIdx (fun i x => f i (g x)) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem compileModuleRo_meta_aux {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (h : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    let sigs := M.fns.map Fn.sig
    let fnNames := M.fns.map Fn.name
    let roNames := M.rodata.map RodataDef.name
    let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
    let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
    ∃ roTable roSize,
      buildRoTable M.rodata = .ok (roTable, roSize) ∧
      M.externs = [] ∧ spInit.toNat % 16 = 0 ∧ (R.fnNames.toList).Nodup ∧
      R.fnNames = (M.fns.map (·.name)).toArray ∧
      R.roBase = roBase ∧ R.spInit = spInit ∧
      (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiRoSupported sigs fnNames roNames (reifyFunc fn.body) = true) ∧
      R.code.size < 2 ^ 32 ∧ R.fns.size < 2 ^ 32 ∧
      R.callTables = resolveCallTables fnTable ctKeys ∧ R.callTables.size < 2 ^ 32 ∧
      R.fns.size = M.fns.length ∧ R.fnNames.size = M.fns.length ∧
      R.fnStackBytes.size = M.fns.length ∧
      checkFnContig R.fns = true ∧
      (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, RB64CompiledRoFnSpec R fnTable roTable ctKeys idx (fnToTFlatFn fn) info) := by
  dsimp only [QbeToRB64.compileModuleRo] at h
  split at h; · cases h
  rename_i hex
  split at h; · cases h
  rename_i hnd
  split at h; · cases h
  rename_i hsp16
  have hexEmpty : M.externs = [] := by
    have := bool_eq_true_of_not_eq_false hex
    cases h0 : M.externs <;> simp_all [List.isEmpty]
  have hnodup : M.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (bool_eq_true_of_not_eq_false hnd)
  have hspMod : spInit.toNat % 16 = 0 := by
    have hf : (spInit.toNat % 16 != 0) = false := Bool.eq_false_iff.mpr hsp16
    simpa [bne] using hf
  cases hro : buildRoTable M.rodata with
  | error _ => rw [hro] at h; cases h
  | ok roPair =>
    rcases roPair with ⟨roTable, roSize⟩
    rw [hro] at h; dsimp only at h
    let sigs := M.fns.map Fn.sig
    let fnNames := M.fns.map Fn.name
    let roNames := M.rodata.map RodataDef.name
    cases hrf : reifyCheckFnsRo sigs fnNames roNames M.fns with
    | error _ => rw [hrf] at h; cases h
    | ok flatFns =>
      rw [hrf] at h; dsimp only at h
      obtain ⟨hFlatEq, hallSpec⟩ := reifyCheckFnsRo_ok_iff sigs fnNames roNames M.fns flatFns hrf
      have htblEq :
          flatFns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
            M.fns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) := by
        rw [hFlatEq, mapIdx_map_comp_ro]; rfl
      have hctKeysEq : collectFnsCallTables flatFns =
          collectFnsCallTables (M.fns.map fnToTFlatFn) := by
        rw [hFlatEq]
      have hloop := compileTFlatRoFnsLoop_spec
        (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) roTable
        (collectFnsCallTables flatFns)
        (resolveCallTables (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          (collectFnsCallTables flatFns))
        roBase spInit flatFns #[] #[] #[] #[] rfl rfl
        (fun ff hm => by
          rw [hFlatEq] at hm
          obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
          exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩) h
      rcases hloop with
        ⟨hc32, hf32, hctEq, hct32, hroEq, hspEq, hfLen, hnLen, hsLen, hcontig, _, _, _, hspec⟩
      have hfLen' : R.fns.size = M.fns.length := by
        rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
      have hnLen' : R.fnNames.size = M.fns.length := by
        rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
      have hsLen' : R.fnStackBytes.size = M.fns.length := by
        simp only [hsLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
        by_cases h0 : M.fns.length = 0 <;> simp [h0]
      have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
          ∃ info, RB64CompiledRoFnSpec R
            (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
            roTable (collectFnsCallTables (M.fns.map fnToTFlatFn))
            idx (fnToTFlatFn fn) info := by
        intro idx fn hi hget
        have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
          rw [hFlatEq, List.getElem?_map, hget]; rfl
        have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
        rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
        rw [Array.size_empty, Nat.zero_add, htblEq, hctKeysEq] at hs
        exact ⟨info, hs⟩
      have hnamesList : R.fnNames.toList = M.fns.map Fn.name := by
        apply List.ext_getElem?; intro i
        rw [Array.getElem?_toList]
        by_cases hi : i < M.fns.length
        · have hfg := List.getElem?_eq_getElem hi
          rcases hspec' i M.fns[i] hi hfg with ⟨_, hs⟩
          rw [hs.getName, List.getElem?_map, hfg]; rfl
        · rw [Array.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      have hnamesArr : R.fnNames = (M.fns.map (·.name)).toArray := by
        rw [← hnamesList, Array.toArray_toList]
      have hnodupNames : (R.fnNames.toList).Nodup := by
        rw [hnamesList]
        dsimp only [Module.namesNodup, Module.names] at hnodup
        rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
        exact hnodup
      rw [htblEq, hctKeysEq] at hctEq
      exact ⟨roTable, roSize, rfl, hexEmpty, hspMod, hnodupNames, hnamesArr, hroEq, hspEq,
        hallSpec, hc32, hf32, hctEq, hct32, hfLen', hnLen', hsLen', hcontig, hspec'⟩

private theorem namesNodup_of_nodup_ro : ∀ {l : List String}, l.Nodup → namesNodup l = true
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨hnd.1, namesNodup_of_nodup_ro hnd.2⟩

private theorem wfRange_of_all_ro {code : Array RB64.Instr} {fns : Array RB64.FnInfo}
    {caller : RB64.FnInfo} :
    ∀ (xs : List RB64.Instr) (start : Nat),
      RB64.CodeSliceAt code start xs →
      (∀ ins ∈ xs, ins.wf fns caller = true) →
      RB64.wfRange code fns caller start xs.length = true
  | [], _, _, _ => rfl
  | x :: xs, start, hslice, hall => by
    have hx : code[start]? = some x := RB64.codeSliceAt_head hslice
    have hwfX : x.wf fns caller = true := hall x List.mem_cons_self
    have htail : RB64.CodeSliceAt code (start + 1) xs := (RB64.codeSliceAt_cons.mp hslice).2
    have hrec := wfRange_of_all_ro xs (start + 1) htail
      (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, RB64.wfRange, hx, hwfX, hrec, Bool.true_and]

private theorem getElem_eq_of_nodup_ro {l : List String} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem findIdx?_loop_eq_ro : ∀ {arr : Array String} {x : String} {k idx : Nat},
    arr.toList.Nodup → k ≤ idx → idx < arr.size → arr[idx]? = some x →
    Array.findIdx?.loop (· == x) arr k = some idx := by
  intro arr x k idx hnd hk hlt hget
  have hdiff : ∀ d, idx = k + d → Array.findIdx?.loop (· == x) arr k = some idx := by
    intro d
    induction d generalizing k with
    | zero =>
      intro hd; subst hd; rw [Array.findIdx?.loop]; simp only [hlt, dite_true]
      have hkx : arr[idx] = x := by
        rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      simp [hkx]
    | succ d' ih =>
      intro hd; rw [Array.findIdx?.loop]; have hklt : k < arr.size := by omega
      simp only [hklt, dite_true]
      have hne : arr[k] ≠ x := by
        intro heq
        have hidxget : arr[idx] = x := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        have hdup : arr.toList[k] = arr.toList[idx] := by
          simp only [Array.getElem_toList]; exact heq.trans hidxget.symm
        have := getElem_eq_of_nodup_ro hnd (by simpa using hklt) (by simpa using hlt) hdup; omega
      have hbeq : (arr[k] == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) (by omega)
  exact hdiff (idx - k) (by omega)

/-- Full structural well-formedness, closure, function names, and per-function slot bounds of
`QbeToRB64.compileModuleRo`. -/
public theorem compileModuleRo_wf {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    R.wf = true ∧
    R.closed = true ∧
    R.fnNames = (M.fns.map (·.name)).toArray ∧
    R.roBase = roBase ∧
    R.spInit = spInit ∧
    spInit.toNat % 16 = 0 ∧
    ∀ {g : Fn}, g ∈ M.fns →
      ∃ (idx : Nat) (info : RB64.FnInfo),
        R.findFn g.name = some idx ∧
        R.fns[idx]? = some info ∧
        info.arity.toNat = g.as.length ∧
        info.retCount.toNat = g.rs.length ∧
        info.numSlots.toNat < 65536 := by
  rcases compileModuleRo_meta_aux hc with
    ⟨roTable, _, _, _, hspMod, hnodupNames, hnamesArr, hroEq, hspEq,
      hallSpec, hc32, hf32, _, _, hfLen, hnLen, _, _, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnNames := M.fns.map Fn.name
  let roNames := M.rodata.map RodataDef.name
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
  have htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        R.fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length := by
    intro f as bs hany
    rcases lookupFn_eq_lookupFnIdx M f as bs hany with ⟨idx, fn, hlt, hget, _, hlu, h1, h2, _⟩
    rcases hspec idx fn hlt hget with ⟨callee, hs⟩
    exact ⟨idx, callee, hlu, by omega, hs.getInfo,
      hs.arityEq.trans (congrArg List.length h1),
      hs.retCountEq.trans (congrArg List.length h2)⟩
  have hallFnProp : ∀ idx (hi : idx < R.fns.size),
      let info := R.fns[idx]
      0 < info.codeLen.toNat ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true ∧
      RB64.FnInfo.closed R.code info = true := by
    intro idx hi
    have hiM : idx < M.fns.length := by omega
    have hfnGet : M.fns[idx]? = some M.fns[idx] := List.getElem?_eq_getElem hiM
    rcases hspec idx M.fns[idx] hiM hfnGet with ⟨info, hs⟩
    dsimp only [fnToTFlatFn] at hs
    have hgetI : R.fns[idx] = info := by
      have := hs.getInfo; rw [Array.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    dsimp only; rw [hgetI]
    have hmemFn : M.fns[idx] ∈ M.fns := List.getElem_mem hiM
    have hfnSpec := hallSpec M.fns[idx] hmemFn
    let ctx0 : RoCtx :=
      { depth := M.fns[idx].as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys,
        roTable := roTable, stackOff := 0 }
    let xs := QbeToRB64.emitRo info.entry.toNat ctx0 (reifyFunc M.fns[idx].body)
    have hCodeLenXs : info.codeLen.toNat = xs.length := hs.codeLenEq
    have hEmit := emitRo_wf sigs fnNames roNames fnTable roTable R.fns info hs.retCountEq
      hs.slotsLt65536 hs.codeLt32 htbl info.entry.toNat ctx0 (pushTypes M.fns[idx].as []) []
      (reifyFunc M.fns[idx].body) rfl rfl (by simp [ctx0, pushTypes_len_ro]) (Nat.le_refl _)
      (by rw [← rb64_emitRo_length info.entry.toNat ctx0, ← hCodeLenXs]; exact Nat.le_refl _)
      (fun _ hm => by cases hm) hfnSpec.2.2.2.2.2 hfnSpec.2.2.2.2.1 hs.reqSlotsLeSlots
    have hCodeAtXs : RB64.CodeSliceAt R.code info.entry.toNat xs := hs.codeAt
    have hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
      rw [hCodeLenXs]
      exact wfRange_of_all_ro xs info.entry.toNat hCodeAtXs hEmit
    have hclosed : RB64.FnInfo.closed R.code info = true := by
      dsimp only [RB64.FnInfo.closed]
      have hlast := rb64_emitRo_last_isTerminator info.entry.toNat ctx0 (reifyFunc M.fns[idx].body)
      rcases hlast.2 with ⟨ins, hins, hterm⟩
      rw [List.getLast?_eq_getElem?] at hins
      have hpos : 0 < xs.length := by rw [← hCodeLenXs]; exact hs.codeLenPos
      have hget : R.code[info.entry.toNat + (xs.length - 1)]? = xs[xs.length - 1]? :=
        hCodeAtXs (xs.length - 1) (by omega)
      rw [hins] at hget
      rw [hCodeLenXs, show info.entry.toNat + xs.length - 1 = info.entry.toNat + (xs.length - 1)
        by omega, hget]
      exact hterm
    exact ⟨hs.codeLenPos, hs.codeBounds, hs.arityLeSlots, hwfr, hclosed⟩
  refine ⟨?_, ?_, hnamesArr, hroEq, hspEq, hspMod, ?_⟩
  · dsimp only [RB64.Prog.wf]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true]
    refine ⟨⟨⟨⟨hfLen.trans hnLen.symm, hc32⟩, hf32⟩, namesNodup_of_nodup_ro hnodupNames⟩,
      fun idx hi => ?_⟩
    have hp := hallFnProp idx hi
    exact ⟨⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩, hp.2.2.2.1⟩
  · dsimp only [RB64.Prog.closed]
    rw [Array.all_eq_true]
    exact fun idx hi => (hallFnProp idx hi).2.2.2.2
  · intro g hg
    rcases List.getElem_of_mem hg with ⟨idx, hlt, hfeq⟩
    have hget : M.fns[idx]? = some g := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
    rcases hspec idx g hlt hget with ⟨info, hs⟩
    have hfind : R.findFn g.name = some idx := by
      dsimp only [RB64.Prog.findFn, Array.findIdx?]
      exact findIdx?_loop_eq_ro hnodupNames (Nat.zero_le idx) (by omega) hs.getName
    exact ⟨idx, info, hfind, hs.getInfo, hs.arityEq, hs.retCountEq, hs.slotsLt65536⟩

/-- Detailed per-function metadata extracted from `QbeToRB64.compileModuleRo`. -/
public theorem compileModuleRo_fn_info {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∃ roTable roSize idx info,
      buildRoTable M.rodata = .ok (roTable, roSize) ∧
      M.fns[idx]? = some fn ∧
      R.fns[idx]? = some info ∧
      R.fnNames[idx]? = some fn.name ∧
      R.findFn fn.name = some idx ∧
      R.fnStackBytes[idx]? = some (UInt32.ofNat (fnStackSlabBytes (reifyFunc fn.body))) ∧
      fnStackSlabBytes (reifyFunc fn.body) < 2 ^ 32 ∧
      tflatFiRoSupported (M.fns.map Fn.sig) (M.fns.map Fn.name)
        (M.rodata.map RodataDef.name) (reifyFunc fn.body) = true ∧
      info.codeLen.toNat = QbeToRB64.sizeRo { depth := fn.as.length, lbls := [] }
        (reifyFunc fn.body) ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 ∧
      info.arity.toNat = fn.as.length ∧
      info.retCount.toNat = fn.rs.length ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      info.numSlots.toNat < 65536 ∧
      QbeToRB64.reqSlotsTFlatRo { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ≤
        info.numSlots.toNat ∧
      RB64CodeAtRo R info.entry.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
          ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn),
          roTable := roTable, stackOff := 0 }
        (reifyFunc fn.body) := by
  rcases compileModuleRo_meta_aux hc with
    ⟨roTable, roSize, hro, _, _, hnodupNames, _, _, _, hallSpec, _, _, _, _, _, hnLen, _, _, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hfnGet : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hfnGet with ⟨info, hs⟩
  have hsup := hallSpec fn hfn
  have hfind : R.findFn fn.name = some idx := by
    dsimp only [RB64.Prog.findFn, Array.findIdx?]
    exact findIdx?_loop_eq_ro hnodupNames (Nat.zero_le idx) (by omega) hs.getName
  exact ⟨roTable, roSize, idx, info, hro, hfnGet, hs.getInfo, hs.getName, hfind,
    hs.getSlab, hs.slabLt32, hsup.2.2.2.2.2,
    by rw [hs.codeLenEq, rb64_emitRo_length]; rfl,
    hs.codeBounds, hs.codeLt32, hs.arityEq, hs.retCountEq, hs.arityLeSlots,
    hs.slotsLt65536, hs.reqSlotsLeSlots, hs.codeAt⟩

private theorem compileModuleRo_roTable {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    ∃ roTable roSize, buildRoTable M.rodata = .ok (roTable, roSize) := by
  rcases compileModuleRo_meta_aux hc with ⟨roTable, roSize, hro, _⟩
  exact ⟨roTable, roSize, hro⟩

public theorem compileModuleRo_callTables_eq {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    R.callTables =
      resolveCallTables (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ∧
    R.callTables.size < 2 ^ 32 := by
  rcases compileModuleRo_meta_aux hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hctEq, hct32, _⟩
  exact ⟨hctEq, hct32⟩

public theorem compileModuleRo_namesNodup {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) : (M.fns.map Fn.name).Nodup := by
  rcases compileModuleRo_meta_aux hc with ⟨_, _, _, _, _, hnodup, hnamesArr, _⟩
  have hEq : R.fnNames.toList = M.fns.map Fn.name := by rw [hnamesArr]
  rwa [← hEq]

public theorem compileModuleRo_fns_size {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    R.fns.size = M.fns.length ∧ R.fnStackBytes.size = M.fns.length ∧ R.fns.size < 2 ^ 32 := by
  rcases compileModuleRo_meta_aux hc with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hf32, _, _, hfLen, _, hsLen, _⟩
  exact ⟨hfLen, hsLen, hf32⟩

public theorem compileModuleRo_stackActive {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) (hne : M.fns ≠ []) :
    R.stackActive = true ∧ R.fnStackBytes.size = R.fns.size ∧ checkFnContig R.fns = true := by
  rcases compileModuleRo_meta_aux hc with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfLen, _, hsLen, hcontig, _⟩
  have hpos : 0 < M.fns.length := List.length_pos_iff.mpr hne
  have hneEmpty : (!R.fnStackBytes.isEmpty) = true := by
    have hne0 : R.fnStackBytes.size ≠ 0 := by omega
    simp [Array.isEmpty, hne0]
  refine ⟨?_, by omega, hcontig⟩
  unfold RB64.Prog.stackActive stackLayoutOk
  simp [hneEmpty, hcontig, hfLen, hsLen]

public theorem compileModuleRo_roBase {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) : R.roBase = roBase :=
  (compileModuleRo_wf hc).2.2.2.1

public theorem compileModuleRo_spInit {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) :
    R.spInit = spInit ∧ spInit.toNat % 16 = 0 :=
  ⟨(compileModuleRo_wf hc).2.2.2.2.1, (compileModuleRo_wf hc).2.2.2.2.2.1⟩

private theorem compileTFlatRoFnsLoop_withLayout (fnTable : List FnEntry) (roTable : List RoEntry)
    (ctTable : List CallTableKey) (callTables : Array (Array UInt32))
    (ro1 sp1 ro2 sp2 : UInt64) :
    ∀ (rest : List TFlatFn) (cA : Array RB64.Instr) (iA : Array RB64.FnInfo)
      (nA : Array String) (sA : Array UInt32) {R : RB64.Prog},
      QbeToRB64.compileTFlatRoFnsLoop fnTable roTable ctTable callTables ro1 sp1 rest
        cA iA nA sA = .ok R →
      QbeToRB64.compileTFlatRoFnsLoop fnTable roTable ctTable callTables ro2 sp2 rest
        cA iA nA sA = .ok (R.withLayout ro2 sp2)
  | [], _, _, _, _, R, h => by
    dsimp only [QbeToRB64.compileTFlatRoFnsLoop] at h ⊢
    split at h; · cases h
    next h32 =>
      rw [ite_eq_right h32]
      cases h; rfl
  | fn :: rest, cA, iA, nA, sA, R, h => by
    dsimp only [QbeToRB64.compileTFlatRoFnsLoop] at h ⊢
    cases hs : QbeToRB64.compileTFlatRoStep fnTable roTable cA.size fn ctTable with
    | error _ => rw [hs] at h; cases h
    | ok res =>
      rcases res with ⟨_, _, _, _⟩
      rw [hs] at h; dsimp only at h ⊢
      exact compileTFlatRoFnsLoop_withLayout fnTable roTable ctTable callTables ro1 sp1 ro2 sp2
        rest _ _ _ _ h

/-- Position independence of `compileModuleRo`: relocating `(roBase, spInit)` produces the exact
same bytecode with updated layout metadata (`R.withLayout roBase2 spInit2`). -/
private theorem compileModuleRo_withLayout {M : Module} {roBase1 spInit1 roBase2 spInit2 : UInt64}
    {R : RB64.Prog} (hc : QbeToRB64.compileModuleRo M roBase1 spInit1 = .ok R)
    (hsp2 : spInit2.toNat % 16 = 0) :
    QbeToRB64.compileModuleRo M roBase2 spInit2 = .ok (R.withLayout roBase2 spInit2) := by
  dsimp only [QbeToRB64.compileModuleRo] at hc ⊢
  split at hc; · cases hc
  next h1 =>
  rw [ite_eq_right h1]
  split at hc; · cases hc
  next h2 =>
  rw [ite_eq_right h2]
  split at hc; · cases hc
  have hsp2F : (spInit2.toNat % 16 != 0) = false := by simp [bne, hsp2]
  simp only [hsp2F, Bool.false_eq_true, ↓reduceIte]
  cases hro : buildRoTable M.rodata with
  | error _ => rw [hro] at hc; cases hc
  | ok pair =>
    rcases pair with ⟨roTable, roSize⟩
    rw [hro] at hc; dsimp only at hc ⊢
    cases hrf : reifyCheckFnsRo (M.fns.map Fn.sig) (M.fns.map Fn.name)
        (M.rodata.map RodataDef.name) M.fns with
    | error _ => rw [hrf] at hc; cases hc
    | ok flatFns =>
      rw [hrf] at hc; dsimp only at hc ⊢
      exact compileTFlatRoFnsLoop_withLayout _ _ _ _ _ _ roBase2 spInit2 flatFns #[] #[] #[] #[] hc

end LeanQbe.T.FastInterp.RB64
