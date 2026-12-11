/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CompileStack
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.ProgClosed
import LeanQbe.T.FlatDirectLemmas

/-!
# Layout, Well-Formedness, Closure, and Stack Metadata for `compileStack`

Proves (`<= std3`, zero `sorry`):
* `stackAlignUp_ge`, `stackAlignUp_mod`, `tflatMaxStackBytes_ge`, `fnStackSlabBytes_mod16`.
* `emitStack_length : (emitStack base ctx spCur tf).length = sizeStack ctx.toDepth tf` and
  `sizeStack_pos`.
* `CodeAtStack` sub-term and group-block PC layout lemmas (including `codeAtStack_stackalloc`).
* `compileStack_wf`, `compileStack_closed`, `compileStack_fnCover`, `compileStack_stackActive`,
  `compileStack_spInit`, `compileStack_fn_info`, and `compileStack_callTables_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Stack Alignment & High-Water-Mark Slab Bounds -/

theorem stackAlignUp_ge {off align : Nat} (ha : 0 < align) : off ≤ stackAlignUp off align := by
  dsimp only [stackAlignUp]
  have hmod := Nat.div_add_mod (off + align - 1) align
  have hlt := Nat.mod_lt (off + align - 1) ha
  rw [Nat.mul_comm]
  omega

theorem stackAlignUp_mod {off align : Nat} : stackAlignUp off align % align = 0 :=
  Nat.mul_mod_left _ _

theorem stackAlignUp_dvd {off align : Nat} : align ∣ stackAlignUp off align :=
  Nat.dvd_mul_left align _

mutual
theorem tflatMaxStackBytes_ge (spCur : Nat) :
    {rs : List Ty} → (tf : TFlat rs) → spCur ≤ tflatMaxStackBytes spCur tf
  | _, .let_ _ k | _, .roAddr _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _
  | _, .callTable _ _ _ _ k => tflatMaxStackBytes_ge spCur k
  | _, .stackalloc _ _ _ _ k =>
    Nat.le_trans (tflatMaxStackBytes_ge spCur k) (Nat.le_max_right _ _)
  | _, .jnz _ t _ =>
    Nat.le_trans (tflatMaxStackBytes_ge spCur t) (Nat.le_max_left _ _)
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => Nat.le_refl spCur
  | _, .group _ k =>
    Nat.le_trans (tflatMaxStackBytes_ge spCur k) (Nat.le_max_right _ _)

theorem tblocksMaxStackBytes_ge (spCur : Nat) :
    {rs : List Ty} → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
      spCur ≤ tblocksMaxStackBytes spCur bs
  | _, _, .nil => Nat.le_refl spCur
  | _, _, .cons _ bs =>
    Nat.le_trans (tblocksMaxStackBytes_ge spCur bs) (Nat.le_max_right _ _)
end

theorem fnStackSlabBytes_mod16 {rs : List Ty} (tf : TFlat rs) :
    fnStackSlabBytes tf % 16 = 0 :=
  stackAlignUp_mod

theorem fnStackSlabBytes_ge {rs : List Ty} (tf : TFlat rs) :
    tflatMaxStackBytes 0 tf ≤ fnStackSlabBytes tf :=
  stackAlignUp_ge (by decide)

theorem prefixStackBytes_mono (slabs : Array UInt32) :
    ∀ {a b : Nat}, a ≤ b → prefixStackBytes slabs a ≤ prefixStackBytes slabs b := by
  intro a b hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => dsimp only [prefixStackBytes]; omega

/-! ## 2. Exact Emission Length (`emitStack_length`), Positivity, and `CodeAtStack` -/

theorem collectGroupLblsStack_map_savedDepth {rs : List Ty} (dctx' : DepthCtx) (sd : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (collectGroupLblsStack dctx' sd bodies pc acc).map (·.savedDepth) =
      pushGroupDepths sd sig (acc.map (·.savedDepth))
  | _, .nil, _, _ => rfl
  | _, .cons _ bs, _, acc => by
    dsimp only [collectGroupLblsStack, pushGroupDepths]
    exact collectGroupLblsStack_map_savedDepth dctx' sd bs _ _

theorem collectGroupLblsStack_append {rs : List Ty} (dctx' : DepthCtx) (sd : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    collectGroupLblsStack dctx' sd bodies pc acc =
      collectGroupLblsStack dctx' sd bodies pc [] ++ acc
  | _, .nil, _, acc => by simp [collectGroupLblsStack]
  | _, .cons (ts := ts) b bs, pc, acc => by
    dsimp only [collectGroupLblsStack]
    let info : LblInfo := ⟨pc, sd, ts.length⟩
    rw [collectGroupLblsStack_append dctx' sd bs _ (info :: acc),
        collectGroupLblsStack_append dctx' sd bs _ [info]]
    simp only [List.append_assoc, List.singleton_append]

theorem collectGroupLblsStack_length {rs : List Ty} (dctx' : DepthCtx) (sd : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (collectGroupLblsStack dctx' sd bodies pc acc).length = acc.length + sig.length
  | _, .nil, _, acc => by simp [collectGroupLblsStack]
  | _, .cons _ bs, _, acc => by
    dsimp only [collectGroupLblsStack]
    rw [collectGroupLblsStack_length dctx' sd bs _ _]
    simp only [List.length_cons]; omega

private theorem listLblGet?_map_s : ∀ (l : List LblInfo) (j : Nat),
    listNatGet? (l.map (·.savedDepth)) j = (listLblGet? l j).map (·.savedDepth)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listLblGet?_map_s xs k

mutual
theorem emitStack_length (base : Nat) (ctx : Ctx) (spCur : Nat) :
    {rs : List Ty} → (tf : TFlat rs) →
    (emitStack base ctx spCur tf).length = sizeStack ctx.toDepth tf
  | _, .let_ (ts := ts) op k => by
    rw [emitStack, sizeStack]
    rw [List.length_append, emitOp_length ctx.depth op,
      emitStack_length _ (ctx.pushDepth ts.length) spCur k, ctx_pushDepth_toDepth]
  | _, .roAddr _ _ => rfl
  | _, .load t a k => by
    rw [emitStack, sizeStack]
    rw [List.length_append, emitLoad_length,
      emitStack_length _ (ctx.pushDepth 1) spCur k, ctx_pushDepth_toDepth]
  | _, .store v a k => by
    rw [emitStack, sizeStack]
    rw [List.length_append, emitStore_length, emitStack_length _ ctx spCur k]
  | _, .call f bs args k _ => by
    rw [emitStack, sizeStack]
    simp only [List.length_append, List.length_singleton, emitArgsTo_length]
    rw [emitStack_length _ (ctx.pushDepth bs.length) spCur k, ctx_pushDepth_toDepth]
  | _, .callTable tbl (as := as) bs idx args k => by
    rw [emitStack, sizeStack]
    simp only [List.length_append, List.length_singleton, emitArgsTo_length, materializeArg_length]
    rw [emitStack_length _ (ctx.pushDepth bs.length) spCur k, ctx_pushDepth_toDepth]
  | _, .stackalloc size align ts body k => by
    rw [emitStack, sizeStack]; dsimp only
    simp only [List.length_append, List.length_singleton]
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let bodyCtx : Ctx := ({
      ctx with
      depth := ctx.depth + 1
      lbls := [⟨base + 1 + sizeStack bodyDctx body, ctx.depth, ts.length⟩]
    })
    have hbody := emitStack_length (base + 1) bodyCtx (stackAlignUp spCur align + size) body
    have hk := emitStack_length (base + 1 + sizeStack bodyDctx body)
      (ctx.pushDepth ts.length) spCur k
    rw [hbody, hk, ctx_pushDepth_toDepth]; rfl
  | _, .jnz (.imm true) t _ => by
    rw [emitStack, sizeStack]; exact emitStack_length base ctx spCur t
  | _, .jnz (.imm false) _ e => by
    rw [emitStack, sizeStack]; exact emitStack_length base ctx spCur e
  | _, .jnz (.var _) t e => by
    rw [emitStack, sizeStack]
    simp only [List.length_append, List.length_singleton]
    rw [emitStack_length (base + 1) ctx spCur e,
      emitStack_length (base + 1 + sizeStack ctx.toDepth e) ctx spCur t]
  | _, .jump j args => by
    rw [emitStack, sizeStack]; dsimp only [Ctx.toDepth]
    rw [listLblGet?_map_s]
    cases listLblGet? ctx.lbls j with
    | none => rfl
    | some _ => simp [emitJumpMoves_length]
  | _, .ret vs => by rw [emitStack, sizeStack]; exact emitRet_length ctx.depth vs
  | _, .exit _ _ => by rw [emitStack, sizeStack]; rfl
  | _, .hlt => by rw [emitStack, sizeStack]; rfl
  | _, .group (sig := sig) bodies k => by
    rw [emitStack, sizeStack]; dsimp only
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let kSize := sizeStack dctx' k
    let lbls' := collectGroupLblsStack dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' : Ctx := { ctx with lbls := lbls' }
    have hctx' : ctx'.toDepth = dctx' := by
      dsimp only [ctx', lbls', Ctx.toDepth]
      rw [collectGroupLblsStack_map_savedDepth]
    rw [List.length_append, emitStack_length base ctx' spCur k,
      emitBlocksStack_length (base + kSize) ctx' spCur bodies, hctx']
    rfl

theorem emitBlocksStack_length (base : Nat) (ctx : Ctx) (spCur : Nat) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (emitBlocksStack base ctx spCur bodies).length = sizeBlocksStack ctx.toDepth bodies
  | _, _, .nil => by rw [emitBlocksStack, sizeBlocksStack]; rfl
  | _, _, .cons (ts := ts) b bs => by
    rw [emitBlocksStack, sizeBlocksStack]
    rw [List.length_append, emitStack_length base (ctx.pushDepth ts.length) spCur b,
      ctx_pushDepth_toDepth, emitBlocksStack_length _ ctx spCur bs]
end

theorem sizeStack_pos (dctx : DepthCtx) :
    {rs : List Ty} → (tf : TFlat rs) → 0 < sizeStack dctx tf
  | _, .let_ (ts := ts) _ k => by
    have := sizeStack_pos (dctx.pushDepth ts.length) k; rw [sizeStack]; omega
  | _, .roAddr _ _ => by rw [sizeStack]; omega
  | _, .load _ _ _ => by rw [sizeStack]; omega
  | _, .store _ _ _ => by rw [sizeStack]; omega
  | _, .call _ _ _ _ _ => by rw [sizeStack]; omega
  | _, .callTable _ _ _ _ _ => by rw [sizeStack]; omega
  | _, .stackalloc _ _ _ _ _ => by rw [sizeStack]; dsimp only; omega
  | _, .jnz (.imm true) t _ => by rw [sizeStack]; exact sizeStack_pos dctx t
  | _, .jnz (.imm false) _ e => by rw [sizeStack]; exact sizeStack_pos dctx e
  | _, .jnz (.var _) _ _ => by rw [sizeStack]; omega
  | _, .jump j args => by
    rw [sizeStack]
    cases listNatGet? dctx.lbls j with
    | none => dsimp only; omega
    | some sd => dsimp only; exact sizeJumpMoves_pos dctx.depth sd args
  | _, .ret vs => by rw [sizeStack]; exact sizeRet_pos vs
  | _, .exit _ _ => by rw [sizeStack]; omega
  | _, .hlt => by rw [sizeStack]; omega
  | _, .group (sig := sig) _ k => by
    have := sizeStack_pos
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k
    rw [sizeStack]; dsimp only; omega

/-- Compiled `TFlat rs` term `tf` sits at `pc` under `(ctx, spCur)` in `P.code`. -/
@[expose] def CodeAtStack (P : Prog) (pc : Nat) (ctx : Ctx) (spCur : Nat)
    {rs : List Ty} (tf : TFlat rs) : Prop :=
  CodeSliceAt P.code pc (emitStack pc ctx spCur tf)

theorem codeAtStack_let {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {ts : List Ty} {op : Op K ts} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.let_ op k)) :
    CodeSliceAt P.code pc (emitOp ctx.depth op) ∧
      CodeAtStack P (pc + (emitOp ctx.depth op).length) (ctx.pushDepth ts.length) spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAtStack_load {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.load t a k)) :
    CodeSliceAt P.code pc (emitLoad ctx.depth t a) ∧
      CodeAtStack P (pc + (emitLoad ctx.depth t a).length) (ctx.pushDepth 1) spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAtStack_store {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.store v a k)) :
    CodeSliceAt P.code pc (emitStore ctx.depth v a) ∧
      CodeAtStack P (pc + (emitStore ctx.depth v a).length) ctx spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAtStack_call {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {f : Sym} {as : List Ty} {bs : List Ty} {hint : InlineHint}
    {args : Tup (Arg K) as} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.call f bs args k hint)) :
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .call (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    CodeSliceAt P.code pc pre ∧
      P.code[pc + pre.length]? = some callIns ∧
      CodeAtStack P (pc + pre.length + 1) (ctx.pushDepth bs.length) spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  have h12 := codeSliceAt_append_left h
  have h3 := codeSliceAt_append_right h
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3
  exact ⟨h1, codeSliceAt_singleton_get h2, h3⟩

theorem codeAtStack_callTable {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {tbl : CallTable} {as : List Ty} {bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.callTable tbl bs idx args k)) :
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let mIdx := materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .callTable (UInt32.ofNat tblIdx) mIdx.2.1
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    CodeSliceAt P.code pc preArgs ∧
      CodeSliceAt P.code (pc + preArgs.length) mIdx.1 ∧
      P.code[pc + preArgs.length + mIdx.1.length]? = some callIns ∧
      CodeAtStack P (pc + preArgs.length + mIdx.1.length + 1)
        (ctx.pushDepth bs.length) spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  have h123 := codeSliceAt_append_left h
  have h4 := codeSliceAt_append_right h
  have h12 := codeSliceAt_append_left h123
  have h3 := codeSliceAt_append_right h123
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at h3 h4
  exact ⟨h1, h2, codeSliceAt_singleton_get h3, h4⟩

theorem codeAtStack_stackalloc {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {size align : Nat} {ts : List Ty} {body k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.stackalloc size align ts body k)) :
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := pc + 1 + sizeStack bodyDctx body
    let bodyCtx : Ctx :=
      { ctx with depth := ctx.depth + 1, lbls := [⟨donePc, ctx.depth, ts.length⟩] }
    P.code[pc]? = some (.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)) ∧
      CodeAtStack P (pc + 1) bodyCtx spNext body ∧
      CodeAtStack P donePc (ctx.pushDepth ts.length) spCur k := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  have h12 := codeSliceAt_append_left h
  have h3 := codeSliceAt_append_right h
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, emitStack_length] at h2 h3
  rw [← Nat.add_assoc] at h3
  exact ⟨codeSliceAt_singleton_get h1, h2, h3⟩

theorem codeAtStack_jnz_var {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {i : Nat} {t e : TFlat rs} (h : CodeAtStack P pc ctx spCur (.jnz (.var i) t e)) :
    let szE := sizeStack ctx.toDepth e
    P.code[pc]? = some (.jnz (slotOf ctx.depth i) (UInt32.ofNat (pc + 1 + szE))) ∧
      CodeAtStack P (pc + 1) ctx spCur e ∧
      CodeAtStack P (pc + 1 + szE) ctx spCur t := by
  dsimp only [CodeAtStack, emitStack] at h ⊢
  have h12 := codeSliceAt_append_left h
  have h3 := codeSliceAt_append_right h
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, emitStack_length] at h2 h3
  rw [← Nat.add_assoc] at h3
  exact ⟨codeSliceAt_singleton_get h1, h2, h3⟩

@[expose] def groupInnerCtxStack (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) : Ctx :=
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  let kSize := sizeStack dctx' k
  { ctx with lbls := collectGroupLblsStack dctx' ctx.depth bodies (pc + kSize) ctx.lbls }

theorem groupInnerCtxStack_toDepth (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) :
    (groupInnerCtxStack pc ctx bodies k).toDepth =
      { depth := ctx.depth,
        lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) } := by
  dsimp only [groupInnerCtxStack, Ctx.toDepth]; rw [collectGroupLblsStack_map_savedDepth]

theorem codeAtStack_group {P : Prog} {pc : Nat} {ctx : Ctx} {spCur : Nat} {rs : List Ty}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs}
    (h : CodeAtStack P pc ctx spCur (.group bodies k)) :
    let ctx' := groupInnerCtxStack pc ctx bodies k
    let kSize := sizeStack ctx'.toDepth k
    CodeAtStack P pc ctx' spCur k ∧
      CodeSliceAt P.code (pc + kSize) (emitBlocksStack (pc + kSize) ctx' spCur bodies) := by
  dsimp only [CodeAtStack] at h; rw [emitStack] at h
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hk : CodeAtStack P pc (groupInnerCtxStack pc ctx bodies k) spCur k :=
    codeSliceAt_append_left h
  have hb := codeSliceAt_append_right h
  change CodeSliceAt P.code
      (pc + (emitStack pc (groupInnerCtxStack pc ctx bodies k) spCur k).length)
      (emitBlocksStack (pc + sizeStack dctx' k) (groupInnerCtxStack pc ctx bodies k) spCur bodies)
    at hb
  have hto := groupInnerCtxStack_toDepth pc ctx bodies k
  dsimp only [dctx'] at hb
  rw [emitStack_length, ← hto] at hb
  exact ⟨hk, hb⟩

theorem codeSliceAt_blocksStack_lookup {P : Prog} {rs : List Ty} (ctx' : Ctx) (savedDepth : Nat)
    (spCur : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    CodeSliceAt P.code curPc (emitBlocksStack curPc ctx' spCur bodies) →
    ∀ idx, idx < sig.length →
      match listGet? (pushTBlocks bodies []) idx,
            listLblGet? (collectGroupLblsStack ctx'.toDepth savedDepth bodies curPc []) idx with
      | some ⟨ts, b⟩, some info =>
        info.savedDepth = savedDepth ∧
        info.arity = ts.length ∧
        curPc ≤ info.pc ∧
        info.pc + sizeStack (ctx'.toDepth.pushDepth ts.length) b ≤
          curPc + sizeBlocksStack ctx'.toDepth bodies ∧
        CodeAtStack P info.pc (ctx'.pushDepth ts.length) spCur b
      | _, _ => False
  | _, .nil, _, _, idx, hlt => by simp at hlt
  | _, .cons (ts := ts) (sig := sig') b bs, curPc, hcode, idx, hlt => by
    dsimp only [emitBlocksStack] at hcode
    have hb := codeSliceAt_append_left hcode
    have hbs := codeSliceAt_append_right hcode
    rw [emitStack_length, ctx_pushDepth_toDepth] at hbs
    have ih := codeSliceAt_blocksStack_lookup ctx' savedDepth spCur bs
      (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b) hbs
    have hp : pushTBlocks (.cons (ts := ts) b bs) [] = pushTBlocks bs [] ++ [⟨ts, b⟩] :=
      pushTBlocks_append bs [⟨ts, b⟩]
    have hc : collectGroupLblsStack ctx'.toDepth savedDepth (.cons (ts := ts) b bs) curPc [] =
        collectGroupLblsStack ctx'.toDepth savedDepth bs
          (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b) [] ++
          [⟨curPc, savedDepth, ts.length⟩] :=
      collectGroupLblsStack_append _ savedDepth bs _ [⟨curPc, savedDepth, ts.length⟩]
    have hsb : sizeBlocksStack ctx'.toDepth (.cons (ts := ts) b bs) =
        sizeStack (ctx'.toDepth.pushDepth ts.length) b + sizeBlocksStack ctx'.toDepth bs := rfl
    rw [hp, hc, hsb, listGet?_eq_getElem?, listLblGet?_eq_getElem?]
    have hlen1 : (pushTBlocks bs []).length = sig'.length := pushTBlocks_length bs
    have hlen2 : (collectGroupLblsStack ctx'.toDepth savedDepth bs
        (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b) []).length = sig'.length := by
      simpa using collectGroupLblsStack_length ctx'.toDepth savedDepth bs
        (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b) []
    by_cases hidx : idx < sig'.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        ← listGet?_eq_getElem?, ← listLblGet?_eq_getElem?]
      have hih := ih idx hidx
      cases h1 : listGet? (pushTBlocks bs []) idx <;>
        cases h2 : listLblGet? (collectGroupLblsStack ctx'.toDepth savedDepth bs
          (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b) []) idx <;>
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
      exact ⟨trivial, trivial, Nat.le_refl _, by omega, hb⟩

/-! ## 3. Terminator Closure (`emitStack_last_isTerminator`) -/

private theorem list_getLast?_append_r {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_append,
    show xs.length + ys.length - 1 = xs.length + (ys.length - 1) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem emitJumpMoves_last_term (depth dstBase tgtPc : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    emitJumpMoves depth dstBase tgtPc args ≠ [] ∧
      ∃ ins, (emitJumpMoves depth dstBase tgtPc args).getLast? = some ins ∧
        ins.isTerminator = true := by
  intro ts args
  dsimp only [emitJumpMoves]
  split <;>
    (refine ⟨by simp, .jmp (UInt32.ofNat tgtPc), ?_, rfl⟩
     rw [list_getLast?_append_r _ [Instr.jmp (UInt32.ofNat tgtPc)] (by simp)]; simp)

private theorem emitRet_last_term (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) →
    emitRet depth vs ≠ [] ∧
      ∃ ins, (emitRet depth vs).getLast? = some ins ∧ ins.isTerminator = true
  | [], () => ⟨by simp [emitRet], .ret 0, by simp [emitRet], rfl⟩
  | [_], (.var i, ()) => ⟨by simp [emitRet], .ret (slotOf depth i), by simp [emitRet], rfl⟩
  | [_], (.imm _, ()) => by
    refine ⟨by simp [emitRet], .ret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [emitRet]
    rw [list_getLast?_append_r _ [Instr.ret (UInt16.ofNat depth)] (by simp)]; simp
  | _ :: _ :: _, _ => by
    refine ⟨by simp [emitRet], .ret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [emitRet]
    rw [list_getLast?_append_r _ [Instr.ret (UInt16.ofNat depth)] (by simp)]; simp

mutual
theorem emitStack_last_isTerminator (base : Nat) (ctx : Ctx) (spCur : Nat) :
    {rs : List Ty} → (tf : TFlat rs) →
    emitStack base ctx spCur tf ≠ [] ∧
      ∃ ins, (emitStack base ctx spCur tf).getLast? = some ins ∧ ins.isTerminator = true
  | _, .let_ (ts := ts) op k => by
    have hk := emitStack_last_isTerminator
      (base + (emitOp ctx.depth op).length) (ctx.pushDepth ts.length) spCur k
    refine ⟨by simp [emitStack, hk.1], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .roAddr _ _ => ⟨by simp [emitStack], .trap, by simp [emitStack], rfl⟩
  | _, .load t a k => by
    have hk := emitStack_last_isTerminator
      (base + (emitLoad ctx.depth t a).length) (ctx.pushDepth 1) spCur k
    refine ⟨by simp [emitStack, hk.1], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .store v a k => by
    have hk := emitStack_last_isTerminator
      (base + (emitStore ctx.depth v a).length) ctx spCur k
    refine ⟨by simp [emitStack, hk.1], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .call _ bs args k _ => by
    let pre := emitArgsTo ctx.depth ctx.depth args
    have hk := emitStack_last_isTerminator
      (base + pre.length + 1) (ctx.pushDepth bs.length) spCur k
    refine ⟨by simp [emitStack], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .callTable _ (as := as) bs idx args k => by
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let preIdx := (materializeArg ctx.depth (ctx.depth + as.length) idx).1
    have hk := emitStack_last_isTerminator
      (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) spCur k
    refine ⟨by simp [emitStack], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .stackalloc _ _ ts body k => by
    let donePc := base + 1 + sizeStack { depth := ctx.depth + 1, lbls := [ctx.depth] } body
    have hk := emitStack_last_isTerminator donePc (ctx.pushDepth ts.length) spCur k
    refine ⟨by simp [emitStack], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ hk.1]; exact hk.2
  | _, .jnz (.imm true) t _ => emitStack_last_isTerminator base ctx spCur t
  | _, .jnz (.imm false) _ e => emitStack_last_isTerminator base ctx spCur e
  | _, .jnz (.var _) t e => by
    let szE := sizeStack ctx.toDepth e
    have ht := emitStack_last_isTerminator (base + 1 + szE) ctx spCur t
    refine ⟨by simp [emitStack], ?_⟩
    dsimp only [emitStack]; rw [list_getLast?_append_r _ _ ht.1]; exact ht.2
  | _, .jump j args => by
    dsimp only [emitStack]
    cases listLblGet? ctx.lbls j with
    | none => exact ⟨by simp, .trap, by simp, rfl⟩
    | some info => exact emitJumpMoves_last_term ctx.depth info.savedDepth info.pc args
  | _, .ret vs => emitRet_last_term ctx.depth vs
  | _, .exit _ _ => ⟨by simp [emitStack], .trap, by simp [emitStack], rfl⟩
  | _, .hlt => ⟨by simp [emitStack], .trap, by simp [emitStack], rfl⟩
  | rs, .group (sig := sig) bodies k => by
    match sig, bodies with
    | [], .nil =>
      let dctx' : DepthCtx :=
        { depth := ctx.depth, lbls := pushGroupDepths ctx.depth [] (ctx.lbls.map (·.savedDepth)) }
      let kSize := sizeStack dctx' k
      let lbls' := collectGroupLblsStack dctx' ctx.depth (TBlocks.nil (rs := rs))
        (base + kSize) ctx.lbls
      have hk := emitStack_last_isTerminator base { ctx with lbls := lbls' } spCur k
      dsimp only [emitStack, emitBlocksStack]; rw [List.append_nil]; exact hk
    | ts :: sig', .cons b bs =>
      let dctx' : DepthCtx :=
        { depth := ctx.depth,
          lbls := pushGroupDepths ctx.depth (ts :: sig') (ctx.lbls.map (·.savedDepth)) }
      let kSize := sizeStack dctx' k
      let lbls' := collectGroupLblsStack dctx' ctx.depth (.cons (ts := ts) b bs)
        (base + kSize) ctx.lbls
      let ctx' : Ctx := { ctx with lbls := lbls' }
      have hb := emitBlocksStack_last_isTerminator (base + kSize) ctx' spCur
        (.cons (ts := ts) b bs) (by simp)
      dsimp only [emitStack]
      refine ⟨fun h => absurd (List.append_eq_nil_iff.mp h).2 hb.1, ?_⟩
      rw [list_getLast?_append_r _ _ hb.1]; exact hb.2

theorem emitBlocksStack_last_isTerminator (base : Nat) (ctx : Ctx) (spCur : Nat) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    sig ≠ [] →
    emitBlocksStack base ctx spCur bodies ≠ [] ∧
      ∃ ins, (emitBlocksStack base ctx spCur bodies).getLast? = some ins ∧
        ins.isTerminator = true
  | _, _, .nil, hne => absurd rfl hne
  | _, _, .cons (ts := ts) (sig := sig') b bs, _ => by
    let codeB := emitStack base (ctx.pushDepth ts.length) spCur b
    have hb := emitStack_last_isTerminator base (ctx.pushDepth ts.length) spCur b
    match sig', bs with
    | [], .nil => simpa [emitBlocksStack] using hb
    | ts2 :: sig2, .cons b2 bs2 =>
      have hrest := emitBlocksStack_last_isTerminator (base + codeB.length) ctx spCur
        (.cons (ts := ts2) (sig := sig2) b2 bs2) (by simp)
      refine ⟨fun h => ?_, ?_⟩
      · rw [emitBlocksStack] at h; exact hb.1 (List.append_eq_nil_iff.mp h).1
      · rw [emitBlocksStack, list_getLast?_append_r _ _ hrest.1]; exact hrest.2
end

/-! ## 4. Instruction Well-Formedness (`emitStack_wfMeta`) & Call-Table Closure -/

private theorem collectGroupLblsStack_mem_bounds {rs : List Ty} (dctx' : DepthCtx)
    (savedDepth lo hi : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) → (acc : List LblInfo) →
    lo ≤ curPc → curPc + sizeBlocksStack dctx' bodies ≤ hi →
    (∀ info ∈ acc, lo ≤ info.pc ∧ info.pc < hi) →
    ∀ info ∈ collectGroupLblsStack dctx' savedDepth bodies curPc acc, lo ≤ info.pc ∧ info.pc < hi
  | _, .nil, _, acc, _, _, hacc, info, hmem => hacc info hmem
  | _, .cons (ts := ts) b bs, curPc, acc, hlo, hhi, hacc, info, hmem => by
    dsimp only [collectGroupLblsStack] at hmem
    rw [sizeBlocksStack] at hhi
    have hpos : 0 < sizeStack (dctx'.pushDepth ts.length) b := sizeStack_pos _ b
    have hlo' : lo ≤ curPc + sizeStack (dctx'.pushDepth ts.length) b := by omega
    have hhi' : curPc + sizeStack (dctx'.pushDepth ts.length) b +
        sizeBlocksStack dctx' bs ≤ hi := by omega
    refine collectGroupLblsStack_mem_bounds dctx' savedDepth lo hi bs _ _ hlo' hhi' ?_ info hmem
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only; exact ⟨hlo, by omega⟩
    · exact hacc x hx

mutual
private theorem tflatFiStackSupported_of_check (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → (tf : TFlat rs) →
    checkTFlatStackErr sigs fnName tf = .ok () → tflatFiStackSupported sigs tf = true
  | _, .let_ _ k, h | _, .load _ _ k, h | _, .store _ _ k, h | _, .call _ _ _ k _, h => by
    dsimp only [checkTFlatStackErr] at h; dsimp only [tflatFiStackSupported]
    split at h
    · rename_i hok; simp only [hok, Bool.true_and]
      exact tflatFiStackSupported_of_check sigs fnName k h
    · cases h
  | _, .roAddr _ _, h => by dsimp only [checkTFlatStackErr] at h; cases h
  | _, .callTable tbl (as := as) bs _ _ k, h => by
    dsimp only [checkTFlatStackErr] at h
    split at h; · cases h
    · rename_i hlen
      have hlen' : as.length < 65536 ∧ bs.length < 65536 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hlen
      cases hf : tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some _ => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        have hall : tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) = true := by
          rw [List.all_eq_true]; intro f hmem
          have hnot := List.find?_eq_none.mp hf f hmem
          cases hsig : sigs.any (SigEntry.beq (f, as, bs)) with
          | true => rfl
          | false => exact absurd (by simp [hsig]) hnot
        simp only [tflatFiStackSupported, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hlen'.1, hlen'.2⟩, hall⟩, tflatFiStackSupported_of_check sigs fnName k h⟩
  | _, .stackalloc size align ts body k, h => by
    dsimp only [checkTFlatStackErr] at h
    split at h; · cases h
    rename_i hok1
    split at h; · cases h
    rename_i hok2
    split at h; · cases h
    rename_i hok3
    dsimp only [bind, Except.bind] at h
    cases hb : checkTFlatStackErr sigs fnName body with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h
      have h1 : checkStackAllocOk size align = true := by
        cases hc : checkStackAllocOk size align <;> simp_all
      have h2 : ts.all tyFiSupported = true := by
        cases hc : ts.all tyFiSupported <;> simp_all
      have h3 : ts.length < 65536 := by simpa using hok3
      simp only [tflatFiStackSupported, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, tflatFiStackSupported_of_check sigs fnName body hb⟩,
        tflatFiStackSupported_of_check sigs fnName k h⟩
  | _, .jnz _ t e, h => by
    dsimp only [checkTFlatStackErr, bind, Except.bind] at h
    cases ht : checkTFlatStackErr sigs fnName t with
    | error _ => rw [ht] at h; cases h
    | ok u =>
      cases u; rw [ht] at h
      simp only [tflatFiStackSupported, Bool.and_eq_true]
      exact ⟨tflatFiStackSupported_of_check sigs fnName t ht,
        tflatFiStackSupported_of_check sigs fnName e h⟩
  | _, .jump _ _, _ | _, .ret _, _ | _, .hlt, _ | _, .exit _ _, _ => rfl
  | _, .group bodies k, h => by
    dsimp only [checkTFlatStackErr, bind, Except.bind] at h
    cases hb : checkTBlocksStackErr sigs fnName bodies with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h
      simp only [tflatFiStackSupported, Bool.and_eq_true]
      exact ⟨tblocksFiStackSupported_of_check sigs fnName bodies hb,
        tflatFiStackSupported_of_check sigs fnName k h⟩

private theorem tblocksFiStackSupported_of_check (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    checkTBlocksStackErr sigs fnName bodies = .ok () →
    tblocksFiStackSupported sigs bodies = true
  | _, _, .nil, _ => rfl
  | _, _, .cons b bs, h => by
    dsimp only [checkTBlocksStackErr, bind, Except.bind] at h
    cases hb : checkTFlatStackErr sigs fnName b with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h
      simp only [tblocksFiStackSupported, Bool.and_eq_true]
      exact ⟨tflatFiStackSupported_of_check sigs fnName b hb,
        tblocksFiStackSupported_of_check sigs fnName bs h⟩
end

mutual
private theorem emitStack_wfMeta (sigs : List SigEntry) (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    {rs : List Ty} → (base : Nat) → (ctx : Ctx) → (spCur : Nat) → (tf : TFlat rs) →
    ctx.fnTable = fnTable →
    caller.entry.toNat ≤ base →
    base + sizeStack ctx.toDepth tf ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tflatFiStackSupported sigs tf = true →
    ∀ {ins}, ins ∈ emitStack base ctx spCur tf →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | _, base, ctx, spCur, .let_ (ts := ts) op k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    rw [emitStack, List.mem_append] at hmem
    rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    have hlen := emitOp_length ctx.depth op
    rcases hmem with hOp | hk
    · exact emitOp_wfMeta fnMeta caller ctx.depth op hsup.1 hOp hreq
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitOp ctx.depth op).length) (ctx.pushDepth ts.length) spCur k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, _, _, _, .roAddr _ _, _, _, _, _, hsup, _, _, _ => by
    simp [tflatFiStackSupported] at hsup
  | _, base, ctx, spCur, .load t a k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    rw [emitStack, List.mem_append] at hmem; rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    have hlen := emitLoad_length ctx.depth t a
    rcases hmem with hLd | hk
    · exact emitLoad_wfMeta fnMeta caller ctx.depth t a hLd hreq
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitLoad ctx.depth t a).length) (ctx.pushDepth 1) spCur k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, spCur, .store v a k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    rw [emitStack, List.mem_append] at hmem; rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    have hlen := emitStore_length ctx.depth v a
    rcases hmem with hSt | hk
    · exact emitStore_wfMeta fnMeta caller ctx.depth v a hSt hreq
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitStore ctx.depth v a).length) ctx spCur k
        hft (by omega) (by omega) hlbls hsup.2 hk hreq
  | _, base, ctx, spCur, .call f (as := as) bs args k _, hft, hlo, hhi, hlbls, hsup, ins, hmem,
      hreq => by
    rw [emitStack] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
    rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    have hlen := emitArgsTo_length ctx.depth ctx.depth args
    rcases hmem with (hpre | rfl) | hk
    · exact emitArgsTo_wfMeta fnMeta caller ctx.depth ctx.depth args hpre hreq
    · rw [hft] at hreq ⊢
      rcases htbl f as bs hsup.1 with ⟨idx, hidx, hidx32, hmeta⟩
      rw [hidx] at hreq ⊢
      apply instr_nonCall_wf_of_reqSlots fnMeta caller hreq
      change (fnMeta[(UInt32.ofNat idx).toNat]?).isSome = true
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]; exact hmeta
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitArgsTo ctx.depth ctx.depth args).length + 1)
        (ctx.pushDepth bs.length) spCur k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, spCur, .callTable tbl (as := as) bs idx args k, hft, hlo, hhi, hlbls, hsup,
      ins, hmem, hreq => by
    rw [emitStack] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
    rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    have hlenA := emitArgsTo_length ctx.depth ctx.depth args
    have hlenI : (materializeArg ctx.depth (ctx.depth + as.length) idx).1.length =
        argImmCost idx := by cases idx <;> rfl
    rcases hmem with ((hpreA | hpreI) | rfl) | hk
    · exact emitArgsTo_wfMeta fnMeta caller ctx.depth ctx.depth args hpreA hreq
    · exact materializeArg_wfMeta fnMeta caller hpreI hreq
    · cases hct : lookupCallTableIdx ctx.ctTable tbl as bs <;>
        (rw [hct] at hreq; exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial)
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitArgsTo ctx.depth ctx.depth args).length +
          (materializeArg ctx.depth (ctx.depth + as.length) idx).1.length + 1)
        (ctx.pushDepth bs.length) spCur k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, spCur, .stackalloc size align ts body k, hft, hlo, hhi, hlbls, hsup, ins,
      hmem, hreq => by
    rw [emitStack] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
    rw [sizeStack] at hhi; dsimp only [Ctx.toDepth] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := base + 1 + sizeStack bodyDctx body
    let bodyCtx : Ctx :=
      { ctx with depth := ctx.depth + 1, lbls := [⟨donePc, ctx.depth, ts.length⟩] }
    have hkPos := sizeStack_pos (ctx.toDepth.pushDepth ts.length) k
    have hhi' : base + (1 + sizeStack bodyDctx body +
        sizeStack (ctx.toDepth.pushDepth ts.length) k) ≤
        caller.entry.toNat + caller.codeLen.toNat := hhi
    rcases hmem with (rfl | hbody) | hk
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · refine emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 (base + 1) bodyCtx
        (stackAlignUp spCur align + size) body hft (by omega) ?_ ?_ hsup.1.2 hbody hreq
      · change (base + 1) + sizeStack bodyDctx body ≤ _; omega
      · intro info hinfo; simp only [bodyCtx, List.mem_singleton] at hinfo
        subst hinfo; dsimp only [donePc]; exact ⟨by omega, by omega⟩
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 donePc
        (ctx.pushDepth ts.length) spCur k hft (by omega)
        (by rw [ctx_pushDepth_toDepth]; dsimp only [donePc]; omega)
        hlbls hsup.2 hk hreq
  | _, base, ctx, spCur, .jnz c t e, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    cases c with
    | imm b =>
      cases b with
      | true =>
        rw [emitStack] at hmem; rw [sizeStack] at hhi
        simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
        exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx spCur t
          hft hlo hhi hlbls hsup.1 hmem hreq
      | false =>
        rw [emitStack] at hmem; rw [sizeStack] at hhi
        simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
        exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx spCur e
          hft hlo hhi hlbls hsup.2 hmem hreq
    | var i =>
      rw [emitStack] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
      rw [sizeStack] at hhi
      simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
      have hposT := sizeStack_pos ctx.toDepth t
      rcases hmem with (rfl | he) | ht
      · apply instr_nonCall_wf_of_reqSlots fnMeta caller hreq
        exact tgtInRange_of_bounds (by omega) (by omega) h32
      · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 (base + 1) ctx spCur e
          hft (by omega) (by omega) hlbls hsup.2 he hreq
      · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32
          (base + 1 + sizeStack ctx.toDepth e) ctx spCur t
          hft (by omega) (by omega) hlbls hsup.1 ht hreq
  | _, _, ctx, _, .jump j args, _, _, _, hlbls, _, _, hmem, hreq => by
    rw [emitStack] at hmem
    cases hget : listLblGet? ctx.lbls j with
    | none =>
      rw [hget, List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    | some info =>
      rw [hget] at hmem; rw [listLblGet?_eq_getElem?] at hget
      have hbd := hlbls info (List.mem_of_getElem? hget)
      exact emitJumpMoves_wfMeta fnMeta caller ctx.depth info.savedDepth info.pc args
        (tgtInRange_of_bounds hbd.1 hbd.2 h32) hmem hreq
  | _, _, ctx, _, .ret vs, _, _, _, _, _, _, hmem, hreq => by
    rw [emitStack] at hmem; exact emitRet_wfMeta fnMeta caller ctx.depth vs hmem hreq
  | _, _, _, _, .exit _ _, _, _, _, _, _, _, hmem, hreq
  | _, _, _, _, .hlt, _, _, _, _, _, _, hmem, hreq => by
    rw [emitStack, List.mem_singleton] at hmem; subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | _, base, ctx, spCur, .group (sig := sig) bodies k, hft, hlo, hhi, hlbls, hsup, ins,
      hmem, hreq => by
    rw [emitStack, List.mem_append] at hmem
    rw [sizeStack] at hhi
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let kSize := sizeStack dctx' k
    let lbls' := collectGroupLblsStack dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' : Ctx := { ctx with lbls := lbls' }
    have hctx' : ctx'.toDepth = dctx' := by
      dsimp only [ctx', lbls', Ctx.toDepth]; rw [collectGroupLblsStack_map_savedDepth]
    have hhi' : base + (kSize + sizeBlocksStack dctx' bodies) ≤
        caller.entry.toNat + caller.codeLen.toNat := hhi
    have hlbls' : ∀ info ∈ ctx'.lbls, caller.entry.toNat ≤ info.pc ∧
        info.pc < caller.entry.toNat + caller.codeLen.toNat :=
      collectGroupLblsStack_mem_bounds dctx' ctx.depth caller.entry.toNat
        (caller.entry.toNat + caller.codeLen.toNat) bodies (base + kSize) ctx.lbls
        (by omega) (by omega) hlbls
    rcases hmem with hk | hb
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx' spCur k
        hft hlo (by rw [hctx']; omega) hlbls' hsup.2 hk hreq
    · exact emitBlocksStack_wfMeta sigs fnTable fnMeta caller htbl h32 (base + kSize) ctx'
        spCur bodies hft (by omega) (by rw [hctx']; omega) hlbls' hsup.1 hb hreq
  termination_by _ _ _ _ tf => sizeOf tf

private theorem emitBlocksStack_wfMeta (sigs : List SigEntry) (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    {rs : List Ty} → {sig : List (List Ty)} →
    (base : Nat) → (ctx : Ctx) → (spCur : Nat) → (bodies : TBlocks rs sig) →
    ctx.fnTable = fnTable →
    caller.entry.toNat ≤ base →
    base + sizeBlocksStack ctx.toDepth bodies ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tblocksFiStackSupported sigs bodies = true →
    ∀ {ins}, ins ∈ emitBlocksStack base ctx spCur bodies →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | _, _, _, _, _, .nil, _, _, _, _, _, _, hmem, _ => by rw [emitBlocksStack] at hmem; simp at hmem
  | _, _, base, ctx, spCur, .cons (ts := ts) b bs, hft, hlo, hhi, hlbls, hsup, _, hmem, hreq => by
    rw [emitBlocksStack, List.mem_append] at hmem
    rw [sizeBlocksStack] at hhi
    simp only [tblocksFiStackSupported, Bool.and_eq_true] at hsup
    have hlen := emitStack_length base (ctx.pushDepth ts.length) spCur b
    rw [ctx_pushDepth_toDepth] at hlen
    rcases hmem with hb | hbs
    · exact emitStack_wfMeta sigs fnTable fnMeta caller htbl h32 base (ctx.pushDepth ts.length)
        spCur b hft hlo (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.1 hb hreq
    · exact emitBlocksStack_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitStack base (ctx.pushDepth ts.length) spCur b).length) ctx spCur bs
        hft (by omega) (by omega) hlbls hsup.2 hbs hreq
  termination_by _ _ _ _ _ bodies => sizeOf bodies
end

mutual
/-- Every `.callTable` key inside `tf` (including inside `.stackalloc`) belongs to `ct`. -/
@[expose] def tflatStackCallTablesIn (ct : List CallTableKey) {rs : List Ty} : TFlat rs → Prop
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ =>
    tflatStackCallTablesIn ct k
  | .callTable tbl (as := as) bs _ _ k => (tbl, as, bs) ∈ ct ∧ tflatStackCallTablesIn ct k
  | .stackalloc _ _ _ body k => tflatStackCallTablesIn ct body ∧ tflatStackCallTablesIn ct k
  | .jnz _ t e => tflatStackCallTablesIn ct t ∧ tflatStackCallTablesIn ct e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => True
  | .group bodies k => tblocksStackCallTablesIn ct bodies ∧ tflatStackCallTablesIn ct k

@[expose] def tblocksStackCallTablesIn (ct : List CallTableKey) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Prop
  | _, .nil => True
  | _, .cons b bs => tflatStackCallTablesIn ct b ∧ tblocksStackCallTablesIn ct bs
end

mutual
private theorem tflatStackCallTablesIn_mono {ct1 ct2 : List CallTableKey}
    (hsub : ∀ x ∈ ct1, x ∈ ct2) {rs : List Ty} :
    (tf : TFlat rs) → tflatStackCallTablesIn ct1 tf → tflatStackCallTablesIn ct2 tf
  | .let_ _ k, h | .roAddr _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h => by
    rw [tflatStackCallTablesIn] at h ⊢; exact tflatStackCallTablesIn_mono hsub k h
  | .callTable _ _ _ _ k, h => by
    rw [tflatStackCallTablesIn] at h ⊢; exact ⟨hsub _ h.1, tflatStackCallTablesIn_mono hsub k h.2⟩
  | .stackalloc _ _ _ b k, h => by
    rw [tflatStackCallTablesIn] at h ⊢
    exact ⟨tflatStackCallTablesIn_mono hsub b h.1, tflatStackCallTablesIn_mono hsub k h.2⟩
  | .jnz _ t e, h => by
    rw [tflatStackCallTablesIn] at h ⊢
    exact ⟨tflatStackCallTablesIn_mono hsub t h.1, tflatStackCallTablesIn_mono hsub e h.2⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => by rw [tflatStackCallTablesIn]; trivial
  | .group bodies k, h => by
    rw [tflatStackCallTablesIn] at h ⊢
    exact ⟨tblocksStackCallTablesIn_mono hsub bodies h.1, tflatStackCallTablesIn_mono hsub k h.2⟩

private theorem tblocksStackCallTablesIn_mono {ct1 ct2 : List CallTableKey}
    (hsub : ∀ x ∈ ct1, x ∈ ct2) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksStackCallTablesIn ct1 bs → tblocksStackCallTablesIn ct2 bs
  | _, .nil, _ => by rw [tblocksStackCallTablesIn]; trivial
  | _, .cons b bs, h => by
    rw [tblocksStackCallTablesIn] at h ⊢
    exact ⟨tflatStackCallTablesIn_mono hsub b h.1, tblocksStackCallTablesIn_mono hsub bs h.2⟩
end

mutual
private theorem collectTFlatCallTablesStack_sub {rs : List Ty} (acc : List CallTableKey) :
    (tf : TFlat rs) → ∀ x ∈ acc, x ∈ collectTFlatCallTablesStack acc tf
  | .let_ _ k, x, hx | .roAddr _ k, x, hx | .load _ _ k, x, hx | .store _ _ k, x, hx
  | .call _ _ _ k _, x, hx =>
    collectTFlatCallTablesStack_sub acc k x hx
  | .callTable tbl (as := as) bs _ _ k, x, hx => by
    dsimp only [collectTFlatCallTablesStack]
    apply collectTFlatCallTablesStack_sub _ k x
    split; · exact hx
    · exact List.mem_append_left _ hx
  | .stackalloc _ _ _ b k, x, hx =>
    collectTFlatCallTablesStack_sub _ k x (collectTFlatCallTablesStack_sub acc b x hx)
  | .jnz _ t e, x, hx =>
    collectTFlatCallTablesStack_sub _ e x (collectTFlatCallTablesStack_sub acc t x hx)
  | .jump _ _, _, hx | .ret _, _, hx | .exit _ _, _, hx | .hlt, _, hx => hx
  | .group bodies k, x, hx =>
    collectTFlatCallTablesStack_sub _ k x (collectTBlocksCallTablesStack_sub acc bodies x hx)

private theorem collectTBlocksCallTablesStack_sub {rs : List Ty} (acc : List CallTableKey) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    ∀ x ∈ acc, x ∈ collectTBlocksCallTablesStack acc bs
  | _, .nil, _, hx => hx
  | _, .cons b bs, x, hx =>
    collectTBlocksCallTablesStack_sub _ bs x (collectTFlatCallTablesStack_sub acc b x hx)
end

mutual
private theorem collectTFlatCallTablesStack_self {rs : List Ty} (acc : List CallTableKey) :
    (tf : TFlat rs) → tflatStackCallTablesIn (collectTFlatCallTablesStack acc tf) tf
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ =>
    collectTFlatCallTablesStack_self acc k
  | .callTable tbl (as := as) bs _ _ k => by
    dsimp only [collectTFlatCallTablesStack, tflatStackCallTablesIn]
    refine ⟨?_, collectTFlatCallTablesStack_self _ k⟩
    apply collectTFlatCallTablesStack_sub _ k
    split
    · rename_i hany
      rcases List.any_eq_true.mp hany with ⟨y, hy, hbeq⟩
      rwa [callTableKey_beq_iff_eq.mp hbeq]
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | .stackalloc _ _ _ b k =>
    ⟨tflatStackCallTablesIn_mono (collectTFlatCallTablesStack_sub _ k) b
      (collectTFlatCallTablesStack_self acc b),
     collectTFlatCallTablesStack_self _ k⟩
  | .jnz _ t e =>
    ⟨tflatStackCallTablesIn_mono (collectTFlatCallTablesStack_sub _ e) t
      (collectTFlatCallTablesStack_self acc t),
     collectTFlatCallTablesStack_self _ e⟩
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => trivial
  | .group bodies k =>
    ⟨tblocksStackCallTablesIn_mono (collectTFlatCallTablesStack_sub _ k) bodies
      (collectTBlocksCallTablesStack_self acc bodies),
     collectTFlatCallTablesStack_self _ k⟩

private theorem collectTBlocksCallTablesStack_self {rs : List Ty} (acc : List CallTableKey) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksStackCallTablesIn (collectTBlocksCallTablesStack acc bs) bs
  | _, .nil => trivial
  | _, .cons b bs =>
    ⟨tflatStackCallTablesIn_mono (collectTBlocksCallTablesStack_sub _ bs) b
      (collectTFlatCallTablesStack_self acc b),
     collectTBlocksCallTablesStack_self _ bs⟩
end

theorem collectFnsCallTablesStack_in {M : Module} {fn : Fn} (hfn : fn ∈ M.fns) :
    tflatStackCallTablesIn
      (collectFnsCallTablesStack (M.fns.map fnToTFlatFn)) (reifyFunc fn.body) := by
  have hfold : ∀ (acc : List CallTableKey) (fs : List TFlatFn),
      (∀ x ∈ acc, x ∈ fs.foldl (fun a f => collectTFlatCallTablesStack a f.body) acc) ∧
      (∀ f ∈ fs, tflatStackCallTablesIn
        (fs.foldl (fun a f => collectTFlatCallTablesStack a f.body) acc) f.body) := by
    intro acc fs
    induction fs generalizing acc with
    | nil => exact ⟨fun _ hx => hx, fun _ hm => by cases hm⟩
    | cons f rest ih =>
      dsimp only [List.foldl]
      have ⟨hsubRest, hinRest⟩ := ih (collectTFlatCallTablesStack acc f.body)
      refine ⟨fun x hx => hsubRest x (collectTFlatCallTablesStack_sub acc f.body x hx), ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with hgf | hg
      · rw [hgf]
        exact tflatStackCallTablesIn_mono hsubRest f.body
          (collectTFlatCallTablesStack_self acc f.body)
      · exact hinRest g hg
  exact (hfold [] (M.fns.map fnToTFlatFn)).2 (fnToTFlatFn fn) (List.mem_map_of_mem hfn)

/-! ## 5. Compiled Function Metadata, `compileStack_wf`, `closed`, `fnCover`, `stackActive` -/

/-- Specification of one compiled `TFlatFn` inside `P : Prog` produced by `compileStack`. -/
structure CompiledStackFnSpec (P : Prog) (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (ctTable : List CallTableKey)
    (idx : Nat) (fn : TFlatFn) (info : FnInfo) : Prop where
  getInfo : P.fns[idx]? = some info
  getName : P.fnNames[idx]? = some fn.name
  getSlab : 0 < P.fns.size →
    P.fnStackBytes[idx]? = some (UInt32.ofNat (fnStackSlabBytes fn.body))
  slabLt32 : fnStackSlabBytes fn.body < 2 ^ 32
  codeLenPos : 0 < info.codeLen.toNat
  codeBounds : info.entry.toNat + info.codeLen.toNat ≤ P.code.size
  codeLt32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32
  arityEq : info.arity.toNat = fn.as.length
  retCountEq : info.retCount.toNat = fn.rs.length
  arityLeSlots : info.arity.toNat ≤ info.numSlots.toNat
  slotsLt65536 : info.numSlots.toNat < 65536
  codeAt : CodeAtStack P info.entry.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } 0 fn.body
  codeLenEq : info.codeLen.toNat =
    (emitStack info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
      0 fn.body).length
  reqSlotsOk : ∀ ins ∈ emitStack info.entry.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } 0 fn.body,
    instrReqSlots fnMeta info.retCount.toNat ins ≤ info.numSlots.toNat

private theorem foldl_max_acc_le_s (f : Instr → Nat) :
    ∀ (l : List Instr) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc
  | [], _ => Nat.le_refl _
  | _ :: xs, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_acc_le_s f xs _)

private theorem foldl_max_mem_le_s (f : Instr → Nat) :
    ∀ {l : List Instr} {acc : Nat} {ins : Instr}, ins ∈ l →
    f ins ≤ l.foldl (fun a x => max a (f x)) acc := by
  intro l; induction l with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro acc ins hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_acc_le_s f xs _)
    · exact ih hmem

private theorem wfRange_of_all_s {code : Array Instr} {fns : Array FnInfo} {caller : FnInfo} :
    ∀ (xs : List Instr) (start : Nat),
    CodeSliceAt code start xs →
    (∀ ins ∈ xs, ins.wf fns caller = true) →
    wfRange code fns caller start xs.length = true
  | [], _, _, _ => rfl
  | x :: xs, start, hslice, hall => by
    dsimp only [List.length_cons, wfRange]
    have h0 : code[start]? = some x := by simpa using hslice.2 0 (by simp)
    rw [h0]
    have htail : CodeSliceAt code (start + 1) xs := by
      simpa [Nat.add_comm] using
        codeSliceAt_append_right (xs := [x]) (ys := xs) (by simpa using hslice)
    simp only [Bool.and_eq_true]
    exact ⟨hall x List.mem_cons_self,
      wfRange_of_all_s xs (start + 1) htail (fun ins h => hall ins (List.mem_cons_of_mem x h))⟩

private theorem getElem?_push_lt {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  rw [Array.getElem?_push]; simp [Nat.ne_of_lt hi, hi]

private theorem reifyCheckFnsStack_ok_iff (sigs : List SigEntry) :
    ∀ (fns : List Fn) (out : List TFlatFn),
    reifyCheckFnsStack sigs fns = .ok out →
    out = fns.map fnToTFlatFn ∧
      ∀ fn ∈ fns,
        fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiStackSupported sigs (reifyFunc fn.body) = true
  | [], out, h => by simp only [reifyCheckFnsStack, Except.ok.injEq] at h; exact ⟨h.symm, by simp⟩
  | fn :: rest, out, h => by
    dsimp only [reifyCheckFnsStack] at h
    cases h1 : reifyCheckFnStackErr sigs fn with
    | error _ => rw [h1] at h; cases h
    | ok ff =>
      rw [h1] at h
      cases h2 : reifyCheckFnsStack sigs rest with
      | error _ => rw [h2] at h; cases h
      | ok rest' =>
        rw [h2] at h; simp only [Except.ok.injEq] at h; subst h
        obtain ⟨hrestEq, hrestAll⟩ := reifyCheckFnsStack_ok_iff sigs rest rest' h2
        dsimp only [reifyCheckFnStackErr] at h1
        cases hsig0 : checkFnSigAndSlots fn.name fn.as fn.rs with
        | error _ => rw [hsig0] at h1; cases h1
        | ok u0 =>
          cases u0; rw [hsig0] at h1; dsimp only at h1
          dsimp only [checkFnSigAndSlots] at hsig0
          split at hsig0; · cases hsig0
          rename_i hsig
          split at hsig0; · cases hsig0
          rename_i hslots
          split at h1; · cases h1
          rename_i hwf
          cases hchk : checkTFlatStackErr sigs fn.name (reifyFunc fn.body) with
          | error _ => rw [hchk] at h1; cases h1
          | ok u =>
            cases u; rw [hchk] at h1; simp only [Except.ok.injEq] at h1; subst h1
            have hsig' : fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true := by
              cases ha : fn.as.all tyFiSupported <;> cases hr : fn.rs.all tyFiSupported <;> simp_all
            have hslots' : fn.as.length < 65536 ∧ fn.rs.length < 65536 := by
              simpa [Bool.and_eq_true, decide_eq_true_eq] using hslots
            have hwf' : (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true := by
              cases hw : (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] <;> simp_all
            refine ⟨congrArg (fnToTFlatFn fn :: ·) hrestEq, ?_⟩
            intro f hf; rcases List.mem_cons.mp hf with hff | hf
            · rw [hff]
              exact ⟨hsig'.1, hsig'.2, hslots'.1, hslots'.2, hwf',
                tflatFiStackSupported_of_check sigs fn.name (reifyFunc fn.body) hchk⟩
            · exact hrestAll f hf

private def prefixFnEntrySum (fns : Array FnInfo) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixFnEntrySum fns i + (fns.getD i default).codeLen.toNat

private theorem foldl_codeLen_eq_prefix (fns : Array FnInfo) :
    ∀ k, k ≤ fns.size →
      (fns.extract 0 k).foldl (fun acc fn => acc + fn.codeLen.toNat) 0 =
        prefixFnEntrySum fns k
  | 0, _ => by simp [prefixFnEntrySum]
  | k + 1, hk => by
    have hlt : k < fns.size := by omega
    have hex : fns.extract 0 (k + 1) = (fns.extract 0 k).push (fns[k]'hlt) := by
      apply Array.ext
      · simp [Nat.min_eq_left hk]
      · intro i hi1 hi2
        rw [Array.getElem_extract]; simp only [Nat.zero_add]
        by_cases hik : i < k
        · have hi_ex : i < (fns.extract 0 k).size := by simp; omega
          rw [Array.getElem_push_lt hi_ex, Array.getElem_extract]; simp
        · have heq : i = k := by simp [Nat.min_eq_left hk] at hi1; omega
          subst heq
          have hsz_ex : (fns.extract 0 i).size = i := by simp; omega
          have heq2 : ((fns.extract 0 i).push (fns[i]'hlt))[i]'hi2 =
              ((fns.extract 0 i).push (fns[i]'hlt))[(fns.extract 0 i).size]'(by
                rw [hsz_ex]; exact hi2) := by
            congr 1; exact hsz_ex.symm
          rw [heq2, Array.getElem_push_eq]
    rw [hex, Array.foldl_push, foldl_codeLen_eq_prefix fns k (Nat.le_of_lt hlt)]
    simp [prefixFnEntrySum, Array.getD, hlt]

private theorem compileTFlatStackFnsLoop_spec (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (ctTable : List CallTableKey)
    (callTables : Array (Array UInt32)) (spInit : UInt64) :
    ∀ (fns : List TFlatFn) (codeAcc : Array Instr) (infoAcc : Array FnInfo)
      (nameAcc : Array String) (slabAcc : Array UInt32) {P : Prog},
      infoAcc.size = nameAcc.size →
      slabAcc.size = infoAcc.size →
      codeAcc.size = prefixFnEntrySum infoAcc infoAcc.size →
      (∀ fn ∈ fns, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
      (∀ i (hi : i < infoAcc.size),
        0 < infoAcc[i].codeLen.toNat ∧
        infoAcc[i].entry.toNat = prefixFnEntrySum infoAcc i ∧
        infoAcc[i].entry.toNat + infoAcc[i].codeLen.toNat ≤ codeAcc.size ∧
        infoAcc[i].arity.toNat ≤ infoAcc[i].numSlots.toNat) →
      compileTFlatStackFnsLoop fnTable fnMeta ctTable callTables spInit
        fns codeAcc infoAcc nameAcc slabAcc = .ok P →
      P.code.size < 2 ^ 32 ∧ P.fns.size < 2 ^ 32 ∧
      P.callTables = callTables ∧ P.callTables.size < 2 ^ 32 ∧
      P.spInit = spInit ∧
      P.fns.size = infoAcc.size + fns.length ∧
      P.fnNames.size = nameAcc.size + fns.length ∧
      P.code.size = prefixFnEntrySum P.fns P.fns.size ∧
      (P.fns.size = 0 ∧ P.fnStackBytes = #[] ∨
        0 < P.fns.size ∧ P.fnStackBytes.size = P.fns.size) ∧
      codeAcc.size ≤ P.code.size ∧
      (∀ i, i < codeAcc.size → P.code[i]? = codeAcc[i]?) ∧
      (∀ i, i < infoAcc.size →
        P.fns[i]? = infoAcc[i]? ∧ P.fnNames[i]? = nameAcc[i]? ∧
        (0 < P.fns.size → P.fnStackBytes[i]? = slabAcc[i]?)) ∧
      (∀ i (hi : i < P.fns.size),
        0 < P.fns[i].codeLen.toNat ∧
        P.fns[i].entry.toNat = prefixFnEntrySum P.fns i) ∧
      (∀ j fn, j < fns.length → fns[j]? = some fn →
        ∃ info, CompiledStackFnSpec P fnTable fnMeta ctTable (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, slabAcc, P, hsz, hslabSz, hcsz, _, hacc, hloop => by
    dsimp only [compileTFlatStackFnsLoop] at hloop
    split at hloop; · cases hloop
    rename_i hbounds
    cases hloop
    have hb : codeAcc.size < 2 ^ 32 ∧ infoAcc.size < 2 ^ 32 ∧ callTables.size < 2 ^ 32 := by
      have h1 : (decide (codeAcc.size < 2 ^ 32) && decide (infoAcc.size < 2 ^ 32) &&
          decide (callTables.size < 2 ^ 32)) = true := by
        cases hc : (decide (codeAcc.size < 2 ^ 32) && decide (infoAcc.size < 2 ^ 32) &&
          decide (callTables.size < 2 ^ 32)) <;> simp_all
      rcases (by simpa [Bool.and_eq_true, decide_eq_true_eq] using h1 :
        (_ ∧ _) ∧ _) with ⟨⟨hb1, hb2⟩, hb3⟩
      exact ⟨hb1, hb2, hb3⟩
    refine ⟨hb.1, hb.2.1, rfl, hb.2.2, rfl, by simp, by simp, hcsz, ?_,
      Nat.le_refl _, fun _ _ => rfl, ?_, ?_, fun _ _ hj => by simp at hj⟩
    · by_cases hem : infoAcc.isEmpty = true
      · left; have h0 : infoAcc.size = 0 := Array.isEmpty_iff.mp hem ▸ rfl
        exact ⟨h0, by simp [hem]⟩
      · right
        have hpos : 0 < infoAcc.size := by
          cases hs : infoAcc.size with
          | zero => exfalso; exact hem (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero hs))
          | succ n => exact Nat.succ_pos n
        simp [hem, hpos, hslabSz]
    · intro i hi
      refine ⟨rfl, rfl, fun _ => ?_⟩
      have hem : infoAcc.isEmpty = false := by
        cases he : infoAcc.isEmpty with
        | false => rfl
        | true => have := Array.isEmpty_iff.mp he; subst this; simp at hi
      simp [hem]
    · intro i hi; exact ⟨(hacc i hi).1, (hacc i hi).2.1⟩
  | fn :: rest, codeAcc, infoAcc, nameAcc, slabAcc, P, hsz, hslabSz, hcsz, hlen65, hacc, hloop => by
    dsimp only [compileTFlatStackFnsLoop] at hloop
    have hfn65 := hlen65 fn List.mem_cons_self
    cases hstep : compileTFlatStackStep fnTable fnMeta codeAcc.size fn ctTable with
    | error _ => rw [hstep] at hloop; cases hloop
    | ok res =>
      rw [hstep] at hloop
      rcases res with ⟨codeArr, info, nm, slabU32⟩
      dsimp only [compileTFlatStackStep] at hstep
      split at hstep; · cases hstep
      rename_i hns
      split at hstep; · cases hstep
      rename_i hce
      cases hstep
      let ctx0 : Ctx :=
        { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
      let fnCode := emitStack codeAcc.size ctx0 0 fn.body
      let numSlots := computeNumSlots fnMeta fn.as.length fn.rs.length fnCode
      let slab := fnStackSlabBytes fn.body
      have hns' : numSlots < 65536 := by simpa using hns
      have hce' : codeAcc.size + fnCode.length < 2 ^ 32 ∧ slab < 2 ^ 32 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hce
      let info0 : FnInfo := {
        entry := UInt32.ofNat codeAcc.size
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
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
        change 0 < (emitStack codeAcc.size ctx0 0 fn.body).length
        rw [emitStack_length]; exact sizeStack_pos _ _
      have harLe : fn.as.length ≤ numSlots :=
        foldl_max_acc_le_s (instrReqSlots fnMeta fn.rs.length) fnCode fn.as.length
      have hprefPush : ∀ k, k ≤ infoAcc.size →
          prefixFnEntrySum (infoAcc.push info0) k = prefixFnEntrySum infoAcc k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k' ih =>
          have hlt : k' < infoAcc.size := by omega
          have hlt1 : k' < (infoAcc.push info0).size := by simp; omega
          simp only [prefixFnEntrySum, ih (Nat.le_of_lt hlt)]
          have hg1 : (infoAcc.push info0).getD k' default = (infoAcc.push info0)[k']'hlt1 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt1]; rfl
          have hg2 : infoAcc.getD k' default = infoAcc[k']'hlt := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]; rfl
          rw [hg1, hg2, Array.getElem_push_lt hlt]
      have hcsz' : (codeAcc ++ fnCode.toArray).size =
          prefixFnEntrySum (infoAcc.push info0) (infoAcc.push info0).size := by
        rw [Array.size_push, prefixFnEntrySum, hprefPush infoAcc.size (Nat.le_refl _)]
        simp [Array.getD, hcsz, hinfoLen]
      have hacc' : ∀ i (hi : i < (infoAcc.push info0).size),
          0 < (infoAcc.push info0)[i].codeLen.toNat ∧
          (infoAcc.push info0)[i].entry.toNat = prefixFnEntrySum (infoAcc.push info0) i ∧
          (infoAcc.push info0)[i].entry.toNat + (infoAcc.push info0)[i].codeLen.toNat ≤
            (codeAcc ++ fnCode.toArray).size ∧
          (infoAcc.push info0)[i].arity.toNat ≤ (infoAcc.push info0)[i].numSlots.toNat := by
        intro i hi
        rw [Array.size_push] at hi
        by_cases hlt : i < infoAcc.size
        · simp only [Array.getElem_push_lt hlt, hprefPush i (Nat.le_of_lt hlt)]
          have ⟨hp1, hp2, hp3, hp4⟩ := hacc i hlt
          exact ⟨hp1, hp2, by simp; omega, hp4⟩
        · have heq : i = infoAcc.size := by omega
          subst heq
          simp only [Array.getElem_push_eq, hprefPush infoAcc.size (Nat.le_refl _)]
          exact ⟨by omega, by omega, by simp; omega, by omega⟩
      have hih := compileTFlatStackFnsLoop_spec fnTable fnMeta ctTable callTables spInit rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name)
        (slabAcc.push (UInt32.ofNat slab)) (by simp [hsz]) (by simp [hslabSz]) hcsz'
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hacc' hloop
      rcases hih with ⟨hc32, hf32, hctEq, hct32, hspEq, hfLen, hnLen, htotCsz, hslabMeta,
        hcodeLe, hcodeAt, hprev, hcontigAll, hrest⟩
      have hszArr : (codeAcc ++ fnCode.toArray).size = codeAcc.size + fnCode.length := by simp
      refine ⟨hc32, hf32, hctEq, hct32, hspEq,
        by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
        by rw [Array.size_push] at hnLen; simp only [List.length_cons]; omega,
        htotCsz, hslabMeta, Nat.le_trans (by omega) hcodeLe,
        fun i hi => by rw [hcodeAt i (by omega), Array.getElem?_append_left hi],
        ?_, hcontigAll, ?_⟩
      · intro i hi
        have hi' : i < (infoAcc.push info0).size := by rw [Array.size_push]; omega
        rcases hprev i hi' with ⟨h1, h2, h3⟩
        rw [getElem?_push_lt _ _ hi] at h1
        rw [getElem?_push_lt _ _ (hsz ▸ hi)] at h2
        refine ⟨h1, h2, fun hpos => ?_⟩
        have hs3 := h3 hpos
        rwa [getElem?_push_lt _ _ (hslabSz ▸ hi)] at hs3
      · intro j fn' hj hget
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          have hidxInfo : infoAcc.size < (infoAcc.push info0).size := by simp
          have hpInfo : P.fns[infoAcc.size]? = some info0 := by
            rw [(hprev infoAcc.size hidxInfo).1, Array.getElem?_push_size]
          have hpName : P.fnNames[infoAcc.size]? = some fn.name := by
            have hpn := (hprev infoAcc.size hidxInfo).2.1
            rw [hsz] at hpn; rw [hsz, hpn, Array.getElem?_push_size]
          have hpSlab : 0 < P.fns.size →
              P.fnStackBytes[infoAcc.size]? = some (UInt32.ofNat slab) := fun hpos => by
            have hps := (hprev infoAcc.size hidxInfo).2.2 hpos
            rw [← hslabSz] at hps; rw [← hslabSz, hps, Array.getElem?_push_size]
          have hslice : CodeSliceAt P.code codeAcc.size fnCode := by
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hcodeAt _ (by omega), Array.getElem?_append_right (Nat.le_add_right _ _)]
            simp [Nat.add_sub_cancel_left]
          refine ⟨info0, hpInfo, hpName, hpSlab, hce'.2, by omega, by omega, by omega,
            hinfoArity, hinfoRet, by omega, by omega, ?_, by rw [hinfoEntry]; exact hinfoLen,
            fun ins hins => ?_⟩
          · rw [hinfoEntry]; exact hslice
          · rw [hinfoSlots, hinfoRet]
            have hins' : ins ∈ fnCode := by dsimp only [fnCode, ctx0]; rw [← hinfoEntry]; exact hins
            exact foldl_max_mem_le_s (instrReqSlots fnMeta fn.rs.length) hins'
        | succ j' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          simp only [List.getElem?_cons_succ] at hget
          rcases hrest j' fn' hj hget with ⟨info', hs'⟩
          have heq : (infoAcc.push info0).size + j' = infoAcc.size + (j' + 1) := by
            rw [Array.size_push]; omega
          rw [heq] at hs'
          exact ⟨info', hs'⟩

private theorem mapIdx_map_comp_s {α β γ : Type _} (g : α → β) (f : Nat → β → γ)
    (xs : List α) :
    (xs.map g).mapIdx f = xs.mapIdx (fun i x => f i (g x)) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]; cases xs[i]? <;> rfl

private theorem compileStack_meta_aux {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) :
    let sigs := M.fns.map Fn.sig
    let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
    let fnMeta := (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
    let ctKeys := collectFnsCallTablesStack (M.fns.map fnToTFlatFn)
    M.externs = [] ∧ M.namesNodup ∧ (P.fnNames.toList).Nodup ∧
    spInit.toNat % 16 = 0 ∧ P.spInit = spInit ∧
    (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiStackSupported sigs (reifyFunc fn.body) = true) ∧
    P.code.size < 2 ^ 32 ∧ P.fns.size < 2 ^ 32 ∧
    P.callTables = resolveCallTables fnTable ctKeys ∧
    P.callTables.size < 2 ^ 32 ∧
    P.fns.size = M.fns.length ∧ P.fnNames.size = M.fns.length ∧
    P.code.size = prefixFnEntrySum P.fns P.fns.size ∧
    (P.fns.size = 0 ∧ P.fnStackBytes = #[] ∨
      0 < P.fns.size ∧ P.fnStackBytes.size = P.fns.size) ∧
    (∀ i (hi : i < P.fns.size),
      0 < P.fns[i].codeLen.toNat ∧ P.fns[i].entry.toNat = prefixFnEntrySum P.fns i) ∧
    (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
      ∃ info, CompiledStackFnSpec P fnTable fnMeta ctKeys idx (fnToTFlatFn fn) info) := by
  dsimp only [compileStack] at h
  split at h; · cases h
  rename_i hex
  split at h; · cases h
  rename_i hnd
  split at h; · cases h
  rename_i hspAlign
  have hexEmpty : M.externs = [] := by
    cases h0 : M.externs <;> simp_all [List.isEmpty]
  have hnodup : M.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (by cases hc : M.checkNamesNodup <;> simp_all)
  have hsp16 : spInit.toNat % 16 = 0 := by
    have : (spInit.toNat % 16 != 0) = false := by
      cases hc : (spInit.toNat % 16 != 0) <;> simp_all
    simpa [bne_eq_false_iff_eq] using this
  let sigs := M.fns.map Fn.sig
  cases hrf : reifyCheckFnsStack sigs M.fns with
  | error _ => rw [hrf] at h; cases h
  | ok flatFns =>
    rw [hrf] at h
    obtain ⟨hFlatEq, hallSpec⟩ := reifyCheckFnsStack_ok_iff sigs M.fns flatFns hrf
    have htblEq :
        flatFns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
          M.fns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) := by
      rw [hFlatEq, mapIdx_map_comp_s]; rfl
    have hmetaEq :
        (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray =
          (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray := by
      rw [hFlatEq, List.map_map]; rfl
    have hctKeysEq :
        collectFnsCallTablesStack flatFns =
          collectFnsCallTablesStack (M.fns.map fnToTFlatFn) := by rw [hFlatEq]
    have hloop := compileTFlatStackFnsLoop_spec
      (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      (collectFnsCallTablesStack flatFns)
      (resolveCallTables (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTablesStack flatFns))
      spInit flatFns #[] #[] #[] #[] rfl rfl rfl
      (fun ff hm => by
        rw [hFlatEq] at hm
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
        exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩)
      (fun i hi => by simp at hi) h
    rcases hloop with ⟨hc32, hf32, hctEq, hct32, hspEq, hfLen, hnLen, htotCsz, hslabMeta,
      _, _, _, hcontigAll, hspec⟩
    have hfLen' : P.fns.size = M.fns.length := by
      rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hnLen' : P.fnNames.size = M.fns.length := by
      rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, CompiledStackFnSpec P (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
          (collectFnsCallTablesStack (M.fns.map fnToTFlatFn)) idx (fnToTFlatFn fn) info := by
      intro idx fn hi hget
      have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
        rw [hFlatEq, List.getElem?_map, hget]; rfl
      have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
      rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
      rw [Array.size_empty, Nat.zero_add, htblEq, hmetaEq, hctKeysEq] at hs
      exact ⟨info, hs⟩
    have hnamesEq : P.fnNames.toList = M.fns.map Fn.name := by
      apply List.ext_getElem?; intro i
      rw [Array.getElem?_toList]
      by_cases hi : i < M.fns.length
      · have hget : M.fns[i]? = some M.fns[i] := List.getElem?_eq_getElem hi
        rcases hspec' i M.fns[i] hi hget with ⟨_, hs⟩
        rw [hs.getName, List.getElem?_map, hget]; rfl
      · rw [Array.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp; omega)]
    have hnodupNames : P.fnNames.toList.Nodup := by
      rw [hnamesEq]
      dsimp only [Module.namesNodup, Module.names] at hnodup
      rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
      exact hnodup
    rw [htblEq, hctKeysEq] at hctEq
    exact ⟨hexEmpty, hnodup, hnodupNames, hsp16, hspEq, hallSpec, hc32, hf32, hctEq, hct32,
      hfLen', hnLen', htotCsz, hslabMeta, hcontigAll, hspec'⟩

private theorem namesNodup_of_nodup_s : ∀ {l : List String}, l.Nodup → namesNodup l = true
  | [], _ => rfl
  | _ :: _, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨hnd.1, namesNodup_of_nodup_s hnd.2⟩

/-- Compiled stack-enabled bytecode programs satisfy `Prog.wf P = true`. -/
theorem compileStack_wf {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) : Prog.wf P = true := by
  have hm := compileStack_meta_aux h
  rcases hm with ⟨_, _, hnodupNames, _, _, hallSpec, hc32, hf32, _, _, hfLen, hnLen, _, _, _, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let fnMeta := (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
  let ctKeys := collectFnsCallTablesStack (M.fns.map fnToTFlatFn)
  have htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true := by
    intro f as bs hany
    rcases lookupFn_eq_lookupFnIdx M f as bs hany with ⟨idx, fn, hlt, hget, _, hlu, _⟩
    refine ⟨idx, hlu, by omega, ?_⟩
    dsimp only [fnMeta]; rw [List.getElem?_toArray, List.getElem?_map, hget]; rfl
  have hmetaLink : ∀ (idx arity rCnt : Nat), fnMeta[idx]? = some (arity, rCnt) →
      ∃ callee : FnInfo, P.fns[idx]? = some callee ∧
        callee.arity.toNat = arity ∧ callee.retCount.toNat = rCnt := by
    intro idx arity rCnt hgetM
    dsimp only [fnMeta] at hgetM
    rw [List.getElem?_toArray, List.getElem?_map] at hgetM
    cases hfn : M.fns[idx]? with
    | none => rw [hfn] at hgetM; cases hgetM
    | some fn =>
      rw [hfn] at hgetM
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgetM
      have hlt : idx < M.fns.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hfn; cases hfn)
      rcases hspec idx fn hlt hfn with ⟨info, hs⟩
      exact ⟨info, hs.getInfo, hs.arityEq.trans hgetM.1, hs.retCountEq.trans hgetM.2⟩
  dsimp only [Prog.wf]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨⟨hfLen.trans hnLen.symm, hc32⟩, hf32⟩, namesNodup_of_nodup_s hnodupNames⟩, ?_⟩
  intro idx hi
  have hiM : idx < M.fns.length := by omega
  have hfnGet : M.fns[idx]? = some M.fns[idx] := List.getElem?_eq_getElem hiM
  rcases hspec idx M.fns[idx] hiM hfnGet with ⟨info, hs⟩
  dsimp only [fnToTFlatFn] at hs
  have hgetI : P.fns[idx] = info := by
    have := hs.getInfo; rw [Array.getElem?_eq_getElem hi] at this; exact Option.some.inj this
  rw [hgetI]
  have hsupFn := (hallSpec M.fns[idx] (List.getElem_mem hiM)).2.2.2.2.2
  have hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true := by
    rw [hs.codeLenEq]
    apply wfRange_of_all_s _ info.entry.toNat hs.codeAt
    intro ins hins
    apply instr_wf_of_meta hmetaLink
    exact emitStack_wfMeta sigs fnTable fnMeta info htbl hs.codeLt32
      info.entry.toNat
      { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
      0 (reifyFunc (M.fns[idx]).body) rfl (Nat.le_refl _)
      (by rw [← emitStack_length info.entry.toNat _ 0, ← hs.codeLenEq]; exact Nat.le_refl _)
      (fun _ hmem => by simp at hmem) hsupFn hins (hs.reqSlotsOk ins hins)
  exact ⟨⟨⟨hs.codeLenPos, hs.codeBounds⟩, hs.arityLeSlots⟩, hwfr⟩

/-- Every function in `compileStack M spInit = .ok P` ends with a terminator (`P.closed = true`). -/
theorem compileStack_closed {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) : P.closed = true := by
  have hm := compileStack_meta_aux h
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, hfLen, _, _, _, _, hspec⟩
  simp only [Prog.closed, Array.all_eq_true, FnInfo.closed]
  intro idx hi
  have hiM : idx < M.fns.length := by omega
  have hfnGet : M.fns[idx]? = some M.fns[idx] := List.getElem?_eq_getElem hiM
  rcases hspec idx M.fns[idx] hiM hfnGet with ⟨info, hs⟩
  dsimp only [fnToTFlatFn] at hs
  have hgetI : P.fns[idx] = info := by
    have := hs.getInfo; rw [Array.getElem?_eq_getElem hi] at this; exact Option.some.inj this
  rw [hgetI]
  let ctx0 : Ctx :=
    { depth := (M.fns[idx]).as.length, lbls := [],
      fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
      ctTable := collectFnsCallTablesStack (M.fns.map fnToTFlatFn) }
  let codeL := emitStack info.entry.toNat ctx0 0 (reifyFunc (M.fns[idx]).body)
  have ⟨hne, ins, hlast, hterm⟩ :=
    emitStack_last_isTerminator info.entry.toNat ctx0 0 (reifyFunc (M.fns[idx]).body)
  have hlenEq : info.codeLen.toNat = codeL.length := hs.codeLenEq
  have hpos : 0 < codeL.length := List.length_pos_iff.mpr hne
  have hlastIdx : codeL[codeL.length - 1]? = some ins := by
    rwa [← List.getLast?_eq_getElem?]
  have hcodeIdx : P.code[info.entry.toNat + info.codeLen.toNat - 1]? = some ins := by
    have hltSub : codeL.length - 1 < codeL.length := Nat.sub_lt hpos Nat.one_pos
    rw [hlenEq, show info.entry.toNat + codeL.length - 1 =
      info.entry.toNat + (codeL.length - 1) by omega]
    exact (hs.codeAt.2 (codeL.length - 1) hltSub).trans hlastIdx
  rw [hcodeIdx]; exact hterm

/-- `compileStack` lays out all functions contiguously covering `[0, P.code.size)`. -/
theorem compileStack_fnCover {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) : checkFnCover P.fns P.code.size = true := by
  have hm := compileStack_meta_aux h
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, htotCsz, _, hcontigAll, _⟩
  have hcontig : checkFnContig P.fns = true := by
    refine checkFnContig_of_prefix P.fns (prefixFnEntrySum P.fns) rfl ?_
    intro i hi
    obtain ⟨hpos, hent⟩ := hcontigAll i hi
    exact ⟨hpos, hent, by simp [prefixFnEntrySum, Array.getD, hi]⟩
  have htot : totalFnCodeLen P.fns = P.code.size := by
    unfold totalFnCodeLen
    have hex : P.fns.extract 0 P.fns.size = P.fns := by
      apply Array.ext
      · simp
      · intro i _ _; simp
    rw [← hex, foldl_codeLen_eq_prefix P.fns P.fns.size (Nat.le_refl _), htotCsz]
  simp [checkFnCover, hcontig, htot]

/-- `compileStack` records 16-byte-aligned `spInit`. -/
theorem compileStack_spInit {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) :
    P.spInit = spInit ∧ spInit.toNat % 16 = 0 := by
  rcases compileStack_meta_aux h with ⟨_, _, _, hsp16, hspEq, _⟩
  exact ⟨hspEq, hsp16⟩

/-- On any non-empty module (`M.fns ≠ []`), `compileStack` produces `P.stackActive = true` with
`P.fnStackBytes.size = P.fns.size`. -/
theorem compileStack_stackActive {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) (hne : M.fns ≠ []) :
    P.stackActive = true ∧ P.fnStackBytes.size = P.fns.size := by
  have hcov := compileStack_fnCover h
  simp only [checkFnCover, Bool.and_eq_true] at hcov
  rcases compileStack_meta_aux h with ⟨_, _, _, _, _, _, _, _, _, _, hfLen, _, _, hslabMeta, _, _⟩
  have hpos : 0 < P.fns.size := by
    rw [hfLen]; exact List.length_pos_iff.mpr hne
  rcases hslabMeta with ⟨h0, _⟩ | ⟨_, hszEq⟩
  · omega
  · refine ⟨?_, hszEq⟩
    have hneArr : P.fnStackBytes.isEmpty = false := by
      cases he : P.fnStackBytes.isEmpty with
      | false => rfl
      | true => have := Array.isEmpty_iff.mp he; rw [this] at hszEq; simp at hszEq; omega
    simp [Prog.stackActive, stackLayoutOk, hneArr, hszEq, hcov.1]

theorem compileStack_namesNodup {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) : (M.fns.map Fn.name).Nodup := by
  rcases compileStack_meta_aux h with ⟨hex, hnd, _⟩
  dsimp only [Module.namesNodup, Module.names] at hnd
  rw [hex, List.map_nil, List.append_nil] at hnd
  exact hnd

private theorem getElem_eq_of_nodup_s {l : List String} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons _ _ ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ _ =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ _ =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ _ =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem findIdx?_loop_eq_s : ∀ {arr : Array String} {x : String} {k idx : Nat},
    arr.toList.Nodup → k ≤ idx → idx < arr.size → arr[idx]? = some x →
    Array.findIdx?.loop (· == x) arr k = some idx := by
  intro arr x k idx hnd hk hlt hget
  have hdiff : ∀ d, idx = k + d → Array.findIdx?.loop (· == x) arr k = some idx := by
    intro d; induction d generalizing k with
    | zero =>
      intro hd; subst hd; rw [Array.findIdx?.loop]; simp only [hlt, dite_true]
      have hkx : arr[idx] = x := by
        rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      simp [hkx]
    | succ _ ih =>
      intro hd; rw [Array.findIdx?.loop]; have hklt : k < arr.size := by omega
      simp only [hklt, dite_true]
      have hne : arr[k] ≠ x := by
        intro heq
        have hidxget : arr[idx] = x := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        have hdup : arr.toList[k] = arr.toList[idx] := by
          simp only [Array.getElem_toList]; exact heq.trans hidxget.symm
        have := getElem_eq_of_nodup_s hnd (by simpa using hklt) (by simpa using hlt) hdup; omega
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (by omega)
  exact hdiff (idx - k) (by omega)

/-- Per-function metadata, code placement, and stack slab size for `fn ∈ M.fns` after
`compileStack M spInit = .ok P`. -/
theorem compileStack_fn_info {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∃ idx info,
      M.fns[idx]? = some fn ∧
      P.fns[idx]? = some info ∧
      P.fnNames[idx]? = some fn.name ∧
      P.findFn fn.name = some idx ∧
      P.fnStackBytes[idx]? = some (UInt32.ofNat (fnStackSlabBytes (reifyFunc fn.body))) ∧
      fnStackSlabBytes (reifyFunc fn.body) < 2 ^ 32 ∧
      fn.as.all tyFiSupported = true ∧
      fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧
      fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiStackSupported (M.fns.map Fn.sig) (reifyFunc fn.body) = true ∧
      info.codeLen.toNat = sizeStack { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ∧
      info.entry.toNat + info.codeLen.toNat ≤ P.code.size ∧
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 ∧
      info.arity.toNat = fn.as.length ∧
      info.retCount.toNat = fn.rs.length ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      info.numSlots.toNat < 65536 ∧
      CodeAtStack P info.entry.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
          ctTable := collectFnsCallTablesStack (M.fns.map fnToTFlatFn) }
        0 (reifyFunc fn.body) := by
  have hm := compileStack_meta_aux h
  rcases hm with ⟨_, _, hnodupNames, _, _, hallSpec, _, _, _, _, hfLen, _, _, _, _, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hfnGet : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hfnGet with ⟨info, hs⟩
  have hsup := hallSpec fn hfn
  have hpos : 0 < P.fns.size := by omega
  have hfind : P.findFn fn.name = some idx := by
    dsimp only [Prog.findFn, Array.findIdx?]
    exact findIdx?_loop_eq_s hnodupNames (Nat.zero_le idx) (by omega) hs.getName
  exact ⟨idx, info, hfnGet, hs.getInfo, hs.getName, hfind, hs.getSlab hpos, hs.slabLt32,
    hsup.1, hsup.2.1, hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2,
    by rw [hs.codeLenEq, emitStack_length]; rfl, hs.codeBounds, hs.codeLt32,
    hs.arityEq, hs.retCountEq, hs.arityLeSlots, hs.slotsLt65536, hs.codeAt⟩

/-- Call-table resolution and size bound after `compileStack M spInit = .ok P`. -/
theorem compileStack_callTables_eq {M : Module} {spInit : UInt64} {P : Prog}
    (h : compileStack M spInit = .ok P) :
    P.callTables = resolveCallTables
      (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (collectFnsCallTablesStack (M.fns.map fnToTFlatFn)) ∧
      P.callTables.size < 2 ^ 32 := by
  rcases compileStack_meta_aux h with ⟨_, _, _, _, _, _, _, _, hct, hct32, _⟩
  exact ⟨hct, hct32⟩

end LeanQbe.T.FastInterp
