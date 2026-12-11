module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.CompileSoundCommon
public import LeanQbe.T.FastInterp.CompileWfLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FlatInterp

/-!
# Bytecode Layout, `emit_length`, and `CodeAt` (`LeanQbe.T.FastInterp.CodeAtLemmas`)

Proves:
* `CodeSliceAt` and `CodeAt` sub-term and group-block PC layout lemmas.
* `emit_length : (emit base ctx tf).length = size ctx.toDepth tf` and `size_pos`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## `CodeSliceAt` and `CodeAt` -/

/-- `code` contains `xs` contiguously starting at `pc`. -/
@[expose] def CodeSliceAt (code : Array Instr) (pc : Nat) (xs : List Instr) : Prop :=
  pc + xs.length ≤ code.size ∧ ∀ (i : Nat), i < xs.length → code[pc + i]? = xs[i]?

/-- Compiled `TFlat rs` term `tf` sits at `pc` under context `ctx` in `P.code`. -/
@[expose] def CodeAt (P : Prog) (pc : Nat) (ctx : Ctx) {rs : List Ty} (tf : TFlat rs) : Prop :=
  CodeSliceAt P.code pc (emit pc ctx tf)

theorem codeSliceAt_nil (code : Array Instr) (pc : Nat) (h : pc ≤ code.size) :
    CodeSliceAt code pc [] :=
  ⟨by simpa using h, fun _ hi => by simp at hi⟩

theorem codeSliceAt_singleton_get {code : Array Instr} {pc : Nat} {x : Instr}
    (h : CodeSliceAt code pc [x]) : code[pc]? = some x := by
  have h0 := h.2 0 (by simp)
  simpa using h0

theorem codeSliceAt_append_left {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code pc (xs ++ ys)) : CodeSliceAt code pc xs := by
  refine ⟨by have := h.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have hi' : i < (xs ++ ys).length := by simp only [List.length_append]; omega
  have hget := h.2 i hi'
  rw [List.getElem?_append_left hi] at hget
  exact hget

theorem codeSliceAt_append_right {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code pc (xs ++ ys)) : CodeSliceAt code (pc + xs.length) ys := by
  refine ⟨by have := h.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have hi' : xs.length + i < (xs ++ ys).length := by simp only [List.length_append]; omega
  have hget := h.2 (xs.length + i) hi'
  rw [List.getElem?_append_right (Nat.le_add_right xs.length i)] at hget
  simp only [Nat.add_sub_cancel_left] at hget
  simpa [Nat.add_assoc] using hget

theorem codeSliceAt_of_append {code : Array Instr} {pc : Nat} {xs ys : List Instr}
    (h1 : CodeSliceAt code pc xs) (h2 : CodeSliceAt code (pc + xs.length) ys) :
    CodeSliceAt code pc (xs ++ ys) := by
  refine ⟨by have := h2.1; simp only [List.length_append]; omega, fun i hi => ?_⟩
  by_cases hix : i < xs.length
  · rw [List.getElem?_append_left hix]
    exact h1.2 i hix
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hix
    have hj : i - xs.length < ys.length := by
      simp only [List.length_append] at hi; omega
    have hget := h2.2 (i - xs.length) hj
    rw [show pc + xs.length + (i - xs.length) = pc + i by omega] at hget
    rw [List.getElem?_append_right hge]
    exact hget

theorem codeSliceAt_array_append_left {a b : Array Instr} {pc : Nat} {xs : List Instr}
    (h : CodeSliceAt a pc xs) : CodeSliceAt (a ++ b) pc xs := by
  refine ⟨by have := h.1; simp only [Array.size_append]; omega, fun i hi => ?_⟩
  have hlt : pc + i < a.size := by have := h.1; omega
  rw [Array.getElem?_append_left hlt]
  exact h.2 i hi

theorem codeSliceAt_array_append_self (a : Array Instr) (xs : List Instr) :
    CodeSliceAt (a ++ xs.toArray) a.size xs := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hge : a.size ≤ a.size + i := Nat.le_add_right _ _
  rw [Array.getElem?_append_right hge]
  simp only [Nat.add_sub_cancel_left]
  rw [Array.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem hi]
  simp

/-! ## Exact Emission Length (`emit_length`) and Positivity (`size_pos`) -/

theorem materializeArg_length (depth scratch : Nat) {t : Ty} (a : Arg K t) :
    (materializeArg depth scratch a).1.length = argImmCost a := by
  cases a <;> rfl

theorem emitArgsTo_length (depth dstBase : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (emitArgsTo depth dstBase args).length = ts.length
  | [], () => rfl
  | _ :: _, (a, as) => by
    simp only [emitArgsTo, List.length_cons]
    rw [emitArgsTo_length depth (dstBase + 1) as]

theorem emitMoveArg_length (depth : Nat) {t : Ty} (a : Arg K t) :
    (emitMoveArg depth a).length = 1 := rfl

theorem emitUnary_length (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → Instr) :
    (emitUnary depth a mk).length = argImmCost a + 1 := by
  dsimp only [emitUnary]
  rw [List.length_append, materializeArg_length]
  rfl

theorem emitBinComm_length (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr) :
    (emitBinComm depth a b mkRR mkRI).length =
      match a, b with
      | .imm _, .imm _ => 2
      | _, _ => 1 := by
  cases a <;> cases b <;> rfl

theorem emitBinNonComm_length (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr) :
    (emitBinNonComm depth a b mkRR mkRI).length =
      match a, b with
      | .imm _, .imm _ => 2
      | .imm _, .var _ => 2
      | .var _, _ => 1 := by
  cases a <;> cases b <;> rfl

theorem emitShift_length (depth n : Nat) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt8 → Instr) :
    (emitShift depth n a b mkRR mkRI).length =
      if n == 0 then 1
      else match a, b with
        | .imm _, .imm _ => 2
        | .imm _, .var _ => 2
        | .var _, _ => 1 := by
  dsimp only [emitShift]
  split
  · rfl
  · cases a <;> cases b <;> rfl

theorem emitCmp_length (depth : Nat) (o : CmpOp) {t : Ty} (sh : UInt8) (a b : Arg K t) :
    (emitCmp depth o sh a b).length =
      match a, b with
      | .imm _, .imm _ => 2
      | _, _ => 1 := by
  cases a <;> cases b <;> rfl

theorem emitBinNoImm_length (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → Instr) :
    (emitBinNoImm depth a b mkRR).length = argImmCost a + argImmCost b + 1 := by
  dsimp only [emitBinNoImm]
  simp only [List.length_append, List.length_singleton, materializeArg_length]

theorem emitBin2_length (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → Instr) :
    (emitBin2 depth a b mk).length = argImmCost a + argImmCost b + 1 := by
  dsimp only [emitBin2]
  simp only [List.length_append, List.length_singleton, materializeArg_length]

theorem emitTern_length (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1)
    (a2 : Arg K t2) (mk : Slot → Slot → Slot → Slot → Instr) :
    (emitTern depth a0 a1 a2 mk).length = argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := by
  dsimp only [emitTern]
  simp only [List.length_append, List.length_singleton, materializeArg_length]

theorem emitTern2_length (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1)
    (a2 : Arg K t2) (mk : Slot → Slot → Slot → Slot → Slot → Instr) :
    (emitTern2 depth a0 a1 a2 mk).length = argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := by
  dsimp only [emitTern2]
  simp only [List.length_append, List.length_singleton, materializeArg_length]

private theorem emitOp_length_aux (depth : Nat) :
    {ts : List Ty} → (op : Op K ts) →
    (emitOp depth op).length = (emitOp 0 op).length
  | _, ⟨.copy _, (_, ())⟩ | _, ⟨.declassify _, (_, ())⟩ => rfl
  | _, ⟨.add t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.sub t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.mul t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.neg t, (a, ())⟩ => by
    cases t <;> cases a <;> rfl
  | _, ⟨.and t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.or t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.xor t, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.not t, (a, ())⟩ => by
    cases t <;> cases a <;> rfl
  | _, ⟨.shl t, (a, b, ())⟩ => by
    cases t with
    | bits n => cases n <;> cases a <;> cases b <;> rfl
    | _ => rfl
  | _, ⟨.lshr t, (a, b, ())⟩ => by
    cases t with
    | bits n => cases n <;> cases a <;> cases b <;> rfl
    | _ => rfl
  | _, ⟨.ashr t, (a, b, ())⟩ => by
    cases t with
    | bits n => cases n <;> cases a <;> cases b <;> rfl
    | _ => rfl
  | _, ⟨.rotl t, (a, b, ())⟩ => by
    cases t with
    | bits n => cases n <;> cases a <;> cases b <;> rfl
    | _ => rfl
  | _, ⟨.rotr t, (a, b, ())⟩ => by
    cases t with
    | bits n => cases n <;> cases a <;> cases b <;> rfl
    | _ => rfl
  | _, ⟨.bswap t, (a, ())⟩ => by
    cases t with
    | bool => cases a <;> rfl
    | bits n =>
      cases a <;> (
        change List.length (if 8 * (n / 8) == 0 then _ else _) =
            List.length (if 8 * (n / 8) == 0 then _ else _)
        split <;> rfl)
    | _ => rfl
  | _, ⟨.clz n, (a, ())⟩ => by
    cases n <;> cases a <;> rfl
  | _, ⟨.ctz n, (a, ())⟩ => by
    cases n <;> cases a <;> rfl
  | _, ⟨.popcnt n, (a, ())⟩ => by
    cases n <;> cases a <;> rfl
  | _, ⟨.cmp o t _ rfl, (a, b, ())⟩ => by
    cases t <;> cases a <;> cases b <;> rfl
  | _, ⟨.select t, (c, a, b, ())⟩ => by
    cases t <;> cases c <;> cases a <;> cases b <;> rfl
  | _, ⟨.zext m n, (a, ())⟩ => by
    cases a <;> (
      change List.length (if m ≤ n then _ else _) = List.length (if m ≤ n then _ else _)
      split <;> rfl)
  | _, ⟨.sext m n, (a, ())⟩ => by
    cases a <;> (
      change List.length (if !(m ≤ n) then _ else if m == 0 then _ else _) =
          List.length (if !(m ≤ n) then _ else if m == 0 then _ else _)
      split <;> try split
      all_goals rfl)
  | _, ⟨.trunc m n, (a, ())⟩ => by
    cases a <;> (
      change List.length (if n ≤ m then _ else _) = List.length (if n ≤ m then _ else _)
      split <;> rfl)
  | _, ⟨.ofBool n, (c, ())⟩ => by
    cases c <;> rfl
  | _, ⟨.addc n, (a, b, c, ())⟩ => by
    cases a <;> cases b <;> cases c <;> rfl
  | _, ⟨.subb n, (a, b, c, ())⟩ => by
    cases a <;> cases b <;> cases c <;> rfl
  | _, ⟨.umulw n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.smulw n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.udiv n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.sdiv n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.urem n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.srem n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.udiv0 n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.sdiv0 n, (a, b, ())⟩ => by
    cases n <;> cases a <;> cases b <;> rfl
  | _, ⟨.bitcast _ _ _, (a, ())⟩ => rfl
  | _, ⟨.blend t m h, _⟩ => by cases h; cases t <;> rfl
  | _, ⟨.mkpair t u, _⟩ | _, ⟨.unpair t u, _⟩ => by
    cases t <;> cases u <;> rfl
  | _, ⟨.ternlog t _, _⟩
  | _, ⟨.shufd t _, _⟩ | _, ⟨.shufb t, _⟩ | _, ⟨.alignr t _, _⟩ | _, ⟨.blendw t _, _⟩
  | _, ⟨.fadd t, _⟩ | _, ⟨.fsub t, _⟩ | _, ⟨.fmul t, _⟩ | _, ⟨.fdiv t, _⟩
  | _, ⟨.ffma t, _⟩ | _, ⟨.fsqrt t, _⟩ | _, ⟨.fneg t, _⟩ | _, ⟨.fabs t, _⟩
  | _, ⟨.fcmp _ t _ _, _⟩ => by
    cases t <;> rfl
  | _, ⟨.pcmpMask _ t, (_, _, ())⟩ | _, ⟨.perm128 t _, (_, _, ())⟩
  | _, ⟨.vmovemask t, (_, ())⟩ => by cases t <;> rfl
  | _, ⟨.insertLane u t _, (_, _, ())⟩ | _, ⟨.permd u t, (_, _, ())⟩
  | _, ⟨.splat u t, (_, ())⟩ | _, ⟨.extractLane u t _, (_, ())⟩ => by
    cases u <;> cases t <;> rfl
  | _, ⟨.fshl _, _⟩ | _, ⟨.fshr _, _⟩
  | _, ⟨.cls _, _⟩ | _, ⟨.rbit _, _⟩
  | _, ⟨.sha256rnds2, _⟩ | _, ⟨.sha256msg1, _⟩ | _, ⟨.sha256msg2, _⟩
  | _, ⟨.fptoui _ _, _⟩ | _, ⟨.fptosi _ _, _⟩
  | _, ⟨.uitofp _ _, _⟩ | _, ⟨.sitofp _ _, _⟩ | _, ⟨.fcvt _ _, _⟩ | _, ⟨.prefetch _, _⟩
  | _, ⟨.urem0 _, _⟩ | _, ⟨.srem0 _, _⟩ =>
    rfl

theorem emitOp_length (depth : Nat) {ts : List Ty} (op : Op K ts) :
    (emitOp depth op).length = sizeOp op :=
  emitOp_length_aux depth op

theorem emitLoad_length (depth : Nat) (t : Ty) (a : Arg K i64) :
    (emitLoad depth t a).length = argImmCost a + 1 := by
  dsimp only [emitLoad]
  rw [List.length_append, materializeArg_length]
  rfl

theorem emitStore_length (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) :
    (emitStore depth v a).length = argImmCost v + argImmCost a + 1 := by
  dsimp only [emitStore]
  simp only [List.length_append, List.length_singleton, materializeArg_length]

theorem emitRet_length (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) → (emitRet depth vs).length = sizeRet vs
  | [], () => rfl
  | [_], (.var _, ()) => rfl
  | [_], (.imm _, ()) => by
    simp only [emitRet, sizeRet, List.length_append, List.length_singleton, emitArgsTo_length]
  | _ :: _ :: _, vs => by
    simp only [emitRet, sizeRet, List.length_append, List.length_singleton, emitArgsTo_length]

theorem emitJumpMoves_length (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts) :
    (emitJumpMoves depth dstBase tgtPc args).length = sizeJumpMoves depth dstBase args := by
  dsimp only [emitJumpMoves, sizeJumpMoves]
  by_cases h : noOverwrite [] (collectJumpMoves depth dstBase args) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_mapIdx,
      List.length_singleton]
    omega

theorem collectGroupLbls_append {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    collectGroupLbls dctx' savedDepth bodies pc acc =
      collectGroupLbls dctx' savedDepth bodies pc [] ++ acc
  | _, .nil, _, _ => rfl
  | _, .cons (ts := ts) b bs, pc, acc => by
    dsimp only [collectGroupLbls]
    rw [collectGroupLbls_append dctx' savedDepth bs (pc + size (dctx'.pushDepth ts.length) b)
        (⟨pc, savedDepth, ts.length⟩ :: acc),
      collectGroupLbls_append dctx' savedDepth bs (pc + size (dctx'.pushDepth ts.length) b)
        [⟨pc, savedDepth, ts.length⟩]]
    simp [List.append_assoc]

theorem collectGroupLbls_map_savedDepth {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (collectGroupLbls dctx' savedDepth bodies pc acc).map (·.savedDepth) =
      pushGroupDepths savedDepth sig (acc.map (·.savedDepth))
  | _, .nil, _, _ => rfl
  | _, .cons _ bs, pc, acc => by
    dsimp only [collectGroupLbls, pushGroupDepths]
    exact collectGroupLbls_map_savedDepth dctx' savedDepth bs _ _

theorem collectGroupLbls_length {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) → (acc : List LblInfo) →
    (collectGroupLbls dctx' savedDepth bodies pc acc).length = sig.length + acc.length
  | _, .nil, _, acc => by simp [collectGroupLbls]
  | _, .cons _ bs, pc, acc => by
    dsimp only [collectGroupLbls]
    rw [collectGroupLbls_length dctx' savedDepth bs _ _]
    simp; omega

mutual
theorem emit_length (base : Nat) (ctx : Ctx) {rs : List Ty} :
    (tf : TFlat rs) → (emit base ctx tf).length = size ctx.toDepth tf
  | .let_ op k => by
    dsimp only [emit, size]
    rw [List.length_append, emitOp_length, emit_length _ (ctx.pushDepth _) k]
    rfl
  | .roAddr _ _ => rfl
  | .load t a k => by
    dsimp only [emit, size]
    rw [List.length_append, emitLoad_length, emit_length _ (ctx.pushDepth 1) k]
    rfl
  | .store v a k => by
    dsimp only [emit, size]
    rw [List.length_append, emitStore_length, emit_length _ ctx k]
  | .call f bs args k _ => by
    dsimp only [emit, size]
    simp only [List.length_append, List.length_singleton, emitArgsTo_length]
    rw [emit_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .callTable _ bs idx _ k => by
    dsimp only [emit, size]
    simp only [List.length_append, List.length_singleton, emitArgsTo_length]
    rw [show (materializeArg ctx.depth (ctx.depth + _) idx).1.length = argImmCost idx by
          cases idx <;> rfl]
    rw [emit_length _ (ctx.pushDepth bs.length) k]
    rfl
  | .stackalloc _ _ _ _ _ => rfl
  | .jnz (.imm true) t _ => emit_length base ctx t
  | .jnz (.imm false) _ e => emit_length base ctx e
  | .jnz (.var _) t e => by
    dsimp only [emit, size]
    simp only [List.length_append, List.length_singleton]
    rw [emit_length _ ctx e, emit_length _ ctx t]
  | .jump j args => by
    dsimp only [emit, size, Ctx.toDepth]
    rw [listNatGet?_map_savedDepth]
    cases listLblGet? ctx.lbls j with
    | none => rfl
    | some info => exact emitJumpMoves_length _ _ _ args
  | .ret vs => emitRet_length ctx.depth vs
  | .exit _ _ => rfl
  | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [emit, size, Ctx.toDepth]
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let lbls' := collectGroupLbls dctx' ctx.depth bodies (base + size dctx' k) ctx.lbls
    let ctx' : Ctx := { ctx with lbls := lbls' }
    have hto : ctx'.toDepth = dctx' := by
      dsimp only [Ctx.toDepth, ctx', lbls']
      rw [collectGroupLbls_map_savedDepth]
    rw [List.length_append, emit_length _ ctx' k, emitBlocks_length _ ctx' bodies, hto]

theorem emitBlocks_length (base : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (emitBlocks base ctx bodies).length = sizeBlocks ctx.toDepth bodies
  | _, .nil => rfl
  | _, .cons (ts := ts) b bs => by
    dsimp only [emitBlocks, sizeBlocks]
    rw [List.length_append, emit_length _ (ctx.pushDepth ts.length) b, emitBlocks_length _ ctx bs]
    rfl
end

theorem size_pos (dctx : DepthCtx) {rs : List Ty} : (tf : TFlat rs) → 0 < size dctx tf
  | .let_ (ts := ts) _ k => by
    dsimp only [size]; have := size_pos (dctx.pushDepth ts.length) k; omega
  | .roAddr _ _ => by dsimp only [size]; omega
  | .load _ _ _ => by dsimp only [size]; omega
  | .store _ _ _ => by dsimp only [size]; omega
  | .call _ _ _ _ _ => by dsimp only [size]; omega
  | .callTable _ _ _ _ _ => by dsimp only [size]; omega
  | .stackalloc _ _ _ _ _ => by simp [size]
  | .jnz (.imm true) t _ => size_pos dctx t
  | .jnz (.imm false) _ e => size_pos dctx e
  | .jnz (.var _) _ _ => by dsimp only [size]; omega
  | .jump j args => by
    dsimp only [size]
    cases listNatGet? dctx.lbls j with
    | none => simp
    | some sd => exact sizeJumpMoves_pos dctx.depth sd args
  | .ret vs => sizeRet_pos vs
  | .exit _ _ => by simp [size]
  | .hlt => by simp [size]
  | .group (sig := sig) bodies k => by
    dsimp only [size]
    have := size_pos { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls } k
    omega

/-! ## Sub-Term `CodeAt` and Group Label Layout Lemmas -/

theorem codeAt_let {P : Prog} {pc : Nat} {ctx : Ctx} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} (h : CodeAt P pc ctx (.let_ op k)) :
    CodeSliceAt P.code pc (emitOp ctx.depth op) ∧
      CodeAt P (pc + (emitOp ctx.depth op).length) (ctx.pushDepth ts.length) k := by
  dsimp only [CodeAt, emit] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAt_load {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t : Ty} {a : Arg K i64} {k : TFlat rs} (h : CodeAt P pc ctx (.load t a k)) :
    CodeSliceAt P.code pc (emitLoad ctx.depth t a) ∧
      CodeAt P (pc + (emitLoad ctx.depth t a).length) (ctx.pushDepth 1) k := by
  dsimp only [CodeAt, emit] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAt_store {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (h : CodeAt P pc ctx (.store v a k)) :
    CodeSliceAt P.code pc (emitStore ctx.depth v a) ∧
      CodeAt P (pc + (emitStore ctx.depth v a).length) ctx k := by
  dsimp only [CodeAt, emit] at h ⊢
  exact ⟨codeSliceAt_append_left h, codeSliceAt_append_right h⟩

theorem codeAt_call {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {f : Sym} {as : List Ty} {bs : List Ty} {hint : InlineHint}
    {args : Tup (Arg K) as} {k : TFlat rs}
    (h : CodeAt P pc ctx (.call f bs (hint := hint) args k)) :
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .call (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    CodeSliceAt P.code pc pre ∧
      P.code[pc + pre.length]? = some callIns ∧
      CodeAt P (pc + pre.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [CodeAt, emit] at h ⊢
  have h12 := codeSliceAt_append_left h
  have h3 := codeSliceAt_append_right h
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton] at h3
  exact ⟨h1, codeSliceAt_singleton_get h2, h3⟩

theorem codeAt_callTable {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {tbl : CallTable} {as : List Ty} {bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : CodeAt P pc ctx (.callTable tbl bs idx args k)) :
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
      CodeAt P (pc + preArgs.length + mIdx.1.length + 1) (ctx.pushDepth bs.length) k := by
  dsimp only [CodeAt, emit] at h ⊢
  have h123 := codeSliceAt_append_left h
  have h4 := codeSliceAt_append_right h
  have h12 := codeSliceAt_append_left h123
  have h3 := codeSliceAt_append_right h123
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at h3 h4
  exact ⟨h1, h2, codeSliceAt_singleton_get h3, h4⟩

theorem codeAt_jnz_imm_true {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t e : TFlat rs} (h : CodeAt P pc ctx (.jnz (.imm true) t e)) :
    CodeAt P pc ctx t := h

theorem codeAt_jnz_imm_false {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {t e : TFlat rs} (h : CodeAt P pc ctx (.jnz (.imm false) t e)) :
    CodeAt P pc ctx e := h

theorem codeAt_jnz_var {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {i : Nat} {t e : TFlat rs} (h : CodeAt P pc ctx (.jnz (.var i) t e)) :
    let szE := size ctx.toDepth e
    P.code[pc]? = some (.jnz (slotOf ctx.depth i) (UInt32.ofNat (pc + 1 + szE))) ∧
      CodeAt P (pc + 1) ctx e ∧
      CodeAt P (pc + 1 + szE) ctx t := by
  dsimp only [CodeAt, emit] at h ⊢
  have h12 := codeSliceAt_append_left h
  have h3 := codeSliceAt_append_right h
  have h1 := codeSliceAt_append_left h12
  have h2 := codeSliceAt_append_right h12
  simp only [List.length_append, List.length_singleton, emit_length] at h3
  rw [← Nat.add_assoc] at h3
  simp only [List.length_singleton] at h2
  exact ⟨codeSliceAt_singleton_get h1, h2, h3⟩

/-- Construct the inner `Ctx` created by `group` for `bodies` and `k` at `pc`. -/
@[expose] def groupInnerCtx (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) : Ctx :=
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  let kSize := size dctx' k
  { ctx with lbls := collectGroupLbls dctx' ctx.depth bodies (pc + kSize) ctx.lbls }

theorem groupInnerCtx_toDepth (pc : Nat) (ctx : Ctx) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (k : TFlat rs) :
    (groupInnerCtx pc ctx bodies k).toDepth =
      { depth := ctx.depth
        lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) } := by
  dsimp only [groupInnerCtx, Ctx.toDepth]; rw [collectGroupLbls_map_savedDepth]

theorem codeAt_group {P : Prog} {pc : Nat} {ctx : Ctx} {rs : List Ty}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs}
    (h : CodeAt P pc ctx (.group bodies k)) :
    let ctx' := groupInnerCtx pc ctx bodies k
    let kSize := size ctx'.toDepth k
    CodeAt P pc ctx' k ∧
      CodeSliceAt P.code (pc + kSize) (emitBlocks (pc + kSize) ctx' bodies) := by
  dsimp only [CodeAt, emit] at h
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hk : CodeAt P pc (groupInnerCtx pc ctx bodies k) k := codeSliceAt_append_left h
  have hb := codeSliceAt_append_right h
  change CodeSliceAt P.code (pc + (emit pc (groupInnerCtx pc ctx bodies k) k).length)
    (emitBlocks (pc + size dctx' k) (groupInnerCtx pc ctx bodies k) bodies) at hb
  have hto : (groupInnerCtx pc ctx bodies k).toDepth = dctx' :=
    groupInnerCtx_toDepth pc ctx bodies k
  rw [← hto, emit_length] at hb
  exact ⟨hk, hb⟩

theorem codeSliceAt_blocks_lookup {P : Prog} {rs : List Ty} (ctx' : Ctx) (savedDepth : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    CodeSliceAt P.code curPc (emitBlocks curPc ctx' bodies) →
    ∀ idx, idx < sig.length →
      match listGet? (pushTBlocks bodies []) idx,
            listLblGet? (collectGroupLbls ctx'.toDepth savedDepth bodies curPc []) idx with
      | some ⟨ts, b⟩, some info =>
        info.savedDepth = savedDepth ∧
        info.arity = ts.length ∧
        curPc ≤ info.pc ∧
        info.pc + size (ctx'.toDepth.pushDepth ts.length) b ≤
          curPc + sizeBlocks ctx'.toDepth bodies ∧
        CodeAt P info.pc (ctx'.pushDepth ts.length) b
      | _, _ => False
  | _, .nil, _, _, idx, hlt => by simp at hlt
  | _, .cons (ts := ts) (sig := sig') b bs, curPc, hcode, idx, hlt => by
    dsimp only [emitBlocks] at hcode
    have hb := codeSliceAt_append_left hcode
    have hbs := codeSliceAt_append_right hcode
    rw [emit_length, ctx_pushDepth_toDepth] at hbs
    have ih := codeSliceAt_blocks_lookup ctx' savedDepth bs
      (curPc + size (ctx'.toDepth.pushDepth ts.length) b) hbs
    have hp : pushTBlocks (.cons (ts := ts) b bs) [] = pushTBlocks bs [] ++ [⟨ts, b⟩] := by
      change pushTBlocks bs [⟨ts, b⟩] = pushTBlocks bs [] ++ [⟨ts, b⟩]
      exact pushTBlocks_append bs [⟨ts, b⟩]
    have hc : collectGroupLbls ctx'.toDepth savedDepth (.cons (ts := ts) b bs) curPc [] =
        collectGroupLbls ctx'.toDepth savedDepth bs
          (curPc + size (ctx'.toDepth.pushDepth ts.length) b) [] ++
          [⟨curPc, savedDepth, ts.length⟩] := by
      change collectGroupLbls ctx'.toDepth savedDepth bs
        (curPc + size (ctx'.toDepth.pushDepth ts.length) b) [⟨curPc, savedDepth, ts.length⟩] = _
      exact collectGroupLbls_append _ savedDepth bs _ [⟨curPc, savedDepth, ts.length⟩]
    have hsb : sizeBlocks ctx'.toDepth (.cons (ts := ts) b bs) =
        size (ctx'.toDepth.pushDepth ts.length) b + sizeBlocks ctx'.toDepth bs := rfl
    rw [hp, hc, hsb, listGet?_eq_getElem?, listLblGet?_eq_getElem?]
    have hlen1 : (pushTBlocks bs []).length = sig'.length := pushTBlocks_length bs
    have hlen2 : (collectGroupLbls ctx'.toDepth savedDepth bs
        (curPc + size (ctx'.toDepth.pushDepth ts.length) b) []).length = sig'.length := by
      simpa using collectGroupLbls_length ctx'.toDepth savedDepth bs
        (curPc + size (ctx'.toDepth.pushDepth ts.length) b) []
    by_cases hidx : idx < sig'.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        ← listGet?_eq_getElem?, ← listLblGet?_eq_getElem?]
      have hih := ih idx hidx
      cases h1 : listGet? (pushTBlocks bs []) idx <;>
        cases h2 : listLblGet? (collectGroupLbls ctx'.toDepth savedDepth bs
          (curPc + size (ctx'.toDepth.pushDepth ts.length) b) []) idx <;>
        rw [h1, h2] at hih
      · exact hih
      · exact hih
      · exact hih
      · rcases hih with ⟨hsd, har, hpc1, hpc2, hca⟩
        exact ⟨hsd, har, by omega, by omega, hca⟩
    · have heq : idx = sig'.length := by
        simp only [List.length_cons] at hlt
        omega
      subst heq
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        hlen1, hlen2]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      have hsz : size (ctx'.toDepth.pushDepth ts.length) b =
          (emit curPc (ctx'.pushDepth ts.length) b).length := by
        rw [emit_length, ctx_pushDepth_toDepth]
      exact ⟨trivial, trivial, Nat.le_refl _, by omega, hb⟩


end LeanQbe.T.FastInterp
