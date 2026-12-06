module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.CompileWfLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatDirectLemmas

/-!
# Bytecode Layout, `emit_length`, `CodeAt`, and `compile_wf` (`LeanQbe.T.FastInterp.CodeLemmas`)

Proves:
* `CodeSliceAt` and `CodeAt` sub-term and group-block PC layout lemmas.
* `emit_length : (emit base ctx tf).length = size ctx.toDepth tf` and `size_pos`.
* `compile_wf : compile M = .ok P → Prog.wf P = true`.
* Entry-point and function-table invariants for compiled modules (`compile_fn_info`,
  `lookupFn_eq_lookupFnIdx`).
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
  | _, ⟨.copy _, (_, ())⟩ => rfl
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
    | bits n =>
      cases a <;> (
        change List.length (if n % 8 != 0 then _ else if n == 0 then _ else _) =
            List.length (if n % 8 != 0 then _ else if n == 0 then _ else _)
        split <;> try split
        all_goals rfl)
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
  | _, ⟨.fshl _, _⟩ | _, ⟨.fshr _, _⟩
  | _, ⟨.cls _, _⟩ | _, ⟨.rbit _, _⟩
  | _, ⟨.sha256rnds2, _⟩ | _, ⟨.sha256msg1, _⟩ | _, ⟨.sha256msg2, _⟩
  | _, ⟨.fptoui _ _, _⟩ | _, ⟨.fptosi _ _, _⟩
  | _, ⟨.uitofp _ _, _⟩ | _, ⟨.sitofp _ _, _⟩ | _, ⟨.fcvt _ _, _⟩ | _, ⟨.prefetch _, _⟩ =>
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

theorem sizeRet_pos : {rs : List Ty} → (vs : Tup (Arg K) rs) → 0 < sizeRet vs
  | [], () => by simp [sizeRet]
  | [_], (.var _, ()) => by simp [sizeRet]
  | [_], (.imm _, ()) => by simp [sizeRet]
  | _ :: _ :: _, _ => by simp [sizeRet]

theorem listNatGet?_map_savedDepth :
    ∀ (lbls : List LblInfo) (j : Nat),
      listNatGet? (lbls.map (·.savedDepth)) j = (listLblGet? lbls j).map (·.savedDepth)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listNatGet?_map_savedDepth xs k

theorem emitJumpMoves_length (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts) :
    (emitJumpMoves depth dstBase tgtPc args).length = sizeJumpMoves depth dstBase args := by
  dsimp only [emitJumpMoves, sizeJumpMoves]
  by_cases h : noOverwrite [] (collectJumpMoves depth dstBase args) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_mapIdx,
      List.length_singleton]
    omega

theorem sizeJumpMoves_pos (depth dstBase : Nat) {ts : List Ty} (args : Tup (Arg K) ts) :
    0 < sizeJumpMoves depth dstBase args := by
  dsimp only [sizeJumpMoves]
  split <;> omega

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

theorem ctx_pushDepth_toDepth (ctx : Ctx) (k : Nat) :
    (ctx.pushDepth k).toDepth = ctx.toDepth.pushDepth k := rfl

mutual
theorem emit_length (base : Nat) (ctx : Ctx) {rs : List Ty} :
    (tf : TFlat rs) → (emit base ctx tf).length = size ctx.toDepth tf
  | .let_ op k => by
    dsimp only [emit, size]
    rw [List.length_append, emitOp_length, emit_length _ (ctx.pushDepth _) k]
    rfl
  | .load t a k => by
    dsimp only [emit, size]
    rw [List.length_append, emitLoad_length, emit_length _ (ctx.pushDepth 1) k]
    rfl
  | .store v a k => by
    dsimp only [emit, size]
    rw [List.length_append, emitStore_length, emit_length _ ctx k]
  | .call f bs args k => by
    dsimp only [emit, size]
    simp only [List.length_append, List.length_singleton, emitArgsTo_length]
    rw [emit_length _ (ctx.pushDepth bs.length) k]
    rfl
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
  | .load _ _ _ => by dsimp only [size]; omega
  | .store _ _ _ => by dsimp only [size]; omega
  | .call _ _ _ _ => by dsimp only [size]; omega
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
    {f : Sym} {as : List Ty} {bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs}
    (h : CodeAt P pc ctx (.call f bs args k)) :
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

theorem listLblGet?_eq_getElem? : ∀ (l : List LblInfo) (i : Nat), listLblGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listLblGet?_eq_getElem? xs k

theorem listGet?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), listGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGet?_eq_getElem? xs k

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

/-! ## Well-Formedness (`compile_wf`) and Compiled Function Metadata -/

private theorem foldl_max_acc_le (f : Instr → Nat) :
    ∀ (l : List Instr) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc
  | [], _ => Nat.le_refl _
  | _ :: xs, _acc => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_acc_le f xs _)

private theorem foldl_max_mem_le (f : Instr → Nat) :
    ∀ {l : List Instr} {acc : Nat} {ins : Instr}, ins ∈ l →
    f ins ≤ l.foldl (fun a x => max a (f x)) acc := by
  intro l
  induction l with
  | nil => intro _ _ hmem; cases hmem
  | cons x xs ih =>
    intro acc ins hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_acc_le f xs _)
    · exact ih hmem

private theorem collectGroupLbls_mem_bounds {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat)
    (lo hi : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) → (acc : List LblInfo) →
    lo ≤ curPc → curPc + sizeBlocks dctx' bodies ≤ hi →
    (∀ info ∈ acc, lo ≤ info.pc ∧ info.pc < hi) →
    ∀ info ∈ collectGroupLbls dctx' savedDepth bodies curPc acc, lo ≤ info.pc ∧ info.pc < hi
  | _, .nil, _, acc, _, _, hacc, info, hmem => hacc info hmem
  | _, .cons (ts := ts) b bs, curPc, acc, hlo, hhi, hacc, info, hmem => by
    dsimp only [collectGroupLbls] at hmem
    dsimp only [sizeBlocks] at hhi
    have hpos : 0 < size (dctx'.pushDepth ts.length) b := size_pos _ b
    apply collectGroupLbls_mem_bounds dctx' savedDepth lo hi bs _ _
      (by omega) (by omega) _ info hmem
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only; exact ⟨hlo, by omega⟩
    · exact hacc x hx

mutual
private theorem tflatFiSupported_of_checkTFlatErr (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → (tf : TFlat rs) →
    checkTFlatErr sigs fnName tf = .ok () → tflatFiSupported sigs tf = true
  | _, .let_ op k, h => by
    dsimp only [checkTFlatErr] at h
    dsimp only [tflatFiSupported]
    split at h
    · rename_i hok
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .load t _ k, h => by
    dsimp only [checkTFlatErr] at h
    dsimp only [tflatFiSupported]
    split at h
    · rename_i hok
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .store _ _ k, h => by
    dsimp only [checkTFlatErr] at h
    dsimp only [tflatFiSupported]
    split at h
    · rename_i hok
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .call f bs _ k, h => by
    dsimp only [checkTFlatErr] at h
    dsimp only [tflatFiSupported]
    split at h
    · rename_i hok
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .jnz _ t e, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases ht : checkTFlatErr sigs fnName t with
    | error _ => rw [ht] at h; cases h
    | ok u =>
      cases u
      rw [ht] at h
      simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName t ht,
        tflatFiSupported_of_checkTFlatErr sigs fnName e h⟩
  | _, .jump _ _, _ => rfl
  | _, .ret _, _ => rfl
  | _, .hlt, _ => rfl
  | _, .exit _ _, _ => rfl
  | _, .group bodies k, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases hb : checkTBlocksErr sigs fnName bodies with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u
      rw [hb] at h
      simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tblocksFiSupported_of_checkTBlocksErr sigs fnName bodies hb,
        tflatFiSupported_of_checkTFlatErr sigs fnName k h⟩

private theorem tblocksFiSupported_of_checkTBlocksErr (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    checkTBlocksErr sigs fnName bodies = .ok () → tblocksFiSupported sigs bodies = true
  | _, _, .nil, _ => rfl
  | _, _, .cons b bs, h => by
    dsimp only [checkTBlocksErr, bind, Except.bind] at h
    cases hb : checkTFlatErr sigs fnName b with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u
      rw [hb] at h
      simp only [tblocksFiSupported, Bool.and_eq_true]
      exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName b hb,
        tblocksFiSupported_of_checkTBlocksErr sigs fnName bs h⟩
end

mutual
private theorem emit_wfMeta (sigs : List SigEntry) (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    {rs : List Ty} → (base : Nat) → (ctx : Ctx) → (tf : TFlat rs) →
    ctx.fnTable = fnTable →
    caller.entry.toNat ≤ base →
    base + size ctx.toDepth tf ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tflatFiSupported sigs tf = true →
    ∀ {ins}, ins ∈ emit base ctx tf →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | _, base, ctx, .let_ (ts := ts) op k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emit] at hmem; rw [List.mem_append] at hmem
    dsimp only [size, sizeOp] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    have hlen : (emitOp ctx.depth op).length = (emitOp 0 op).length := emitOp_length ctx.depth op
    rcases hmem with hOp | hk
    · exact emitOp_wfMeta fnMeta caller ctx.depth op hsup.1 hOp hreq
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitOp ctx.depth op).length) (ctx.pushDepth ts.length) k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, .load t a k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emit] at hmem; rw [List.mem_append] at hmem
    dsimp only [size] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    have hlen : (emitLoad ctx.depth t a).length = argImmCost a + 1 := emitLoad_length ctx.depth t a
    rcases hmem with hLd | hk
    · exact emitLoad_wfMeta fnMeta caller ctx.depth t a hLd hreq
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitLoad ctx.depth t a).length) (ctx.pushDepth 1) k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, .store v a k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emit] at hmem; rw [List.mem_append] at hmem
    dsimp only [size] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    have hlen : (emitStore ctx.depth v a).length = argImmCost v + argImmCost a + 1 :=
      emitStore_length ctx.depth v a
    rcases hmem with hSt | hk
    · exact emitStore_wfMeta fnMeta caller ctx.depth v a hSt hreq
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitStore ctx.depth v a).length) ctx k
        hft (by omega) (by omega) hlbls hsup.2 hk hreq
  | _, base, ctx, .call f (as := as) bs args k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emit] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    dsimp only [size] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    have hlen : (emitArgsTo ctx.depth ctx.depth args).length = as.length :=
      emitArgsTo_length ctx.depth ctx.depth args
    rcases hmem with (hpre | rfl) | hk
    · exact emitArgsTo_wfMeta fnMeta caller ctx.depth ctx.depth args hpre hreq
    · rw [hft] at hreq ⊢
      rcases htbl f as bs hsup.1 with ⟨idx, hidx, hidx32, hmeta⟩
      rw [hidx] at hreq ⊢
      dsimp only at hreq ⊢
      apply instr_nonCall_wf_of_reqSlots fnMeta caller hreq
      change (fnMeta[(UInt32.ofNat idx).toNat]?).isSome = true
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
      exact hmeta
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitArgsTo ctx.depth ctx.depth args).length + 1) (ctx.pushDepth bs.length) k
        hft (by omega) (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.2 hk hreq
  | _, base, ctx, .jnz c t e, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    cases c with
    | imm b =>
      cases b with
      | true =>
        dsimp only [emit] at hmem; dsimp only [size] at hhi
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx t hft hlo hhi hlbls hsup.1
          hmem hreq
      | false =>
        dsimp only [emit] at hmem; dsimp only [size] at hhi
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx e hft hlo hhi hlbls hsup.2
          hmem hreq
    | var i =>
      dsimp only [emit] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      dsimp only [size] at hhi
      simp only [tflatFiSupported, Bool.and_eq_true] at hsup
      have hposT : 0 < size ctx.toDepth t := size_pos _ t
      rcases hmem with (rfl | he) | ht
      · apply instr_nonCall_wf_of_reqSlots fnMeta caller hreq
        exact tgtInRange_of_bounds (by omega) (by omega) h32
      · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 (base + 1) ctx e
          hft (by omega) (by omega) hlbls hsup.2 he hreq
      · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 (base + 1 + size ctx.toDepth e) ctx t
          hft (by omega) (by omega) hlbls hsup.1 ht hreq
  | _, base, ctx, .jump j args, _, _, _, hlbls, _, ins, hmem, hreq => by
    dsimp only [emit] at hmem
    cases hget : listLblGet? ctx.lbls j with
    | none =>
      rw [hget, List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    | some info =>
      rw [hget] at hmem
      rw [listLblGet?_eq_getElem?] at hget
      have hbd := hlbls info (List.mem_of_getElem? hget)
      exact emitJumpMoves_wfMeta fnMeta caller ctx.depth info.savedDepth info.pc args
        (tgtInRange_of_bounds hbd.1 hbd.2 h32) hmem hreq
  | _, _, ctx, .ret vs, _, _, _, _, _, _, hmem, hreq =>
    emitRet_wfMeta fnMeta caller ctx.depth vs hmem hreq
  | _, _, _, .exit _ _, _, _, _, _, _, ins, hmem, hreq
  | _, _, _, .hlt, _, _, _, _, _, ins, hmem, hreq => by
    simp only [emit, List.mem_singleton] at hmem; subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | _, base, ctx, .group (sig := sig) bodies k, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emit] at hmem; rw [List.mem_append] at hmem
    dsimp only [size] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    have hhi' : base + (size dctx' k + sizeBlocks dctx' bodies) ≤
        caller.entry.toNat + caller.codeLen.toNat := hhi
    let ctx' := groupInnerCtx base ctx bodies k
    have hto : ctx'.toDepth = dctx' := groupInnerCtx_toDepth base ctx bodies k
    have hlbls' : ∀ info ∈ ctx'.lbls,
        caller.entry.toNat ≤ info.pc ∧ info.pc < caller.entry.toNat + caller.codeLen.toNat := by
      intro info hinfo
      exact collectGroupLbls_mem_bounds dctx' ctx.depth caller.entry.toNat
        (caller.entry.toNat + caller.codeLen.toNat) bodies (base + size dctx' k)
        ctx.lbls (by omega) (by omega) hlbls info hinfo
    rcases hmem with hk | hb
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 base ctx' k hft hlo
        (by rw [hto]; omega) hlbls' hsup.2 hk hreq
    · exact emitBlocks_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + size dctx' k) ctx' bodies hft (by omega)
        (by rw [hto]; omega) hlbls' hsup.1 hb hreq

private theorem emitBlocks_wfMeta (sigs : List SigEntry) (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    {rs : List Ty} → {sig : List (List Ty)} → (base : Nat) → (ctx : Ctx) →
    (bodies : TBlocks rs sig) →
    ctx.fnTable = fnTable →
    caller.entry.toNat ≤ base →
    base + sizeBlocks ctx.toDepth bodies ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tblocksFiSupported sigs bodies = true →
    ∀ {ins}, ins ∈ emitBlocks base ctx bodies →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | _, _, _, _, .nil, _, _, _, _, _, _, hmem, _ => by simp [emitBlocks] at hmem
  | _, _, base, ctx, .cons (ts := ts) b bs, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
    dsimp only [emitBlocks] at hmem; rw [List.mem_append] at hmem
    dsimp only [sizeBlocks] at hhi
    simp only [tblocksFiSupported, Bool.and_eq_true] at hsup
    have hlen : (emit base (ctx.pushDepth ts.length) b).length =
        size (ctx.toDepth.pushDepth ts.length) b := by
      rw [emit_length, ctx_pushDepth_toDepth]
    rcases hmem with hb | hbs
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32 base (ctx.pushDepth ts.length) b
        hft hlo (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.1 hb hreq
    · exact emitBlocks_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emit base (ctx.pushDepth ts.length) b).length) ctx bs
        hft (by omega) (by rw [hlen]; omega) hlbls hsup.2 hbs hreq
end

private theorem wfRange_of_all {code : Array Instr} {fns : Array FnInfo} {caller : FnInfo} :
    ∀ (xs : List Instr) (start : Nat),
    CodeSliceAt code start xs →
    (∀ ins ∈ xs, ins.wf fns caller = true) →
    wfRange code fns caller start xs.length = true
  | [], _, _, _ => rfl
  | x :: xs, start, hslice, hall => by
    have hx : code[start]? = some x := by simpa using hslice.2 0 (by simp)
    have hwfX : x.wf fns caller = true := hall x (by simp)
    have htail : CodeSliceAt code (start + 1) xs := by
      refine ⟨by have := hslice.1; simp only [List.length_cons] at this; omega, fun i hi => ?_⟩
      have h := hslice.2 (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
    have hrec := wfRange_of_all xs (start + 1) htail
      (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, wfRange, hx, hwfX, hrec, Bool.true_and]

private theorem namesNodup_of_nodup : ∀ {l : List String}, l.Nodup → namesNodup l = true
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨hnd.1, namesNodup_of_nodup hnd.2⟩

private def fnTableFrom (k : Nat) : List Fn → List FnEntry
  | [] => []
  | fn :: rest => (fn.name, k, fn.as, fn.rs) :: fnTableFrom (k + 1) rest

private theorem getElem?_fnTableFrom : ∀ (k i : Nat) (fns : List Fn),
    (fnTableFrom k fns)[i]? = fns[i]?.map fun fn => (fn.name, k + i, fn.as, fn.rs)
  | _, _, [] => rfl
  | k, 0, _ :: _ => by simp [fnTableFrom]
  | k, i + 1, _ :: rest => by
    simp only [fnTableFrom, List.getElem?_cons_succ]; rw [getElem?_fnTableFrom (k + 1) i rest]
    simp [Nat.add_assoc, Nat.add_comm 1 i]

private theorem fnTable_eq (fns : List Fn) :
    (fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) = fnTableFrom 0 fns := by
  apply List.ext_getElem?; intro i; rw [List.getElem?_mapIdx, getElem?_fnTableFrom]; simp

private theorem find?_fnTableFrom (f : Sym) (as bs : List Ty) :
    ∀ (k : Nat) (fns : List Fn),
    match fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs),
          (fnTableFrom k fns).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
    | some fn, some (nm, idx, as', bs') =>
      nm = fn.name ∧ as' = fn.as ∧ bs' = fn.rs ∧
      k ≤ idx ∧ idx < k + fns.length ∧ fns[idx - k]? = some fn
    | none, none => True
    | _, _ => False
  | _, [] => by simp [fnTableFrom]
  | k, x :: xs => by
    dsimp only [List.find?, fnTableFrom]
    cases hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs)
    · dsimp only
      have ih := find?_fnTableFrom f as bs (k + 1) xs
      cases h1 : xs.find?
          (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
      | none =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => simp
        | some _ => rw [h1, h2] at ih; exact False.elim ih
      | some fn1 =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => rw [h1, h2] at ih; exact False.elim ih
        | some entry =>
          rw [h1, h2] at ih; rcases entry with ⟨nm', idx', as'', bs''⟩
          rcases ih with ⟨hnm, has, hbs, hk1, hlen, hget⟩
          refine ⟨hnm, has, hbs, by omega, by simp only [List.length_cons]; omega, ?_⟩
          have hpos : idx' - k = (idx' - (k + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]
          exact hget
    · dsimp only
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, by simp, by simp⟩

private theorem find?_eq_some_of_sigs_any (f : Sym) (as bs : List Ty) :
    ∀ (fns : List Fn), (fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true →
    ∃ fn, fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) =
      some fn
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h
    have hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) =
        SigEntry.beq (f, as, bs) x.sig := by
      cases hx : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) <;>
        cases hs : SigEntry.beq (f, as, bs) x.sig
      · rfl
      · rw [SigEntry.beq_iff_eq] at hs
        have heq1 : f = x.name := congrArg Prod.fst hs
        have heq2 : as = x.as := congrArg (fun p => p.2.1) hs
        have heq3 : bs = x.rs := congrArg (fun p => p.2.2) hs
        have htrue : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) = true := by
          simp [Bool.and_eq_true, Ty.listBeq_iff_eq, heq1, heq2, heq3]
        rw [htrue] at hx; cases hx
      · simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hx
        rcases hx with ⟨⟨hf', has'⟩, hbs'⟩
        have htrue : SigEntry.beq (f, as, bs) x.sig = true :=
          SigEntry.beq_iff_eq.mpr (by simp [Fn.sig, hf', has', hbs'])
        rw [htrue] at hs; exact hs
      · rfl
    dsimp only [List.find?]
    rw [hpred]
    cases hs : SigEntry.beq (f, as, bs) x.sig
    · rw [hs] at h
      rcases h with h1 | h2
      · cases h1
      · exact find?_eq_some_of_sigs_any f as bs xs h2
    · exact ⟨x, rfl⟩

private theorem getElem?_array_push_lt {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  have hne : i ≠ arr.size := by omega
  simp [Array.getElem?_push, hne]

private theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem checkFnSigAndSlots_ok_iff (fnName : Sym) (as rs : List Ty) :
    checkFnSigAndSlots fnName as rs = .ok () →
    as.all tyFiSupported = true ∧
    rs.all tyFiSupported = true ∧
    as.length < 65536 ∧
    rs.length < 65536 := by
  intro h
  dsimp only [checkFnSigAndSlots] at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  have h1' := bool_eq_true_of_not_eq_false h1
  have h2' := bool_eq_true_of_not_eq_false h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1' h2'
  exact ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩

private theorem checkTFlatFnErr_ok_iff (sigs : List SigEntry) (fn : TFlatFn) :
    checkTFlatFnErr sigs fn = .ok () →
    fn.as.all tyFiSupported = true ∧
    fn.rs.all tyFiSupported = true ∧
    fn.as.length < 65536 ∧
    fn.rs.length < 65536 ∧
    fn.wfCheck = true ∧
    tflatFiSupported sigs fn.body = true := by
  intro h
  dsimp only [checkTFlatFnErr] at h
  cases hs : checkFnSigAndSlots fn.name fn.as fn.rs with
  | error e => rw [hs] at h; cases h
  | ok u =>
    cases u; rw [hs] at h; dsimp only at h
    split at h; · cases h
    rename_i h3
    obtain ⟨ha, hr, hal, hrl⟩ := checkFnSigAndSlots_ok_iff fn.name fn.as fn.rs hs
    exact ⟨ha, hr, hal, hrl, bool_eq_true_of_not_eq_false h3,
      tflatFiSupported_of_checkTFlatErr sigs fn.name _ h⟩

private theorem reifyCheckFnErr_ok_iff (sigs : List SigEntry) (fn : Fn) (ff : TFlatFn) :
    reifyCheckFnErr sigs fn = .ok ff →
    ff = fnToTFlatFn fn ∧
    fn.as.all tyFiSupported = true ∧
    fn.rs.all tyFiSupported = true ∧
    fn.as.length < 65536 ∧
    fn.rs.length < 65536 ∧
    (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
    tflatFiSupported sigs (reifyFunc fn.body) = true := by
  intro h
  dsimp only [reifyCheckFnErr] at h
  cases hs : checkFnSigAndSlots fn.name fn.as fn.rs with
  | error e => rw [hs] at h; cases h
  | ok u =>
    cases u; rw [hs] at h; dsimp only at h
    split at h; · cases h
    rename_i h3
    cases hchk : checkTFlatErr sigs fn.name (reifyFunc fn.body) with
    | error e => rw [hchk] at h; cases h
    | ok u' =>
      cases u'; rw [hchk] at h
      obtain rfl := Except.ok.inj h
      obtain ⟨ha, hr, hal, hrl⟩ := checkFnSigAndSlots_ok_iff fn.name fn.as fn.rs hs
      exact ⟨rfl, ha, hr, hal, hrl, bool_eq_true_of_not_eq_false h3,
        tflatFiSupported_of_checkTFlatErr sigs fn.name _ hchk⟩

private theorem reifyCheckFns_ok_iff (sigs : List SigEntry) :
    ∀ (fns : List Fn) (flatFns : List TFlatFn),
      reifyCheckFns sigs fns = .ok flatFns →
      flatFns = fns.map fnToTFlatFn ∧
      ∀ fn ∈ fns, fn.as.all tyFiSupported = true ∧
        fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiSupported sigs (reifyFunc fn.body) = true
  | [], flatFns, h => by
    dsimp only [reifyCheckFns] at h
    obtain rfl := Except.ok.inj h
    exact ⟨rfl, fun _ hm => by simp at hm⟩
  | fn :: rest, flatFns, h => by
    dsimp only [reifyCheckFns] at h
    cases h1 : reifyCheckFnErr sigs fn with
    | error e => rw [h1] at h; cases h
    | ok ff =>
      rw [h1] at h
      cases h2 : reifyCheckFns sigs rest with
      | error e => rw [h2] at h; cases h
      | ok rest' =>
        rw [h2] at h
        obtain rfl := Except.ok.inj h
        obtain ⟨hEq1, hSpec1⟩ := reifyCheckFnErr_ok_iff sigs fn ff h1
        obtain ⟨hEqRest, hSpecRest⟩ := reifyCheckFns_ok_iff sigs rest rest' h2
        refine ⟨by rw [hEq1, hEqRest, List.map_cons], fun g hg => ?_⟩
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hSpec1
        · exact hSpecRest g hg

/-- Per-function compilation record produced by `compile` / `compileFlat`. -/
structure CompiledTFlatFnSpec (P : Prog) (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (idx : Nat) (fn : TFlatFn) (info : FnInfo) : Prop where
  getInfo : P.fns[idx]? = some info
  getName : P.fnNames[idx]? = some fn.name
  codeLenPos : 0 < info.codeLen.toNat
  codeBounds : info.entry.toNat + info.codeLen.toNat ≤ P.code.size
  codeLt32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32
  arityEq : info.arity.toNat = fn.as.length
  retCountEq : info.retCount.toNat = fn.rs.length
  arityLeSlots : info.arity.toNat ≤ info.numSlots.toNat
  slotsLt65536 : info.numSlots.toNat < 65536
  codeAt : CodeAt P info.entry.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable } fn.body
  codeLenEq : info.codeLen.toNat =
    (emit info.entry.toNat { depth := fn.as.length, lbls := [], fnTable := fnTable }
      fn.body).length
  reqSlotsOk : ∀ ins ∈ emit info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable } fn.body,
    instrReqSlots fnMeta info.retCount.toNat ins ≤ info.numSlots.toNat

/-- Per-function compilation record produced by `compile` (on `Module` `Fn`). -/
abbrev CompiledFnSpec (P : Prog) (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (idx : Nat) (fn : Fn) (info : FnInfo) : Prop :=
  CompiledTFlatFnSpec P fnTable fnMeta idx (fnToTFlatFn fn) info

private theorem compileTFlatFnsLoop_spec (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat)) :
    ∀ (rest : List TFlatFn) (codeAcc : Array Instr) (infoAcc : Array FnInfo)
      (nameAcc : Array String) {P : Prog},
    infoAcc.size = nameAcc.size →
    (∀ fn ∈ rest, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
    (∀ i, i < infoAcc.size →
      ∃ info, infoAcc[i]? = some info ∧ 0 < info.codeLen.toNat ∧
        info.entry.toNat + info.codeLen.toNat ≤ codeAcc.size ∧
        info.arity.toNat ≤ info.numSlots.toNat) →
    compileTFlatFnsLoop fnTable fnMeta rest codeAcc infoAcc nameAcc = .ok P →
    P.code.size < 2 ^ 32 ∧
    P.fns.size < 2 ^ 32 ∧
    P.fns.size = infoAcc.size + rest.length ∧
    P.fnNames.size = nameAcc.size + rest.length ∧
    codeAcc.size ≤ P.code.size ∧
    (∀ i, i < codeAcc.size → P.code[i]? = codeAcc[i]?) ∧
    (∀ i, i < infoAcc.size → P.fns[i]? = infoAcc[i]? ∧ P.fnNames[i]? = nameAcc[i]?) ∧
    (∀ j fn, j < rest.length → rest[j]? = some fn →
      ∃ info, CompiledTFlatFnSpec P fnTable fnMeta (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, P, _, _, _, hloop => by
    dsimp only [compileTFlatFnsLoop] at hloop
    split at hloop
    · cases hloop
    · rename_i h32
      simp only [Except.ok.injEq] at hloop
      subst hloop
      have h32' := bool_eq_true_of_not_eq_false h32
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h32'
      exact ⟨h32'.1, h32'.2, by simp, by simp, Nat.le_refl _, fun _ _ => rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun j _ hj _ => by simp at hj⟩
  | fn :: rest, codeAcc, infoAcc, nameAcc, P, hsz, hlen65, hacc, hloop => by
    dsimp only [compileTFlatFnsLoop] at hloop
    have hfn65 := hlen65 fn (List.mem_cons_self)
    cases hstep : compileTFlatStep fnTable fnMeta codeAcc.size fn with
    | error e => rw [hstep] at hloop; cases hloop
    | ok res =>
      rw [hstep] at hloop
      rcases res with ⟨codeArr, info, nm⟩
      dsimp only at hloop
      dsimp only [compileTFlatStep] at hstep
      split at hstep; · cases hstep
      rename_i hns
      split at hstep; · cases hstep
      rename_i hce
      cases hstep
      let ctx0 : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable }
      let fnCode := emit codeAcc.size ctx0 fn.body
      let numSlots := computeNumSlots fnMeta fn.as.length fn.rs.length fnCode
      have hns' : numSlots < 65536 := by
        have := bool_eq_true_of_not_eq_false hns
        exact of_decide_eq_true this
      have hce' : codeAcc.size + fnCode.length < 2 ^ 32 := by
        have := bool_eq_true_of_not_eq_false hce
        exact of_decide_eq_true this
      let info0 : FnInfo := {
        entry := UInt32.ofNat codeAcc.size
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
      change compileTFlatFnsLoop fnTable fnMeta rest (codeAcc ++ fnCode.toArray)
        (infoAcc.push info0) (nameAcc.push fn.name) = .ok P at hloop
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
        change 0 < (emit codeAcc.size ctx0 fn.body).length
        rw [emit_length]
        exact size_pos _ _
      have harLe : fn.as.length ≤ numSlots :=
        foldl_max_acc_le (instrReqSlots fnMeta fn.rs.length) fnCode fn.as.length
      have hszArr : (codeAcc ++ fnCode.toArray).size = codeAcc.size + fnCode.length := by simp
      have hacc' : ∀ i, i < (infoAcc.push info0).size →
          ∃ info', (infoAcc.push info0)[i]? = some info' ∧ 0 < info'.codeLen.toNat ∧
            info'.entry.toNat + info'.codeLen.toNat ≤ (codeAcc ++ fnCode.toArray).size ∧
            info'.arity.toNat ≤ info'.numSlots.toNat := by
        intro i hi
        rw [Array.size_push] at hi
        by_cases hlt : i < infoAcc.size
        · rw [getElem?_array_push_lt _ _ hlt]
          rcases hacc i hlt with ⟨info', hget', hpos, hbd, har⟩
          exact ⟨info', hget', hpos, by omega, har⟩
        · have heq : i = infoAcc.size := by omega
          subst heq
          simp only [Array.getElem?_push_size]
          exact ⟨info0, rfl, by omega, by omega, by omega⟩
      have hih := compileTFlatFnsLoop_spec fnTable fnMeta rest (codeAcc ++ fnCode.toArray)
        (infoAcc.push info0) (nameAcc.push fn.name) (by simp [hsz])
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hacc' hloop
      rcases hih with ⟨hc32, hf32, hfLen, hnLen, hcodeLe, hcodeAt, hprev, hrest⟩
      have hcodeLeSelf : codeAcc.size ≤ P.code.size := Nat.le_trans (by omega) hcodeLe
      have hcodeEq : ∀ i, i < codeAcc.size → P.code[i]? = codeAcc[i]? := by
        intro i hi
        rw [hcodeAt i (by omega), Array.getElem?_append_left hi]
      refine ⟨hc32, hf32, by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
        by rw [Array.size_push] at hnLen; simp only [List.length_cons]; omega,
        hcodeLeSelf, hcodeEq, ?_, ?_⟩
      · intro i hi
        have hi' : i < (infoAcc.push info0).size := by rw [Array.size_push]; omega
        rcases hprev i hi' with ⟨h1, h2⟩
        rw [getElem?_array_push_lt _ _ hi] at h1
        rw [getElem?_array_push_lt _ _ (hsz ▸ hi)] at h2
        exact ⟨h1, h2⟩
      · intro j fn' hj hget
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          have hidxInfo : infoAcc.size < (infoAcc.push info0).size := by simp
          have hpInfo : P.fns[infoAcc.size]? = some info0 := by
            rw [(hprev infoAcc.size hidxInfo).1, Array.getElem?_push_size]
          have hpName : P.fnNames[infoAcc.size]? = some fn.name := by
            have hpn := (hprev infoAcc.size hidxInfo).2
            rw [hsz] at hpn
            rw [hsz, hpn, Array.getElem?_push_size]
          have hslice : CodeSliceAt P.code codeAcc.size fnCode := by
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hcodeAt _ (by omega), Array.getElem?_append_right (Nat.le_add_right _ _)]
            simp [Nat.add_sub_cancel_left]
          have hinfoLen' : info0.codeLen.toNat =
              (emit info0.entry.toNat ctx0 fn.body).length := by
            rw [hinfoEntry]; exact hinfoLen
          refine ⟨info0, hpInfo, hpName, by omega, by omega, by omega, hinfoArity, hinfoRet,
            by omega, by omega, ?_, hinfoLen', fun ins hins => ?_⟩
          · rw [hinfoEntry]; exact hslice
          · rw [hinfoSlots, hinfoRet]
            have hins' : ins ∈ fnCode := by
              dsimp only [fnCode, ctx0]; rw [← hinfoEntry]; exact hins
            exact foldl_max_mem_le (instrReqSlots fnMeta fn.rs.length) hins'
        | succ j' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          simp only [List.getElem?_cons_succ] at hget
          rcases hrest j' fn' hj hget with ⟨info', hs'⟩
          have heq : (infoAcc.push info0).size + j' = infoAcc.size + (j' + 1) := by
            rw [Array.size_push]; omega
          rw [heq] at hs'
          exact ⟨info', hs'⟩

private theorem mapIdx_map_comp {α β γ : Type _} (g : α → β) (f : Nat → β → γ)
    (xs : List α) :
    (xs.map g).mapIdx f = xs.mapIdx (fun i x => f i (g x)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem compile_meta_aux {M : Module} {P : Prog} (h : compile M = .ok P) :
    let sigs := M.fns.map Fn.sig
    let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
    let fnMeta := (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
    M.externs = [] ∧ (P.fnNames.toList).Nodup ∧
    (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiSupported sigs (reifyFunc fn.body) = true) ∧
    P.code.size < 2 ^ 32 ∧ P.fns.size < 2 ^ 32 ∧
    P.fns.size = M.fns.length ∧ P.fnNames.size = M.fns.length ∧
    (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
      ∃ info, CompiledFnSpec P fnTable fnMeta idx fn info) := by
  dsimp only [compile] at h
  split at h; · cases h
  rename_i hex
  split at h; · cases h
  rename_i hnd
  have hexEmpty : M.externs = [] := by
    have := bool_eq_true_of_not_eq_false hex
    cases h0 : M.externs <;> simp_all [List.isEmpty]
  have hnodup : M.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (bool_eq_true_of_not_eq_false hnd)
  let sigs := M.fns.map Fn.sig
  cases hrf : reifyCheckFns sigs M.fns with
  | error e => rw [hrf] at h; cases h
  | ok flatFns =>
    rw [hrf] at h
    dsimp only at h
    obtain ⟨hFlatEq, hallSpec⟩ := reifyCheckFns_ok_iff sigs M.fns flatFns hrf
    have htblEq :
        flatFns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
          M.fns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) := by
      rw [hFlatEq, mapIdx_map_comp]; rfl
    have hmetaEq :
        (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray =
          (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray := by
      rw [hFlatEq, List.map_map]; rfl
    have hloop := compileTFlatFnsLoop_spec
      (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      flatFns #[] #[] #[] rfl
      (fun ff hm => by
        rw [hFlatEq] at hm
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
        exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩)
      (fun i hi => by simp at hi) h
    rcases hloop with ⟨hc32, hf32, hfLen, hnLen, _, _, _, hspec⟩
    have hfLen' : P.fns.size = M.fns.length := by
      rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hnLen' : P.fnNames.size = M.fns.length := by
      rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, CompiledFnSpec P (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray idx fn info := by
      intro idx fn hi hget
      have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
        rw [hFlatEq, List.getElem?_map, hget]; rfl
      have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
      rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
      rw [Array.size_empty, Nat.zero_add, htblEq, hmetaEq] at hs
      exact ⟨info, hs⟩
    have hnamesEq : P.fnNames.toList = M.fns.map Fn.name := by
      apply List.ext_getElem?
      intro i
      rw [Array.getElem?_toList]
      by_cases hi : i < M.fns.length
      · have hfg := List.getElem?_eq_getElem hi
        rcases hspec' i (M.fns[i]) hi hfg with ⟨_, hs⟩
        rw [hs.getName, List.getElem?_map, hfg]; rfl
      · have h1 : P.fnNames[i]? = none := Array.getElem?_eq_none (by omega)
        have h2 : (M.fns.map Fn.name)[i]? = none := List.getElem?_eq_none (by simp; omega)
        rw [h1, h2]
    have hnodupNames : (P.fnNames.toList).Nodup := by
      rw [hnamesEq]
      dsimp only [Module.namesNodup, Module.names] at hnodup
      rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
      exact hnodup
    exact ⟨hexEmpty, hnodupNames, hallSpec, hc32, hf32, hfLen', hnLen', hspec'⟩

private theorem checkTFlatFns_ok_iff_reify (sigs : List SigEntry) :
    ∀ (fns : List TFlatFn),
      (∀ f ∈ fns, f.wfCheck = true) →
      match checkTFlatFns sigs fns with
      | .error e => reifyCheckFns sigs (fns.map TFlatFn.toFn) = .error e
      | .ok () => reifyCheckFns sigs (fns.map TFlatFn.toFn) = .ok fns
  | [], _ => rfl
  | f :: rest, hwf => by
    have hwf0 : f.wfCheck = true := hwf f List.mem_cons_self
    have hwfr : ∀ g ∈ rest, g.wfCheck = true :=
      fun g hg => hwf g (List.mem_cons_of_mem f hg)
    have hrf : reifyFunc (denoteFunc (as := f.as) f.body) = f.body :=
      reifyFunc_denoteFunc_eq f.body hwf0
    have hOne : reifyCheckFnErr sigs f.toFn =
        match checkTFlatFnErr sigs f with
        | .error e => .error e
        | .ok () => .ok f := by
      dsimp only [reifyCheckFnErr, checkTFlatFnErr, TFlatFn.toFn]
      rw [hrf]
      cases checkFnSigAndSlots f.name f.as f.rs with
      | error e => rfl
      | ok u =>
        cases u; dsimp only
        have hwfF : f.wfCheck = true := hwf0
        have hwfRe : f.body.wfCheck (pushTypes f.as []) [] = true := hwf0
        simp only [hwfF, hwfRe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases checkTFlatErr sigs f.name f.body <;> rfl
    dsimp only [checkTFlatFns]
    rw [List.map_cons, reifyCheckFns, hOne]
    cases checkTFlatFnErr sigs f with
    | error e => rfl
    | ok u =>
      cases u
      dsimp only
      have ih := checkTFlatFns_ok_iff_reify sigs rest hwfr
      cases hc : checkTFlatFns sigs rest with
      | error e => simp [hc] at ih; simp [ih]
      | ok u' => cases u'; simp [hc] at ih; simp [ih]

/-- `compileFlat externs fns` produces the exact same `Except CompileError Prog` as
`compile ⟨fns.map TFlatFn.toFn, externs, exits⟩` whenever all functions in `fns` are
`wfCheck`-valid, with zero `reifyFunc` / `denoteFunc` round-trips. -/
theorem compileFlat_eq_compile (externs : List Extern) (exits : List Sym)
    (fns : List TFlatFn) (hwf : ∀ f ∈ fns, f.wfCheck = true) :
    compileFlat externs fns = compile ⟨fns.map TFlatFn.toFn, externs, exits⟩ := by
  dsimp only [compileFlat, compile]
  have hndEq : checkTFlatNamesNodup externs fns =
      ({ fns := fns.map TFlatFn.toFn, externs := externs, exits := exits } :
        Module).checkNamesNodup := by
    dsimp only [checkTFlatNamesNodup, Module.checkNamesNodup, Module.names]
    rw [List.map_map]; rfl
  have hsigEq : fns.map tflatFnSig = (fns.map TFlatFn.toFn).map Fn.sig := by
    rw [List.map_map]; rfl
  have htblEq :
      (fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
        (fns.map TFlatFn.toFn).mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs) := by
    rw [mapIdx_map_comp]; rfl
  have hmetaEq :
      (fns.map fun fn => (fn.as.length, fn.rs.length)).toArray =
        ((fns.map TFlatFn.toFn).map fun fn => (fn.as.length, fn.rs.length)).toArray := by
    rw [List.map_map]; rfl
  rw [← hndEq, ← hsigEq]
  split; · rfl
  split; · rfl
  have hChk := checkTFlatFns_ok_iff_reify (fns.map tflatFnSig) fns hwf
  cases hc : checkTFlatFns (fns.map tflatFnSig) fns with
  | error e => simp [hc] at hChk; simp [hChk]
  | ok u => cases u; simp [hc] at hChk; simp [hChk, htblEq, hmetaEq]

/-- Compiled bytecode programs satisfy `Prog.wf P = true`. -/
theorem compile_wf {M : Module} {P : Prog} (h : compile M = .ok P) : Prog.wf P = true := by
  have hm := compile_meta_aux h
  rcases hm with ⟨_, hnodupNames, hallSpec, hc32, hf32, hfLen, hnLen, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let fnMeta := (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
  have htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx, lookupFnIdx fnTable f as bs = some idx ∧
        idx < 2 ^ 32 ∧ (fnMeta[idx]?).isSome = true := by
    intro f as bs hany
    rcases find?_eq_some_of_sigs_any f as bs M.fns hany with ⟨fn, hfind⟩
    have hft := find?_fnTableFrom f as bs 0 M.fns
    rw [hfind] at hft
    cases hft2 : (fnTableFrom 0 M.fns).find? (fun (nm, _, as', bs') =>
        nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
    | none => rw [hft2] at hft; exact False.elim hft
    | some entry =>
      rcases entry with ⟨nm, idx, as', bs'⟩
      rw [hft2] at hft
      rcases hft with ⟨_, _, _, _, hlt, hget⟩
      have hidx32 : idx < 2 ^ 32 := by omega
      have hmeta : (fnMeta[idx]?).isSome = true := by
        simp only [Nat.sub_zero] at hget
        dsimp only [fnMeta]
        rw [List.getElem?_toArray, List.getElem?_map, hget]
        rfl
      refine ⟨idx, ?_, hidx32, hmeta⟩
      dsimp only [lookupFnIdx, fnTable]
      rw [fnTable_eq, hft2]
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
  refine ⟨⟨⟨⟨hfLen.trans hnLen.symm, hc32⟩, hf32⟩, namesNodup_of_nodup hnodupNames⟩, ?_⟩
  intro idx hi
  have hiM : idx < M.fns.length := by omega
  have hfnGet : M.fns[idx]? = some (M.fns[idx]) := List.getElem?_eq_getElem hiM
  rcases hspec idx (M.fns[idx]) hiM hfnGet with ⟨info, hs⟩
  have hgetI : P.fns[idx] = info := by
    have := hs.getInfo
    rw [Array.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  rw [hgetI]
  have hmemFn : M.fns[idx] ∈ M.fns := List.getElem_mem hiM
  have hsupFn := (hallSpec (M.fns[idx]) hmemFn).2.2.2.2.2
  have hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true := by
    have hCodeLen : info.codeLen.toNat =
        (emit info.entry.toNat { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable }
          (reifyFunc (M.fns[idx]).body)).length := hs.codeLenEq
    have hAt : CodeAt P info.entry.toNat
        { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable }
        (reifyFunc (M.fns[idx]).body) := hs.codeAt
    have hReq : ∀ ins ∈ emit info.entry.toNat
        { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable }
        (reifyFunc (M.fns[idx]).body),
        instrReqSlots fnMeta info.retCount.toNat ins ≤ info.numSlots.toNat := hs.reqSlotsOk
    rw [hCodeLen]
    apply wfRange_of_all _ info.entry.toNat hAt
    intro ins hins
    apply instr_wf_of_meta hmetaLink
    exact emit_wfMeta sigs fnTable fnMeta info htbl hs.codeLt32
      info.entry.toNat { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable }
      (reifyFunc (M.fns[idx]).body) rfl (Nat.le_refl _)
      (by rw [← emit_length info.entry.toNat, ← hCodeLen]; exact Nat.le_refl _)
      (fun _ hmem => by simp at hmem) hsupFn hins (hReq ins hins)
  exact ⟨⟨⟨hs.codeLenPos, hs.codeBounds⟩, hs.arityLeSlots⟩, hwfr⟩

private theorem getElem_eq_of_nodup {l : List String} (hnd : l.Nodup) {i j : Nat}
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

private theorem findIdx?_loop_eq : ∀ {arr : Array String} {x : String} {k idx : Nat},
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
        have := getElem_eq_of_nodup hnd (by simpa using hklt) (by simpa using hlt) hdup; omega
      have hbeq : (arr[k] == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) (by omega)
  exact hdiff (idx - k) (by omega)

/-- Metadata and code-location properties for every `fn ∈ M.fns` after `compile M = .ok P`. -/
theorem compile_fn_info {M : Module} {P : Prog} (h : compile M = .ok P) {fn : Fn}
    (hfn : fn ∈ M.fns) :
    ∃ idx info,
      M.fns[idx]? = some fn ∧
      P.fns[idx]? = some info ∧
      P.fnNames[idx]? = some fn.name ∧
      P.findFn fn.name = some idx ∧
      fn.as.all tyFiSupported = true ∧
      fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧
      fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiSupported (M.fns.map Fn.sig) (reifyFunc fn.body) = true ∧
      info.codeLen.toNat = size { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ∧
      info.entry.toNat + info.codeLen.toNat ≤ P.code.size ∧
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 ∧
      info.arity.toNat = fn.as.length ∧
      info.retCount.toNat = fn.rs.length ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      info.numSlots.toNat < 65536 ∧
      CodeAt P info.entry.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs) }
        (reifyFunc fn.body) := by
  have hm := compile_meta_aux h
  rcases hm with ⟨_, hnodupNames, hallSpec, _, _, hfLen, hnLen, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hfnGet : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hfnGet with ⟨info, hs⟩
  have hsup := hallSpec fn hfn
  have hfind : P.findFn fn.name = some idx := by
    dsimp only [Prog.findFn, Array.findIdx?]
    exact findIdx?_loop_eq hnodupNames (Nat.zero_le idx) (by omega) hs.getName
  have hCodeLen : info.codeLen.toNat =
      (emit info.entry.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs) }
        (reifyFunc fn.body)).length := hs.codeLenEq
  exact ⟨idx, info, hfnGet, hs.getInfo, hs.getName, hfind, hsup.1, hsup.2.1, hsup.2.2.1,
    hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2,
    (by rw [hCodeLen, emit_length]; rfl), hs.codeBounds, hs.codeLt32,
    hs.arityEq, hs.retCountEq, hs.arityLeSlots, hs.slotsLt65536, hs.codeAt⟩

/-- When `sigs.any (SigEntry.beq (f, as, bs)) = true`, `lookupFnIdx` and `FlatInterp.lookupFn`
resolve to the exact same `Fn` in `M.fns`. -/
theorem lookupFn_eq_lookupFnIdx (M : Module) (f : Sym) (as bs : List Ty)
    (hany : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true) :
    ∃ idx fn, idx < M.fns.length ∧ M.fns[idx]? = some fn ∧ fn ∈ M.fns ∧
      lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) f as bs = some idx ∧
      (∃ (h1 : fn.as = as) (h2 : fn.rs = bs), lookupFn M f as bs = some (h1 ▸ h2 ▸ fn.body)) := by
  rcases find?_eq_some_of_sigs_any f as bs M.fns hany with ⟨fn, hfind⟩
  have hft := find?_fnTableFrom f as bs 0 M.fns; rw [hfind] at hft
  cases hft2 : (fnTableFrom 0 M.fns).find? (fun (nm, _, as', bs') =>
      nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | none => rw [hft2] at hft; exact False.elim hft
  | some entry =>
    rcases entry with ⟨nm, idx, as', bs'⟩; rw [hft2] at hft
    rcases hft with ⟨_, _, _, _, hlt, hget⟩
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨_, h1⟩, h2⟩
    refine ⟨idx, fn, by omega, hget, List.mem_of_getElem? hget, ?_, h1, h2, ?_⟩
    · dsimp only [lookupFnIdx]; rw [fnTable_eq, hft2]
    · dsimp only [lookupFn]; rw [hfind]; dsimp only
      have hl1 : listTyDecEq fn.as as = isTrue h1 := by
        cases listTyDecEq fn.as as with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h1)
      have hl2 : listTyDecEq fn.rs bs = isTrue h2 := by
        cases listTyDecEq fn.rs bs with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h2)
      rw [hl1, hl2]

end LeanQbe.T.FastInterp
