module

public import AnnealQbe.CompileV1
public import AnnealQbe.CompileV1Wf
meta import LeanQbe.T.Native.Std3Guard

/-!
# Profile v2 Verified Slice-Kernel Compiler (`AnnealQbe.SliceV2`)

Computable compiler `compileSliceProgV2 : Trusted.MirAst.Program → Except String LeanQbe.T.Module`
extending our Profile v1 scalar/loop/checked-arith compiler to Anneal Profile v2 slice kernels:
- Integer slices `&[T]` and `&mut [T]` (`T ∈ {i8,u8,i16,u16,i32,u32,i64,u64,isize,usize}`)
  lowered to flat `(ptr : i64, len : i64)` pairs;
- Slice length via `Rvalue.unaryOp .ptrMetadata` and `TerminatorKind.coreCall .sliceLen`;
- Slice element read `(*s)[i]` / `(*s)[c]` lowered to `Expr.load (.bits (8 * eb))`;
- Slice element write `(*s)[i] = v` / `(*s)[c] = v` lowered to `Expr.store`;
- Loops (`Expr.group`), checked arithmetic + zero-branch `Assert` elision, casts, switches.
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Profile v2 Type & Slice-Place Checking -/

/-- Whether an `ATy` is admitted in our Profile v2 slice-kernel compiler. -/
@[expose] public def ATy.isV2Slice : ATy → Bool
  | .sliceRef _ _ _ _ => true
  | a => a.isV1

/-- Parse all local types of a Profile v2 slice-kernel body. -/
@[expose] public def parseLocalsV2 : List MirTy → Option (List ATy)
  | [] => some []
  | ty :: rest =>
    match ATy.ofMirTy ty, parseLocalsV2 rest with
    | some a, some as => if a.isV2Slice then some (a :: as) else none
    | _, _ => none

/-- Parsed Profile v2 slice-kernel body plan. -/
public structure ParsedBodyV2 where
  defId : DefId
  body : Body
  retTy : ATy
  paramTys : List ATy
  restTys : List ATy

/-- Extract the full local `ATy` list of a `ParsedBodyV2`. -/
@[expose] public def ParsedBodyV2.locals (pb : ParsedBodyV2) : List ATy :=
  pb.retTy :: (pb.paramTys ++ pb.restTys)

/-- Parse a Profile v2 body (return type must be a non-reference V1 scalar/unit/bool/ovPair;
parameters and locals may include `&[T]` and `&mut [T]` integer slices). -/
@[expose] public def parseBodyV2 (defId : DefId) (b : Body) : Option ParsedBodyV2 :=
  if b.isExternal || b.basicBlocks.isEmpty || b.identity.isEmpty ||
      !(b.argumentCount < b.locals.length) then
    none
  else
    match parseLocalsV2 b.locals with
    | some (retTy :: tail) =>
      if retTy.isV1 then
        let paramTys := tail.take b.argumentCount
        let restTys := tail.drop b.argumentCount
        some { defId, body := b, retTy, paramTys, restTys }
      else none
    | _ => none

/-- Check whether `place` is a slice element access `(*s)[i]` or `(*s)[c]` in `locals`,
returning `(mut, elemW, elemSigned, elemBytes, idxSpec)` where `idxSpec` is either
`Sum.inl idxLocalId` (dynamic `usize` index) or `Sum.inr constIdx`. -/
@[expose] public def matchSlicePlace (locals : List ATy) (p : Place) :
    Option (Mutability × IntWidth × Bool × Nat × (LocalId ⊕ Nat)) :=
  match locals[p.localId]?, p.projection with
  | some (.sliceRef m ew es eb), [.deref, .index idxLoc] =>
    match locals[idxLoc]? with
    | some (.int .isize false 64) => some (m, ew, es, eb, .inl idxLoc)
    | _ => none
  | some (.sliceRef m ew es eb), [.deref, .constantIndex off _ false] =>
    some (m, ew, es, eb, .inr off)
  | _, _ => none

/-- Static check that an operand is supported in our Profile v2 slice-kernel fragment
(unprojected local copy/move, or V1 scalar/zero-sized constant — rejecting `.rodata*`). -/
@[expose] public def opndSupportedV2 : Operand → Bool
  | .copy p | .move p => p.projection.isEmpty
  | .constant c =>
    match c.lit, ATy.ofMirTy c.ty with
    | .scalar _, some a | .zeroSized, some a => a.isV1
    | _, _ => false

public theorem opndSupportedV2_implies_V1 :
    ∀ {o : Operand}, opndSupportedV2 o = true → opndSupportedV1 o = true
  | .copy _, h => h
  | .move _, h => h
  | .constant c, h => by
    dsimp only [opndSupportedV2] at h
    dsimp only [opndSupportedV1]
    cases hl : c.lit <;> cases ht : ATy.ofMirTy c.ty <;>
      simp only [hl, ht] at h ⊢ <;> first | exact h | cases h

/-- Static check that a Profile v2 statement is in the verified slice-kernel fragment. -/
@[expose] public def stmtSupportedV2 (locals : List ATy) : StatementKind → Bool
  | .nop | .storageLive _ | .storageDead _ => true
  | .assign dst rv =>
    if dst.projection.isEmpty then
      match locals[dst.localId]? with
      | none => false
      | some dstTy =>
        match rv with
        | .use (.copy src) =>
          if src.projection.isEmpty then true
          else
            match matchSlicePlace locals src with
            | some (_, ew, es, eb, _) => dstTy.beq (.int ew es (8 * eb))
            | none => false
        | .use o => opndSupportedV2 o
        | .unaryOp .ptrMetadata (.copy p) | .unaryOp .ptrMetadata (.move p) =>
          p.projection.isEmpty &&
            match locals[p.localId]? with
            | some (.sliceRef _ _ _ _) => dstTy.beq (.int .isize false 64)
            | _ => false
        | .binaryOp _ l r => opndSupportedV2 l && opndSupportedV2 r
        | .unaryOp .not o | .unaryOp .neg o => opndSupportedV2 o
        | .cast .intToInt o castTy =>
          opndSupportedV2 o &&
            match ATy.ofMirTy castTy with
            | some a => a.isV1
            | none => false
        | .discriminant p => p.projection.isEmpty
        | _ => false
    else
      -- Mutable slice element write `(*s)[i] = v`
      match matchSlicePlace locals dst, rv with
      | some (.mut, _, _, _, _), .use o => opndSupportedV2 o
      | _, _ => false
  | _ => false

/-- Static check that a Profile v2 terminator is in the verified slice-kernel fragment. -/
@[expose] public def termSupportedV2 (locals : List ATy) : TerminatorKind → Bool
  | .goto _ | .return_ | .unreachable => true
  | .assert cond _ _ _ _ => opndSupportedV2 cond
  | .switchInt discr _ => opndSupportedV2 discr
  | .coreCall .sliceLen [opnd] dst (some _) _ =>
    dst.projection.isEmpty &&
      match locals[dst.localId]?, opnd with
      | some (.int .isize false 64), .copy p | some (.int .isize false 64), .move p =>
        p.projection.isEmpty &&
          match locals[p.localId]? with
          | some (.sliceRef _ _ _ _) => true
          | _ => false
      | _, _ => false
  | _ => false

/-- Check that every basic block in `b` is supported by `compileSliceProgV2`. -/
@[expose] public def bodySupportedV2 (locals : List ATy) (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    !bb.cleanup &&
    bb.statements.all (stmtSupportedV2 locals) &&
    termSupportedV2 locals bb.terminator)

/-! ## 2. Slice Extractors, Address Computation, Loads, Stores & Body Emission -/

/-- Extract a slice reference `(m, ew, es, eb, ptr, len)` from an optional typed `AVal`. -/
@[expose] public def asSliceRef {V : Ty → Type}
    (o : Option ((a : ATy) × AVal V a)) :
    Option (Mutability × IntWidth × Bool × Nat × Arg V i64 × Arg V i64) :=
  match o with
  | none => none
  | some ⟨_, v⟩ =>
    match v with
    | .sliceRef (m := m) (w := ew) (s := es) (eb := eb) ptr len =>
        some (m, ew, es, eb, ptr, len)
    | _ => none

/-- Extract a 64-bit `usize` index `Arg V i64` from an optional typed `AVal`. -/
@[expose] public def asUsize {V : Ty → Type}
    (o : Option ((a : ATy) × AVal V a)) : Option (Arg V i64) :=
  match o with
  | none => none
  | some ⟨_, v⟩ =>
    match v with
    | .int (w := .isize) (s := false) (n := n) idx =>
      if h : n = 64 then some (h ▸ idx : Arg V (.bits 64)) else none
    | _ => none

/-- Parse a slice element projection `[.deref, .index idxLoc]` or
`[.deref, .constantIndex off _ false]`. -/
@[expose] public def parseSliceProj : List ProjectionElem → Option (LocalId ⊕ Nat)
  | [.deref, .index idxLoc] => some (.inl idxLoc)
  | [.deref, .constantIndex off _ false] => some (.inr off)
  | _ => none

/-- Compute the 64-bit byte address `ptr + idx * elemBytes` for a slice element access. -/
@[expose] public def emitSliceAddr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ptr : Arg V i64) (elemBytes : Nat) (idx : Arg V i64)
    (k : Arg V i64 → Expr V L rs) : Expr V L rs :=
  letOp2 (.mul i64) idx (.imm (BitVec.ofNat 64 elemBytes)) fun byteOff =>
    letOp2 (.add i64) ptr byteOff k

/-- Emit a Profile v2 statement list followed by its terminator. -/
@[expose] public def compileStmtsV2 {V : Ty → Type} {L : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals)))
    (term : TerminatorKind) :
    List StatementKind → AEnv V locals → Expr V L retTy.flatTys
  | [], env =>
    match term with
    | .coreCall .sliceLen [opnd] dst (some tgt) _ =>
      if !dst.projection.isEmpty then .hlt
      else
        match asSliceRef (evalOperandAVal env opnd) with
        | some (_, _, _, _, _, len) =>
          match AEnv.set? env dst.localId (.int .isize false 64) (.int len) with
          | some env' => jumpBlock Js tgt env'
          | none => .hlt
        | none => .hlt
    | _ => compileTermV1 (fun _ => none) Js env term
  | stmt :: rest, env =>
    match stmt with
    | .nop | .storageLive _ | .storageDead _ =>
      compileStmtsV2 Js term rest env
    | .assign dst rv =>
      if dst.projection.isEmpty then
        match AEnv.get? env dst.localId with
        | none => .hlt
        | some ⟨dstTy, _⟩ =>
          match rv with
          | .use (.copy src) =>
            if src.projection.isEmpty then
              compileRvalueV1 env dstTy rv fun av =>
                match AEnv.set? env dst.localId dstTy av with
                | some env' => compileStmtsV2 Js term rest env'
                | none => .hlt
            else
              -- Slice element read `(*s)[i]` or `(*s)[c]`
              match asSliceRef (AEnv.get? env src.localId) with
              | some (_, ew, es, eb, ptr, _) =>
                match parseSliceProj src.projection with
                | some (.inl idxLoc) =>
                  match asUsize (AEnv.get? env idxLoc) with
                  | some idxV =>
                    if h : ATy.beq (.int ew es (8 * eb)) dstTy = true then
                      emitSliceAddr ptr eb idxV fun addr =>
                        .load (.bits (8 * eb)) addr fun loaded =>
                          let av : AVal V dstTy := (ATy.beq_iff.mp h) ▸ (.int (.var loaded))
                          match AEnv.set? env dst.localId dstTy av with
                          | some env' => compileStmtsV2 Js term rest env'
                          | none => .hlt
                    else .hlt
                  | none => .hlt
                | some (.inr off) =>
                  if h : ATy.beq (.int ew es (8 * eb)) dstTy = true then
                    emitSliceAddr ptr eb (.imm (BitVec.ofNat 64 off)) fun addr =>
                      .load (.bits (8 * eb)) addr fun loaded =>
                        let av : AVal V dstTy := (ATy.beq_iff.mp h) ▸ (.int (.var loaded))
                        match AEnv.set? env dst.localId dstTy av with
                        | some env' => compileStmtsV2 Js term rest env'
                        | none => .hlt
                  else .hlt
                | none => .hlt
              | none => .hlt
          | .unaryOp .ptrMetadata opnd =>
            match asSliceRef (evalOperandAVal env opnd) with
            | some (_, _, _, _, _, len) =>
              if h : ATy.beq (.int .isize false 64) dstTy = true then
                let av : AVal V dstTy := (ATy.beq_iff.mp h) ▸ (.int len)
                match AEnv.set? env dst.localId dstTy av with
                | some env' => compileStmtsV2 Js term rest env'
                | none => .hlt
              else .hlt
            | none => .hlt
          | _ =>
            compileRvalueV1 env dstTy rv fun av =>
              match AEnv.set? env dst.localId dstTy av with
              | some env' => compileStmtsV2 Js term rest env'
              | none => .hlt
      else
        -- Mutable slice element write `(*s)[i] = v` or `(*s)[c] = v`
        match asSliceRef (AEnv.get? env dst.localId) with
        | none => .hlt
        | some (m, ew, es, eb, ptr, _) =>
          match m with
          | .shared => .hlt
          | .mut =>
            match parseSliceProj dst.projection with
            | some (.inl idxLoc) =>
              match rv with
              | .use opnd =>
                match asUsize (AEnv.get? env idxLoc) with
                | some idxV =>
                  match evalOperandAVal env opnd with
                  | some ⟨valTy, av⟩ =>
                    if h : valTy.beq (.int ew es (8 * eb)) = true then
                      match (ATy.beq_iff.mp h) ▸ av with
                      | .int vArg =>
                        emitSliceAddr ptr eb idxV fun addr =>
                          .store vArg addr (compileStmtsV2 Js term rest env)
                    else .hlt
                  | none => .hlt
                | none => .hlt
              | _ => .hlt
            | some (.inr off) =>
              match rv with
              | .use opnd =>
                match evalOperandAVal env opnd with
                | some ⟨valTy, av⟩ =>
                  if h : valTy.beq (.int ew es (8 * eb)) = true then
                    match (ATy.beq_iff.mp h) ▸ av with
                    | .int vArg =>
                      emitSliceAddr ptr eb (.imm (BitVec.ofNat 64 off)) fun addr =>
                        .store vArg addr (compileStmtsV2 Js term rest env)
                  else .hlt
                | none => .hlt
              | _ => .hlt
            | none => .hlt
    | _ => .hlt

/-- Build `Blocks` for a Profile v2 slice-kernel body. -/
@[expose] public def compileBlocksV2 {V : Ty → Type} {L : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (Js : Tup L (List.replicate numBlocks (flatTysList locals))) :
    (bbs : List BasicBlock) →
    Blocks V L retTy.flatTys (List.replicate bbs.length (flatTysList locals))
  | [] => .nil
  | bb :: rest =>
    .cons
      (fun stTup => compileStmtsV2 Js bb.terminator bb.statements (AEnv.unpack locals stTup))
      (compileBlocksV2 Js rest)

/-- Compile a single validated Profile v2 slice-kernel body into a `LeanQbe.T.Func`. -/
@[expose] public def compileBodyFuncV2 (retTy : ATy) (paramTys restTys : List ATy)
    (bbs : List BasicBlock) : Func (flatTysList paramTys) retTy.flatTys :=
  fun _ _ paramTup =>
    let locals := retTy :: (paramTys ++ restTys)
    let initEnv := initEntryEnv retTy paramTys restTys paramTup
    .group (sig := List.replicate bbs.length (flatTysList locals))
      (fun Js => compileBlocksV2 Js bbs)
      (fun Js => jumpBlock Js 0 initEnv)

/-- Compile a `ParsedBodyV2` to a `LeanQbe.T.Fn`. -/
@[expose] public def compileParsedBodyV2 (pb : ParsedBodyV2) : Fn :=
  { name := pb.body.identity
    as := flatTysList pb.paramTys
    rs := pb.retTy.flatTys
    body := compileBodyFuncV2 pb.retTy pb.paramTys pb.restTys pb.body.basicBlocks }

/-- Parse all bodies of a Profile v2 slice-kernel program. -/
@[expose] public def parseAllBodiesV2 (bodies : List Body) : Option (List ParsedBodyV2) :=
  let rec go (idx : Nat) : List Body → Option (List ParsedBodyV2)
    | [] => some []
    | b :: rest =>
      match parseBodyV2 idx b, go (idx + 1) rest with
      | some pb, some pbs =>
        if bodySupportedV2 pb.locals pb.body then some (pb :: pbs) else none
      | _, _ => none
  go 0 bodies

/-- Once-and-for-all computable Profile v2 slice-kernel compiler from Anneal `Program`
to `LeanQbe.T.Module`. Fails closed on unsupported types/ops, wrong profile/pointer width,
or duplicate identities. -/
@[expose] public def compileSliceProgV2 (p : Program) : Except String LeanQbe.T.Module :=
  if p.pointerWidthBits != 64 then
    .error "anneal_qbe: pointerWidthBits must be 64"
  else if p.mirProfileVersion != 2 then
    .error "anneal_qbe: compileSliceProgV2 requires mirProfileVersion = 2"
  else if p.bodies.isEmpty then
    .error "anneal_qbe: program has no bodies"
  else if !(p.entryDefId < p.bodies.length) then
    .error "anneal_qbe: entryDefId out of bounds"
  else if !stringsNodup (p.bodies.map Body.identity) then
    .error "anneal_qbe: duplicate body identities"
  else
    match parseAllBodiesV2 p.bodies with
    | none => .error "anneal_qbe: unsupported Profile v2 slice-kernel type, op, or terminator"
    | some pbs =>
      .ok { fns := pbs.map compileParsedBodyV2, externs := [], exits := [] }

/-! ## 3. Parametricity (`Wf`) & Call-Graph (`callsOk`) Proofs (`<= std3`) -/

private theorem asSliceRef_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {o₁ : Option ((a : ATy) × AVal V₁ a)} {o₂ : Option ((a : ATy) × AVal V₂ a)}
    (ho : match o₁, o₂ with
      | some ⟨a₁, v₁⟩, some ⟨a₂, v₂⟩ => ∃ h : a₁ = a₂, AVal.rel G (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False) :
    match asSliceRef o₁, asSliceRef o₂ with
    | some (m₁, ew₁, es₁, eb₁, p₁, l₁), some (m₂, ew₂, es₂, eb₂, p₂, l₂) =>
        m₁ = m₂ ∧ ew₁ = ew₂ ∧ es₁ = es₂ ∧ eb₁ = eb₂ ∧
        ArgRel G i64 p₁ p₂ ∧ ArgRel G i64 l₁ l₂
    | none, none => True
    | _, _ => False := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => trivial
    | some _ => cases ho
  | some x₁ =>
    cases o₂ with
    | none => cases ho
    | some x₂ =>
      rcases x₁ with ⟨a₁, v₁⟩; rcases x₂ with ⟨a₂, v₂⟩
      obtain ⟨heq, hrel⟩ := ho
      cases heq
      cases hrel with
      | sliceRef hp hl => exact ⟨rfl, rfl, rfl, rfl, hp, hl⟩
      | _ => trivial

private theorem asUsize_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {o₁ : Option ((a : ATy) × AVal V₁ a)} {o₂ : Option ((a : ATy) × AVal V₂ a)}
    (ho : match o₁, o₂ with
      | some ⟨a₁, v₁⟩, some ⟨a₂, v₂⟩ => ∃ h : a₁ = a₂, AVal.rel G (h ▸ v₁) v₂
      | none, none => True
      | _, _ => False) :
    match asUsize o₁, asUsize o₂ with
    | some i₁, some i₂ => ArgRel G i64 i₁ i₂
    | none, none => True
    | _, _ => False := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => trivial
    | some _ => cases ho
  | some x₁ =>
    cases o₂ with
    | none => cases ho
    | some x₂ =>
      rcases x₁ with ⟨a₁, v₁⟩; rcases x₂ with ⟨a₂, v₂⟩
      obtain ⟨heq, hrel⟩ := ho
      cases heq
      cases hrel with
      | @int w s n _ _ hi =>
        cases w <;> try trivial
        cases s <;> try trivial
        by_cases h64 : n = 64
        · subst h64; simp only [asUsize, ↓reduceDIte]; exact hi
        · simp only [asUsize, h64, ↓reduceDIte]
      | _ => trivial

private theorem emitSliceAddr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {p₁ : Arg V₁ i64} {p₂ : Arg V₂ i64} (hp : ArgRel G i64 p₁ p₂)
    (eb : Nat) {i₁ : Arg V₁ i64} {i₂ : Arg V₂ i64} (hi : ArgRel G i64 i₁ i₂)
    {k₁ : Arg V₁ i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {a₁ : Arg V₁ i64} {a₂ : Arg V₂ i64},
      (∀ x, x ∈ G → x ∈ G') → ArgRel G' i64 a₁ a₂ → Wf G' D (k₁ a₁) (k₂ a₂)) :
    Wf G D (emitSliceAddr p₁ eb i₁ k₁) (emitSliceAddr p₂ eb i₂ k₂) := by
  unfold emitSliceAddr
  refine letOp2_wf (.mul i64) hi (.imm _) fun o₁ o₂ => ?_
  have hsub1 : ∀ x, x ∈ G → x ∈ ⟨i64, o₁, o₂⟩ :: G :=
    fun _ hx => List.mem_cons_of_mem _ hx
  refine letOp2_wf (.add i64) (argRel_mono_wf hsub1 hp)
    (.var (List.mem_cons_self ..)) fun a₁ a₂ => ?_
  have hsub2 : ∀ x, x ∈ G → x ∈ ⟨i64, a₁, a₂⟩ :: ⟨i64, o₁, o₂⟩ :: G :=
    fun _ hx => List.mem_cons_of_mem _ (hsub1 _ hx)
  exact hk hsub2 (.var (List.mem_cons_self ..))

private theorem emitSliceAddr_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (p : Arg (fun _ => Unit) i64) (eb : Nat) (i : Arg (fun _ => Unit) i64)
    {k : Arg (fun _ => Unit) i64 → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ a, (k a).callsOk allowed exits) :
    (emitSliceAddr p eb i k).callsOk allowed exits :=
  hk _

private theorem compileStmtsV2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    (term : TerminatorKind) :
    ∀ (stmts : List StatementKind) {G : Ctx V₁ V₂}
      {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals},
      AEnv.rel G e₁ e₂ →
      Wf G D (compileStmtsV2 (retTy := retTy) Js₁ term stmts e₁)
             (compileStmtsV2 (retTy := retTy) Js₂ term stmts e₂)
  | [], G, e₁, e₂, hrel => by
    dsimp only [compileStmtsV2]
    cases term with
    | coreCall op args dst optTgt uw =>
      cases op with
      | sliceLen =>
        cases args with
        | cons opnd rest =>
          cases rest with
          | nil =>
            cases optTgt with
            | some tgt =>
              dsimp only
              split
              · exact .hlt
              · have hs := asSliceRef_rel (evalOperandAVal_rel hrel opnd)
                cases h1 : asSliceRef (evalOperandAVal e₁ opnd) <;>
                  cases h2 : asSliceRef (evalOperandAVal e₂ opnd) <;>
                  simp only [h1, h2] at hs ⊢
                · exact .hlt
                · rename_i r1 r2
                  rcases r1 with ⟨m1, ew1, es1, eb1, p1, l1⟩
                  rcases r2 with ⟨m2, ew2, es2, eb2, p2, l2⟩
                  obtain ⟨_, _, _, _, _, hlen⟩ := hs
                  have hset := AEnv.rel_set? locals dst.localId hrel
                    (AVal.rel.int (w := .isize) (s := false) hlen)
                  cases hs1 : AEnv.set? e₁ dst.localId (.int .isize false 64) (.int l1) <;>
                    cases hs2 : AEnv.set? e₂ dst.localId (.int .isize false 64) (.int l2) <;>
                    simp only [hs1, hs2] at hset ⊢
                  · exact .hlt
                  · exact jumpBlock_wf hJs hset tgt
            | none => exact compileTermV1_wf (fun _ => none) hJs hrel _
          | cons _ _ => exact compileTermV1_wf (fun _ => none) hJs hrel _
        | nil => exact compileTermV1_wf (fun _ => none) hJs hrel _
      | _ => exact compileTermV1_wf (fun _ => none) hJs hrel _
    | _ => exact compileTermV1_wf (fun _ => none) hJs hrel _
  | stmt :: rest, G, e₁, e₂, hrel => by
    cases stmt with
    | nop | storageLive _ | storageDead _ =>
      exact compileStmtsV2_wf hJs term rest hrel
    | placeMention _ | unsupported => exact .hlt
    | assign dst rv =>
      dsimp only [compileStmtsV2]
      by_cases hpe : dst.projection.isEmpty = true
      · simp only [hpe, ↓reduceIte]
        have hg := AEnv.rel_get? locals dst.localId hrel
        cases hg1 : AEnv.get? e₁ dst.localId <;>
          cases hg2 : AEnv.get? e₂ dst.localId <;>
          simp only [hg1, hg2] at hg ⊢
        · exact .hlt
        · rename_i dp1 dp2
          rcases dp1 with ⟨dstTy, dv1⟩; rcases dp2 with ⟨dstTy2, dv2⟩
          obtain ⟨heqd, _⟩ := hg
          cases heqd
          have hfallback : Wf G D
              (compileRvalueV1 e₁ dstTy rv fun av =>
                match AEnv.set? e₁ dst.localId dstTy av with
                | some env' => compileStmtsV2 (retTy := retTy) Js₁ term rest env'
                | none => .hlt)
              (compileRvalueV1 e₂ dstTy rv fun av =>
                match AEnv.set? e₂ dst.localId dstTy av with
                | some env' => compileStmtsV2 (retTy := retTy) Js₂ term rest env'
                | none => .hlt) := by
            refine compileRvalueV1_wf hrel dstTy rv fun hsub hav => ?_
            have hs := AEnv.rel_set? locals dst.localId (AEnv.rel_mono hsub hrel) hav
            cases hs1 : AEnv.set? e₁ dst.localId dstTy _ <;>
              cases hs2 : AEnv.set? e₂ dst.localId dstTy _ <;>
              simp only [hs1, hs2] at hs ⊢
            · exact .hlt
            · exact compileStmtsV2_wf hJs term rest hs
          cases rv with
          | use opnd =>
            cases opnd with
            | copy src =>
              dsimp only
              by_cases hsp : src.projection.isEmpty = true
              · simp only [hsp, ↓reduceIte]; exact hfallback
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                have hsr := asSliceRef_rel (AEnv.rel_get? locals src.localId hrel)
                cases h1 : asSliceRef (AEnv.get? e₁ src.localId) <;>
                  cases h2 : asSliceRef (AEnv.get? e₂ src.localId) <;>
                  simp only [h1, h2] at hsr ⊢
                · exact .hlt
                · rename_i sr1 sr2
                  rcases sr1 with ⟨m1, ew1, es1, eb1, p1, l1⟩
                  rcases sr2 with ⟨m2, ew2, es2, eb2, p2, l2⟩
                  obtain ⟨hm, hew, hes, heb, hptr, _⟩ := hsr
                  subst hm; subst hew; subst hes; subst heb
                  dsimp only
                  cases parseSliceProj src.projection with
                  | none => exact .hlt
                  | some idxSpec =>
                    cases idxSpec with
                    | inl idxLoc =>
                      dsimp only
                      have hi := asUsize_rel (AEnv.rel_get? locals idxLoc hrel)
                      cases hi1 : asUsize (AEnv.get? e₁ idxLoc) <;>
                        cases hi2 : asUsize (AEnv.get? e₂ idxLoc) <;>
                        simp only [hi1, hi2] at hi ⊢
                      · exact .hlt
                      · by_cases hty : ATy.beq (.int ew1 es1 (8 * eb1)) dstTy = true
                        · rw [dite_eq_left hty, dite_eq_left hty]
                          refine emitSliceAddr_wf hptr eb1 hi fun {G'} _ _ hsub ha => ?_
                          refine Wf.load (.bits (8 * eb1)) ha fun v₁ v₂ => ?_
                          have hsub' : ∀ x, x ∈ G →
                              x ∈ ⟨.bits (8 * eb1), v₁, v₂⟩ :: G' :=
                            fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)
                          have hav : AVal.rel (⟨.bits (8 * eb1), v₁, v₂⟩ :: G')
                              ((ATy.beq_iff.mp hty) ▸ AVal.int (.var v₁))
                              ((ATy.beq_iff.mp hty) ▸ AVal.int (.var v₂)) := by
                            have heq := ATy.beq_iff.mp hty
                            cases heq
                            exact AVal.rel.int (.var (List.mem_cons_self ..))
                          have hs := AEnv.rel_set? locals dst.localId
                            (AEnv.rel_mono hsub' hrel) hav
                          cases hs1 : AEnv.set? e₁ dst.localId dstTy _ <;>
                            cases hs2 : AEnv.set? e₂ dst.localId dstTy _ <;>
                            simp only [hs1, hs2] at hs ⊢
                          · exact .hlt
                          · exact compileStmtsV2_wf hJs term rest hs
                        · rw [dite_eq_right hty, dite_eq_right hty]; exact .hlt
                    | inr off =>
                      dsimp only
                      by_cases hty : ATy.beq (.int ew1 es1 (8 * eb1)) dstTy = true
                      · rw [dite_eq_left hty, dite_eq_left hty]
                        refine emitSliceAddr_wf hptr eb1 (.imm _) fun {G'} _ _ hsub ha => ?_
                        refine Wf.load (.bits (8 * eb1)) ha fun v₁ v₂ => ?_
                        have hsub' : ∀ x, x ∈ G →
                            x ∈ ⟨.bits (8 * eb1), v₁, v₂⟩ :: G' :=
                          fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)
                        have hav : AVal.rel (⟨.bits (8 * eb1), v₁, v₂⟩ :: G')
                            ((ATy.beq_iff.mp hty) ▸ AVal.int (.var v₁))
                            ((ATy.beq_iff.mp hty) ▸ AVal.int (.var v₂)) := by
                          have heq := ATy.beq_iff.mp hty
                          cases heq
                          exact AVal.rel.int (.var (List.mem_cons_self ..))
                        have hs := AEnv.rel_set? locals dst.localId
                          (AEnv.rel_mono hsub' hrel) hav
                        cases hs1 : AEnv.set? e₁ dst.localId dstTy _ <;>
                          cases hs2 : AEnv.set? e₂ dst.localId dstTy _ <;>
                          simp only [hs1, hs2] at hs ⊢
                        · exact .hlt
                        · exact compileStmtsV2_wf hJs term rest hs
                      · rw [dite_eq_right hty, dite_eq_right hty]; exact .hlt
            | move _ | constant _ => exact hfallback
          | unaryOp uop opnd =>
            cases uop with
            | ptrMetadata =>
              dsimp only
              have hsr := asSliceRef_rel (evalOperandAVal_rel hrel opnd)
              cases h1 : asSliceRef (evalOperandAVal e₁ opnd) <;>
                cases h2 : asSliceRef (evalOperandAVal e₂ opnd) <;>
                simp only [h1, h2] at hsr ⊢
              · exact .hlt
              · rename_i sr1 sr2
                rcases sr1 with ⟨m1, ew1, es1, eb1, p1, l1⟩
                rcases sr2 with ⟨m2, ew2, es2, eb2, p2, l2⟩
                obtain ⟨_, _, _, _, _, hlen⟩ := hsr
                by_cases hty : ATy.beq (.int .isize false 64) dstTy = true
                · rw [dite_eq_left hty, dite_eq_left hty]
                  have hav' : AVal.rel G
                      ((ATy.beq_iff.mp hty) ▸ AVal.int (w := .isize) (s := false) l1)
                      ((ATy.beq_iff.mp hty) ▸ AVal.int (w := .isize) (s := false) l2) := by
                    have heq := ATy.beq_iff.mp hty; cases heq; exact AVal.rel.int hlen
                  have hs := AEnv.rel_set? locals dst.localId hrel hav'
                  cases hs1 : AEnv.set? e₁ dst.localId dstTy _ <;>
                    cases hs2 : AEnv.set? e₂ dst.localId dstTy _ <;>
                    simp only [hs1, hs2] at hs ⊢
                  · exact .hlt
                  · exact compileStmtsV2_wf hJs term rest hs
                · rw [dite_eq_right hty, dite_eq_right hty]; exact .hlt
            | not | neg => exact hfallback
          | _ => exact hfallback
      · simp only [hpe, Bool.false_eq_true, ↓reduceIte]
        have hsr := asSliceRef_rel (AEnv.rel_get? locals dst.localId hrel)
        cases h1 : asSliceRef (AEnv.get? e₁ dst.localId) <;>
          cases h2 : asSliceRef (AEnv.get? e₂ dst.localId) <;>
          simp only [h1, h2] at hsr ⊢
        · exact .hlt
        · rename_i sr1 sr2
          rcases sr1 with ⟨m1, ew1, es1, eb1, p1, l1⟩
          rcases sr2 with ⟨m2, ew2, es2, eb2, p2, l2⟩
          obtain ⟨hm, hew, hes, heb, hptr, _⟩ := hsr
          subst hm; subst hew; subst hes; subst heb
          dsimp only
          cases m1 with
          | shared => exact .hlt
          | «mut» =>
            cases parseSliceProj dst.projection with
            | none => exact .hlt
            | some idxSpec =>
              cases idxSpec with
              | inl idxLoc =>
                cases rv with
                | use opnd =>
                  dsimp only
                  have hi := asUsize_rel (AEnv.rel_get? locals idxLoc hrel)
                  cases hi1 : asUsize (AEnv.get? e₁ idxLoc) <;>
                    cases hi2 : asUsize (AEnv.get? e₂ idxLoc) <;>
                    simp only [hi1, hi2] at hi ⊢
                  · exact .hlt
                  · have ho := evalOperandAVal_rel hrel opnd
                    cases ho1 : evalOperandAVal e₁ opnd <;>
                      cases ho2 : evalOperandAVal e₂ opnd <;>
                      simp only [ho1, ho2] at ho ⊢
                    · exact .hlt
                    · rename_i vp1 vp2
                      rcases vp1 with ⟨vTy1, vv1⟩; rcases vp2 with ⟨vTy2, vv2⟩
                      obtain ⟨heqv, hvrel⟩ := ho
                      cases heqv
                      by_cases hty : vTy1.beq (.int ew1 es1 (8 * eb1)) = true
                      · rw [dite_eq_left hty, dite_eq_left hty]
                        have heq := ATy.beq_iff.mp hty
                        subst heq
                        cases hvrel with
                        | int hv =>
                          refine emitSliceAddr_wf hptr eb1 hi fun hsub ha => ?_
                          exact Wf.store (argRel_mono_wf hsub hv) ha
                            (compileStmtsV2_wf hJs term rest (AEnv.rel_mono hsub hrel))
                      · rw [dite_eq_right hty, dite_eq_right hty]; exact .hlt
                | _ => exact .hlt
              | inr off =>
                cases rv with
                | use opnd =>
                  dsimp only
                  have ho := evalOperandAVal_rel hrel opnd
                  cases ho1 : evalOperandAVal e₁ opnd <;>
                    cases ho2 : evalOperandAVal e₂ opnd <;>
                    simp only [ho1, ho2] at ho ⊢
                  · exact .hlt
                  · rename_i vp1 vp2
                    rcases vp1 with ⟨vTy1, vv1⟩; rcases vp2 with ⟨vTy2, vv2⟩
                    obtain ⟨heqv, hvrel⟩ := ho
                    cases heqv
                    by_cases hty : vTy1.beq (.int ew1 es1 (8 * eb1)) = true
                    · rw [dite_eq_left hty, dite_eq_left hty]
                      have heq := ATy.beq_iff.mp hty
                      subst heq
                      cases hvrel with
                      | int hv =>
                        refine emitSliceAddr_wf hptr eb1 (.imm _) fun hsub ha => ?_
                        exact Wf.store (argRel_mono_wf hsub hv) ha
                          (compileStmtsV2_wf hJs term rest (AEnv.rel_mono hsub hrel))
                    · rw [dite_eq_right hty, dite_eq_right hty]; exact .hlt
                | _ => exact .hlt

private theorem compileBlocksV2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJs : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) :
    ∀ (bbs : List BasicBlock),
      WfB G D (compileBlocksV2 (retTy := retTy) Js₁ bbs)
              (compileBlocksV2 (retTy := retTy) Js₂ bbs)
  | [] => WfB.nil
  | bb :: rest =>
    WfB.cons (fun st₁ st₂ =>
      compileStmtsV2_wf hJs bb.terminator bb.statements
        (AEnv.rel_unpack locals st₁ st₂ (fun _ hx => List.mem_append_left _ hx)))
      (compileBlocksV2_wf hJs rest)

/-- Every compiled Profile v2 slice-kernel function is PHOAS-parametric (`Func.Wf`). -/
public theorem compileBodyFuncV2_wf (retTy : ATy) (paramTys restTys : List ATy)
    (bbs : List BasicBlock) :
    (compileBodyFuncV2 retTy paramTys restTys bbs).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  unfold compileBodyFuncV2
  refine Wf.group
    (fun Js₁ Js₂ => compileBlocksV2_wf (fun _ hx => List.mem_append_left _ hx) bbs)
    (fun Js₁ Js₂ => jumpBlock_wf (fun _ hx => List.mem_append_left _ hx)
      (initEntryEnv_rel retTy paramTys restTys xs₁ xs₂) 0)

private theorem compileStmtsV2_callsOk {allowed : List SigEntry} {exits : List Sym}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (term : TerminatorKind) (htok : termSupportedV2 locals term = true) :
    ∀ (stmts : List StatementKind) (env : AEnv (fun _ => Unit) locals),
      (compileStmtsV2 (retTy := retTy) Js term stmts env).callsOk allowed exits
  | [], env => by
    dsimp only [compileStmtsV2]
    cases term with
    | coreCall op args dst optTgt uw =>
      cases op with
      | sliceLen =>
        cases args with
        | cons opnd rest =>
          cases rest with
          | nil =>
            cases optTgt with
            | some tgt =>
              dsimp only; split
              · trivial
              · cases asSliceRef (evalOperandAVal env opnd) with
                | none => trivial
                | some r =>
                  rcases r with ⟨_, _, _, _, _, len⟩
                  dsimp only
                  cases AEnv.set? env dst.localId (.int .isize false 64) (.int len) with
                  | none => trivial
                  | some env' => exact jumpBlock_callsOk Js tgt env'
            | none => simp [termSupportedV2] at htok
          | cons _ _ => simp [termSupportedV2] at htok
        | nil => simp [termSupportedV2] at htok
      | _ => simp [termSupportedV2] at htok
    | goto _ | return_ | unreachable | assert _ _ _ _ _ | switchInt _ _ =>
      exact compileTermV1_callsOk (fun _ => none) [] (fun _ _ hm => by cases hm) Js env _
        (by
          simp [termSupportedV2, termCallsIn] at htok ⊢
          try exact opndSupportedV2_implies_V1 htok)
    | _ => simp [termSupportedV2] at htok
  | stmt :: rest, env => by
    cases stmt with
    | nop | storageLive _ | storageDead _ =>
      exact compileStmtsV2_callsOk Js term htok rest env
    | placeMention _ | unsupported => trivial
    | assign dst rv =>
      dsimp only [compileStmtsV2]
      by_cases hpe : dst.projection.isEmpty = true
      · simp only [hpe, ↓reduceIte]
        cases AEnv.get? env dst.localId with
        | none => trivial
        | some p =>
          rcases p with ⟨dstTy, _⟩
          dsimp only
          cases rv with
          | use opnd =>
            cases opnd with
            | copy src =>
              dsimp only
              by_cases hsp : src.projection.isEmpty = true
              · simp only [hsp, ↓reduceIte]
                refine compileRvalueV1_callsOk env dstTy _ fun av => ?_
                cases AEnv.set? env dst.localId dstTy av with
                | none => trivial
                | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                cases asSliceRef (AEnv.get? env src.localId) with
                | none => trivial
                | some sr =>
                  rcases sr with ⟨_, ew, es, eb, ptr, _⟩
                  dsimp only
                  cases parseSliceProj src.projection with
                  | none => trivial
                  | some idxSpec =>
                    cases idxSpec with
                    | inl idxLoc =>
                      dsimp only
                      cases asUsize (AEnv.get? env idxLoc) with
                      | none => trivial
                      | some idxV =>
                        dsimp only
                        by_cases hty : ATy.beq (.int ew es (8 * eb)) dstTy = true
                        · rw [dite_eq_left hty]
                          refine emitSliceAddr_callsOk ptr eb idxV fun _ => ?_
                          dsimp only [Expr.callsOk]
                          cases AEnv.set? env dst.localId dstTy _ with
                          | none => trivial
                          | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
                        · rw [dite_eq_right hty]; trivial
                    | inr off =>
                      dsimp only
                      by_cases hty : ATy.beq (.int ew es (8 * eb)) dstTy = true
                      · rw [dite_eq_left hty]
                        refine emitSliceAddr_callsOk ptr eb _ fun _ => ?_
                        dsimp only [Expr.callsOk]
                        cases AEnv.set? env dst.localId dstTy _ with
                        | none => trivial
                        | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
                      · rw [dite_eq_right hty]; trivial
            | move _ | constant _ =>
              dsimp only
              refine compileRvalueV1_callsOk env dstTy _ fun av => ?_
              cases AEnv.set? env dst.localId dstTy av with
              | none => trivial
              | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
          | unaryOp uop opnd =>
            cases uop with
            | ptrMetadata =>
              dsimp only
              cases asSliceRef (evalOperandAVal env opnd) with
              | none => trivial
              | some sr =>
                rcases sr with ⟨_, _, _, _, _, len⟩
                dsimp only
                by_cases hty : ATy.beq (.int .isize false 64) dstTy = true
                · rw [dite_eq_left hty]
                  cases AEnv.set? env dst.localId dstTy _ with
                  | none => trivial
                  | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
                · rw [dite_eq_right hty]; trivial
            | not | neg =>
              dsimp only
              refine compileRvalueV1_callsOk env dstTy _ fun av => ?_
              cases AEnv.set? env dst.localId dstTy av with
              | none => trivial
              | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
          | _ =>
            dsimp only
            refine compileRvalueV1_callsOk env dstTy _ fun av => ?_
            cases AEnv.set? env dst.localId dstTy av with
            | none => trivial
            | some env' => exact compileStmtsV2_callsOk Js term htok rest env'
      · simp only [hpe, Bool.false_eq_true, ↓reduceIte]
        cases asSliceRef (AEnv.get? env dst.localId) with
        | none => trivial
        | some sr =>
          rcases sr with ⟨sm, ew, es, eb, ptr, _⟩
          dsimp only
          cases sm with
          | shared => trivial
          | «mut» =>
            cases parseSliceProj dst.projection with
            | none => trivial
            | some idxSpec =>
              cases idxSpec with
              | inl idxLoc =>
                cases rv with
                | use opnd =>
                  dsimp only
                  cases asUsize (AEnv.get? env idxLoc) with
                  | none => trivial
                  | some idxV =>
                    dsimp only
                    cases evalOperandAVal env opnd with
                    | none => trivial
                    | some vp =>
                      rcases vp with ⟨va, vv⟩
                      dsimp only
                      by_cases hty : va.beq (.int ew es (8 * eb)) = true
                      · rw [dite_eq_left hty]
                        have heq := ATy.beq_iff.mp hty
                        subst heq
                        cases vv with
                        | int vArg =>
                          exact emitSliceAddr_callsOk ptr eb idxV fun _ =>
                            compileStmtsV2_callsOk Js term htok rest env
                      · rw [dite_eq_right hty]; trivial
                | _ => trivial
              | inr off =>
                cases rv with
                | use opnd =>
                  dsimp only
                  cases evalOperandAVal env opnd with
                  | none => trivial
                  | some vp =>
                    rcases vp with ⟨va, vv⟩
                    dsimp only
                    by_cases hty : va.beq (.int ew es (8 * eb)) = true
                    · rw [dite_eq_left hty]
                      have heq := ATy.beq_iff.mp hty
                      subst heq
                      cases vv with
                      | int vArg =>
                        exact emitSliceAddr_callsOk ptr eb _ fun _ =>
                          compileStmtsV2_callsOk Js term htok rest env
                    · rw [dite_eq_right hty]; trivial
                | _ => trivial

private theorem compileBlocksV2_callsOk {allowed : List SigEntry} {exits : List Sym}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals))) :
    ∀ (bbs : List BasicBlock),
      bbs.all (fun bb => termSupportedV2 locals bb.terminator) = true →
      (compileBlocksV2 (retTy := retTy) Js bbs).callsOk allowed exits
  | [], _ => trivial
  | bb :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact ⟨compileStmtsV2_callsOk Js bb.terminator hall.1 bb.statements _,
      compileBlocksV2_callsOk Js rest hall.2⟩

/-- Every compiled Profile v2 slice-kernel function satisfies `Fn.callsOk`. -/
public theorem compileParsedBodyV2_callsOk {allowed : List SigEntry} {exits : List Sym}
    (pb : ParsedBodyV2) (hbody : bodySupportedV2 pb.locals pb.body = true) :
    (compileParsedBodyV2 pb).callsOk allowed exits := by
  have hall :
      pb.body.basicBlocks.all (fun bb => termSupportedV2 pb.locals bb.terminator) = true := by
    rw [List.all_eq_true]
    intro bb hmem
    unfold bodySupportedV2 at hbody
    have h1 := (List.all_eq_true.mp hbody) bb hmem
    simp only [Bool.and_eq_true] at h1
    exact h1.2
  exact ⟨compileBlocksV2_callsOk _ pb.body.basicBlocks hall, jumpBlock_callsOk _ 0 _⟩

#assert_std3 compileBodyFuncV2_wf
#assert_std3 compileParsedBodyV2_callsOk

end AnnealQbe
