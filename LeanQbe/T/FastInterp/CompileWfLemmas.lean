module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr

/-!
# Instruction-Level Well-Formedness of Emitted Bytecode (`CompileWfLemmas`)

Helper lemmas proving that every instruction emitted by `emit` satisfies `Instr.wf` when its
`instrReqSlots` bound and module signature/bounds invariants hold, factored out of
`CodeLemmas.lean` to keep every file well under `1500` LOC.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- `Instr.wf` variant checking `.call` against `fnMeta` before the full `fns` array is built. -/
@[expose] def instrWfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo) (ins : Instr) : Bool :=
  match ins with
  | .call fnIdx argBase retBase =>
    match fnMeta[fnIdx.toNat]? with
    | none => false
    | some (arity, rCnt) =>
      argBase.toNat + arity ≤ caller.numSlots.toNat &&
        retBase.toNat + rCnt ≤ caller.numSlots.toNat
  | _ => ins.wf #[] caller

theorem instr_wf_of_meta {fns : Array FnInfo} {fnMeta : Array (Nat × Nat)}
    {caller : FnInfo} {ins : Instr}
    (hmeta : ∀ (idx arity rCnt : Nat), fnMeta[idx]? = some (arity, rCnt) →
      ∃ callee : FnInfo, fns[idx]? = some callee ∧
        callee.arity.toNat = arity ∧ callee.retCount.toNat = rCnt)
    (hwf : instrWfMeta fnMeta caller ins = true) :
    ins.wf fns caller = true := by
  cases ins with
  | call fnIdx argBase retBase =>
    dsimp only [instrWfMeta] at hwf
    dsimp only [Instr.wf]
    cases hm : fnMeta[fnIdx.toNat]? with
    | none => rw [hm] at hwf; cases hwf
    | some pair =>
      rcases pair with ⟨arity, rCnt⟩
      rw [hm] at hwf
      rcases hmeta fnIdx.toNat arity rCnt hm with ⟨callee, hget, har, hrc⟩
      rw [hget]
      dsimp only at hwf ⊢
      rw [har, hrc]
      exact hwf
  | _ => exact hwf

/-- Non-slot scalar invariants required by `Instr.wf` / `instrWfMeta`. -/
@[expose] def instrSideOk (fnMeta : Array (Nat × Nat)) (caller : FnInfo) : Instr → Prop
  | .shlM _ _ _ n _ | .lshr _ _ _ n | .ashr _ _ _ n _
  | .rotl _ _ _ n _ | .rotr _ _ _ n _ | .ctz _ _ n | .umulw _ _ _ _ n _ =>
    1 ≤ n.toNat ∧ n.toNat ≤ 64
  | .shlI _ _ amt _ | .lshrI _ _ amt => amt.toNat < 64
  | .ashrI _ _ amt sh _ => amt.toNat + sh.toNat < 64
  | .rotlI _ _ amt n _ | .rotrI _ _ amt n _ =>
    1 ≤ n.toNat ∧ n.toNat ≤ 64 ∧ amt.toNat < n.toNat
  | .cmp o _ _ _ sh | .cmpI o _ _ _ sh => o.toNat < 10 ∧ sh.toNat < 64
  | .sext _ _ sh _ | .clz _ _ sh | .bswap _ _ sh
  | .sdiv _ _ _ sh _ | .srem _ _ _ sh _ | .sdiv0 _ _ _ sh _ => sh.toNat < 64
  | .addc _ _ _ _ _ n _ => n.toNat ≤ 64
  | .smulw _ _ _ _ n sh _ => 1 ≤ n.toNat ∧ n.toNat ≤ 64 ∧ sh.toNat = 64 - n.toNat
  | .jmp tgt | .jnz _ tgt
  | .jeq _ _ tgt | .jne _ _ tgt | .jult _ _ tgt | .juge _ _ tgt
  | .jeqI _ _ tgt | .jneI _ _ tgt | .jtst _ _ tgt | .jntst _ _ tgt
  | .jvgt _ _ tgt | .jvge _ _ tgt | .jsgt8 _ tgt | .jslt8 _ tgt
  | .incjlt _ _ tgt => tgtInRange caller tgt = true
  | .call fnIdx _ _ => (fnMeta[fnIdx.toNat]?).isSome = true
  | _ => True

theorem instr_nonCall_wf_of_reqSlots (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    {ins : Instr}
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat)
    (hok : instrSideOk fnMeta caller ins) :
    instrWfMeta fnMeta caller ins = true := by
  cases ins <;>
    dsimp only [instrWfMeta, Instr.wf, instrReqSlots] at hreq ⊢ <;>
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq ⊢
  case jmp => exact hok
  case jnz | jeq | jne | jult | juge | jeqI | jneI | jtst | jntst
     | jvgt | jvge | jsgt8 | jslt8 | incjlt =>
    dsimp only [instrSideOk] at hok
    exact ⟨by omega, hok⟩
  case call fnIdx _ _ =>
    dsimp only [instrSideOk] at hok
    cases hm : fnMeta[fnIdx.toNat]? with
    | none => simp [hm] at hok
    | some pair =>
      rcases pair with ⟨arity, rCnt⟩
      rw [hm] at hreq
      dsimp only at hreq ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  case smulw =>
    dsimp only [instrSideOk] at hok
    rcases hok with ⟨h1, h2, h3⟩
    simp only [beq_iff_eq]
    omega
  all_goals
    dsimp only [instrSideOk] at hok
    first
    | omega
    | (rcases hok with ⟨h1, h2⟩; try rcases h2 with ⟨h2, h3⟩; omega)
    | exact hok

private theorem materializeArg_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    {depth scratch : Nat} {t : Ty} {a : Arg K t} {ins : Instr}
    (hmem : ins ∈ (materializeArg depth scratch a).1)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  cases a with
  | var _ => simp [materializeArg] at hmem
  | imm _ =>
    simp only [materializeArg, List.mem_singleton] at hmem
    subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial

theorem emitArgsTo_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth dstBase : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → ∀ {ins}, ins ∈ emitArgsTo depth dstBase args →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | [], (), _, hmem, _ => by simp [emitArgsTo] at hmem
  | _ :: _, (a, as), _, hmem, hreq => by
    simp only [emitArgsTo, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · cases a <;> exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact emitArgsTo_wfMeta fnMeta caller depth (dstBase + 1) as hmem hreq

theorem emitJumpMoves_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts)
    (htgt : tgtInRange caller (UInt32.ofNat tgtPc) = true) :
    ∀ {ins}, ins ∈ emitJumpMoves depth dstBase tgtPc args →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true := by
  intro ins hmem hreq
  dsimp only [emitJumpMoves] at hmem
  split at hmem
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨⟨_, src⟩, _, rfl⟩ | rfl
    · cases src <;> exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq htgt
  · simp only [List.mem_append, List.mem_mapIdx, List.mem_singleton] at hmem
    rcases hmem with (⟨k, _, _, rfl⟩ | ⟨_, _, ⟨_, _⟩, _, rfl⟩) | rfl
    · cases hs : (collectJumpMoves depth dstBase args)[k].snd <;>
        rw [hs] at hreq <;>
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq htgt

/-- Predicate identifying load/store/trap instructions with trivial `instrSideOk`. -/
@[expose] def isLdStTrap : Instr → Prop
  | .ld1 _ _ _ | .ld2 _ _ _ | .ld4 _ _ _ | .ld8 _ _ _ | .ldBool _ _
  | .st1 _ _ | .st2 _ _ | .st4 _ _ | .st8 _ _ | .trap => True
  | _ => False

private theorem ldSt_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo) {ins : Instr}
    (h : isLdStTrap ins)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  apply instr_nonCall_wf_of_reqSlots fnMeta caller hreq
  cases ins <;> first | exact False.elim h | exact trivial

theorem emitLoad_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) (t : Ty) (a : Arg K i64) {ins : Instr}
    (hmem : ins ∈ emitLoad depth t a)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitLoad] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hpre | rfl
  · exact materializeArg_wfMeta fnMeta caller hpre hreq
  · apply ldSt_wfMeta fnMeta caller _ hreq
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits _ => dsimp only; split <;> trivial

theorem emitStore_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) {ins : Instr}
    (hmem : ins ∈ emitStore depth v a)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitStore] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (hv | ha) | rfl
  · exact materializeArg_wfMeta fnMeta caller hv hreq
  · exact materializeArg_wfMeta fnMeta caller ha hreq
  · apply ldSt_wfMeta fnMeta caller _ hreq
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits _ => dsimp only; split <;> trivial

theorem emitRet_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) : {rs : List Ty} → (vs : Tup (Arg K) rs) →
    ∀ {ins}, ins ∈ emitRet depth vs →
    instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat →
    instrWfMeta fnMeta caller ins = true
  | [], (), _, hmem, hreq => by
    simp only [emitRet, List.mem_singleton] at hmem; subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | [_], (.var _, ()), _, hmem, hreq => by
    simp only [emitRet, List.mem_singleton] at hmem; subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | [_], (.imm _, ()), _, hmem, hreq => by
    simp only [emitRet, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hpre | rfl
    · exact emitArgsTo_wfMeta fnMeta caller depth depth _ hpre hreq
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | _ :: _ :: _, vs, _, hmem, hreq => by
    simp only [emitRet, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hpre | rfl
    · exact emitArgsTo_wfMeta fnMeta caller depth depth vs hpre hreq
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial

private theorem emitMoveArg_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (a : Arg K t) {ins : Instr} (hmem : ins ∈ emitMoveArg depth a)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  simp only [emitMoveArg, List.mem_singleton] at hmem
  subst hmem
  cases a <;> exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial

private theorem emitUnary_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → Instr)
    (hmk : ∀ d sa,
      instrReqSlots fnMeta caller.retCount.toNat (mk d sa) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mk d sa) = true)
    {ins : Instr} (hmem : ins ∈ emitUnary depth a mk)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitUnary] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hpre | rfl
  · exact materializeArg_wfMeta fnMeta caller hpre hreq
  · exact hmk _ _ hreq

private theorem emitBinComm_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr)
    (hRR : ∀ d s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mkRR d s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRR d s1 s2) = true)
    (hRI : ∀ d s1 imm,
      instrReqSlots fnMeta caller.retCount.toNat (mkRI d s1 imm) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRI d s1 imm) = true)
    {ins : Instr} (hmem : ins ∈ emitBinComm depth a b mkRR mkRI)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  cases a <;> cases b <;>
    simp only [emitBinComm, List.mem_cons, List.not_mem_nil, or_false] at hmem
  · subst hmem; exact hRR _ _ _ hreq
  · subst hmem; exact hRI _ _ _ hreq
  · subst hmem; exact hRI _ _ _ hreq
  · rcases hmem with rfl | rfl
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact hRI _ _ _ hreq

private theorem emitBinNonComm_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr)
    (hRR : ∀ d s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mkRR d s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRR d s1 s2) = true)
    (hRI : ∀ d s1 imm,
      instrReqSlots fnMeta caller.retCount.toNat (mkRI d s1 imm) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRI d s1 imm) = true)
    {ins : Instr} (hmem : ins ∈ emitBinNonComm depth a b mkRR mkRI)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  cases a <;> cases b <;>
    simp only [emitBinNonComm, List.mem_cons, List.not_mem_nil, or_false] at hmem
  · subst hmem; exact hRR _ _ _ hreq
  · subst hmem; exact hRI _ _ _ hreq
  · rcases hmem with rfl | rfl
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact hRR _ _ _ hreq
  · rcases hmem with rfl | rfl
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact hRI _ _ _ hreq

private theorem emitShift_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth n : Nat) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt8 → Instr)
    (hRR : 0 < n → ∀ d s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mkRR d s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRR d s1 s2) = true)
    (hRI : 0 < n → ∀ d s1 amt, amt.toNat < n →
      instrReqSlots fnMeta caller.retCount.toNat (mkRI d s1 amt) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRI d s1 amt) = true)
    {ins : Instr} (hmem : ins ∈ emitShift depth n a b mkRR mkRI)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitShift] at hmem
  cases n with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | succ k =>
    have hn : 0 < k + 1 := Nat.zero_lt_succ k
    have hne : ((k + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmem
    cases a <;> cases b <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · subst hmem; exact hRR hn _ _ _ hreq
    · rename_i c
      subst hmem
      have hamt : (UInt8.ofNat (c.toNat % (k + 1))).toNat < k + 1 := by
        rw [UInt8.toNat_ofNat']
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hn)
      exact hRI hn _ _ _ hamt hreq
    · rcases hmem with rfl | rfl
      · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
      · exact hRR hn _ _ _ hreq
    · rcases hmem with rfl | rfl
      · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
      · rename_i c2
        have hamt : (UInt8.ofNat (c2.toNat % (k + 1))).toNat < k + 1 := by
          rw [UInt8.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hn)
        exact hRI hn _ _ _ hamt hreq

private theorem cmpCode_lt_10 (o : CmpOp) : (cmpCode o).toNat < 10 := by
  cases o <;> decide

private theorem emitCmp_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) (o : CmpOp) {t : Ty} (sh : UInt8) (hsh : sh.toNat < 64)
    (a b : Arg K t) {ins : Instr} (hmem : ins ∈ emitCmp depth o sh a b)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  cases a <;> cases b <;>
    simp only [emitCmp, List.mem_cons, List.not_mem_nil, or_false] at hmem
  · subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq ⟨cmpCode_lt_10 o, hsh⟩
  · subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq ⟨cmpCode_lt_10 o, hsh⟩
  · subst hmem
    exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq ⟨cmpCode_lt_10 o.swap, hsh⟩
  · rcases hmem with rfl | rfl
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq ⟨cmpCode_lt_10 o, hsh⟩

private theorem emitBinNoImm_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → Instr)
    (hRR : ∀ d s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mkRR d s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mkRR d s1 s2) = true)
    {ins : Instr} (hmem : ins ∈ emitBinNoImm depth a b mkRR)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitBinNoImm] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (ha | hb) | rfl
  · exact materializeArg_wfMeta fnMeta caller ha hreq
  · exact materializeArg_wfMeta fnMeta caller hb hreq
  · exact hRR _ _ _ hreq

private theorem emitBin2_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → Instr)
    (hmk : ∀ d0 d1 s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mk d0 d1 s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mk d0 d1 s1 s2) = true)
    {ins : Instr} (hmem : ins ∈ emitBin2 depth a b mk)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitBin2] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (ha | hb) | rfl
  · exact materializeArg_wfMeta fnMeta caller ha hreq
  · exact materializeArg_wfMeta fnMeta caller hb hreq
  · exact hmk _ _ _ _ hreq

private theorem emitTern2_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Slot → Instr)
    (hmk : ∀ d0 d1 s0 s1 s2,
      instrReqSlots fnMeta caller.retCount.toNat (mk d0 d1 s0 s1 s2) ≤ caller.numSlots.toNat →
      instrWfMeta fnMeta caller (mk d0 d1 s0 s1 s2) = true)
    {ins : Instr} (hmem : ins ∈ emitTern2 depth a0 a1 a2 mk)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  dsimp only [emitTern2] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with ((h0 | h1) | h2) | rfl
  · exact materializeArg_wfMeta fnMeta caller h0 hreq
  · exact materializeArg_wfMeta fnMeta caller h1 hreq
  · exact materializeArg_wfMeta fnMeta caller h2 hreq
  · exact hmk _ _ _ _ _ hreq

private theorem u8_sub64_lt {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) :
    (UInt8.ofNat (64 - n)).toNat < 64 := by
  rw [UInt8.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

private theorem u8_ofNat_eq {n : Nat} (hn : n ≤ 64) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem emitOp_wfMeta (fnMeta : Array (Nat × Nat)) (caller : FnInfo)
    (depth : Nat) {ts : List Ty} (op : Op K ts)
    (hsup : opCodeFiSupported op.code = true)
    {ins : Instr} (hmem : ins ∈ emitOp depth op)
    (hreq : instrReqSlots fnMeta caller.retCount.toNat ins ≤ caller.numSlots.toNat) :
    instrWfMeta fnMeta caller ins = true := by
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ => rcases args with ⟨a, ⟨⟩⟩; exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool =>
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | bits n =>
      change ins ∈ emitBinComm depth a b
        (fun d sa sb => .addM d sa sb (widthMask n))
        (fun d sa imm => .addI d sa imm (widthMask n)) at hmem
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | sub t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool =>
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | bits n =>
      change ins ∈ emitBinNonComm depth a b
        (fun d sa sb => .subM d sa sb (widthMask n))
        (fun d sa imm => .subI d sa imm (widthMask n)) at hmem
      apply emitBinNonComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | mul t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool =>
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | bits n =>
      change ins ∈ emitBinComm depth a b
        (fun d sa sb => .mulM d sa sb (widthMask n))
        (fun d sa imm => .mulI d sa imm (widthMask n)) at hmem
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | neg t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      change ins ∈ emitUnary depth a (fun d sa => .negM d sa (widthMask n)) at hmem
      apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | and t | or t | xor t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool | bits _ =>
      apply emitBinComm_wfMeta fnMeta caller depth a b _ _ _ _ hmem hreq
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
      · intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | not t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bool =>
      change ins ∈ emitUnary depth a (fun d sa => .notM d sa 1) at hmem
      apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | bits n =>
      change ins ∈ emitUnary depth a (fun d sa => .notM d sa (widthMask n)) at hmem
      apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ emitShift depth n a b
        (fun d sa sb => .shlM d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .shlI d sa amt (widthMask n)) at hmem
      apply emitShift_wfMeta fnMeta caller depth n a b _ _ _ _ hmem hreq
      · intro hn0 _ _ _ hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
      · intro _ _ _ amt hamt hr
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (by change amt.toNat < 64; omega)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | lshr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ emitShift depth n a b
        (fun d sa sb => .lshr d sa sb (UInt8.ofNat n)) .lshrI at hmem
      apply emitShift_wfMeta fnMeta caller depth n a b _ _ _ _ hmem hreq
      · intro hn0 _ _ _ hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
      · intro _ _ _ amt hamt hr
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (by change amt.toNat < 64; omega)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ emitShift depth n a b
        (fun d sa sb => .ashr d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .ashrI d sa amt (UInt8.ofNat (64 - n)) (widthMask n)) at hmem
      apply emitShift_wfMeta fnMeta caller depth n a b _ _ _ _ hmem hreq
      · intro hn0 _ _ _ hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
      · intro _ _ _ amt hamt hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change amt.toNat + (UInt8.ofNat (64 - n)).toNat < 64
        rw [UInt8.toNat_ofNat']; have := Nat.mod_le (64 - n) 256; omega
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | rotl t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ emitShift depth n a b
        (fun d sa sb => .rotl d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .rotlI d sa amt (UInt8.ofNat n) (widthMask n)) at hmem
      apply emitShift_wfMeta fnMeta caller depth n a b _ _ _ _ hmem hreq
      · intro hn0 _ _ _ hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
      · intro hn0 _ _ amt hamt hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64 ∧
          amt.toNat < (UInt8.ofNat n).toNat
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup, hamt⟩
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | rotr t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ emitShift depth n a b
        (fun d sa sb => .rotr d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .rotrI d sa amt (UInt8.ofNat n) (widthMask n)) at hmem
      apply emitShift_wfMeta fnMeta caller depth n a b _ _ _ _ hmem hreq
      · intro hn0 _ _ _ hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
      · intro hn0 _ _ amt hamt hr
        apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
        change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64 ∧
          amt.toNat < (UInt8.ofNat n).toNat
        rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup, hamt⟩
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | bswap t =>
    rcases args with ⟨a, ⟨⟩⟩
    cases t with
    | bool =>
      change ins ∈ [.trap] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      change ins ∈ (if n % 8 != 0 then [.trap] else if n == 0 then _ else _) at hmem
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
      · split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem
          exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
        · rename_i hne0
          have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
          apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
          intro _ _ hr
          exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (u8_sub64_lt hn0 hsup)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | clz n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ (if n == 0 then _ else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · rename_i hne0
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (u8_sub64_lt hn0 hsup)
  | ctz n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ (if n == 0 then _ else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · rename_i hne0
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr
      apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
      change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
      rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
  | popcnt n =>
    rcases args with ⟨a, ⟨⟩⟩
    change ins ∈ (if n == 0 then _ else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
  | cmp o t _ rfl =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases t with
    | bool => exact emitCmp_wfMeta fnMeta caller depth o 63 (by decide) a b hmem hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      have hsh : (if n == 0 then (0 : UInt8) else UInt8.ofNat (64 - n)).toNat < 64 := by
        split
        · decide
        · rename_i hne0; exact u8_sub64_lt (Nat.pos_of_ne_zero (by simpa using hne0)) hsup
      exact emitCmp_wfMeta fnMeta caller depth o _ hsh a b hmem hreq
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    cases t <;> (
      change ins ∈ emitTern depth c a b .select at hmem
      dsimp only [emitTern] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((h0 | h1) | h2) | rfl
      · exact materializeArg_wfMeta fnMeta caller h0 hreq
      · exact materializeArg_wfMeta fnMeta caller h1 hreq
      · exact materializeArg_wfMeta fnMeta caller h2 hreq
      · exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial)
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    change ins ∈ (if m ≤ n then emitUnary _ _ _ else [.trap]) at hmem
    split at hmem
    · apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    change ins ∈ (if !(m ≤ n) then [.trap] else if m == 0 then _ else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
      · rename_i hne0
        have hm0 : 0 < m := Nat.pos_of_ne_zero (by simpa using hne0)
        apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
        intro _ _ hr
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (u8_sub64_lt hm0 hsup.1)
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    change ins ∈ (if n ≤ m then emitUnary _ _ _ else [.trap]) at hmem
    split at hmem
    · apply emitUnary_wfMeta fnMeta caller depth a _ _ hmem hreq
      intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
  | ofBool n =>
    rcases args with ⟨c, ⟨⟩⟩
    change ins ∈ emitUnary depth c (fun d sa => .trunc d sa (widthMask n)) at hmem
    apply emitUnary_wfMeta fnMeta caller depth c _ _ hmem hreq
    intro _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ emitTern2 depth a b c0
      (fun d0 d1 sa sb sc => .addc d0 d1 sa sb sc (UInt8.ofNat n) (widthMask n)) at hmem
    apply emitTern2_wfMeta fnMeta caller depth a b c0 _ _ hmem hreq
    intro _ _ _ _ _ hr
    apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
    change (UInt8.ofNat n).toNat ≤ 64
    rw [u8_ofNat_eq hsup]; exact hsup
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩
    change ins ∈ emitTern2 depth a b c0
      (fun d0 d1 sa sb sc => .subb d0 d1 sa sb sc (widthMask n)) at hmem
    apply emitTern2_wfMeta fnMeta caller depth a b c0 _ _ hmem hreq
    intro _ _ _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ (if n == 0 then [_, _] else _) at hmem
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · rename_i hne0
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      apply emitBin2_wfMeta fnMeta caller depth a b _ _ hmem hreq
      intro _ _ _ _ hr
      apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
      change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64
      rw [u8_ofNat_eq hsup]; exact ⟨hn0, hsup⟩
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ (if n == 0 then [_, _] else _) at hmem
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · rename_i hne0
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      apply emitBin2_wfMeta fnMeta caller depth a b _ _ hmem hreq
      intro _ _ _ _ hr
      apply instr_nonCall_wf_of_reqSlots fnMeta caller hr
      change 1 ≤ (UInt8.ofNat n).toNat ∧ (UInt8.ofNat n).toNat ≤ 64 ∧
        (UInt8.ofNat (64 - n)).toNat = 64 - (UInt8.ofNat n).toNat
      rw [u8_ofNat_eq hsup, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact ⟨hn0, hsup, rfl⟩
  | udiv n | urem n | udiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    change ins ∈ (if n == 0 then [_] else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · apply emitBinNoImm_wfMeta fnMeta caller depth a b _ _ hmem hreq
      intro _ _ _ hr; exact instr_nonCall_wf_of_reqSlots fnMeta caller hr trivial
  | sdiv n | srem n | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    change ins ∈ (if n == 0 then [_] else _) at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · rename_i hne0
      have hn0 : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      apply emitBinNoImm_wfMeta fnMeta caller depth a b _ _ hmem hreq
      intro _ _ _ hr
      exact instr_nonCall_wf_of_reqSlots fnMeta caller hr (u8_sub64_lt hn0 hsup)
  | bitcast _ _ _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitMoveArg_wfMeta fnMeta caller depth a hmem hreq
  | prefetch _ =>
    change ins ∈ ([] : List Instr) at hmem
    cases hmem
  | ternlog _ _ | fshl _ | fshr _ | cls _ | rbit _ | blend _ _ _ | mkpair _ _ | unpair _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _
  | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _
  | urem0 _ | srem0 _ =>
    dsimp only [opCodeFiSupported] at hsup; cases hsup

theorem tgtInRange_of_bounds {caller : FnInfo} {pc : Nat}
    (h1 : caller.entry.toNat ≤ pc)
    (h2 : pc < caller.entry.toNat + caller.codeLen.toNat)
    (h3 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    tgtInRange caller (UInt32.ofNat pc) = true := by
  dsimp only [tgtInRange]
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

end LeanQbe.T.FastInterp
