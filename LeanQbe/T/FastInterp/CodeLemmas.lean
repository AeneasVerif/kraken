module

public import LeanQbe.T.FastInterp.CodeAtLemmas
import LeanQbe.T.FlatDirectLemmas

/-!
# Bytecode Well-Formedness (`compile_wf`) and Compiled Function Metadata (`CodeLemmas`)

Re-exports `CodeSliceAt`, `CodeAt`, `emit_length`, and `size_pos` from `CodeAtLemmas` and proves:
* `compileFlat_eq_compile`: zero-round-trip equivalence between `compileFlat` and `compile`.
* `compile_wf : compile M = .ok P → Prog.wf P = true`.
* Entry-point and function-table invariants for compiled modules (`compile_fn_info`,
  `lookupFn_eq_lookupFnIdx`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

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
  | _, .roAddr _ _, h => by dsimp only [checkTFlatErr] at h; cases h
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
  | _, .call f bs _ k _, h => by
    dsimp only [checkTFlatErr] at h
    dsimp only [tflatFiSupported]
    split at h
    · rename_i hok
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .callTable tbl (as := as) bs _ _ k, h => by
    dsimp only [checkTFlatErr] at h
    split at h
    · cases h
    · rename_i hlen
      have hlen' : as.length < 65536 ∧ bs.length < 65536 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hlen
      cases hf : tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some _ => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        have hall : tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) = true := by
          rw [List.all_eq_true]
          intro f hmem
          have hnot := List.find?_eq_none.mp hf f hmem
          cases hsig : sigs.any (SigEntry.beq (f, as, bs)) with
          | true => rfl
          | false => exact absurd (by simp [hsig]) hnot
        simp only [tflatFiSupported, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hlen'.1, hlen'.2⟩, hall⟩, tflatFiSupported_of_checkTFlatErr sigs fnName k h⟩
  | _, .stackalloc _ _ _ _ _, h => by cases h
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
  | _, base, ctx, .call f (as := as) bs args k _, hft, hlo, hhi, hlbls, hsup, ins, hmem, hreq => by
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
  | _, base, ctx, .callTable tbl (as := as) bs idx args k, hft, hlo, hhi, hlbls, hsup, ins,
      hmem, hreq => by
    dsimp only [emit] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    dsimp only [size] at hhi
    simp only [tflatFiSupported, Bool.and_eq_true] at hsup
    have hlenA : (emitArgsTo ctx.depth ctx.depth args).length = as.length :=
      emitArgsTo_length ctx.depth ctx.depth args
    have hlenI : (materializeArg ctx.depth (ctx.depth + as.length) idx).1.length =
        argImmCost idx := by
      cases idx <;> rfl
    rcases hmem with ((hpreA | hpreI) | rfl) | hk
    · exact emitArgsTo_wfMeta fnMeta caller ctx.depth ctx.depth args hpreA hreq
    · exact materializeArg_wfMeta fnMeta caller hpreI hreq
    · cases hct : lookupCallTableIdx ctx.ctTable tbl as bs with
      | none =>
        rw [hct] at hreq
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
      | some tblIdx =>
        rw [hct] at hreq
        exact instr_nonCall_wf_of_reqSlots fnMeta caller hreq trivial
    · exact emit_wfMeta sigs fnTable fnMeta caller htbl h32
        (base + (emitArgsTo ctx.depth ctx.depth args).length +
          (materializeArg ctx.depth (ctx.depth + as.length) idx).1.length + 1)
        (ctx.pushDepth bs.length) k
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
  | _, _, _, .hlt, _, _, _, _, _, ins, hmem, hreq
  | _, _, _, .stackalloc _ _ _ _ _, _, _, _, _, _, ins, hmem, hreq => by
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
    (ctTable : List CallTableKey) (idx : Nat) (fn : TFlatFn) (info : FnInfo) : Prop where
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
    { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } fn.body
  codeLenEq : info.codeLen.toNat =
    (emit info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
      fn.body).length
  reqSlotsOk : ∀ ins ∈ emit info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } fn.body,
    instrReqSlots fnMeta info.retCount.toNat ins ≤ info.numSlots.toNat

/-- Per-function compilation record produced by `compile` (on `Module` `Fn`). -/
abbrev CompiledFnSpec (P : Prog) (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey) (idx : Nat) (fn : Fn) (info : FnInfo) : Prop :=
  CompiledTFlatFnSpec P fnTable fnMeta ctTable idx (fnToTFlatFn fn) info

private theorem compileTFlatFnsLoop_spec (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey) (callTables : Array (Array UInt32)) :
    ∀ (rest : List TFlatFn) (codeAcc : Array Instr) (infoAcc : Array FnInfo)
      (nameAcc : Array String) {P : Prog},
    infoAcc.size = nameAcc.size →
    (∀ fn ∈ rest, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
    (∀ i, i < infoAcc.size →
      ∃ info, infoAcc[i]? = some info ∧ 0 < info.codeLen.toNat ∧
        info.entry.toNat + info.codeLen.toNat ≤ codeAcc.size ∧
        info.arity.toNat ≤ info.numSlots.toNat) →
    compileTFlatFnsLoop fnTable fnMeta ctTable callTables rest codeAcc infoAcc nameAcc = .ok P →
    P.code.size < 2 ^ 32 ∧
    P.fns.size < 2 ^ 32 ∧
    P.callTables = callTables ∧
    P.callTables.size < 2 ^ 32 ∧
    P.fns.size = infoAcc.size + rest.length ∧
    P.fnNames.size = nameAcc.size + rest.length ∧
    codeAcc.size ≤ P.code.size ∧
    (∀ i, i < codeAcc.size → P.code[i]? = codeAcc[i]?) ∧
    (∀ i, i < infoAcc.size → P.fns[i]? = infoAcc[i]? ∧ P.fnNames[i]? = nameAcc[i]?) ∧
    (∀ j fn, j < rest.length → rest[j]? = some fn →
      ∃ info, CompiledTFlatFnSpec P fnTable fnMeta ctTable (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, P, _, _, _, hloop => by
    dsimp only [compileTFlatFnsLoop] at hloop
    split at hloop
    · cases hloop
    · rename_i h32
      simp only [Except.ok.injEq] at hloop
      subst hloop
      have h32' := bool_eq_true_of_not_eq_false h32
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h32'
      exact ⟨h32'.1.1, h32'.1.2, rfl, h32'.2, by simp, by simp, Nat.le_refl _, fun _ _ => rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun j _ hj _ => by simp at hj⟩
  | fn :: rest, codeAcc, infoAcc, nameAcc, P, hsz, hlen65, hacc, hloop => by
    dsimp only [compileTFlatFnsLoop] at hloop
    have hfn65 := hlen65 fn (List.mem_cons_self)
    cases hstep : compileTFlatStep fnTable fnMeta codeAcc.size fn ctTable with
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
      let ctx0 : Ctx :=
        { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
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
      change compileTFlatFnsLoop fnTable fnMeta ctTable callTables rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name) = .ok P at hloop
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
      have hih := compileTFlatFnsLoop_spec fnTable fnMeta ctTable callTables rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name) (by simp [hsz])
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hacc' hloop
      rcases hih with ⟨hc32, hf32, hctEq, hct32, hfLen, hnLen, hcodeLe, hcodeAt, hprev, hrest⟩
      have hcodeLeSelf : codeAcc.size ≤ P.code.size := Nat.le_trans (by omega) hcodeLe
      have hcodeEq : ∀ i, i < codeAcc.size → P.code[i]? = codeAcc[i]? := by
        intro i hi
        rw [hcodeAt i (by omega), Array.getElem?_append_left hi]
      refine ⟨hc32, hf32, hctEq, hct32,
        by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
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
    let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
    M.externs = [] ∧ (P.fnNames.toList).Nodup ∧
    (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiSupported sigs (reifyFunc fn.body) = true) ∧
    P.code.size < 2 ^ 32 ∧ P.fns.size < 2 ^ 32 ∧
    P.callTables = resolveCallTables fnTable ctKeys ∧
    P.callTables.size < 2 ^ 32 ∧
    P.fns.size = M.fns.length ∧ P.fnNames.size = M.fns.length ∧
    (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
      ∃ info, CompiledFnSpec P fnTable fnMeta ctKeys idx fn info) := by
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
    have hctKeysEq :
        collectFnsCallTables flatFns = collectFnsCallTables (M.fns.map fnToTFlatFn) := by
      rw [hFlatEq]
    have hloop := compileTFlatFnsLoop_spec
      (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      (collectFnsCallTables flatFns)
      (resolveCallTables (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables flatFns))
      flatFns #[] #[] #[] rfl
      (fun ff hm => by
        rw [hFlatEq] at hm
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
        exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩)
      (fun i hi => by simp at hi) h
    rcases hloop with ⟨hc32, hf32, hctEq, hct32, hfLen, hnLen, _, _, _, hspec⟩
    have hfLen' : P.fns.size = M.fns.length := by
      rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hnLen' : P.fnNames.size = M.fns.length := by
      rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, CompiledFnSpec P (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
          (collectFnsCallTables (M.fns.map fnToTFlatFn)) idx fn info := by
      intro idx fn hi hget
      have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
        rw [hFlatEq, List.getElem?_map, hget]; rfl
      have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
      rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
      rw [Array.size_empty, Nat.zero_add, htblEq, hmetaEq, hctKeysEq] at hs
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
    rw [htblEq, hctKeysEq] at hctEq
    exact ⟨hexEmpty, hnodupNames, hallSpec, hc32, hf32, hctEq, hct32, hfLen', hnLen', hspec'⟩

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
    compileFlat externs fns = compile ⟨fns.map TFlatFn.toFn, externs, exits, []⟩ := by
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
  rcases hm with ⟨_, hnodupNames, hallSpec, hc32, hf32, _, _, hfLen, hnLen, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let fnMeta := (M.fns.map fun fn => (fn.as.length, fn.rs.length)).toArray
  let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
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
        (emit info.entry.toNat
          { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
          (reifyFunc (M.fns[idx]).body)).length := hs.codeLenEq
    have hAt : CodeAt P info.entry.toNat
        { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
        (reifyFunc (M.fns[idx]).body) := hs.codeAt
    have hReq : ∀ ins ∈ emit info.entry.toNat
        { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
        (reifyFunc (M.fns[idx]).body),
        instrReqSlots fnMeta info.retCount.toNat ins ≤ info.numSlots.toNat := hs.reqSlotsOk
    rw [hCodeLen]
    apply wfRange_of_all _ info.entry.toNat hAt
    intro ins hins
    apply instr_wf_of_meta hmetaLink
    exact emit_wfMeta sigs fnTable fnMeta info htbl hs.codeLt32
      info.entry.toNat
      { depth := (M.fns[idx]).as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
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
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
          ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
        (reifyFunc fn.body) := by
  have hm := compile_meta_aux h
  rcases hm with ⟨_, hnodupNames, hallSpec, _, _, _, _, hfLen, hnLen, hspec⟩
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
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
          ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
        (reifyFunc fn.body)).length := hs.codeLenEq
  exact ⟨idx, info, hfnGet, hs.getInfo, hs.getName, hfind, hsup.1, hsup.2.1, hsup.2.2.1,
    hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2,
    (by rw [hCodeLen, emit_length]; rfl), hs.codeBounds, hs.codeLt32,
    hs.arityEq, hs.retCountEq, hs.arityLeSlots, hs.slotsLt65536, hs.codeAt⟩

/-- Call-table resolution and size bound after `compile M = .ok P`. -/
theorem compile_callTables_eq {M : Module} {P : Prog} (h : compile M = .ok P) :
    P.callTables = resolveCallTables
      (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (collectFnsCallTables (M.fns.map fnToTFlatFn)) ∧
      P.callTables.size < 2 ^ 32 := by
  rcases compile_meta_aux h with ⟨_, _, _, _, _, hct, hct32, _, _, _⟩
  exact ⟨hct, hct32⟩

private theorem compileTFlatFnsLoop_fnStackBytes (fnTable : List FnEntry)
    (fnMeta : Array (Nat × Nat)) (ctTable : List CallTableKey)
    (callTables : Array (Array UInt32)) :
    ∀ (fns : List TFlatFn) (cAcc : Array Instr) (iAcc : Array FnInfo)
      (nAcc : Array String) {P : Prog},
      compileTFlatFnsLoop fnTable fnMeta ctTable callTables fns cAcc iAcc nAcc = .ok P →
      P.fnStackBytes = #[]
  | [], _, _, _, _, h => by
    unfold compileTFlatFnsLoop at h; split at h; · cases h
    · cases h; rfl
  | fn :: rest, cAcc, iAcc, nAcc, _, h => by
    unfold compileTFlatFnsLoop at h
    cases hs : compileTFlatStep fnTable fnMeta cAcc.size fn ctTable with
    | error _ => rw [hs] at h; cases h
    | ok t =>
      rcases t with ⟨cArr, inf, nm⟩; rw [hs] at h
      exact compileTFlatFnsLoop_fnStackBytes fnTable fnMeta ctTable callTables rest _ _ _ h

theorem compile_fnStackBytes {M : Module} {P : Prog} (h : compile M = .ok P) :
    P.fnStackBytes = #[] := by
  dsimp only [compile] at h
  split at h; · cases h
  · split at h; · cases h
    · cases hrf : reifyCheckFns (M.fns.map Fn.sig) M.fns with
      | error _ => rw [hrf] at h; cases h
      | ok flatFns =>
        rw [hrf] at h
        exact compileTFlatFnsLoop_fnStackBytes _ _ _ _ flatFns #[] #[] #[] h

theorem callTableKey_beq_iff_eq {a b : CallTableKey} :
    CallTableKey.beq a b = true ↔ a = b := by
  rcases a with ⟨ta, asa, bsa⟩
  rcases b with ⟨tb, asb, bsb⟩
  simp only [CallTableKey.beq, Bool.and_eq_true, CallTable.beq_iff_eq, Ty.listBeq_iff_eq,
    Prod.mk.injEq, and_assoc]

mutual
/-- Every `.callTable` site in `tf` appears in `ct`. -/
@[expose] def tflatCallTablesIn (ct : List CallTableKey) {rs : List Ty} : TFlat rs → Prop
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ =>
    tflatCallTablesIn ct k
  | .callTable tbl (as := as) bs _ _ k => (tbl, as, bs) ∈ ct ∧ tflatCallTablesIn ct k
  | .jnz _ t e => tflatCallTablesIn ct t ∧ tflatCallTablesIn ct e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt | .stackalloc _ _ _ _ _ => True
  | .group bodies k => tblocksCallTablesIn ct bodies ∧ tflatCallTablesIn ct k

/-- Every `.callTable` site in `bodies` appears in `ct`. -/
@[expose] def tblocksCallTablesIn (ct : List CallTableKey) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Prop
  | _, .nil => True
  | _, .cons b bs => tflatCallTablesIn ct b ∧ tblocksCallTablesIn ct bs
end

mutual
theorem tflatCallTablesIn_mono {ct1 ct2 : List CallTableKey} (hsub : ∀ x, x ∈ ct1 → x ∈ ct2)
    {rs : List Ty} : (tf : TFlat rs) → tflatCallTablesIn ct1 tf → tflatCallTablesIn ct2 tf
  | .let_ _ k, h | .roAddr _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h =>
    tflatCallTablesIn_mono hsub k h
  | .callTable _ _ _ _ k, ⟨hm, hk⟩ => ⟨hsub _ hm, tflatCallTablesIn_mono hsub k hk⟩
  | .jnz _ t e, ⟨ht, he⟩ =>
    ⟨tflatCallTablesIn_mono hsub t ht, tflatCallTablesIn_mono hsub e he⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ | .stackalloc _ _ _ _ _, _ => trivial
  | .group bodies k, ⟨hb, hk⟩ =>
    ⟨tblocksCallTablesIn_mono hsub bodies hb, tflatCallTablesIn_mono hsub k hk⟩

theorem tblocksCallTablesIn_mono {ct1 ct2 : List CallTableKey} (hsub : ∀ x, x ∈ ct1 → x ∈ ct2)
    {rs : List Ty} : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksCallTablesIn ct1 bs → tblocksCallTablesIn ct2 bs
  | _, .nil, _ => trivial
  | _, .cons b bs, h => by
    dsimp only [tblocksCallTablesIn] at h ⊢
    exact ⟨tflatCallTablesIn_mono hsub b h.1, tblocksCallTablesIn_mono hsub bs h.2⟩
end

mutual
private theorem collectTFlatCallTables_subset {rs : List Ty} :
    (acc : List CallTableKey) → (tf : TFlat rs) →
    ∀ x, x ∈ acc → x ∈ collectTFlatCallTables acc tf
  | acc, .let_ _ k, x, hx | acc, .roAddr _ k, x, hx | acc, .load _ _ k, x, hx
  | acc, .store _ _ k, x, hx | acc, .call _ _ _ k _, x, hx =>
    collectTFlatCallTables_subset acc k x hx
  | acc, .callTable tbl (as := as) bs _ _ k, x, hx => by
    dsimp only [collectTFlatCallTables]
    apply collectTFlatCallTables_subset _ k x
    split
    · exact hx
    · exact List.mem_append_left _ hx
  | acc, .jnz _ t e, x, hx =>
    collectTFlatCallTables_subset _ e x (collectTFlatCallTables_subset acc t x hx)
  | _, .jump _ _, _, hx | _, .ret _, _, hx | _, .exit _ _, _, hx | _, .hlt, _, hx => hx
  | acc, .stackalloc _ _ _ body k, x, hx =>
    collectTFlatCallTables_subset _ k x (collectTFlatCallTables_subset acc body x hx)
  | acc, .group bodies k, x, hx =>
    collectTFlatCallTables_subset _ k x (collectTBlocksCallTables_subset acc bodies x hx)

private theorem collectTBlocksCallTables_subset {rs : List Ty} :
    (acc : List CallTableKey) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    ∀ x, x ∈ acc → x ∈ collectTBlocksCallTables acc bs
  | _, _, .nil, _, hx => hx
  | acc, _, .cons b bs, x, hx =>
    collectTBlocksCallTables_subset _ bs x (collectTFlatCallTables_subset acc b x hx)
end

mutual
private theorem collectTFlatCallTables_in {rs : List Ty} :
    (acc : List CallTableKey) → (tf : TFlat rs) →
    tflatCallTablesIn (collectTFlatCallTables acc tf) tf
  | acc, .let_ _ k | acc, .roAddr _ k | acc, .load _ _ k | acc, .store _ _ k
  | acc, .call _ _ _ k _ =>
    collectTFlatCallTables_in acc k
  | acc, .callTable tbl (as := as) bs _ _ k => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    refine ⟨?_, collectTFlatCallTables_in _ k⟩
    apply collectTFlatCallTables_subset _ k
    split
    · next hany =>
      rcases List.any_eq_true.mp hany with ⟨y, hymem, hbeq⟩
      have heq : (tbl, as, bs) = y := callTableKey_beq_iff_eq.mp hbeq
      exact heq ▸ hymem
    · exact List.mem_append_right _ List.mem_cons_self
  | acc, .jnz _ t e => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    exact ⟨tflatCallTablesIn_mono (collectTFlatCallTables_subset _ e) t
        (collectTFlatCallTables_in acc t),
      collectTFlatCallTables_in _ e⟩
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt | _, .stackalloc _ _ _ _ _ => trivial
  | acc, .group bodies k => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    exact ⟨tblocksCallTablesIn_mono (collectTFlatCallTables_subset _ k) bodies
        (collectTBlocksCallTables_in acc bodies),
      collectTFlatCallTables_in _ k⟩

private theorem collectTBlocksCallTables_in {rs : List Ty} :
    (acc : List CallTableKey) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksCallTablesIn (collectTBlocksCallTables acc bs) bs
  | _, _, .nil => trivial
  | acc, _, .cons b bs => by
    dsimp only [collectTBlocksCallTables, tblocksCallTablesIn]
    exact ⟨tflatCallTablesIn_mono (collectTBlocksCallTables_subset _ bs) b
        (collectTFlatCallTables_in acc b),
      collectTBlocksCallTables_in _ bs⟩
end

private theorem foldl_collectCallTables_subset (fns : List TFlatFn) (acc : List CallTableKey) :
    ∀ x, x ∈ acc → x ∈ fns.foldl (fun a fn => collectTFlatCallTables a fn.body) acc := by
  induction fns generalizing acc with
  | nil => intro x hx; exact hx
  | cons fn rest ih =>
    intro x hx
    exact ih _ x (collectTFlatCallTables_subset acc fn.body x hx)

private theorem foldl_collectCallTables_in (fns : List TFlatFn) (acc : List CallTableKey) :
    ∀ fn ∈ fns,
      tflatCallTablesIn (fns.foldl (fun a f => collectTFlatCallTables a f.body) acc) fn.body := by
  induction fns generalizing acc with
  | nil => intro _ h; cases h
  | cons fn rest ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hrest
    · exact tflatCallTablesIn_mono (foldl_collectCallTables_subset rest _) g.body
        (collectTFlatCallTables_in acc g.body)
    · exact ih _ g hrest

/-- Every `.callTable` site in any `fn ∈ M.fns` appears in `collectFnsCallTables`. -/
theorem collectFnsCallTables_in {M : Module} {fn : Fn} (hfn : fn ∈ M.fns) :
    tflatCallTablesIn (collectFnsCallTables (M.fns.map fnToTFlatFn)) (reifyFunc fn.body) :=
  foldl_collectCallTables_in (M.fns.map fnToTFlatFn) [] (fnToTFlatFn fn)
    (List.mem_map.mpr ⟨fn, hfn, rfl⟩)

private theorem lookupCallTableIdxAux_of_mem :
    ∀ (off : Nat) (ks : List CallTableKey) (tbl : CallTable) (as bs : List Ty),
      (tbl, as, bs) ∈ ks →
      ∃ j, lookupCallTableIdxAux off ks tbl as bs = some (off + j) ∧
        j < ks.length ∧ ks[j]? = some (tbl, as, bs)
  | _, [], _, _, _, h => by cases h
  | off, k :: ks, tbl, as, bs, h => by
    dsimp only [lookupCallTableIdxAux]
    split
    · next hbeq =>
      have heq : k = (tbl, as, bs) := callTableKey_beq_iff_eq.mp hbeq
      exact ⟨0, by simp, Nat.zero_lt_succ _, by simp [heq]⟩
    · next hne =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact absurd (callTableKey_beq_iff_eq.mpr rfl) hne
      · rcases lookupCallTableIdxAux_of_mem (off + 1) ks tbl as bs hrest with ⟨j, hl, hlt, hget⟩
        exact ⟨j + 1, by rw [hl]; congr 1; omega, Nat.succ_lt_succ hlt, by simpa using hget⟩

/-- Membership in `ctTable` implies `lookupCallTableIdx` returns an in-bounds index matching `k`. -/
theorem lookupCallTableIdx_of_mem {ctTable : List CallTableKey} {tbl : CallTable}
    {as bs : List Ty} (hm : (tbl, as, bs) ∈ ctTable) :
    ∃ tblIdx, lookupCallTableIdx ctTable tbl as bs = some tblIdx ∧
      tblIdx < ctTable.length ∧ ctTable[tblIdx]? = some (tbl, as, bs) := by
  rcases lookupCallTableIdxAux_of_mem 0 ctTable tbl as bs hm with ⟨j, hl, hlt, hget⟩
  exact ⟨j, by simpa [lookupCallTableIdx] using hl, hlt, hget⟩

/-- `resolveCallTables` resolves `(tblIdx, j)` to `UInt32.ofNat fnIdx` when `tbl.targets[j]?`
is `some f` and `lookupFnIdx fnTable f as bs = some fnIdx`. -/
theorem resolveCallTables_getElem? {fnTable : List FnEntry} {ctTable : List CallTableKey}
    {tblIdx : Nat} {tbl : CallTable} {as bs : List Ty} {j : Nat} {f : Sym} {fnIdx : Nat}
    (hct : ctTable[tblIdx]? = some (tbl, as, bs))
    (htgt : tbl.targets[j]? = some f)
    (hlu : lookupFnIdx fnTable f as bs = some fnIdx) :
    ∃ arr, (resolveCallTables fnTable ctTable)[tblIdx]? = some arr ∧
      arr[j]? = some (UInt32.ofNat fnIdx) := by
  refine ⟨resolveCallTable fnTable (tbl, as, bs), ?_, ?_⟩
  · dsimp only [resolveCallTables]
    rw [List.getElem?_toArray, List.getElem?_map, hct]; rfl
  · dsimp only [resolveCallTable]
    rw [List.getElem?_toArray, List.getElem?_map, htgt]
    simp only [Option.map_some, hlu]

end LeanQbe.T.FastInterp
