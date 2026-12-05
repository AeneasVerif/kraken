/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame

/-!
# Concrete Fuel-Free Proof-Carrying VM (`LeanQbe.T.FastInterp.VM`)

Pure-Lean concrete register VM with:
- Zero runtime bounds checks on instruction fetch (`P.code.uget`), linear memory (`Mem.ld1/2/4/8`
  and `Mem.st1/2/4/8`), or spill slots (`Frame.get`/`Frame.withSet`), supplied by erased
  `SafeStep P s : Prop` proofs.
- Flat `match` in `@[inline] stepSafe` (zero descriptor closures, zero `lean_apply`, zero
  `lean_box_uint64`, zero `lean_nat_` in the dispatch loop).
- Fuel-free well-founded loop `runSafe` on `{ s : State // SafeHalts P s }` with unboxed
  loop-carried arguments (`pc`, `lo`, `hi`, `mem`, `stk`, `retCount`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. VM State, Call Stack, and Step Output -/

/-- Saved caller continuation on the concrete VM call stack. -/
public structure VM.SavedFrame where
  pc : USize
  lo : R16
  hi : ByteArray
  retBase : Slot
  retCount : UInt16
  deriving Inhabited

/-- Concrete VM machine state. -/
public structure VM.State where
  pc : USize
  lo : R16
  hi : ByteArray
  mem : ByteArray
  stk : List VM.SavedFrame
  retCount : UInt16
  deriving Inhabited

/-- Transition outcome of `stepSafe` (no `.trap` constructor: trapping states are ruled out by
`SafeStep`). -/
public inductive VM.StepOut where
  | done (rs : List UInt64) (mem : ByteArray)
  | next (s : VM.State)

namespace VM

/-! ## 2. Non-Circular Single-Step Safety Predicate (`SafeStep`) -/

/-- Non-circular safety predicate for executing a single instruction `ins` from state `s`. -/
@[expose] public def InstrSafe (P : Prog) (s : State) : Instr → Prop
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv0 d a b | .sdiv0 d a b _ _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a
  | .movI d _ =>
    Frame.SlotOk s.hi d
  | .select d c a b =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .umulw d0 d1 a b _ _ | .smulw d0 d1 a b _ _ _ =>
    Frame.SlotOk s.hi d0 ∧ Frame.SlotOk s.hi d1 ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ =>
    Frame.SlotOk s.hi d0 ∧ Frame.SlotOk s.hi d1 ∧
      Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c
  | .udiv d a b | .urem d a b =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        Frame.get s.lo s.hi b hb hhi ≠ 0
  | .sdiv d a b sh m =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a) (hb : Frame.SlotOk s.hi b),
        (evalSdiv sh m (Frame.get s.lo s.hi a ha hhi) (Frame.get s.lo s.hi b hb hhi)).isSome
  | .srem d a b sh m =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a) (hb : Frame.SlotOk s.hi b),
        (evalSrem sh m (Frame.get s.lo s.hi a ha hhi) (Frame.get s.lo s.hi b hb hhi)).isSome
  | .ld1 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat < s.mem.size
  | .ld2 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size
  | .ld4 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size
  | .ld8 d a _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size
  | .ldBool d a =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        ∃ h : (Frame.get s.lo s.hi a ha hhi).toUSize.toNat < s.mem.size,
          ld1 s.mem (Frame.get s.lo s.hi a ha hhi).toUSize h ≤ 1
  | .st1 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat < s.mem.size
  | .st2 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size
  | .st4 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size
  | .st8 v a =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi a ∧
      ∀ (hhi : s.hi.size < USize.size) (ha : Frame.SlotOk s.hi a),
        (Frame.get s.lo s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size
  | .jmp _ => True
  | .jnz c _ => Frame.SlotOk s.hi c
  | .call fnIdx argBase _ =>
    fnIdx.toNat < P.fns.size ∧
      ∀ (hfn : fnIdx.toNat < P.fns.size),
        let callee := P.fns[fnIdx.toNat]
        Frame.SliceOk s.hi argBase callee.arity ∧ callee.arity.toNat ≤ callee.numSlots.toNat
  | .ret resBase =>
    Frame.SliceOk s.hi resBase s.retCount ∧
      match s.stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase s.retCount
  | .trap => False
  | .ld4x d b i disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.lo s.hi b hb hhi + (Frame.get s.lo s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size
  | .st4x v b i disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.lo s.hi b hb hhi + (Frame.get s.lo s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size
  | .ld1x d b i disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.lo s.hi b hb hhi + Frame.get s.lo s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size
  | .st1x v b i disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.lo s.hi b hb hhi + Frame.get s.lo s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size
  | .ld8d d b disp _ =>
    Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.lo s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size
  | .st8d v b disp =>
    Frame.SlotOk s.hi v ∧ Frame.SlotOk s.hi b ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b),
        (Frame.get s.lo s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _ | .incjlt a b _ =>
    Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b
  | .jeqI a _ _ | .jneI a _ _ | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    Frame.SlotOk s.hi a
  | .jvgt b i _ | .jvge b i _ =>
    Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi i ∧
      ∀ (hhi : s.hi.size < USize.size) (hb : Frame.SlotOk s.hi b) (hi : Frame.SlotOk s.hi i),
        (Frame.get s.lo s.hi b hb hhi + Frame.get s.lo s.hi i hi hhi).toUSize.toNat < s.mem.size

/-- Erased proof bundle witnessing that `s` can safely execute one step in `P`. -/
public structure SafeStep (P : Prog) (s : State) : Prop where
  hpc : s.pc.toNat < P.code.size
  hmem : s.mem.size < USize.size
  hhi : s.hi.size < USize.size
  hins : InstrSafe P s (P.code.uget s.pc hpc)

/-! ## 3. Cold Call/Ret Helpers & Flat `stepSafe` -/

public theorem u32_toUSize_toNat (x : UInt32) : x.toUSize.toNat = x.toNat :=
  UInt32.toNat_toUSize x

public theorem callee_slice_ok (callee : FnInfo)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk (Frame.initSpill callee.numSlots) 0 callee.arity := by
  have hsz : (Frame.initSpill callee.numSlots).size = (callee.numSlots.toNat - 16) * 8 :=
    Frame.initSpill_size callee.numSlots
  have hns : callee.numSlots.toNat < 65536 := callee.numSlots.toBitVec.isLt
  have h0 : (0 : UInt16).toNat = 0 := rfl
  refine ⟨by rw [h0]; omega, fun i hi h16 => ?_⟩
  rw [hsz]
  rw [h0, Nat.zero_add] at h16 ⊢
  omega

/-- Cold `call` transition helper (keeps `List` / `initSpill` allocation out of hot loop). -/
@[expose, noinline] public def execCall (P : Prog)
    (pc : USize) (lo : R16) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hfn : fnIdx.toNat < P.fns.size)
    (harg : Frame.SliceOk hi argBase (P.fns[fnIdx.toNat]).arity)
    (har : (P.fns[fnIdx.toNat]).arity.toNat ≤ (P.fns[fnIdx.toNat]).numSlots.toNat) : StepOut :=
  have hfn' : fnIdx.toUSize.toNat < P.fns.size := by rw [u32_toUSize_toNat]; exact hfn
  let callee := P.fns.uget fnIdx.toUSize hfn'
  have hcallee : callee = P.fns[fnIdx.toNat] := by
    change P.fns[fnIdx.toUSize.toNat] = P.fns[fnIdx.toNat]
    congr 1
  let hi0 := Frame.initSpill callee.numSlots
  have hdst : Frame.SliceOk hi0 0 callee.arity :=
    callee_slice_ok callee (hcallee ▸ har)
  have hsrc : Frame.SliceOk hi argBase callee.arity := hcallee ▸ harg
  let p := Frame.copySlice lo hi argBase R16.zero hi0 0 callee.arity
    hsrc hdst hhi (Frame.initSpill_lt_usize callee.numSlots)
  let saved : SavedFrame := ⟨pc + 1, lo, hi, retBase, retCount⟩
  .next ⟨callee.entry.toUSize, p.1, p.2, mem, saved :: stk, callee.retCount⟩

/-- Cold `ret` transition helper (keeps `List UInt64` boxing out of hot loop). -/
@[expose, noinline] public def execRet
    (lo : R16) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (resBase : Slot)
    (hhi : hi.size < USize.size)
    (hres : Frame.SliceOk hi resBase retCount)
    (hstk : match stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount) :
    StepOut :=
  match hstkEq : stk with
  | [] => .done (Frame.readSlice lo hi resBase retCount hres hhi) mem
  | saved :: rest =>
    have hs : saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount := by
      simpa [hstkEq] using hstk
    let p := Frame.copySlice lo hi resBase saved.lo saved.hi saved.retBase retCount
      hres hs.2 hhi hs.1
    .next ⟨saved.pc, p.1, p.2, mem, rest, saved.retCount⟩

/-- Cold instruction handler (`@[noinline]`) taking unboxed state fields so `runSafe` never
allocates a boxed `VM.State` on the hot dispatch path. -/
@[expose, noinline] public def stepCold (P : Prog)
    (pc : USize) (lo : R16) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (_hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    (ins : Instr) → InstrSafe P ⟨pc, lo, hi, mem, stk, retCount⟩ ins → StepOut
  | .ashr d a b n m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2 hhi
    Frame.withSetCold lo hi d (evalAshr n m va vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .rotl d a b n m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2 hhi
    Frame.withSetCold lo hi d (evalRotl n m va vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .rotr d a b n m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2 hhi
    Frame.withSetCold lo hi d (evalRotr n m va vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .rotlI d a amt n m, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (evalRotlI amt n m va) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .rotrI d a amt n m, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (evalRotrI amt n m va) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get lo hi a h.2.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.2.1 hhi
    let vc := Frame.get lo hi c h.2.2.2.2 hhi
    let (r0, r1) := evalAddc n m va vb vc
    Frame.withSetCold lo hi d0 r0 h.1 hhi fun lo1 hi1 hsz1 =>
      have hd1 : Frame.SlotOk hi1 d1 := fun hd => by rw [hsz1]; exact h.2.1 hd
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      Frame.withSetCold lo1 hi1 d1 r1 hd1 hhi1 fun lo2 hi2 _ =>
        .next ⟨pc + 1, lo2, hi2, mem, stk, retCount⟩
  | .subb d0 d1 a b c m, h =>
    let va := Frame.get lo hi a h.2.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.2.1 hhi
    let vc := Frame.get lo hi c h.2.2.2.2 hhi
    let (r0, r1) := evalSubb m va vb vc
    Frame.withSetCold lo hi d0 r0 h.1 hhi fun lo1 hi1 hsz1 =>
      have hd1 : Frame.SlotOk hi1 d1 := fun hd => by rw [hsz1]; exact h.2.1 hd
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      Frame.withSetCold lo1 hi1 d1 r1 hd1 hhi1 fun lo2 hi2 _ =>
        .next ⟨pc + 1, lo2, hi2, mem, stk, retCount⟩
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get lo hi a h.2.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.2 hhi
    let (r0, r1) := evalUmulw n m va vb
    Frame.withSetCold lo hi d0 r0 h.1 hhi fun lo1 hi1 hsz1 =>
      have hd1 : Frame.SlotOk hi1 d1 := fun hd => by rw [hsz1]; exact h.2.1 hd
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      Frame.withSetCold lo1 hi1 d1 r1 hd1 hhi1 fun lo2 hi2 _ =>
        .next ⟨pc + 1, lo2, hi2, mem, stk, retCount⟩
  | .smulw d0 d1 a b n sh m, h =>
    let va := Frame.get lo hi a h.2.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.2 hhi
    let (r0, r1) := evalSmulw n sh m va vb
    Frame.withSetCold lo hi d0 r0 h.1 hhi fun lo1 hi1 hsz1 =>
      have hd1 : Frame.SlotOk hi1 d1 := fun hd => by rw [hsz1]; exact h.2.1 hd
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      Frame.withSetCold lo1 hi1 d1 r1 hd1 hhi1 fun lo2 hi2 _ =>
        .next ⟨pc + 1, lo2, hi2, mem, stk, retCount⟩
  | .udiv d a b, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.1 hhi
    Frame.withSetCold lo hi d (va / vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .sdiv d a b sh m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.1 hhi
    Frame.withSetCold lo hi d (((sext64 sh va / sext64 sh vb).toUInt64) &&& m)
      h.1 hhi fun lo' hi' _ =>
        .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .urem d a b, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.1 hhi
    Frame.withSetCold lo hi d (va % vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .srem d a b sh m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2.1 hhi
    Frame.withSetCold lo hi d (((sext64 sh va % sext64 sh vb).toUInt64) &&& m)
      h.1 hhi fun lo' hi' _ =>
        .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .udiv0 d a b, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2 hhi
    Frame.withSetCold lo hi d (if vb == 0 then 0 else va / vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .sdiv0 d a b sh m, h =>
    let va := Frame.get lo hi a h.2.1 hhi
    let vb := Frame.get lo hi b h.2.2 hhi
    Frame.withSetCold lo hi d (evalSdiv0 sh m va vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .clz d a sh, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (clz64 va - sh.toUInt64) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .ctz d a n, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (evalCtz n va) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .popcnt d a, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (popcnt64 va) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | .bswap d a sh, h =>
    let va := Frame.get lo hi a h.2 hhi
    Frame.withSetCold lo hi d (bswap64 va >>> sh.toUInt64) h.1 hhi fun lo' hi' _ =>
      .next ⟨pc + 1, lo', hi', mem, stk, retCount⟩
  | _, _ => .next ⟨pc, lo, hi, mem, stk, retCount⟩

/-- Flat instruction dispatch on an already-fetched `Instr` (keeps `Instr` non-dependent for proofs
and inlines cleanly into `stepSafe` / `runSafe`, routing cold ops through `@[noinline] stepCold`).
-/
@[expose, inline] public def stepSafeAux (P : Prog) (s : State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size) :
    (ins : Instr) → InstrSafe P s ins → StepOut
  | .addM d a b m, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d ((va + vb) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .subM d a b m, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d ((va - vb) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .mulM d a b m, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d ((va * vb) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .negM d a m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d ((0 - va) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .and d a b, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d (va &&& vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .or d a b, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d (va ||| vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .xor d a b, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d (va ^^^ vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .notM d a m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d ((~~~va) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .shlM d a b n m, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSetCold s.lo s.hi d ((va <<< (vb % n.toUInt64)) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .lshr d a b n, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSetCold s.lo s.hi d (va >>> (vb % n.toUInt64)) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .addI d a imm m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSet s.lo s.hi d ((va + imm) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .subI d a imm m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSet s.lo s.hi d ((va - imm) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .mulI d a imm m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d ((va * imm) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .andI d a imm, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (va &&& imm) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .orI d a imm, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (va ||| imm) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .xorI d a imm, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (va ^^^ imm) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .shlI d a amt m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d ((va <<< amt.toUInt64) &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .lshrI d a amt, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (va >>> amt.toUInt64) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ashrI d a amt sh m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (evalAshrI amt sh m va) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .mov d a, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSet s.lo s.hi d va h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .movI d imm, h =>
    Frame.withSet s.lo s.hi d imm h hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .cmp o d a b sh, h =>
    let va := Frame.get s.lo s.hi a h.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2 hhi
    Frame.withSet s.lo s.hi d (evalCmp o sh va vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .cmpI o d a imm sh, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSet s.lo s.hi d (evalCmp o sh va imm) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .select d c a b, h =>
    let vc := Frame.get s.lo s.hi c h.2.1 hhi
    let va := Frame.get s.lo s.hi a h.2.2.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.2.2 hhi
    Frame.withSetCold s.lo s.hi d (if vc != 0 then va else vb) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .zext d a, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d va h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .sext d a sh m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (evalSext sh m va) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .trunc d a m, h =>
    let va := Frame.get s.lo s.hi a h.2 hhi
    Frame.withSetCold s.lo s.hi d (va &&& m) h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ld1 d a m, h =>
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let v := (ld1 s.mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ld2 d a m, h =>
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let v := (ld2 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    Frame.withSetCold s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ld4 d a m, h =>
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let v := (ld4 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ld8 d a m, h =>
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let v := (ld8 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .ldBool d a, h =>
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let v := ld1 s.mem addr.toUSize (h.2.2 hhi h.2.1).1
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .st1 v a, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let mem' := st1 s.mem addr.toUSize vv (h.2.2 hhi h.2.1)
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .st2 v a, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let mem' := st2 s.mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .st4 v a, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let mem' := st4 s.mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .st8 v a, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let addr := Frame.get s.lo s.hi a h.2.1 hhi
    let mem' := st8 s.mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .jmp tgt, _ =>
    .next ⟨tgt.toUSize, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jnz c tgt, h =>
    let vc := Frame.get s.lo s.hi c h hhi
    .next ⟨if vc != 0 then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .call fnIdx argBase retBase, h =>
    execCall P s.pc s.lo s.hi s.mem s.stk s.retCount fnIdx argBase retBase
      hhi h.1 (h.2 h.1).1 (h.2 h.1).2
  | .ret resBase, h =>
    execRet s.lo s.hi s.mem s.stk s.retCount resBase hhi h.1 h.2
  | .trap, h =>
    False.elim h
  | .ld4x d b i disp m, h =>
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    let v := (ld4 s.mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .st4x v b i disp, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    let mem' := st4 s.mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .ld1x d b i disp m, h =>
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let v := (ld1 s.mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .st1x v b i disp, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let mem' := st1 s.mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .ld8d d b disp m, h =>
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld8 s.mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    Frame.withSet s.lo s.hi d v h.1 hhi fun lo' hi' _ =>
      .next ⟨s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | .st8d v b disp, h =>
    let vv := Frame.get s.lo s.hi v h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2.1 hhi
    let addr := vb + disp
    let mem' := st8 s.mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem
    .next ⟨s.pc + 1, s.lo, s.hi, mem', s.stk, s.retCount⟩
  | .jeq a b tgt, h =>
    let va := Frame.get s.lo s.hi a h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2 hhi
    .next ⟨if va == vb then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jne a b tgt, h =>
    let va := Frame.get s.lo s.hi a h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2 hhi
    .next ⟨if va != vb then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jult a b tgt, h =>
    let va := Frame.get s.lo s.hi a h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2 hhi
    .next ⟨if va < vb then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .juge a b tgt, h =>
    let va := Frame.get s.lo s.hi a h.1 hhi
    let vb := Frame.get s.lo s.hi b h.2 hhi
    .next ⟨if vb ≤ va then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jeqI a imm tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if va == imm then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jneI a imm tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if va != imm then tgt.toUSize else s.pc + 1, s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jtst a imm tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if (va &&& imm) != 0 then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jntst a imm tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if (va &&& imm) == 0 then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jvgt b i tgt, h =>
    let vb := Frame.get s.lo s.hi b h.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.1 hhi
    let v := ld1 s.mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next ⟨if v - 1 < 0x7f then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jvge b i tgt, h =>
    let vb := Frame.get s.lo s.hi b h.1 hhi
    let vi := Frame.get s.lo s.hi i h.2.1 hhi
    let v := ld1 s.mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next ⟨if (v &&& 0x80) == 0 then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jsgt8 a tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if (va &&& 0xff) - 1 < 0x7f then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .jslt8 a tgt, h =>
    let va := Frame.get s.lo s.hi a h hhi
    .next ⟨if (va &&& 0x80) != 0 then tgt.toUSize else s.pc + 1,
      s.lo, s.hi, s.mem, s.stk, s.retCount⟩
  | .incjlt i lim tgt, h =>
    let vi := Frame.get s.lo s.hi i h.1 hhi + 1
    Frame.withSet s.lo s.hi i vi h.1 hhi fun lo' hi' hsz' =>
      let vlim := Frame.get lo' hi' lim (fun hs => hsz' ▸ h.2 hs) (hsz' ▸ hhi)
      .next ⟨if vi < vlim then tgt.toUSize else s.pc + 1, lo', hi', s.mem, s.stk, s.retCount⟩
  | ins, h => stepCold P s.pc s.lo s.hi s.mem s.stk s.retCount hmem hhi ins h

/-- Flat single-step VM transition (`@[inline]`, zero descriptor closures, zero `Option`,
zero `.trap`). Evaluates all source slots before writing `d0`/`d1` on 2-result ops. -/
@[expose, inline] public def stepSafe (P : Prog) (s : State) (hs : SafeStep P s) : StepOut :=
  stepSafeAux P s hs.hmem hs.hhi (P.code.uget s.pc hs.hpc) hs.hins

/-! ## 4. Constructive Halting Predicate & Fuel-Free `runSafe` -/

/-- Constructive `n`-step safe halting predicate for `stepSafe`. -/
public inductive SafeHaltsIn (P : Prog) : Nat → State → Prop where
  | zero {s : State} (hs : SafeStep P s)
      (hdone : ∃ rs mem, stepSafe P s hs = .done rs mem) :
      SafeHaltsIn P 0 s
  | succ {n : Nat} {s : State} (hs : SafeStep P s)
      (hnext : ∀ s', stepSafe P s hs = .next s' → SafeHaltsIn P n s') :
      SafeHaltsIn P (n + 1) s

/-- Total termination certificate: `s` safely executes to `.done` in finitely many steps. -/
@[expose] public def SafeHalts (P : Prog) (s : State) : Prop :=
  ∃ n, SafeHaltsIn P n s

/-- Extract the erased single-step safety proof from `SafeHalts P s`. -/
public theorem SafeHalts.safeStep {P : Prog} {s : State} (h : SafeHalts P s) : SafeStep P s := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hs _ => exact hs
  | succ hs _ => exact hs

/-- Step preservation for `SafeHalts`. -/
public theorem SafeHalts.next {P : Prog} {s s' : State} (h : SafeHalts P s)
    (hstep : stepSafe P s h.safeStep = .next s') : SafeHalts P s' := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hs hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    rw [hd] at hstep
    cases hstep
  | succ hs hnext =>
    exact ⟨_, hnext s' hstep⟩

/-- Step relation on halting states `{ s : State // SafeHalts P s }`. -/
@[expose] public def SafeRel (P : Prog) (a b : { s : State // SafeHalts P s }) : Prop :=
  stepSafe P b.1 b.2.safeStep = .next a.1

/-- Constructive well-foundedness of `SafeRel P`. -/
public theorem safeRel_wf (P : Prog) : WellFounded (SafeRel P) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn⟩ := x.2
  induction n generalizing x with
  | zero =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | zero hs hdone =>
      obtain ⟨rs, mem, hd⟩ := hdone
      change stepSafe P x.1 x.2.safeStep = .next y.1 at hy
      rw [hd] at hy
      cases hy
  | succ k ih =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | succ hs hnext =>
      change stepSafe P x.1 x.2.safeStep = .next y.1 at hy
      exact ih y (hnext y.1 hy)

public instance instSafeRelWF {P : Prog} : WellFoundedRelation { s : State // SafeHalts P s } :=
  ⟨SafeRel P, safeRel_wf P⟩

/-- Fuel-free proof-carrying VM execution loop with unboxed loop-carried state. -/
@[expose] public def runSafe (P : Prog) (pc : USize) (lo : R16) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, lo, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  match hres : stepSafe P ⟨pc, lo, hi, mem, stk, retCount⟩ h.safeStep with
  | .done rs mem' => (rs, mem')
  | .next ⟨pc', lo', hi', mem', stk', retCount'⟩ =>
    runSafe P pc' lo' hi' mem' stk' retCount' (h.next hres)
termination_by (⟨⟨pc, lo, hi, mem, stk, retCount⟩, h⟩ : { s : State // SafeHalts P s })
decreasing_by exact hres

end VM

end LeanQbe.T.FastInterp
