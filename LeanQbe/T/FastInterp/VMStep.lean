/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VMTypes

/-!
# Concrete VM Stepper & Pool-Safe Halting (`LeanQbe.T.FastInterp.VMStep`)

Hot inline word helpers, cold call/ret/op helpers, `stepSafeAux`, `stepSafe`, `runSafeSlow`,
`LoopCfg`, `PoolSafe`, `stepLoop`, and `PoolHalts` / `PoolRel` well-foundedness.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

namespace VM

/-! ## 3. Hot Inline Word Helpers, Cold Call/Ret/Op Helpers & Flat `stepSafeAux` -/

/-- Module-local `@[noinline]` unsigned 64×64→high-64 multiply helper.
Staying `@[noinline]` in `VM.lean`'s `.c` TU prevents Lean LCNF from CSEing the 32-bit halves
across `a * b` and `vmMulHi64 a b`, so `clang -O3` inlines it straight into hardware `mulq`. -/
@[expose, noinline] public def vmMulHi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

public theorem vmMulHi64_eq_mulHi64 (a b : UInt64) :
    vmMulHi64 a b = mulHi64 a b := rfl

public theorem vmMulHi64_eq_umul64_snd (a b : UInt64) :
    vmMulHi64 a b = (umul64 a b).2 := rfl

/-- Inlined 64-bit sign-extension matching `Descr.sext64` (zero external call in hot loop). -/
@[expose, inline] public def vmSext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

/-- Inlined immediate arithmetic right shift matching `Descr.evalAshrI`. -/
@[expose, inline] public def vmEvalAshrI (amt sh : UInt8) (m a : UInt64) : UInt64 :=
  (((a <<< sh.toUInt64).toInt64) >>> (sh.toUInt64 + amt.toUInt64).toInt64).toUInt64 &&& m

/-- Inlined sign extension matching `Descr.evalSext`. -/
@[expose, inline] public def vmEvalSext (sh : UInt8) (m a : UInt64) : UInt64 :=
  (vmSext64 sh a).toUInt64 &&& m

/-- Inlined branch-light comparison matching `Descr.evalCmp` without a secondary jump table. -/
@[expose, inline] public def vmEvalCmp (o : CmpCode) (sh : UInt8) (a b : UInt64) : UInt64 :=
  if o < 2 then
    (decide (a == b)).toUInt64 ^^^ o.toUInt64
  else if o < 6 then
    let k := o - 2
    let swap := k == 1 || k == 2
    let lhs := if swap then b else a
    let rhs := if swap then a else b
    (decide (lhs < rhs)).toUInt64 ^^^ (o &&& 1).toUInt64
  else if o < 10 then
    let sa := vmSext64 sh a
    let sb := vmSext64 sh b
    let k := o - 6
    let swap := k == 1 || k == 2
    let lhs := if swap then sb else sa
    let rhs := if swap then sa else sb
    (decide (lhs < rhs)).toUInt64 ^^^ (o &&& 1).toUInt64
  else 0

private theorem u64_decide_xor0 (p : Prop) [Decidable p] :
    ((decide p).toUInt64 ^^^ (0 : UInt64)) = if decide p = true then 1 else 0 := by
  by_cases hp : p <;> simp [hp] <;> decide

private theorem u64_decide_xor1_iff {p q : Prop} [Decidable p] [Decidable q] (h : ¬ p ↔ q) :
    ((decide p).toUInt64 ^^^ (1 : UInt64)) = if decide q = true then 1 else 0 := by
  by_cases hp : p
  · have hnq : ¬ q := fun hq => h.mpr hq hp
    simp [hp, hnq]; decide
  · have hq : q := h.mp hp
    simp [hp, hq]; decide

private theorem u64_not_lt_iff_le (x y : UInt64) : ¬ (x < y) ↔ y ≤ x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega

private theorem i64_not_lt_iff_le (x y : Int64) : ¬ (x < y) ↔ y ≤ x := by
  rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega

public theorem vmEvalCmp_eq (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    vmEvalCmp o sh a b = evalCmp o sh a b := by
  by_cases h0 : o = 0
  · subst h0
    simp only [vmEvalCmp, evalCmp, evalCmpBool, show (0 : UInt8) < 2 by decide, ↓reduceIte,
      show (0 : UInt8).toUInt64 = 0 from rfl]
    by_cases he : (a == b) = true <;> simp [he] <;> decide
  · by_cases h1 : o = 1
    · subst h1
      simp only [vmEvalCmp, evalCmp, evalCmpBool, show (1 : UInt8) < 2 by decide, ↓reduceIte,
        show (1 : UInt8).toUInt64 = 1 from rfl, bne]
      by_cases he : (a == b) = true <;> simp [he] <;> decide
    · by_cases h2 : o = 2
      · subst h2
        simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((2 : UInt8) < 2) by decide,
          show (2 : UInt8) < 6 by decide, ↓reduceIte,
          show ((2 : UInt8) - 2 == 1 || (2 : UInt8) - 2 == 2) = false by decide,
          Bool.false_eq_true, show ((2 : UInt8) &&& 1).toUInt64 = 0 by decide]
        exact u64_decide_xor0 (a < b)
      · by_cases h3 : o = 3
        · subst h3
          simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((3 : UInt8) < 2) by decide,
            show (3 : UInt8) < 6 by decide, ↓reduceIte,
            show ((3 : UInt8) - 2 == 1 || (3 : UInt8) - 2 == 2) = true by decide,
            show ((3 : UInt8) &&& 1).toUInt64 = 1 by decide]
          exact u64_decide_xor1_iff (u64_not_lt_iff_le b a)
        · by_cases h4 : o = 4
          · subst h4
            simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((4 : UInt8) < 2) by decide,
              show (4 : UInt8) < 6 by decide, ↓reduceIte,
              show ((4 : UInt8) - 2 == 1 || (4 : UInt8) - 2 == 2) = true by decide,
              show ((4 : UInt8) &&& 1).toUInt64 = 0 by decide]
            exact u64_decide_xor0 (b < a)
          · by_cases h5 : o = 5
            · subst h5
              simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((5 : UInt8) < 2) by decide,
                show (5 : UInt8) < 6 by decide, ↓reduceIte,
                show ((5 : UInt8) - 2 == 1 || (5 : UInt8) - 2 == 2) = false by decide,
                Bool.false_eq_true, show ((5 : UInt8) &&& 1).toUInt64 = 1 by decide]
              exact u64_decide_xor1_iff (u64_not_lt_iff_le a b)
            · by_cases h6 : o = 6
              · subst h6
                simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((6 : UInt8) < 2) by decide,
                  show ¬ ((6 : UInt8) < 6) by decide, show (6 : UInt8) < 10 by decide, ↓reduceIte,
                  show ((6 : UInt8) - 6 == 1 || (6 : UInt8) - 6 == 2) = false by decide,
                  Bool.false_eq_true, show ((6 : UInt8) &&& 1).toUInt64 = 0 by decide]
                exact u64_decide_xor0 (sext64 sh a < sext64 sh b)
              · by_cases h7 : o = 7
                · subst h7
                  simp only [vmEvalCmp, evalCmp, evalCmpBool, show ¬ ((7 : UInt8) < 2) by decide,
                    show ¬ ((7 : UInt8) < 6) by decide, show (7 : UInt8) < 10 by decide, ↓reduceIte,
                    show ((7 : UInt8) - 6 == 1 || (7 : UInt8) - 6 == 2) = true by decide,
                    show ((7 : UInt8) &&& 1).toUInt64 = 1 by decide]
                  exact u64_decide_xor1_iff (i64_not_lt_iff_le (sext64 sh b) (sext64 sh a))
                · by_cases h8 : o = 8
                  · subst h8
                    simp only [vmEvalCmp, evalCmp, evalCmpBool,
                      show ¬ ((8 : UInt8) < 2) by decide,
                      show ¬ ((8 : UInt8) < 6) by decide, show (8 : UInt8) < 10 by decide,
                      ↓reduceIte,
                      show ((8 : UInt8) - 6 == 1 || (8 : UInt8) - 6 == 2) = true by decide,
                      show ((8 : UInt8) &&& 1).toUInt64 = 0 by decide]
                    exact u64_decide_xor0 (sext64 sh b < sext64 sh a)
                  · by_cases h9 : o = 9
                    · subst h9
                      simp only [vmEvalCmp, evalCmp, evalCmpBool,
                        show ¬ ((9 : UInt8) < 2) by decide,
                        show ¬ ((9 : UInt8) < 6) by decide, show (9 : UInt8) < 10 by decide,
                        ↓reduceIte,
                        show ((9 : UInt8) - 6 == 1 || (9 : UInt8) - 6 == 2) = false by decide,
                        Bool.false_eq_true, show ((9 : UInt8) &&& 1).toUInt64 = 1 by decide]
                      exact u64_decide_xor1_iff (i64_not_lt_iff_le (sext64 sh a) (sext64 sh b))
                    · have ho_ge : 10 ≤ o.toNat := by
                        have hne : ∀ k : UInt8, o ≠ k → o.toNat ≠ k.toNat := fun k hk hnat =>
                          hk (UInt8.toNat.inj hnat)
                        have c0 : o.toNat ≠ 0 := hne 0 h0
                        have c1 : o.toNat ≠ 1 := hne 1 h1
                        have c2 : o.toNat ≠ 2 := hne 2 h2
                        have c3 : o.toNat ≠ 3 := hne 3 h3
                        have c4 : o.toNat ≠ 4 := hne 4 h4
                        have c5 : o.toNat ≠ 5 := hne 5 h5
                        have c6 : o.toNat ≠ 6 := hne 6 h6
                        have c7 : o.toNat ≠ 7 := hne 7 h7
                        have c8 : o.toNat ≠ 8 := hne 8 h8
                        have c9 : o.toNat ≠ 9 := hne 9 h9
                        omega
                      have ho10 : ¬ (o < 10) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 10); omega
                      have ho6 : ¬ (o < 6) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 6); omega
                      have ho2 : ¬ (o < 2) := by
                        rw [UInt8.lt_iff_toNat_lt]; change ¬ (o.toNat < 2); omega
                      unfold vmEvalCmp evalCmp evalCmpBool
                      simp only [ho2, ho6, ho10, ↓reduceIte]
                      split <;> first | rfl | contradiction

public theorem u32_toUSize_toNat (x : UInt32) : x.toUSize.toNat = x.toNat :=
  UInt32.toNat_toUSize x

public theorem callee_slice_ok_of_size (hi0 : ByteArray) (callee : FnInfo)
    (hsz : callee.numSlots.toNat * 8 ≤ hi0.size)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk hi0 0 callee.arity := by
  have hns : callee.numSlots.toNat < 65536 := callee.numSlots.toBitVec.isLt
  have h0 : (0 : UInt16).toNat = 0 := rfl
  refine ⟨by rw [h0]; omega, fun i hi => ?_⟩
  rw [h0, Nat.zero_add]
  omega

public theorem callee_slice_ok (callee : FnInfo)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat) :
    Frame.SliceOk (Frame.initRegs callee.numSlots) 0 callee.arity :=
  callee_slice_ok_of_size (Frame.initRegs callee.numSlots) callee
    (Nat.le_of_eq (Frame.initRegs_size callee.numSlots).symm) har

public theorem allocFromPool_nil_miss (n : UInt16) :
    Frame.allocFromPool [] n = .miss (Frame.initRegs n) [] := by
  unfold Frame.allocFromPool
  split
  · next h0 =>
    have hn : n = 0 := beq_iff_eq.mp h0
    subst hn
    unfold Frame.initRegs
    rfl
  · split <;> rfl

@[expose, inline] public def nextPoolLen (poolLen : UInt16) : Frame.AllocRes → UInt16
  | .hit _ _ => if poolLen == 0 then 0 else poolLen - 1
  | .miss _ _ => poolLen

@[expose, inline] public def finishAlloc (callee : FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame)
    (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size)
    (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes)
    (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) : LoopOut :=
  let next (buf : ByteArray) (pool' : List ByteArray) (poolLen' : UInt16)
      (hbp' : Frame.BytePrefix (Frame.initRegs callee.numSlots) buf) : LoopOut :=
    have hmin : callee.numSlots.toNat * 8 ≤ buf.size := by
      rw [← Frame.initRegs_size callee.numSlots]; exact hbp'.1
    have hdst : Frame.SliceOk buf 0 callee.arity :=
      callee_slice_ok_of_size buf callee hmin har
    let hi' := Frame.copyArgsFast hi argBase buf 0 callee.arity harg hdst hhi hbp'.2.1
    let saved : SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
    .next callee.entry.toUSize hi' mem
      ⟨saved :: stk, pool', callee.retCount, poolLen'⟩
  match hres : res with
  | .hit buf pool' =>
    next buf pool' (if poolLen == 0 then 0 else poolLen - 1)
      (by simp only [Frame.AllocRes.buf] at hbp; exact hbp)
  | .miss buf pool' =>
    next buf pool' poolLen
      (by simp only [Frame.AllocRes.buf] at hbp; exact hbp)

public theorem finishAlloc_eq_of_eq (callee : FnInfo) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (r : Frame.AllocRes) (hr : r = .miss (Frame.initRegs callee.numSlots) [])
    (hbp1 : Frame.BytePrefix (Frame.initRegs callee.numSlots) r.buf) :
    finishAlloc callee pc hi mem stk argBase retBase retCount poolLen hhi harg har r hbp1 =
    let hi' := Frame.copyArgsFast hi argBase (Frame.initRegs callee.numSlots) 0 callee.arity
      harg (callee_slice_ok callee har) hhi (Frame.initRegs_lt_usize callee.numSlots)
    .next callee.entry.toUSize hi' mem
      ⟨⟨pc + 1, hi, retBase, retCount⟩ :: stk, [], callee.retCount, poolLen⟩ := by
  subst hr
  rfl

/-- Cold `call` transition helper: recycles a pooled `ByteArray` frame (`size >= numSlots * 8`)
zeroed in-place via `regsZeros.copySlice` (`RC=1` C `memcpy`), specializes fixed-arity `0..4`
arg copies, and falls back to `Frame.initRegs` on pool miss. -/
@[expose, noinline] public def execCall (fns : Array FnInfo)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size)
    (hpool : PoolOk ctl.pool)
    (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) : LoopOut :=
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  let callee := fns.uget fnIdx.toUSize hfn'
  have hcallee : callee = fns[fnIdx.toNat] := by
    change fns[fnIdx.toUSize.toNat] = fns[fnIdx.toNat]
    congr 1
  let ⟨stk, pool, retCount, poolLen⟩ := ctl
  finishAlloc callee pc hi mem stk argBase retBase retCount poolLen
    hhi (hcallee ▸ harg) (hcallee ▸ har)
    (Frame.allocFromPool pool callee.numSlots)
    (Frame.allocFromPool_spec hpool callee.numSlots).1

public theorem fns_uget_eq (fns : Array FnInfo) (fnIdx : UInt32) (_hfn : fnIdx.toNat < fns.size)
    (hfn' : fnIdx.toUSize.toNat < fns.size) :
    fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := by
  change fns[fnIdx.toUSize.toNat] = fns[fnIdx.toNat]
  congr 1

public theorem execCall_nil_toStepOut (fns : Array FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    (execCall fns pc hi mem ⟨stk, [], retCount, 0⟩ fnIdx argBase retBase
      hhi (fun _ hx => by cases hx) hfn harg har).toStepOut =
    let callee := fns[fnIdx.toNat]
    let hi0 := Frame.initRegs callee.numSlots
    let hi' := Frame.copySlice hi argBase hi0 0 callee.arity
      harg (callee_slice_ok callee har) hhi (Frame.initRegs_lt_usize callee.numSlots)
    let saved : SavedFrame := ⟨pc + 1, hi, retBase, retCount⟩
    .next ⟨callee.entry.toUSize, hi', mem, saved :: stk, callee.retCount⟩ := by
  unfold execCall
  dsimp only
  rw [finishAlloc_eq_of_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (allocFromPool_nil_miss _)]
  simp only [LoopOut.toStepOut, Frame.copyArgsFast_eq]
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu : fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := fns_uget_eq fns fnIdx hfn hfn'
  have hcongr : ∀ (c1 c2 : FnInfo) (hc : c1 = c2)
      (ha1 : Frame.SliceOk hi argBase c1.arity) (ha2 : Frame.SliceOk hi argBase c2.arity)
      (hs1 : c1.arity.toNat ≤ c1.numSlots.toNat) (hs2 : c2.arity.toNat ≤ c2.numSlots.toNat),
      StepOut.next ⟨c1.entry.toUSize,
        Frame.copySlice hi argBase (Frame.initRegs c1.numSlots) 0 c1.arity
          ha1 (callee_slice_ok c1 hs1) hhi (Frame.initRegs_lt_usize c1.numSlots),
        mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, c1.retCount⟩ =
      StepOut.next ⟨c2.entry.toUSize,
        Frame.copySlice hi argBase (Frame.initRegs c2.numSlots) 0 c2.arity
          ha2 (callee_slice_ok c2 hs2) hhi (Frame.initRegs_lt_usize c2.numSlots),
        mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, c2.retCount⟩ := by
    intro c1 c2 hc ha1 ha2 hs1 hs2; subst hc; rfl
  exact hcongr _ _ hu _ harg (fns_uget_eq fns fnIdx hfn hfn' ▸ har) har

/-- Cold `ret` transition helper: specializes fixed-arity `0..1` return copies and pushes the
dead callee frame `hi` back onto `pool` (capped at `poolLen < 64`, `0 < hi.size ≤ 2048`). -/
@[expose, noinline] public def execRet
    (hi mem : ByteArray) (ctl : CallStk) (resBase : Slot)
    (hhi : hi.size < USize.size)
    (_hpool : PoolOk ctl.pool)
    (hres : Frame.SliceOk hi resBase ctl.retCount)
    (hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount) :
    LoopOut :=
  match ctl, hres, hstk with
  | ⟨[], _, retCount, _⟩, hres', _ =>
    .done (Frame.readSlice hi resBase retCount hres' hhi) mem
  | ⟨saved :: rest, pool, retCount, poolLen⟩, hres', hstk' =>
    let hi' := Frame.copyRetFast hi resBase saved.hi saved.retBase retCount
      hres' hstk'.2 hhi hstk'.1
    let push := poolLen < 64 && 0 < hi.usize && hi.usize ≤ 2048
    let pool' := if push then hi :: pool else pool
    let poolLen' := if push then poolLen + 1 else poolLen
    .next saved.pc hi' mem ⟨rest, pool', saved.retCount, poolLen'⟩

public theorem execRet_nil_toStepOut
    (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16) (resBase : Slot)
    (hhi : hi.size < USize.size)
    (hres : Frame.SliceOk hi resBase retCount)
    (hstk : match stk with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount) :
    (execRet hi mem ⟨stk, [], retCount, 0⟩ resBase hhi
        (fun _ hx => by cases hx) hres hstk).toStepOut =
    match hstkEq : stk with
    | [] => .done (Frame.readSlice hi resBase retCount hres hhi) mem
    | saved :: rest =>
      have hs : saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount := by
        simpa [hstkEq] using hstk
      let hi' := Frame.copySlice hi resBase saved.hi saved.retBase retCount hres hs.2 hhi hs.1
      .next ⟨saved.pc, hi', mem, rest, saved.retCount⟩ := by
  cases stk with
  | nil =>
    unfold execRet LoopOut.toStepOut
    rfl
  | cons saved rest =>
    unfold execRet LoopOut.toStepOut
    dsimp only
    congr 2
    exact Frame.copyRetFast_eq ..

/-- Cold instruction handler (`@[noinline]`) taking unboxed state fields so `runSafeLoop` never
allocates a boxed `VM.State` or `LoopOut` on the hot dispatch path. -/
@[expose, noinline] public def stepCold (P : Prog)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (_hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    (ins : Instr) → InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins → LoopOut
  | .ashr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalAshr n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotl d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotl n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotr d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalRotr n m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotlI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotlI amt n m va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .rotrI d a amt n m, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalRotrI amt n m va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .udiv d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va / vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .sdiv d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va / sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .urem d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (va % vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .srem d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2.1 hhi
    let hi' := Frame.set hi d (((sext64 sh va % sext64 sh vb).toUInt64) &&& m) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .udiv0 d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (if vb == 0 then 0 else va / vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .sdiv0 d a b sh m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    let hi' := Frame.set hi d (evalSdiv0 sh m va vb) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .clz d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (clz64 va - sh.toUInt64) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .ctz d a n, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (evalCtz n va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .popcnt d a, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (popcnt64 va) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | .bswap d a sh, h =>
    let va := Frame.get hi a h.2 hhi
    let hi' := Frame.set hi d (bswap64 va >>> sh.toUInt64) h.1 hhi
    .next (pc + 1) hi' mem ctl
  | _, _ => .next pc hi mem ctl

/-- Flat instruction dispatch on an already-fetched `Instr` (keeps `Instr` non-dependent for proofs
and inlines cleanly into `stepSafe` / `runSafeLoop`, routing rare cold ops through
`@[noinline] stepCold`, keeping `addc`/`subb`/`umulw`/`smulw` hot & unboxed, sharing `set1`/`set2`
and `doSt4`/`doSt8` join points, and applying the 40-bit BasicAA store mask when
`mask40 = true`). -/
@[expose, always_inline] public def stepSafeAux (P : Prog) (fns : Array FnInfo)
    (hfns : fns = P.fns) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (mask40 : Bool) (h40 : mask40 = true → mem.size < 2 ^ 40)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) : LoopOut :=
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : LoopOut :=
    let hi' := Frame.set hi d v hd hhi
    .next (pc + 1) hi' mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    let hi2 := Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)
    .next (pc + 1) hi2 mem ctl
  let doSt2 (addr v : UInt64) (hm : addr.toUSize.toNat + 1 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st2Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st2 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  let doSt4 (addr v : UInt64) (hm : addr.toUSize.toNat + 3 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st4Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st4 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  let doSt8 (addr v : UInt64) (hm : addr.toUSize.toNat + 7 < mem.size) : LoopOut :=
    let mem' :=
      if h : mask40 = true then st8Mask40 mem addr.toUSize v hm hmem (h40 h)
      else st8 mem addr.toUSize v hm hmem
    .next (pc + 1) hi mem' ctl
  match ins, hins with
  | .addM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va + vb) &&& m) h.1
  | .subM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va - vb) &&& m) h.1
  | .mulM d a b m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va * vb) &&& m) h.1
  | .negM d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((0 - va) &&& m) h.1
  | .and d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va &&& vb) h.1
  | .or d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va ||| vb) h.1
  | .xor d a b, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va ^^^ vb) h.1
  | .notM d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((~~~va) &&& m) h.1
  | .shlM d a b n m, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d ((va <<< (vb % n.toUInt64)) &&& m) h.1
  | .lshr d a b n, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (va >>> (vb % n.toUInt64)) h.1
  | .addI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va + imm) &&& m) h.1
  | .subI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va - imm) &&& m) h.1
  | .mulI d a imm m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va * imm) &&& m) h.1
  | .andI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va &&& imm) h.1
  | .orI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va ||| imm) h.1
  | .xorI d a imm, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va ^^^ imm) h.1
  | .shlI d a amt m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d ((va <<< amt.toUInt64) &&& m) h.1
  | .lshrI d a amt, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va >>> amt.toUInt64) h.1
  | .ashrI d a amt sh m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalAshrI amt sh m va) h.1
  | .mov d a, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d va h.1
  | .movI d imm, h =>
    set1 d imm h
  | .cmp o d a b sh, h =>
    let va := Frame.get hi a h.2.1 hhi
    let vb := Frame.get hi b h.2.2 hhi
    set1 d (vmEvalCmp o sh va vb) h.1
  | .cmpI o d a imm sh, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalCmp o sh va imm) h.1
  | .select d c a b, h =>
    let vc := Frame.get hi c h.2.1 hhi
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    set1 d (if vc != 0 then va else vb) h.1
  | .zext d a, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d va h.1
  | .sext d a sh m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (vmEvalSext sh m va) h.1
  | .trunc d a m, h =>
    let va := Frame.get hi a h.2 hhi
    set1 d (va &&& m) h.1
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let s1 := va + vb
    let s2 := s1 + cin
    let r0 := if n == 64 then s2 else s2 &&& m
    let r1 : UInt64 :=
      if n == 64 then
        (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
      else
        (decide (m < s2)).toUInt64
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .subb d0 d1 a b c m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let r0 := (va - vb - cin) &&& m
    let r1 : UInt64 :=
      (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    if n == 64 then
      set2 d0 d1 (va * vb) (vmMulHi64 va vb) h.1 h.2.1
    else if n ≤ 32 then
      let lo64 := va * vb
      set2 d0 d1 (lo64 &&& m) (lo64 >>> n.toUInt64) h.1 h.2.1
    else
      let lo64 := va * vb
      let hi64 := vmMulHi64 va vb
      let nw := n.toUInt64
      set2 d0 d1 (lo64 &&& m) (((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m) h.1 h.2.1
  | .smulw d0 d1 a b n sh m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    let sa := (vmSext64 sh va).toUInt64
    let sb := (vmSext64 sh vb).toUInt64
    let lo64 := sa * sb
    let uhi64 := vmMulHi64 sa sb
    let shi64 :=
      uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
    let r0 := if n == 64 then lo64 else lo64 &&& m
    let r1 :=
      if n == 64 then shi64
      else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .ld1 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m
    set1 d v h.1
  | .ld2 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld2 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld4 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ld8 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .ldBool d a, h =>
    let addr := Frame.get hi a h.2.1 hhi
    let v := ld1 mem addr.toUSize (h.2.2 hhi h.2.1).1
    set1 d v h.1
  | .st1 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    let mem' := st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)
    .next (pc + 1) hi mem' ctl
  | .st2 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt2 addr vv (h.2.2 hhi h.2.1)
  | .st4 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt4 addr vv (h.2.2 hhi h.2.1)
  | .st8 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .jmp tgt, _ =>
    .next tgt.toUSize hi mem ctl
  | .jnz c tgt, h =>
    let vc := Frame.get hi c h hhi
    .next (if vc != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .call fnIdx argBase retBase, h =>
    execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool
      (hfns ▸ h.1) (hfns ▸ (h.2 h.1).1) (hfns ▸ (h.2 h.1).2)
  | .ret resBase, h =>
    execRet hi mem ctl resBase hhi hpool h.1 h.2
  | .trap, h =>
    False.elim h
  | .ld4x d b i disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    let v := (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m
    set1 d v h.1
  | .st4x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 2) + disp
    doSt4 addr vv (h.2.2.2 hhi h.2.1 h.2.2.1)
  | .ld1x d b i disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let v := (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m
    set1 d v h.1
  | .st1x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + vi + disp
    let mem' := st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)
    .next (pc + 1) hi mem' ctl
  | .ld8d d b disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .st8d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    doSt8 addr vv (h.2.2 hhi h.2.1)
  | .ld8x d b i disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 3) + disp
    let v := (ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m
    set1 d v h.1
  | .st8x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let vi := Frame.get hi i h.2.2.1 hhi
    let addr := vb + (vi <<< 3) + disp
    doSt8 addr vv (h.2.2.2 hhi h.2.1 h.2.2.1)
  | .ld4d d b disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m
    set1 d v h.1
  | .st4d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    doSt4 addr vv (h.2.2 hhi h.2.1)
  | .ld1d d b disp m, h =>
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    let v := (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m
    set1 d v h.1
  | .st1d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let vb := Frame.get hi b h.2.1 hhi
    let addr := vb + disp
    let mem' := st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)
    .next (pc + 1) hi mem' ctl
  | .jeq a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va == vb then tgt.toUSize else pc + 1) hi mem ctl
  | .jne a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va != vb then tgt.toUSize else pc + 1) hi mem ctl
  | .jult a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if va < vb then tgt.toUSize else pc + 1) hi mem ctl
  | .juge a b tgt, h =>
    let va := Frame.get hi a h.1 hhi
    let vb := Frame.get hi b h.2 hhi
    .next (if vb ≤ va then tgt.toUSize else pc + 1) hi mem ctl
  | .jeqI a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if va == imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jneI a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if va != imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jtst a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jntst a imm tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jvgt b i tgt, h =>
    let vb := Frame.get hi b h.1 hhi
    let vi := Frame.get hi i h.2.1 hhi
    let v := ld1 mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jvge b i tgt, h =>
    let vb := Frame.get hi b h.1 hhi
    let vi := Frame.get hi i h.2.1 hhi
    let v := ld1 mem (vb + vi).toUSize (h.2.2 hhi h.1 h.2.1)
    .next (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jsgt8 a tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jslt8 a tgt, h =>
    let va := Frame.get hi a h hhi
    .next (if (va &&& 0x80) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .incjlt i lim tgt, h =>
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then tgt.toUSize else pc + 1) hi' mem ctl
  | ins, h => stepCold P pc hi mem ctl hmem hhi ins h

/-- Flat single-step VM transition (`@[noinline]`, used in proofs and the cold `≥ 1 TiB` fallback;
the hot `runSafeLoop` inlines `stepSafeAux` directly with `mask40 := true` and unpacked
`code := P.code`, `fns := P.fns`). -/
@[expose, noinline] public def stepSafe (P : Prog) (s : State) (hs : SafeStep P s) : StepOut :=
  (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
    (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
    (P.code.uget s.pc hs.hpc) hs.hins).toStepOut

private theorem vm_st2_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    (st2 mem off v h hsz).size = mem.size := by
  unfold st2; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_st4_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (st4 mem off v h hsz).size = mem.size := by
  unfold st4; exact ByteArray.size_usetUInt32LE mem off v.toUInt32 (by omega)

private theorem vm_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem off v h hsz).size = mem.size := by
  unfold st8; exact ByteArray.size_usetUInt64LE mem off v (by omega)

private theorem stepCold_mem_size (P : Prog) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    match stepCold P pc hi mem ctl hmem hhi ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  cases ins <;> rfl

private theorem finishAlloc_mem_size (callee : FnInfo) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes) (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) :
    match finishAlloc callee pc hi mem stk argBase retBase retCount poolLen
        hhi harg har res hbp with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  unfold finishAlloc
  cases res <;> rfl

private theorem execCall_mem_size (fns : Array FnInfo) (pc : USize) (hi mem : ByteArray)
    (ctl : CallStk) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    match execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool hfn harg har with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu := fns_uget_eq fns fnIdx hfn hfn'
  exact finishAlloc_mem_size _ pc hi mem ctl.stk argBase retBase ctl.retCount ctl.poolLen
    hhi (hu ▸ harg) (hu ▸ har) _ _

private theorem execRet_mem_size (hi mem : ByteArray) (ctl : CallStk) (resBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (hres : Frame.SliceOk hi resBase ctl.retCount)
    (hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount) :
    match execRet hi mem ctl resBase hhi hpool hres hstk with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk <;> rfl

private theorem stepSafeAux_mem_size (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    match stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool false
        (fun h => Bool.noConfusion h) ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  subst hfns
  cases ins
  case call fnIdx argBase retBase =>
    dsimp only [stepSafeAux]
    exact execCall_mem_size P.fns pc hi mem ctl fnIdx argBase retBase hhi hpool
      hins.1 (hins.2 hins.1).1 (hins.2 hins.1).2
  case ret =>
    dsimp only [stepSafeAux]
    exact execRet_mem_size ..
  case trap => exact False.elim hins
  case st1 => exact Array.size_uset _
  case st2 => exact vm_st2_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4 => exact vm_st4_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st8 => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4x => exact vm_st4_size _ _ _ (hins.2.2.2 hhi hins.2.1 hins.2.2.1) hmem
  case st1x => exact Array.size_uset _
  case st8d => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st8x => exact vm_st8_size _ _ _ (hins.2.2.2 hhi hins.2.1 hins.2.2.1) hmem
  case st4d => exact vm_st4_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st1d => exact Array.size_uset _
  case umulw d0 d1 a b n m =>
    dsimp only [stepSafeAux]
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
    · by_cases h32 : n ≤ 32 <;> simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
  all_goals
    dsimp only [stepSafeAux] <;>
      first | rfl | exact stepCold_mem_size P pc hi mem ctl hmem hhi _ hins

/-- Every safe concrete VM step (`VM.stepSafe`) preserves linear memory `ByteArray.size`
(covering all hot arms, superinstructions, and `VM.stepCold`). -/
public theorem stepSafe_mem_size (P : Prog) (s : State) (hs : SafeStep P s) :
    match stepSafe P s hs with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  unfold stepSafe
  have hmem := stepSafeAux_mem_size P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
    hs.hmem hs.hhi (fun _ hx => by cases hx) (P.code.uget s.pc hs.hpc) hs.hins
  cases hres : stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
      hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      (P.code.uget s.pc hs.hpc) hs.hins with
  | done rs mem' => rw [hres] at hmem; exact hmem
  | next pc' hi' mem' ctl' => rw [hres] at hmem; exact hmem

private theorem stepSafeAux_mask40_eq (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool)
    (h40 : mem.size < 2 ^ 40)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool true (fun _ => h40) ins hins =
    stepSafeAux P fns hfns pc hi mem ctl hmem hhi hpool false
      (fun h => Bool.noConfusion h) ins hins := by
  cases ins <;> dsimp only [stepSafeAux] <;>
    simp only [↓reduceDIte, Bool.false_eq_true] <;>
    first
    | rfl
    | exact False.elim hins
    | (rw [st2Mask40_eq_st2])
    | (rw [st4Mask40_eq_st4])
    | (rw [st8Mask40_eq_st8])

/-! ## 4. Constructive Halting Predicate, Pool Equivalence & Fuel-Free `runSafeLoop` / `runSafe` -/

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

/-- Cold fallback loop for linear memories `≥ 2^40` bytes (`1 TiB`), delegating to
`@[noinline] stepSafe` so `VM.c` stays compact while `VM.runSafe` remains total for all
`< USize.size`. -/
@[expose, noinline] public def runSafeSlow (P : Prog) (pc : USize) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  match hres : stepSafe P ⟨pc, hi, mem, stk, retCount⟩ h.safeStep with
  | .done rs mem' => (rs, mem')
  | .next ⟨pc', hi', mem', stk', retCount'⟩ =>
    runSafeSlow P pc' hi' mem' stk' retCount' (h.next hres)
termination_by (⟨⟨pc, hi, mem, stk, retCount⟩, h⟩ : { s : State // SafeHalts P s })
decreasing_by exact hres

/-- Erased configuration bundle for pool-carrying `runSafeLoop` termination proofs. -/
public structure LoopCfg where
  pc : USize
  hi : ByteArray
  mem : ByteArray
  ctl : CallStk

/-- Erased single-step safety certificate for a pool-carrying loop configuration `c`. -/
public structure PoolSafe (P : Prog) (c : LoopCfg) : Prop where
  hpc : c.pc.toNat < P.code.size
  hmem : c.mem.size < USize.size
  hhi : c.hi.size < USize.size
  hpool : PoolOk c.ctl.pool
  hins : InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ (P.code.uget c.pc hpc)

@[expose, noinline] public def stepLoop (P : Prog) (c : LoopCfg) (h : PoolSafe P c) : LoopOut :=
  stepSafeAux P P.fns rfl c.pc c.hi c.mem c.ctl h.hmem h.hhi h.hpool false
    (fun hb => Bool.noConfusion hb) (P.code.uget c.pc h.hpc) h.hins

public theorem stepLoop_mem_size (P : Prog) (c : LoopCfg) (hs : PoolSafe P c) :
    match stepLoop P c hs with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size :=
  stepSafeAux_mem_size P P.fns rfl c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool
    (P.code.uget c.pc hs.hpc) hs.hins

public theorem stepLoop40_eq_stepLoop (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (c : LoopCfg) (hs : PoolSafe P c) (h40 : c.mem.size < 2 ^ 40)
    (hpc : c.pc.toNat < code.size)
    (hins : InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ (code.uget c.pc hpc)) :
    stepSafeAux P fns hfns c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool true (fun _ => h40)
      (code.uget c.pc hpc) hins =
    stepLoop P c hs := by
  subst hcode
  subst hfns
  exact stepSafeAux_mask40_eq P P.fns rfl c.pc c.hi c.mem c.ctl hs.hmem hs.hhi hs.hpool h40
    (P.code.uget c.pc hs.hpc) hs.hins

public inductive PoolHaltsIn (P : Prog) : Nat → LoopCfg → Prop where
  | zero {c : LoopCfg} (hc : PoolSafe P c)
      (hdone : ∃ rs mem, stepLoop P c hc = .done rs mem) :
      PoolHaltsIn P 0 c
  | succ {n : Nat} {c : LoopCfg} (hc : PoolSafe P c)
      (hnext : ∀ pc' hi' mem' ctl',
        stepLoop P c hc = .next pc' hi' mem' ctl' → PoolHaltsIn P n ⟨pc', hi', mem', ctl'⟩) :
      PoolHaltsIn P (n + 1) c

@[expose] public def PoolHalts (P : Prog) (c : LoopCfg) : Prop :=
  ∃ n, PoolHaltsIn P n c

public theorem PoolHalts.poolSafe {P : Prog} {c : LoopCfg} (h : PoolHalts P c) :
    PoolSafe P c := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hc _ => exact hc
  | succ hc _ => exact hc

public theorem PoolHalts.next {P : Prog} {c : LoopCfg} (h : PoolHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : CallStk}
    (hstep : stepLoop P c h.poolSafe = .next pc' hi' mem' ctl') :
    PoolHalts P ⟨pc', hi', mem', ctl'⟩ := by
  obtain ⟨n, hn⟩ := h
  cases hn with
  | zero hc hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    rw [hd] at hstep
    cases hstep
  | succ hc hnext =>
    exact ⟨_, hnext pc' hi' mem' ctl' hstep⟩

@[expose] public def PoolRel (P : Prog) (a b : { c : LoopCfg // PoolHalts P c }) : Prop :=
  stepLoop P b.1 b.2.poolSafe = .next a.1.pc a.1.hi a.1.mem a.1.ctl

public theorem poolRel_wf (P : Prog) : WellFounded (PoolRel P) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn⟩ := x.2
  induction n generalizing x with
  | zero =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | zero hc hdone =>
      obtain ⟨rs, mem, hd⟩ := hdone
      change stepLoop P x.1 x.2.poolSafe = .next y.1.pc y.1.hi y.1.mem y.1.ctl at hy
      rw [hd] at hy
      cases hy
  | succ k ih =>
    refine Acc.intro x fun y hy => ?_
    cases hn with
    | succ hc hnext =>
      change stepLoop P x.1 x.2.poolSafe = .next y.1.pc y.1.hi y.1.mem y.1.ctl at hy
      exact ih y (hnext y.1.pc y.1.hi y.1.mem y.1.ctl hy)

public instance instPoolRelWF {P : Prog} : WellFoundedRelation { c : LoopCfg // PoolHalts P c } :=
  ⟨PoolRel P, poolRel_wf P⟩


end VM

end LeanQbe.T.FastInterp
