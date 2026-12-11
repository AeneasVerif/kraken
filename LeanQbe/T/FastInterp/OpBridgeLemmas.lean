module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CodeAtLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.OpEmitLemmas
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.WordDescrLemmas
public import LeanQbe.T.FastInterp.WordBitLemmas
public import LeanQbe.T.FastInterp.OpSimLemmas
public import LeanQbe.T.FlatInterp

/-!
# Operator Lowering Bridge (`LeanQbe.T.FastInterp.OpBridgeLemmas`)

Proves `reachIn_emitOp`: for every supported `OpCode` (`opCodeFiSupported op.code = true`),
if `evalOp vs op = some r`, then executing `emitOp vs.length op` under `EnvRel vs s.frame`
reaches a state extending `EnvRel` with `pushTup r vs`, leaving slots `< vs.length` untouched.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Tuple & Bit-Width Helpers -/

private theorem evalArgs_one {vs : List ((t : Ty) × Val t)} {t0 : Ty}
    {a0 : Arg K t0} {v0 : Val t0}
    (hev : evalArgs vs (ts := [t0]) (a0, ()) = some (v0, ())) :
    evalArg vs a0 = some v0 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    rw [h0] at hev
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
    rw [hev.1]

private theorem evalArgs_two {vs : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {a0 : Arg K t0} {a1 : Arg K t1} {v0 : Val t0} {v1 : Val t1}
    (hev : evalArgs vs (ts := [t0, t1]) (a0, a1, ()) = some (v0, v1, ())) :
    evalArg vs a0 = some v0 ∧ evalArg vs a1 = some v1 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    cases h1 : evalArg vs a1 with
    | none => rw [h0, h1] at hev; cases hev
    | some x1 =>
      rw [h0, h1] at hev
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
      exact ⟨hev.1 ▸ rfl, hev.2.1 ▸ rfl⟩

private theorem evalArgs_three {vs : List ((t : Ty) × Val t)} {t0 t1 t2 : Ty}
    {a0 : Arg K t0} {a1 : Arg K t1} {a2 : Arg K t2}
    {v0 : Val t0} {v1 : Val t1} {v2 : Val t2}
    (hev : evalArgs vs (ts := [t0, t1, t2]) (a0, a1, a2, ()) = some (v0, v1, v2, ())) :
    evalArg vs a0 = some v0 ∧ evalArg vs a1 = some v1 ∧ evalArg vs a2 = some v2 := by
  dsimp only [evalArgs, Option.bind_eq_bind] at hev
  cases h0 : evalArg vs a0 with
  | none => rw [h0] at hev; cases hev
  | some x0 =>
    cases h1 : evalArg vs a1 with
    | none => rw [h0, h1] at hev; cases hev
    | some x1 =>
      cases h2 : evalArg vs a2 with
      | none => rw [h0, h1, h2] at hev; cases hev
      | some x2 =>
        rw [h0, h1, h2] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.1 ▸ rfl, hev.2.1 ▸ rfl, hev.2.2.1 ▸ rfl⟩

private theorem evalOp_unfold {vs : List ((t : Ty) × Val t)} {as rs : List Ty}
    (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (heval : evalOp vs ⟨c, args⟩ = some r) :
    ∃ xs : Tup Val as, evalArgs vs args = some xs ∧ c.eval? xs = some r := by
  dsimp only [evalOp, Option.bind_eq_bind] at heval
  cases ha : evalArgs vs args with
  | none => rw [ha] at heval; cases heval
  | some xs => rw [ha] at heval; exact ⟨xs, rfl, heval⟩

private theorem u8_n_toUInt64' {n : Nat} (hn : n ≤ 64) :
    (UInt8.ofNat n).toUInt64 = UInt64.ofNat n := by
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem u8_mod_toUInt64 {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (vb : BitVec n) :
    (UInt8.ofNat (vb.toNat % n)).toUInt64 = encVal (t := .bits n) vb % UInt64.ofNat n := by
  have hbm : vb.toNat % n < n := Nat.mod_lt _ hn0
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_mod, encVal_bits_toNat hn, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv0_encVal_eq_zero (x : Val (.bits 0)) : encVal (t := .bits 0) x = 0 := by
  have hx : x = 0#0 := Subsingleton.elim x 0#0
  subst hx
  decide

local macro "wf2_lt" : term =>
  `(fun _ _ h => by
    dsimp only [Instr.wf] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)

local macro "wf3_lt" : term =>
  `(fun _ _ _ h => by
    dsimp only [Instr.wf] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)

local macro "wf4_lt" : term =>
  `(fun _ _ _ _ h => by
    dsimp only [Instr.wf] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)

local macro "wf4_pair_lt" : term =>
  `(fun _ _ _ _ h => by
    dsimp only [Instr.wf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨by omega, by omega⟩)

local macro "wf5_pair_lt" : term =>
  `(fun _ _ _ _ _ h => by
    dsimp only [Instr.wf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨by omega, by omega⟩)

private theorem reachIn_emitBitwiseComm {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} {c : OpCode [t, t] [t]} (a b : Arg K t) (va vb vr : Val t)
    (mkM : Slot → Slot → Slot → Instr) (mkI : Slot → Slot → UInt64 → Instr)
    (fn : UInt64 → UInt64 → UInt64)
    (hsemM : ∀ d sa sb, (mkM d sa sb).sem = .bin fn d sa sb)
    (hsemI : ∀ d sa imm, (mkI d sa imm).sem = .binI fn d sa imm)
    (hwfM : ∀ d sa sb, (mkM d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hwfI : ∀ d sa imm, (mkI d sa imm).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hc1 : fn (encVal va) (encVal vb) = encVal vr)
    (hc2 : fn (encVal vb) (encVal va) = encVal vr)
    (hemit : emitOp vs.length ⟨c, (a, b, ())⟩ = emitBinComm vs.length a b mkM mkI)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, (a, b, ())⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, (a, b, ())⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, (a, b, ())⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, (a, b, ())⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rw [hemit] at hcode hhi ⊢
  exact reachIn_emitBinComm hwf h65 s vs a b va vb vr mkM mkI fn hsemM hsemI hwfM hwfI
    hc1 hc2 hcode hlo hhi hrel hdepth hlen ha hb

private theorem reachIn_emitBitUn {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a : Arg K (.bits n)) (va vr : Val (.bits n))
    (insNz : Slot → Slot → Instr) (fn : UInt64 → UInt64)
    (hsem : ∀ d sa, (insNz d sa).sem = .un fn d sa)
    (hwfIns : ∀ d sa, (insNz d sa).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hzero : n = 0 → encVal vr = 0)
    (hnz : 0 < n → fn (encVal va) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc
      (if n == 0 then [.movI (UInt16.ofNat vs.length) 0] else emitUnary vs.length a insNz))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (if n == 0 then [.movI (UInt16.ofNat vs.length) 0]
        else emitUnary vs.length a insNz).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (ha : evalArg vs a = some va) :
    ∃ frame',
      ReachIn P (if n == 0 then [.movI (UInt16.ofNat vs.length) 0]
          else emitUnary vs.length a insNz).length s
        { s with pc := s.pc + (if n == 0 then [.movI (UInt16.ofNat vs.length) 0]
            else emitUnary vs.length a insNz).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
    exact reachIn_emitMovI_zero hwf h65 s vs (.bits 0) vr (hzero rfl) hcode hlo hhi hrel hdepth hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
    exact reachIn_emitUnary hwf h65 s vs a va vr insNz fn hsem hwfIns (hnz hpos)
      hcode hlo hhi hrel hdepth hlen ha

/-! ## Category Helpers (`arith`, `shift`, `bit`, `cast`, `wideDiv`) -/

private theorem reachIn_emitOp_arith {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opCodeFiSupported c = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, args⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, args⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .copy _ | .declassify _ | .add _ | .sub _ | .mul _ | .neg _
      | .and _ | .or _ | .xor _ | .not _ => True
      | _ => False) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, args⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, args⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opCodeFiSupported_eq c ▸ hsup) xs r hceval
  cases c with
  | copy t | declassify t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hval : encVal vr = encVal va := by
      rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
    exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hx1 : encVal va ^^^ encVal vb = encVal vr := by
        have h0 : (enc .bool va + enc .bool vb) &&& mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      have hx2 : encVal vb ^^^ encVal va = encVal vr := by rw [UInt64.xor_comm, hx1]
      exact reachIn_emitBinComm hwf h65 s vs a b va vb vr .xor .xorI (· ^^^ ·)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx1 hx2 hcode hlo hhi hrel hdepth hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx1 : (encVal va + encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      have hx2 : (encVal vb + encVal va) &&& widthMask n = encVal vr := by
        rw [UInt64.add_comm, hx1]
      exact reachIn_emitBinComm hwf h65 s vs a b va vb vr
        (fun d sa sb => .addM d sa sb (widthMask n))
        (fun d sa imm => .addI d sa imm (widthMask n))
        (fun x y => (x + y) &&& widthMask n)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx1 hx2 hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | sub t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hx1 : encVal va ^^^ encVal vb = encVal vr := by
        have h0 : (enc .bool va - enc .bool vb) &&& mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      have hx2 : encVal vb ^^^ encVal va = encVal vr := by rw [UInt64.xor_comm, hx1]
      exact reachIn_emitBinComm hwf h65 s vs a b va vb vr .xor .xorI (· ^^^ ·)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx1 hx2 hcode hlo hhi hrel hdepth hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (encVal va - encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      exact reachIn_emitBinNonComm hwf h65 s vs a b va vb vr
        (fun d sa sb => .subM d sa sb (widthMask n))
        (fun d sa imm => .subI d sa imm (widthMask n))
        (fun x y => (x - y) &&& widthMask n)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | mul t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hx1 : encVal va &&& encVal vb = encVal vr := by
        have h0 : (enc .bool va * enc .bool vb) &&& mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      have hx2 : encVal vb &&& encVal va = encVal vr := by rw [UInt64.and_comm, hx1]
      exact reachIn_emitBinComm hwf h65 s vs a b va vb vr .and .andI (· &&& ·)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx1 hx2 hcode hlo hhi hrel hdepth hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx1 : (encVal va * encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      have hx2 : (encVal vb * encVal va) &&& widthMask n = encVal vr := by
        rw [UInt64.mul_comm, hx1]
      exact reachIn_emitBinComm hwf h65 s vs a b va vb vr
        (fun d sa sb => .mulM d sa sb (widthMask n))
        (fun d sa imm => .mulI d sa imm (widthMask n))
        (fun x y => (x * y) &&& widthMask n)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        hx1 hx2 hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | neg t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : (0 - enc .bool va) &&& mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (0 - encVal va) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .negM d sa (widthMask n)) (fun x => (0 - x) &&& widthMask n)
        (fun _ _ => rfl)
        wf2_lt
        hx hcode hlo hhi hrel hdepth hlen ha
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | and t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hx1 : encVal va &&& encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    exact reachIn_emitBitwiseComm hwf h65 s vs (c := .and t) a b va vb vr .and .andI (· &&& ·)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) wf3_lt wf3_lt
      hx1 (by rw [UInt64.and_comm, hx1])
      (by cases t <;> first | rfl | simp [Ty.wordSupported] at hsup)
      hcode hlo hhi hrel hdepth hlen ha hb
  | or t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hx1 : encVal va ||| encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    exact reachIn_emitBitwiseComm hwf h65 s vs (c := .or t) a b va vb vr .or .orI (· ||| ·)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) wf3_lt wf3_lt
      hx1 (by rw [UInt64.or_comm, hx1])
      (by cases t <;> first | rfl | simp [Ty.wordSupported] at hsup)
      hcode hlo hhi hrel hdepth hlen ha hb
  | xor t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hx1 : encVal va ^^^ encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    exact reachIn_emitBitwiseComm hwf h65 s vs (c := .xor t) a b va vb vr .xor .xorI (· ^^^ ·)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) wf3_lt wf3_lt
      hx1 (by rw [UInt64.xor_comm, hx1])
      (by cases t <;> first | rfl | simp [Ty.wordSupported] at hsup)
      hcode hlo hhi hrel hdepth hlen ha hb
  | not t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hx : (~~~encVal va) &&& 1 = encVal vr := by
        rw [show (1 : UInt64) = mask64 1 by decide, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .notM d sa 1) (fun x => (~~~x) &&& 1) (fun _ _ => rfl)
        wf2_lt
        hx hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (~~~encVal va) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc]
        exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .notM d sa (widthMask n)) (fun x => (~~~x) &&& widthMask n) (fun _ _ => rfl)
        wf2_lt
        hx hcode hlo hhi hrel hdepth hlen ha
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | _ => cases hc

private theorem reachIn_emitOp_shift {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opCodeFiSupported c = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, args⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, args⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .shl _ | .lshr _ | .ashr _ | .rotl _ | .rotr _ => True
      | _ => False) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, args⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, args⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opCodeFiSupported_eq c ▸ hsup) xs r hceval
  cases c with
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : shlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hsim' : shlWord n (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitShift hwf h65 s vs hsup a b va vb vr
        (fun d sa sb => .shlM d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .shlI d sa amt (widthMask n))
        (fun x y => (x <<< (y % (UInt8.ofNat n).toUInt64)) &&& widthMask n)
        (fun amt x => (x <<< amt.toUInt64) &&& widthMask n)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
        (fun hn0 => by
          have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
          rw [u8_n_toUInt64' hsup, widthMask_eq_mask64 hsup]
          simpa [shlWord, hne0] using hsim')
        (fun hn0 => by
          have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
          rw [u8_mod_toUInt64 hn0 hsup vb, widthMask_eq_mask64 hsup]
          simpa [shlWord, hne0] using hsim')
        hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | lshr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : lshrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hsim' : lshrWord n (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitShift hwf h65 s vs hsup a b va vb vr
        (fun d sa sb => .lshr d sa sb (UInt8.ofNat n)) .lshrI
        (fun x y => x >>> (y % (UInt8.ofNat n).toUInt64)) (fun amt x => x >>> amt.toUInt64)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
        (fun hn0 => by
          have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
          rw [u8_n_toUInt64' hsup]
          simpa [lshrWord, hne0] using hsim')
        (fun hn0 => by
          have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
          rw [u8_mod_toUInt64 hn0 hsup vb]
          simpa [lshrWord, hne0] using hsim')
        hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : ashrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      exact reachIn_emitShift hwf h65 s vs hsup a b va vb vr
        (fun d sa sb => .ashr d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .ashrI d sa amt (UInt8.ofNat (64 - n)) (widthMask n))
        (evalAshr (UInt8.ofNat n) (widthMask n))
        (fun amt => evalAshrI amt (UInt8.ofNat (64 - n)) (widthMask n))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalAshr_eq_ashrWord hn0 hsup va vb]
          exact hsim.1)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, evalAshrI_eq_ashrWord hn0 hsup va vb]
          exact hsim.1)
        hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | rotl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : rotlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      exact reachIn_emitShift hwf h65 s vs hsup a b va vb vr
        (fun d sa sb => .rotl d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .rotlI d sa amt (UInt8.ofNat n) (widthMask n))
        (evalRotl (UInt8.ofNat n) (widthMask n))
        (fun amt => evalRotlI amt (UInt8.ofNat n) (widthMask n))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalRotl_eq_rotlWord hn0 hsup va vb]
          exact hsim.1)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, evalRotlI_eq_rotlWord hn0 hsup va vb]
          exact hsim.1)
        hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | rotr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : rotrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      exact reachIn_emitShift hwf h65 s vs hsup a b va vb vr
        (fun d sa sb => .rotr d sa sb (UInt8.ofNat n) (widthMask n))
        (fun d sa amt => .rotrI d sa amt (UInt8.ofNat n) (widthMask n))
        (evalRotr (UInt8.ofNat n) (widthMask n))
        (fun amt => evalRotrI amt (UInt8.ofNat n) (widthMask n))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        wf3_lt
        wf3_lt
        (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalRotr_eq_rotrWord hn0 hsup va vb]
          exact hsim.1)
        (fun hn0 => by
          rw [encVal_eq_enc, encVal_eq_enc, evalRotrI_eq_rotrWord hn0 hsup va vb]
          exact hsim.1)
        hcode hlo hhi hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | _ => cases hc

private theorem reachIn_emitOp_bit {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opCodeFiSupported c = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, args⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, args⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .bswap _ | .clz _ | .ctz _ | .popcnt _ => True
      | _ => False) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, args⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, args⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opCodeFiSupported_eq c ▸ hsup) xs r hceval
  cases c with
  | bswap t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    cases t with
    | bool =>
      simp only [Ty.wordSupported, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
      have hval : encVal vr = encVal va := by rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
      exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      simp only [Ty.wordSupported, hsup, decide_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hsim
      change CodeSliceAt P.code s.pc (if 8 * (n / 8) == 0 then _ else _) at hcode
      change s.pc + List.length (if 8 * (n / 8) == 0 then _ else _) ≤ _ at hhi
      change ∃ frame', ReachIn P (List.length (if 8 * (n / 8) == 0 then _ else _)) s
          { s with
            pc := s.pc + List.length (if 8 * (n / 8) == 0 then _ else _)
            frame := frame' } ∧ _
      by_cases hnb0 : 8 * (n / 8) = 0
      · have hdiv0 : n / 8 = 0 := by omega
        simp only [hnb0, beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
        have hvr : encVal vr = 0 := by
          rw [encVal_eq_enc, ← hsim.1]; simp [bswapWord, Ty.wordWidth, hdiv0, bswapBytes]
        exact reachIn_emitMovI_zero hwf h65 s vs (.bits n) vr hvr
          hcode hlo hhi hrel hdepth hlen
      · have hnbpos : 0 < 8 * (n / 8) := Nat.pos_of_ne_zero hnb0
        have hne0 : (8 * (n / 8) == 0) = false := beq_false_of_ne hnb0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
        have hx : bswap64 (encVal va) >>> (UInt8.ofNat (64 - 8 * (n / 8))).toUInt64 = encVal vr :=
          by
          rw [encVal_eq_enc, encVal_eq_enc, bswap64_shr_eq_bswapWord hnbpos hsup va]
          exact hsim.1
        exact reachIn_emitUnary hwf h65 s vs a va vr
          (fun d sa => .bswap d sa (UInt8.ofNat (64 - 8 * (n / 8))))
          (fun x => bswap64 x >>> (UInt8.ofNat (64 - 8 * (n / 8))).toUInt64) (fun _ _ => rfl)
          wf2_lt
          hx hcode hlo hhi hrel hdepth hlen ha
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | clz n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    exact reachIn_emitBitUn hwf h65 s vs n a va vr
      (fun d sa => .clz d sa (UInt8.ofNat (64 - n)))
      (fun x => clz64 x - (UInt8.ofNat (64 - n)).toUInt64) (fun _ _ => rfl) wf2_lt
      (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
      (fun hpos => by
        rw [encVal_eq_enc, encVal_eq_enc, clz64_sub_eq_clzAux hpos hsup va]; exact hsim.1)
      hcode hlo hhi hrel hdepth hlen ha
  | ctz n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    exact reachIn_emitBitUn hwf h65 s vs n a va vr
      (fun d sa => .ctz d sa (UInt8.ofNat n)) (evalCtz (UInt8.ofNat n)) (fun _ _ => rfl) wf2_lt
      (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
      (fun hpos => by
        rw [encVal_eq_enc, encVal_eq_enc, evalCtz_eq_ctzAux hpos hsup va]; exact hsim.1)
      hcode hlo hhi hrel hdepth hlen ha
  | popcnt n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    exact reachIn_emitBitUn hwf h65 s vs n a va vr .popcnt popcnt64 (fun _ _ => rfl) wf2_lt
      (fun hn0 => by subst hn0; exact bv0_encVal_eq_zero vr)
      (fun hpos => by
        rw [encVal_eq_enc, encVal_eq_enc, popcnt64_eq_popcntAux hpos hsup va]; exact hsim.1)
      hcode hlo hhi hrel hdepth hlen ha
  | _ => cases hc

private theorem reachIn_emitOp_cast {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opCodeFiSupported c = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, args⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, args⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .cmp _ _ _ _ | .select _ | .zext _ _ | .sext _ _
      | .trunc _ _ | .ofBool _ | .bitcast _ _ _ => True
      | _ => False) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, args⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, args⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opCodeFiSupported_eq c ▸ hsup) xs r hceval
  cases c with
  | cmp o t dst hdst =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    cases t with
    | bool =>
      have hf1 : evalCmp (cmpCode o) 63 (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bool]
        exact hsim.1
      have hf2 : evalCmp (cmpCode o.swap) 63 (encVal vb) (encVal va) = encVal vr := by
        have hsw := cmpWord_swap_eq o hsup va vb
        dsimp only [Ty.wordWidth] at hsw
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bool, hsw]
        exact hsim.1
      exact reachIn_emitCmp hwf h65 s vs o hdst 63 a b va vb vr hf1 hf2 hcode hlo hhi
        hrel hdepth hlen ha hb
    | bits n =>
      have hsw := cmpWord_swap_eq o hsup va vb
      dsimp only [Ty.wordWidth] at hsw
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hf1 : evalCmp (cmpCode o) (if n == 0 then 0 else UInt8.ofNat (64 - n))
          (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bits o hsup va vb]
        exact hsim.1
      have hf2 : evalCmp (cmpCode o.swap) (if n == 0 then 0 else UInt8.ofNat (64 - n))
          (encVal vb) (encVal va) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bits o.swap hsup vb va,
          hsw]
        exact hsim.1
      exact reachIn_emitCmp hwf h65 s vs o hdst _ a b va vb vr hf1 hf2 hcode hlo hhi
        hrel hdepth hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | select t =>
    rcases args with ⟨cond, a, b, ⟨⟩⟩; rcases xs with ⟨vc, va, vb, ⟨⟩⟩
    rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_three hxs with ⟨hc0, ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hf : (if encVal vc != 0 then encVal va else encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    cases t with
    | bool | bits _ =>
      exact reachIn_emitTern hwf h65 s vs cond a b vc va vb vr .select
        (fun cv av bv => if cv != 0 then av else bv) (fun _ _ _ _ => rfl)
        wf4_lt
        hf hcode hlo hhi hrel hdepth hlen hc0 ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if m ≤ n then _ else _) at hcode
    change s.pc + List.length (if m ≤ n then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if m ≤ n then _ else _)) s
        { s with
          pc := s.pc + List.length (if m ≤ n then _ else _)
          frame := frame' } ∧ _
    by_cases hmn' : m ≤ n
    · simp only [hmn', ↓reduceIte] at hsim hcode hhi ⊢
      have hf : id (encVal va) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr .zext id (fun _ _ => rfl)
        wf2_lt
        hf hcode hlo hhi hrel hdepth hlen ha
    · simp only [hmn', ↓reduceIte] at hsim hcode hhi ⊢
      have hf : encVal va &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .trunc d sa (widthMask n)) (· &&& widthMask n) (fun _ _ => rfl)
        wf2_lt
        hf hcode hlo hhi hrel hdepth hlen ha
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if !(m ≤ n) then _ else if m == 0 then _ else _) at hcode
    change s.pc + List.length (if !(m ≤ n) then _ else if m == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if !(m ≤ n) then _ else if m == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if !(m ≤ n) then _ else if m == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hmn' : m ≤ n
    · simp only [hmn', ↓reduceIte] at hsim hcode hhi ⊢
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
        have hvr : encVal vr = 0 := by
          have h0 : sextWord 0 n (enc (.bits 0) va) = enc (.bits n) vr := hsim.1
          rw [encVal_eq_enc, ← h0]; rfl
        exact reachIn_emitMovI_zero hwf h65 s vs (.bits n) vr hvr hcode hlo hhi hrel hdepth hlen
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hne0 : (m == 0) = false := beq_false_of_ne hm0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
        have hf : evalSext (UInt8.ofNat (64 - m)) (widthMask n) (encVal va) = encVal vr := by
          rw [encVal_eq_enc, encVal_eq_enc, evalSext_eq_sextWord hpos (by omega) (by omega) va]
          exact hsim.1
        exact reachIn_emitUnary hwf h65 s vs a va vr
          (fun d sa => .sext d sa (UInt8.ofNat (64 - m)) (widthMask n))
          (evalSext (UInt8.ofNat (64 - m)) (widthMask n)) (fun _ _ => rfl)
          wf2_lt
          hf hcode hlo hhi hrel hdepth hlen ha
    · simp only [hmn', ↓reduceIte] at hsim hcode hhi ⊢
      have hf : encVal va &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .trunc d sa (widthMask n)) (· &&& widthMask n) (fun _ _ => rfl)
        wf2_lt
        hf hcode hlo hhi hrel hdepth hlen ha
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2, decide_true, Bool.and_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if n ≤ m then _ else _) at hcode
    change s.pc + List.length (if n ≤ m then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n ≤ m then _ else _)) s
        { s with
          pc := s.pc + List.length (if n ≤ m then _ else _)
          frame := frame' } ∧ _
    by_cases hnm' : n ≤ m
    · simp only [hnm', ↓reduceIte] at hsim hcode hhi ⊢
      have hf : encVal va &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr
        (fun d sa => .trunc d sa (widthMask n)) (· &&& widthMask n) (fun _ _ => rfl)
        wf2_lt
        hf hcode hlo hhi hrel hdepth hlen ha
    · simp only [hnm', ↓reduceIte] at hsim hcode hhi ⊢
      have hf : id (encVal va) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitUnary hwf h65 s vs a va vr .zext id (fun _ _ => rfl)
        wf2_lt
        hf hcode hlo hhi hrel hdepth hlen ha
  | ofBool n =>
    rcases args with ⟨c0, ⟨⟩⟩; rcases xs with ⟨vc, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hf : encVal vc &&& widthMask n = encVal vr := by
      rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    exact reachIn_emitUnary hwf h65 s vs c0 vc vr
      (fun d sa => .trunc d sa (widthMask n)) (· &&& widthMask n) (fun _ _ => rfl)
      wf2_lt
      hf hcode hlo hhi hrel hdepth hlen ha
  | bitcast t u hsz =>
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [tyFiSupported_eq, Bool.and_eq_true] at hsup
    simp only [hsup.1, hsup.2, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hval : encVal vr = encVal va := by
      rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
    exact reachIn_emitMoveArg hwf h65 s vs a va vr hval hcode hlo hhi hrel hdepth hlen ha
  | _ => cases hc

private theorem reachIn_emitOp_wideDiv {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opCodeFiSupported c = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length ⟨c, args⟩))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length ⟨c, args⟩).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .addc _ | .subb _ | .umulw _ | .smulw _ | .udiv _
      | .sdiv _ | .urem _ | .srem _ | .udiv0 _ | .sdiv0 _ => True
      | _ => False) :
    ∃ frame',
      ReachIn P (emitOp vs.length ⟨c, args⟩).length s
        { s with pc := s.pc + (emitOp vs.length ⟨c, args⟩).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opCodeFiSupported_eq c ▸ hsup) xs r hceval
  cases c with
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases xs with ⟨va, vb, vc, ⟨⟩⟩
    rcases r with ⟨r0, r1, ⟨⟩⟩
    rcases evalArgs_three hxs with ⟨ha, hb, hc0⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hf : evalAddc (UInt8.ofNat n) (widthMask n) (encVal va) (encVal vb) (encVal vc) =
        (encVal r0, encVal r1) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
        evalAddc_eq_addcWord hsup va vb vc]
      exact Prod.ext hsim.1 hsim.2.1
    exact reachIn_emitTern2 hwf h65 s vs a b c0 va vb vc r0 r1
      (fun d0 d1 s0 s1 s2 => .addc d0 d1 s0 s1 s2 (UInt8.ofNat n) (widthMask n))
      (evalAddc (UInt8.ofNat n) (widthMask n)) (fun _ _ _ _ _ => rfl)
      wf5_pair_lt
      hf hcode hlo hhi hrel hdepth hlen ha hb hc0
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases xs with ⟨va, vb, vc, ⟨⟩⟩
    rcases r with ⟨r0, r1, ⟨⟩⟩
    rcases evalArgs_three hxs with ⟨ha, hb, hc0⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hf : evalSubb (widthMask n) (encVal va) (encVal vb) (encVal vc) =
        (encVal r0, encVal r1) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
        evalSubb_eq_subbWord hsup va vb vc]
      exact Prod.ext hsim.1 hsim.2.1
    exact reachIn_emitTern2 hwf h65 s vs a b c0 va vb vc r0 r1
      (fun d0 d1 s0 s1 s2 => .subb d0 d1 s0 s1 s2 (widthMask n))
      (evalSubb (widthMask n)) (fun _ _ _ _ _ => rfl)
      wf5_pair_lt
      hf hcode hlo hhi hrel hdepth hlen ha hb hc0
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
      exact reachIn_emitMovI2_zero hwf h65 s vs (.bits 0) (.bits 0) r0 r1
        (bv0_encVal_eq_zero r0) (bv0_encVal_eq_zero r1) hcode hlo hhi hrel hdepth hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      have hf : evalUmulw (UInt8.ofNat n) (widthMask n) (encVal va) (encVal vb) =
          (encVal r0, encVal r1) := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
          evalUmulw_eq_umulw hpos hsup va vb]
        exact Prod.ext hsim.1 hsim.2.1
      exact reachIn_emitBin2 hwf h65 s vs a b va vb r0 r1
        (fun d0 d1 sa sb => .umulw d0 d1 sa sb (UInt8.ofNat n) (widthMask n))
        (evalUmulw (UInt8.ofNat n) (widthMask n)) (fun _ _ _ _ => rfl)
        wf4_pair_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨r0, r1, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
      exact reachIn_emitMovI2_zero hwf h65 s vs (.bits 0) (.bits 0) r0 r1
        (bv0_encVal_eq_zero r0) (bv0_encVal_eq_zero r1) hcode hlo hhi hrel hdepth hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      have hf : evalSmulw (UInt8.ofNat n) (UInt8.ofNat (64 - n)) (widthMask n)
          (encVal va) (encVal vb) = (encVal r0, encVal r1) := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
          evalSmulw_eq_smulw hpos hsup va vb]
        exact Prod.ext hsim.1 hsim.2.1
      exact reachIn_emitBin2 hwf h65 s vs a b va vb r0 r1
        (fun d0 d1 sa sb => .smulw d0 d1 sa sb (UInt8.ofNat n) (UInt8.ofNat (64 - n)) (widthMask n))
        (evalSmulw (UInt8.ofNat n) (UInt8.ofNat (64 - n)) (widthMask n))
        (fun _ _ _ _ => rfl)
        wf4_pair_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | udiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, decide_true, Bool.true_and] at hsim
    have hbnz : (enc (.bits n) vb != 0) = true := by
      cases h : enc (.bits n) vb != 0
      · rw [h] at hsim; cases hsim
      · rfl
    simp only [hbnz, ↓reduceIte] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      rw [← encVal_eq_enc vb, bv0_encVal_eq_zero vb] at hbnz
      cases hbnz
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hsim
      have hbf : (encVal vb == 0) = false := by
        rw [encVal_eq_enc]
        cases hq : enc (.bits n) vb == 0
        · rfl
        · exfalso; simp [bne, hq] at hbnz
      have hf : (if encVal vb == 0 then none else some (encVal va / encVal vb)) =
          some (encVal vr) := by
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, hsim.1]
      exact reachIn_emitBinNoImm_trap hwf h65 s vs a b va vb vr .udiv
        (fun x y => if y == 0 then none else some (x / y)) (fun _ _ _ => rfl)
        wf3_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | sdiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, decide_true, Bool.true_and] at hsim
    have hok : sdivWordOk n (enc (.bits n) va) (enc (.bits n) vb) = true := by
      cases h : sdivWordOk n (enc (.bits n) va) (enc (.bits n) vb)
      · rw [h] at hsim; cases hsim
      · rfl
    simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hn0 : n ≠ 0 := by
      intro hz; subst hz
      dsimp only [sdivWordOk] at hok; cases hok
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
    have hf : evalSdiv (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) =
        some (encVal vr) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSdiv_eq_sdivWord hpos hsup va vb, hok]
      simp [hsim.1]
    exact reachIn_emitBinNoImm_trap hwf h65 s vs a b va vb vr
      (fun d sa sb => .sdiv d sa sb (UInt8.ofNat (64 - n)) (widthMask n))
      (evalSdiv (UInt8.ofNat (64 - n)) (widthMask n)) (fun _ _ _ => rfl)
      wf3_lt
      hf hcode hlo hhi hrel hdepth hlen ha hb
  | urem n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, decide_true, Bool.true_and] at hsim
    have hbnz : (enc (.bits n) vb != 0) = true := by
      cases h : enc (.bits n) vb != 0
      · rw [h] at hsim; cases hsim
      · rfl
    simp only [hbnz, ↓reduceIte] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      rw [← encVal_eq_enc vb, bv0_encVal_eq_zero vb] at hbnz
      cases hbnz
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hsim
      have hbf : (encVal vb == 0) = false := by
        rw [encVal_eq_enc]
        cases hq : enc (.bits n) vb == 0
        · rfl
        · exfalso; simp [bne, hq] at hbnz
      have hf : (if encVal vb == 0 then none else some (encVal va % encVal vb)) =
          some (encVal vr) := by
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, hsim.1]
      exact reachIn_emitBinNoImm_trap hwf h65 s vs a b va vb vr .urem
        (fun x y => if y == 0 then none else some (x % y)) (fun _ _ _ => rfl)
        wf3_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | srem n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, decide_true, Bool.true_and] at hsim
    have hok : sdivWordOk n (enc (.bits n) va) (enc (.bits n) vb) = true := by
      cases h : sdivWordOk n (enc (.bits n) va) (enc (.bits n) vb)
      · rw [h] at hsim; cases hsim
      · rfl
    simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    have hn0 : n ≠ 0 := by
      intro hz; subst hz
      dsimp only [sdivWordOk] at hok; cases hok
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
    have hf : evalSrem (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) =
        some (encVal vr) := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSrem_eq_sremWord hpos hsup va vb, hok]
      simp [hsim.1]
    exact reachIn_emitBinNoImm_trap hwf h65 s vs a b va vb vr
      (fun d sa sb => .srem d sa sb (UInt8.ofNat (64 - n)) (widthMask n))
      (evalSrem (UInt8.ofNat (64 - n)) (widthMask n)) (fun _ _ _ => rfl)
      wf3_lt
      hf hcode hlo hhi hrel hdepth hlen ha hb
  | udiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
      exact reachIn_emitMovI_zero hwf h65 s vs (.bits 0) vr (bv0_encVal_eq_zero vr)
        hcode hlo hhi hrel hdepth hlen
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      have hf : (if encVal vb == 0 then 0 else encVal va / encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      exact reachIn_emitBinNoImm hwf h65 s vs a b va vb vr .udiv0
        (fun x y => if y == 0 then 0 else x / y) (fun _ _ _ => rfl)
        wf3_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    change CodeSliceAt P.code s.pc (if n == 0 then _ else _) at hcode
    change s.pc + List.length (if n == 0 then _ else _) ≤ _ at hhi
    change ∃ frame', ReachIn P (List.length (if n == 0 then _ else _)) s
        { s with
          pc := s.pc + List.length (if n == 0 then _ else _)
          frame := frame' } ∧ _
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
      exact reachIn_emitMovI_zero hwf h65 s vs (.bits 0) vr (bv0_encVal_eq_zero vr)
        hcode hlo hhi hrel hdepth hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
      have hf : evalSdiv0 (UInt8.ofNat (64 - n)) (widthMask n) (encVal va) (encVal vb) =
          encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalSdiv0_eq_sdivWord hpos hsup va vb]
        exact hsim.1
      exact reachIn_emitBinNoImm hwf h65 s vs a b va vb vr
        (fun d sa sb => .sdiv0 d sa sb (UInt8.ofNat (64 - n)) (widthMask n))
        (evalSdiv0 (UInt8.ofNat (64 - n)) (widthMask n)) (fun _ _ _ => rfl)
        wf3_lt
        hf hcode hlo hhi hrel hdepth hlen ha hb
  | _ => cases hc

/-! ## Main Operator Lowering Theorem (`reachIn_emitOp`) -/

/-- Execute `emitOp vs.length op` under `EnvRel vs s.frame` when `opCodeFiSupported op.code`
and `evalOp vs op = some r`. Preserves all outer frame slots `< vs.length`. -/
public theorem reachIn_emitOp {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {rs : List Ty} (op : Op K rs) (r : Tup Val rs)
    (hsup : opCodeFiSupported op.code = true)
    (hcode : CodeSliceAt P.code s.pc (emitOp vs.length op))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitOp vs.length op).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (heval : evalOp vs op = some r) :
    ∃ frame',
      ReachIn P (emitOp vs.length op).length s
        { s with pc := s.pc + (emitOp vs.length op).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ | declassify _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _ =>
    exact reachIn_emitOp_arith hwf h65 s vs _ args r hsup hcode hlo hhi hrel hdepth hlen heval
      trivial
  | shl _ | lshr _ | ashr _ | rotl _ | rotr _ =>
    exact reachIn_emitOp_shift hwf h65 s vs _ args r hsup hcode hlo hhi hrel hdepth hlen heval
      trivial
  | bswap _ | clz _ | ctz _ | popcnt _ =>
    exact reachIn_emitOp_bit hwf h65 s vs _ args r hsup hcode hlo hhi hrel hdepth hlen heval trivial
  | cmp _ _ _ _ | select _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | bitcast _ _ _ =>
    exact reachIn_emitOp_cast hwf h65 s vs _ args r hsup hcode hlo hhi hrel hdepth hlen heval
      trivial
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ =>
    exact reachIn_emitOp_wideDiv hwf h65 s vs _ args r hsup hcode hlo hhi hrel hdepth hlen heval
      trivial
  | prefetch _ =>
    rcases r with ⟨⟩
    exact ⟨s.frame,
      by change ReachIn P 0 s { s with pc := s.pc + 0, frame := s.frame }
         simpa using reachIn_zero P s,
      hlen, by simpa using hdepth, hrel, fun _ _ => rfl⟩
  | ternlog _ _ | fshl _ | fshr _ | cls _ | rbit _ | blend _ _ _
  | mkpair _ _ | unpair _ _ | shufd _ _ | shufb _ | alignr _ _ | blendw _ _
  | sha256rnds2 | sha256msg1 | sha256msg2
  | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
  | extractLane _ _ _ | perm128 _ _ | permd _ _
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _
  | urem0 _ | srem0 _ =>
    dsimp only [opCodeFiSupported] at hsup; cases hsup

end LeanQbe.T.FastInterp
