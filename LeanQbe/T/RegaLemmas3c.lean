module

public import LeanQbe.T.RegaLemmas3a
public import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmasZero
import LeanQbe.T.RegaProofKit

/-!
# `RegaLemmas` Part 3c: Bool-Def Deferral, Shift-ALU, LEA Arith, and Flag-Cmp Reuse

Factored from `RegaLemmas3a` to keep every file well below 2,500 LOC:
`recordBoolDef_ok`, `rmwVarVar?_ok`, `shiftAluGo_ok`, `tryShiftAlu_ok`,
`tryLeaArith_ok`, `tryReuseFlagCmp_ok`, and `tryShiftAlu_clean`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  nomatch h

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem deferBoolDef_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {co : CmpOp} {n : Nat}
    {a₁ b₁ : Arg Val (.bits n)} {a b : Arg VNat (.bits n)}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hn : n ≤ 64) {co0 : CmpOp} {t : Nat}
    (hpair : (match a, b with
      | .var t, .imm c =>
        let (co0, c0) := normCmpZero1 co c
        if c0 == 0#n then some (co0, t) else none
      | .imm c, .var t =>
        let (co0, c0) := normCmpZero1 co.swap c
        if c0 == 0#n then some (co0, t) else none
      | _, _ => none) = some (co0, t))
    (h1 : ArgRel G (.bits n) a₁ a) (h2 : ArgRel G (.bits n) b₁ b) :
    let res := co.evalBits a₁.val b₁.val
    let df := match defs.find? t with
      | some (.andVarImm w x mask) =>
        if (co0 == .eq || co0 == .ne) && Nat.beq w n then
          match defs.find? x with
          | some (.zextVar m n' u) =>
            if Nat.beq n' w && Nat.blt 0 m && Nat.blt m w then
              DefFact.testBitVar (co0 == .ne) m u mask
            else .testBitVar (co0 == .ne) w x mask
          | _ => .testBitVar (co0 == .ne) w x mask
        else .cmpZeroVar co0 n t
      | some (.shiftVarImm w sk x k) =>
        if (co0 == .eq || co0 == .ne) && sk != .lsl && Nat.beq w n && isStdBitWidth w &&
            Nat.beq (k + 1) w then
          .testBitVar (co0 == .ne) w x (1#64 <<< (w - 1))
        else .cmpZeroVar co0 n t
      | some (.sextVar m n' x) =>
        if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co0 then
          .cmpZeroVar co0 m x
        else .cmpZeroVar co0 n t
      | some (.zextVar m n' x) =>
        if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co0 then
          .cmpZeroVar co0 m x
        else .cmpZeroVar co0 n t
      | _ => .cmpZeroVar co0 n t
    DefOk (⟨Ty.bool, res, nv⟩ :: G) nv df := by
  intro res df
  have hbase : ∃ vt : BitVec n, ⟨.bits n, vt, t⟩ ∈ G ∧ res = co0.evalBits vt 0#n := by
    cases a <;> cases b <;> dsimp only at hpair
    · cases hpair
    · obtain ⟨hc, heq⟩ := ite_some_eq hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      cases h1 with | var hm => cases h2 with | imm =>
      exact ⟨_, hm, by
        dsimp [res]; rw [← normCmpZero1_evalBits co _ _, beq_iff_eq.mp hc]⟩
    · obtain ⟨hc, heq⟩ := ite_some_eq hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      cases h1 with | imm => cases h2 with | var hm =>
      exact ⟨_, hm, by
        dsimp [res]
        rw [← CmpOp.swap_evalBits, ← normCmpZero1_evalBits co.swap _ _, beq_iff_eq.mp hc]⟩
    · cases hpair
  obtain ⟨vt, hmt, hres⟩ := hbase
  have hCmpT : DefOk (⟨Ty.bool, res, nv⟩ :: G) nv (.cmpZeroVar co0 n t) := by
    refine ⟨hn, fun cv hcv => ?_⟩
    cases mem_cons_top hlt hcv
    exact ⟨vt, List.mem_cons_of_mem _ hmt, hres⟩
  dsimp only [df]
  cases hdx : defs.find? t with
  | none => exact hCmpT
  | some d =>
    have hdok := hdefs t d hdx
    cases d with
    | andVarImm w x mask =>
      dsimp only
      by_cases hc : ((co0 == .eq || co0 == .ne) && Nat.beq w n) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at hc
        obtain ⟨hco, rfl⟩ := hc
        obtain ⟨hw, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        have hbaseBit : DefOk (⟨Ty.bool, res, nv⟩ :: G) nv
            (.testBitVar (co0 == .ne) w x mask) := by
          refine ⟨hw, fun cv hcv => ?_⟩
          cases mem_cons_top hlt hcv
          refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
          rw [hres]; rcases hco with rfl | rfl <;> simp
        cases hzx : defs.find? x with
        | none => exact hbaseBit
        | some dx =>
          cases dx with
          | zextVar m n' u =>
            dsimp only
            by_cases hzc : (Nat.beq n' w && Nat.blt 0 m && Nat.blt m w) = true
            · simp only [hzc, ↓reduceIte]
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hzc
              obtain ⟨⟨rfl, _⟩, hmw⟩ := hzc
              obtain ⟨_, _, _, hux⟩ := hdefs x _ hzx
              obtain ⟨vu, hmu, rfl⟩ := hux vx hmx
              refine ⟨by omega, fun cv hcv => ?_⟩
              cases mem_cons_top hlt hcv
              refine ⟨vu, List.mem_cons_of_mem _ hmu, ?_⟩
              have htr : (mask.setWidth n').truncate m = mask.setWidth m := by
                change (mask.setWidth n').setWidth m = mask.setWidth m
                exact BitVec.setWidth_setWidth_of_le mask (Nat.le_of_lt hmw)
              have hiff := zext_and_eq_zero_iff (Nat.le_of_lt hmw) vu (mask.setWidth n')
              rw [htr] at hiff
              rw [hres]; rcases hco with rfl | rfl <;> (dsimp only [CmpOp.evalBits]; simp [hiff])
            · simp only [hzc, Bool.false_eq_true, ↓reduceIte]; exact hbaseBit
          | _ => exact hbaseBit
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hCmpT
    | shiftVarImm w sk x k =>
      dsimp only
      by_cases hc : ((co0 == .eq || co0 == .ne) && sk != .lsl && Nat.beq w n &&
          isStdBitWidth w && Nat.beq (k + 1) w) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.beq_eq] at hc
        obtain ⟨⟨⟨⟨hco, hsk⟩, rfl⟩, hstd⟩, hk⟩ := hc
        obtain ⟨hw, hklt, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        refine ⟨hw, fun cv hcv => ?_⟩
        cases mem_cons_top hlt hcv
        refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
        have hiff : (sk.eval vx k = 0#w) ↔ ((vx &&& (1#64 <<< (w - 1)).setWidth w) = 0#w) := by
          have hw8 : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
            simp only [isStdBitWidth, Bool.or_eq_true, Nat.beq_eq] at hstd
            omega
          have hk' : k = w - 1 := by omega
          subst hk'
          have hmask : (1#64 <<< (w - 1)).setWidth w = 1#w <<< (w - 1) := by
            rcases hw8 with rfl | rfl | rfl | rfl <;> decide
          rw [hmask]
          have hw0 : 0 < w := by rcases hw8 with rfl | rfl | rfl | rfl <;> decide
          have h2 : (vx &&& 1#w <<< (w - 1) = 0#w) ↔ vx.getLsbD (w - 1) = false := by
            constructor
            · intro h
              have := congrArg (fun bv => bv.getLsbD (w - 1)) h
              simpa [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
                show w - 1 < w by omega] using this
            · intro h
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              by_cases heq : i = w - 1
              · subst heq; simp [BitVec.getLsbD_and, h]
              · have hlt : i < w - 1 := by omega
                simp [hi, Nat.not_le.mpr hlt]
          cases sk with
          | lsl => exact absurd rfl hsk
          | lsr =>
            simp only [AluShift.eval]
            have h1 : (vx >>> (w - 1) = 0#w) ↔ vx.getLsbD (w - 1) = false := by
              constructor
              · intro h
                have := congrArg (fun bv => bv.getLsbD 0) h
                simpa [BitVec.getLsbD_ushiftRight, hw0, Nat.sub_add_cancel hw0] using this
              · intro h
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                cases i with
                | zero => simpa [BitVec.getLsbD_ushiftRight, hw0] using h
                | succ i' =>
                  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
                  change vx.toNat.testBit (w - 1 + (i' + 1)) = false
                  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le vx.isLt
                    (Nat.pow_le_pow_right (by decide) (by omega)))
            exact h1.trans h2.symm
          | asr =>
            simp only [AluShift.eval]
            have h1 : (vx.sshiftRight (w - 1) = 0#w) ↔ vx.getLsbD (w - 1) = false := by
              constructor
              · intro h
                have h0 := congrArg (fun bv => bv.getLsbD 0) h
                rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero] at h0
                simp only [BitVec.msb_eq_getLsbD_last] at h0
                exact (by simpa [hw0] using h0 : ¬w = 0 → vx.getLsbD (w - 1) = false) (by omega)
              · intro h
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
                simp only [BitVec.msb_eq_getLsbD_last]
                by_cases hlt : w - 1 + i < w
                · have hi0 : i = 0 := by omega
                  subst hi0; simpa [Nat.add_zero] using fun _ => h
                · simp [hlt, h]
            exact h1.trans h2.symm
        rw [hres]; rcases hco with rfl | rfl <;> (dsimp only [CmpOp.evalBits]; simp [hiff])
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hCmpT
    | sextVar m n' x =>
      dsimp only
      by_cases hc : (Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co0) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        obtain ⟨⟨⟨rfl, hm0⟩, hmn⟩, hco⟩ := hc
        obtain ⟨_, _, _, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        refine ⟨by omega, fun cv hcv => ?_⟩
        cases mem_cons_top hlt hcv
        refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
        have htr : ((0#n').truncate m).signExtend n' = 0#n' := by
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_signExtend_of_le (Nat.le_of_lt hmn)]
          simp [BitVec.truncate]
        have hev := cmpOp_evalBits_signExtend hm0 hmn hco vx 0#n' htr
        have h0m : (0#n').truncate m = 0#m := BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
        rw [hres, hev, h0m]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hCmpT
    | zextVar m n' x =>
      dsimp only
      by_cases hc : (Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co0) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        obtain ⟨⟨⟨rfl, hm0⟩, hmn⟩, hco⟩ := hc
        obtain ⟨_, _, _, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        refine ⟨by omega, fun cv hcv => ?_⟩
        cases mem_cons_top hlt hcv
        refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
        have htr : ((0#n').truncate m).zeroExtend n' = 0#n' := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hev := cmpOp_evalBits_zeroExtend hmn hco vx 0#n' htr
        have h0m : (0#n').truncate m = 0#m := BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
        rw [hres, hev, h0m]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hCmpT
    | _ => exact hCmpT

private theorem recordBoolDef_tag {defs : Trie DefFact} {sig rs : List Ty}
    {code : OpCode sig rs} {args : Tup (Arg VNat) sig} {df : DefFact}
    (hd : recordBoolDef defs code args = some df) : opTagIn maskCmpFcmp (opTag code) = true := by
  revert hd; cases code <;> intro hd <;> first | rfl | exact none_ne_some hd

private theorem defToF64Arg_f64ArgToDef (a : Arg VNat f64) :
    defToF64Arg (f64ArgToDef a).1 (f64ArgToDef a).2 = a := by
  cases a <;> rfl

public theorem recordBoolDef_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {sig rs : List Ty}
    {code : OpCode sig rs} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact}
    (hd : recordBoolDef defs code args = some df) :
    ∃ (_h : rs = [.bool]) (rvs : Tup Val rs), P rvs ∧
      DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df := by
  cases code using OpCode.cases_cmp_fcmp with
  | other _ hne => rw [recordBoolDef_tag hd] at hne; cases hne
  | cmp co ty mty hty =>
    cases ty with
    | bits n =>
      cases mty with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases hrel with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        dsimp only [recordBoolDef] at hd
        obtain ⟨hnle_b, hd1⟩ := ite_not_none_eq hd; clear hd
        have hnle : n ≤ 64 := Nat.ble_eq.mp hnle_b
        obtain ⟨⟨co0, t⟩, hpair, hd2⟩ := Option.map_eq_some_iff.mp hd1
        subst hd2
        simp only [OpCode.wp_cmp, liftCmp, vals] at hwp
        exact ⟨rfl, (co.evalBits a₁.val b₁.val, ()), hwp,
          deferBoolDef_ok hdefs hlt hnle hpair ha hb⟩
      | bits _ | float _ | pair _ _ => dsimp only [recordBoolDef] at hd; cases hd
    | bool | float _ | pair _ _ => dsimp only [recordBoolDef] at hd; cases hd
  | fcmp o ty mty hty =>
    cases ty with
    | float f =>
      cases f with
      | h | s | q => dsimp only [recordBoolDef] at hd; cases hd
      | d =>
        cases mty with
        | bool =>
          rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
          rcases hrel with _ | ⟨ha, _ | ⟨hb, -⟩⟩
          dsimp only [recordBoolDef] at hd
          rega_peelIf _ at hd; cases hd
          simp only [OpCode.wp_fcmp, liftFCmp, vals] at hwp
          refine ⟨rfl, (fcmpLeaf o .d a₁.val b₁.val, ()), hwp, fun cv hcv => ?_⟩
          dsimp only [Tup.zip, Tup.levels] at hcv
          cases mem_cons_top hlt hcv
          refine ⟨a₁, b₁, ?_, ?_, rfl⟩
          · rw [defToF64Arg_f64ArgToDef]
            cases ha with | var hm => exact .var (List.mem_cons_of_mem _ hm) | imm => exact .imm _
          · rw [defToF64Arg_f64ArgToDef]
            cases hb with | var hm => exact .var (List.mem_cons_of_mem _ hm) | imm => exact .imm _
        | bits _ | float _ | pair _ _ => dsimp only [recordBoolDef] at hd; cases hd
    | bool | bits _ | pair _ _ => dsimp only [recordBoolDef] at hd; cases hd

private theorem rmwVarVar?_tag {w : Nat} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args : Tup (Arg VNat) sig} {res : RmwOp × Nat × Nat}
    (h : rmwVarVar? code args = some res) : opTagIn maskRmw (opTag code) = true := by
  revert h; cases code <;> intro h <;> first | rfl | exact none_ne_some h

/-- `rmwVarVar?` soundness: both operands are variables and `P` holds of `op.eval`. -/
private theorem rmwVarVar?_ok {G : VCtx} {w : Nat} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {op : RmwOp} {x y : Nat} (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (h : rmwVarVar? code args = some (op, x, y)) :
    ∃ vx vy : BitVec w, ⟨.bits w, vx, x⟩ ∈ G ∧ ⟨.bits w, vy, y⟩ ∈ G ∧ P (op.eval vx vy, ()) := by
  cases code using OpCode.cases_rmw_bits with
  | other _ hne => rw [rmwVarVar?_tag h] at hne; cases hne
  | add | sub | and | or | xor =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases a with
    | imm _ => dsimp only [rmwVarVar?] at h; cases h
    | var _ =>
      cases b with
      | imm _ => dsimp only [rmwVarVar?] at h; cases h
      | var _ =>
        dsimp only [rmwVarVar?] at h; cases h
        rcases hargs with _ | ⟨h1, _ | ⟨h2, -⟩⟩
        cases h1 with | var hmx => cases h2 with | var hmy =>
        exact ⟨_, _, hmx, hmy, (RmwOp.wp_eval _ _ _ P).mp hwp⟩

private theorem shiftAluGo_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits w] → Prop} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool} {op : RmwOp} {a t : Nat}
    {va vt : BitVec w} (hA : Agree T G nv st s σ) (hrd : rd ∉ T.frame.scratch)
    (hinf : c.IsInfixAt (T.mach.prog host) k) (ha : ⟨.bits w, va, a⟩ ∈ G)
    (ht : ⟨.bits w, vt, t⟩ ∈ G) (hP : P (op.eval va vt, ()))
    (h : shiftAluGo T.toIsa st w op rd a t = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta shiftAluGo at h
  obtain ⟨⟨src, sh, n⟩, hsh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c', cl'⟩, hsa, heq⟩ := Option.map_eq_some_iff.mp h
  clear h; rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨vs, hs, rfl⟩ := asShiftOf?_ok hA.defs hsh ht
  obtain ⟨hra_s, hra_g⟩ := findGprFor_ok hA hra
  obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
  have hva : GprHolds (T.mach.getGpr s ra) (.bits w) va := hra_g _ _ ha
  have hvs : GprHolds (T.mach.getGpr s rs) (.bits w) vs := hrs_g _ _ hs
  cases hsr : T.gpr.scrAddrReg? with
  | none =>
    have hkNone : ∀ s', ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
        (killScrAddr [rd] st.scrAddr) s' := fun _ => by
      cases hst : st.scrAddr with
      | none => simp [killScrAddr, ScrAddrOk]
      | some _ => have h0 := hA.scrAddr_ok; rw [hst, hsr] at h0; obtain ⟨_, ⟨⟩, _⟩ := h0
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32ShiftAlu) = true
    · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32ShiftAlu = true := by
        simpa [Bool.and_eq_true, Nat.beq_eq] using hz
      refine T.gprSpec.shiftAlu_zero32 hz32 hsa hra_s hrs_s hrd hva hvs hinf
        fun s' ⟨hg, hm⟩ hfr => fin32 hz rfl s' _ hP ((RmwOp.wp_eval _ _ _ _).mp hg) hm
          (hkNone s') hfr
    · refine T.gprSpec.shiftAlu_spec hsa hra_s hrs_s hrd hva hvs hinf
        fun s' ⟨hg, hm⟩ hfr => fin (Bool.eq_false_iff.mpr hz) s' _ hP
          ((RmwOp.wp_eval _ _ _ _).mp hg) hm (hkNone s') hfr
  | some sr =>
    refine T.gprSpecExt.shiftAlu_scrReg_spec hsr hsa hra_s hrs_s hrd hva hvs hinf
      fun s' ⟨hwpS, hm, hsrEq⟩ hfr => ?_
    have hsa_ok := scrAddrOk_kill_reg_gen hrd hA.scrAddr_ok
      (fun _ _ _ he => by rw [hsr] at he; cases he; exact hsrEq)
      (fun r hr hne => hfr.1 r (by simpa [List.mem_cons] using ⟨hne, hr⟩))
    obtain ⟨hg, hzu32⟩ := (RmwOp.wp_eval _ _ _ _).mp hwpS
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32ShiftAlu) = true
    · obtain ⟨rfl, hzu⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32ShiftAlu = true := by
        simpa [Bool.and_eq_true, Nat.beq_eq] using hz
      exact fin32 hz rfl s' _ hP (hzu32 rfl hzu) hm hsa_ok hfr
    · exact fin (Bool.eq_false_iff.mpr hz) s' _ hP hg hm hsa_ok hfr

/-- `tryShiftAlu` soundness (`a op t`, or `t op a` for commutative `op`). -/
private theorem tryShiftAlu_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {rd : T.Reg} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hrd : rd ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryShiftAlu T.toIsa st w code args rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta tryShiftAlu at h
  obtain ⟨⟨op, x, y⟩, hrv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vx, vy, hx, hy, hP⟩ := rmwVarVar?_ok hargs hwp hrv
  dsimp only at h
  rcases orElse_eq_some h with h1 | h2
  · exact shiftAluGo_ok hA hrd hinf hx hy hP h1 fin fin32
  · obtain ⟨hcomm, h3⟩ := ite_else_none_eq h2
    rw [RmwOp.eval_comm hcomm] at hP
    exact shiftAluGo_ok hA hrd hinf hy hx hP h3 fin fin32

private theorem lowMaskWidth?_ok {w : Nat} {mask : BitVec w} {mw : Nat}
    (h : lowMaskWidth? mask = some mw) :
    1 ≤ mw ∧ mw ≤ w ∧ mask = ((~~~0#w).setWidth mw).setWidth w := by
  dsimp only [lowMaskWidth?] at h
  obtain ⟨hp, l1, l2, hl, _⟩ := List.find?_eq_some_iff_append.mp h
  have hmem : mw ∈ (List.range w).map (· + 1) := by rw [hl]; simp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
  have hjw := List.mem_range.mp hj
  exact ⟨by omega, by omega, beq_iff_eq.mp hp⟩

private theorem getLsbD_lowMask {w mw : Nat} (hmw : mw ≤ w) (i : Nat) (hi : i < w) :
    (((~~~0#w).setWidth mw).setWidth w).getLsbD i = decide (i < mw) := by
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases himw : i < mw
  · have hiw : i < w := Nat.lt_of_lt_of_le himw hmw
    simp [himw, hiw]
  · simp [himw]

private theorem ubfx_mask_clamp {w lsb mw : Nat} (hmw : mw ≤ w) (_hlsb : lsb < w) (vx : BitVec w) :
    (vx >>> lsb) &&& (((~~~0#w).setWidth mw).setWidth w) =
      ((vx >>> lsb).setWidth (min mw (w - lsb))).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_lowMask hmw i hi, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases hlt : lsb + i < w
  · have himin : decide (i < min mw (w - lsb)) = decide (i < mw) := by
      by_cases hm : i < mw <;> simp [hm, Nat.lt_min, show i < w - lsb from by omega]
    rw [himin, Bool.and_comm]
  · rw [BitVec.getLsbD_of_ge vx (lsb + i) (by omega)]
    simp

private theorem ubfiz_mask_clamp {w lsb mw : Nat} (hmw : mw ≤ w) (_hlsb : lsb < w) (vx : BitVec w) :
    (vx &&& (((~~~0#w).setWidth mw).setWidth w)) <<< lsb =
      ((vx.setWidth (min mw (w - lsb))).setWidth w) <<< lsb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hlt : i < lsb
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_and,
      getLsbD_lowMask hmw (i - lsb) (by omega), BitVec.getLsbD_setWidth,
      decide_eq_true (show i - lsb < w from by omega), Bool.true_and]
    have himin : decide (i - lsb < min mw (w - lsb)) = decide (i - lsb < mw) := by
      by_cases hm : i - lsb < mw <;> simp [hm, Nat.lt_min, show i - lsb < w - lsb from by omega]
    rw [himin, Bool.and_comm]

private theorem sbfx_shl_ashr_eq {w shl ashr : Nat} (hle : shl ≤ ashr) (hlt : ashr < w)
    (vx : BitVec w) :
    (vx <<< shl).sshiftRight ashr = ((vx >>> (ashr - shl)).setWidth (w - ashr)).signExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, decide_eq_false (by omega : ¬(w ≤ i)),
    Bool.not_false]
  by_cases hiw : i < w - ashr
  · have hlt' : ashr + i < w := by omega
    simp only [hiw, hlt', ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_false (by omega : ¬(ashr + i < shl)), Bool.not_false]
    rw [show ashr + i - shl = ashr - shl + i from by omega]
  · have hge : ¬(ashr + i < w) := by omega
    simp only [hiw, hge, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_setWidth, decide_eq_true (by omega : w - ashr - 1 < w - ashr), Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_true (by omega : w - 1 < w),
      decide_eq_false (by omega : ¬(w - 1 < shl)), Bool.not_false]
    rw [show w - 1 - shl = ashr - shl + (w - ashr - 1) from by omega]

private theorem asShlVar?_ok {G : VCtx} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {w t x shl : Nat}
    (h : asShlVar? defs w t = some (x, shl)) {vt : BitVec w} (ht : ⟨.bits w, vt, t⟩ ∈ G) :
    ∃ vx : BitVec w, ⟨.bits w, vx, x⟩ ∈ G ∧ vt = vx <<< shl := by
  delta asShlVar? at h
  cases hd : defs.find? t with
  | none => rw [hd] at h; cases h
  | some df =>
    rw [hd] at h
    cases df with
    | shlVarImm w' x' sh' =>
      dsimp only at h
      obtain ⟨hw, heq⟩ := ite_some_eq h
      obtain rfl := Nat.beq_eq.mp hw
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact (hdefs t _ hd).2.2 vt ht
    | scaleOff x' sh' disp =>
      dsimp only at h
      obtain ⟨hc, heq⟩ := ite_some_eq h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, _⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨vx, hmx, heq'⟩ := hdefs t _ hd vt ht
      exact ⟨vx, hmx, by simpa using heq'⟩
    | _ => cases h

private theorem tryBitfieldArith_runBf_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits w] → Prop} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    {bfFn : BitfieldOp → Nat → T.Reg → Nat → Nat → T.Reg → Option (List T.Directive × FlagMask)}
    (hA : Agree T G nv st s σ) (hrd : rd ∉ T.frame.scratch)
    (hinf : c.IsInfixAt (T.mach.prog host) k) (hbf : T.gpr.bitfield? = some bfFn)
    (op : BitfieldOp) (x lsb width : Nat) (vx : BitVec w)
    (hmx : ⟨.bits w, vx, x⟩ ∈ G) (hP : P (op.eval vx lsb width, ()))
    (hgo : ((findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
      (bfFn op w rx lsb width rd).map fun (c0, cl0) =>
        (c0, cl0, Nat.beq w 32 && T.toIsa.gpr.zeroUpper32Bitfield)) = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  obtain ⟨rx, hrx, hgo1⟩ := Option.bind_eq_some_iff.mp hgo; clear hgo
  obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hgo1; clear hgo1
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨hrx_s, hrx_g⟩ := findGprFor_ok hA hrx
  have hvx := hrx_g (.bits w) vx hmx
  refine T.gprSpec.bitfield_spec hbf hcall hrx_s hrd hvx hinf fun s' ⟨hg, hz32, hm⟩ hfr => ?_
  by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32Bitfield) = true
  · obtain ⟨hw32, hzu⟩ := Bool.and_eq_true_iff.mp hz
    obtain rfl := Nat.beq_eq.mp hw32
    exact fin32 hz rfl s' _ hP (hz32 rfl hzu) hm hfr
  · exact fin (Bool.eq_false_iff.mpr hz) s' _ hP hg hm hfr

private theorem tryBitfieldArith_runUbfx_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits w] → Prop} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    {bfFn : BitfieldOp → Nat → T.Reg → Nat → Nat → T.Reg → Option (List T.Directive × FlagMask)}
    (hA : Agree T G nv st s σ) (hrd : rd ∉ T.frame.scratch)
    (hinf : c.IsInfixAt (T.mach.prog host) k) (hbf : T.gpr.bitfield? = some bfFn)
    (t : Nat) (vt mask : BitVec w) (hmt : ⟨.bits w, vt, t⟩ ∈ G) (hP : P (vt &&& mask, ()))
    (hu : (match st.defs.find? t with
      | some (.shiftVarImm w' .lsr x lsb) =>
        if Nat.beq w' w && Nat.blt lsb w then
          (lowMaskWidth? mask).bind fun mw =>
            (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
              (bfFn .ubfx w rx lsb (min mw (w - lsb)) rd).map fun (c0, cl0) =>
                (c0, cl0, Nat.beq w 32 && T.toIsa.gpr.zeroUpper32Bitfield)
        else none
      | _ => none) = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at hu; cases hu
  | some df =>
    rw [hdt] at hu
    cases df <;> try (cases hu; done)
    rename_i w' sk x lsb
    cases sk <;> try (cases hu; done)
    dsimp only at hu
    obtain ⟨hcond, hu0⟩ := ite_else_none_eq hu; clear hu
    have ⟨hwEq, hlsb⟩ : w' = w ∧ lsb < w := by
      simpa [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] using hcond
    cases hwEq
    obtain ⟨mw, hmw, hu1⟩ := Option.bind_eq_some_iff.mp hu0
    obtain ⟨_, hmwLe, rfl⟩ := lowMaskWidth?_ok hmw
    obtain ⟨vx, hmx, rfl⟩ := (hA.defs t _ hdt).2.2 vt hmt
    dsimp only [AluShift.eval] at hP
    rw [ubfx_mask_clamp hmwLe hlsb vx] at hP
    exact tryBitfieldArith_runBf_ok hA hrd hinf hbf .ubfx x lsb (min mw (w - lsb)) vx hmx hP hu1
      fin fin32

private theorem tryBitfieldArith_tag {I : Isa} {st : SymState I} {w : Nat} {sig : List Ty}
    {code : OpCode sig [.bits w]} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {res : List I.Directive × FlagMask × Bool}
    (h : tryBitfieldArith I st w code args rd = some res) :
    opTagIn maskBitfield (opTag code) = true := by
  cases hbf : I.gpr.bitfield? with
  | none => delta tryBitfieldArith at h; rw [hbf] at h; exact none_ne_some h
  | some bfFn =>
    cases hw : (Nat.beq w 32 || Nat.beq w 64) with
    | false => delta tryBitfieldArith at h; rw [hbf, hw] at h; exact none_ne_some h
    | true =>
      revert h; cases code <;> intro h <;> first
        | rfl | (delta tryBitfieldArith at h; rw [hbf, hw] at h; exact none_ne_some h)

private theorem tryBitfieldArith_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {rd : T.Reg} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hrd : rd ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryBitfieldArith T.toIsa st w code args rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases code using OpCode.cases_bitfield_bits with
  | other _ hne => rw [tryBitfieldArith_tag h] at hne; cases hne
  | and =>
    delta tryBitfieldArith at h
    obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h; clear h; dsimp only at h0
    obtain ⟨_, h⟩ := ite_none_eq h0; clear h0
    rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    cases a with
    | var t =>
      cases b with
      | var _ => cases h
      | imm mask =>
        cases ha with | var hmt => cases hb with | imm =>
        simp only [OpCode.wp_and, vals, Arg.val, lift2] at hwp
        exact tryBitfieldArith_runUbfx_ok hA hrd hinf hbf t _ mask hmt hwp h fin fin32
    | imm mask =>
      cases b with
      | imm _ => cases h
      | var t =>
        cases ha with | imm => cases hb with | var hmt =>
        simp only [OpCode.wp_and, vals, Arg.val, lift2] at hwp
        rw [BitVec.and_comm] at hwp
        exact tryBitfieldArith_runUbfx_ok hA hrd hinf hbf t _ mask hmt hwp h fin fin32
  | shl =>
    delta tryBitfieldArith at h
    obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h; clear h; dsimp only at h0
    obtain ⟨_, h⟩ := ite_none_eq h0; clear h0
    rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    cases a with
    | imm _ => cases h
    | var t =>
      cases b with
      | var _ => cases h
      | imm lsbBv =>
        cases ha with | var hmt => cases hb with | imm =>
        obtain ⟨hlsb_n, ha1⟩ := ite_not_none_eq h; clear h
        have hlsb : lsbBv.toNat < w := Nat.blt_eq.mp hlsb_n
        cases hdt : st.defs.find? t with
        | none => rw [hdt] at ha1; cases ha1
        | some df =>
          rw [hdt] at ha1
          cases df <;> try (cases ha1; done)
          rename_i w' x mask64
          dsimp only at ha1
          obtain ⟨hw_b, ha2⟩ := ite_else_none_eq ha1; clear ha1
          have hwEq := Nat.beq_eq.mp hw_b; cases hwEq
          obtain ⟨mw, hmw, h1⟩ := Option.bind_eq_some_iff.mp ha2
          obtain ⟨_, hmwLe, hmaskEq⟩ := lowMaskWidth?_ok hmw
          obtain ⟨vx, hmx, hvtEq⟩ := (hA.defs t _ hdt).2 _ hmt
          dsimp only [vals, Arg.val] at hwp
          simp only [OpCode.wp_shl, lift2] at hwp
          rw [Nat.mod_eq_of_lt hlsb, hvtEq, hmaskEq, ubfiz_mask_clamp hmwLe hlsb vx] at hwp
          exact tryBitfieldArith_runBf_ok hA hrd hinf hbf .ubfiz x lsbBv.toNat
            (min mw (w - lsbBv.toNat)) vx hmx hwp h1 fin fin32
  | ashr =>
    delta tryBitfieldArith at h
    obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h; clear h; dsimp only at h0
    obtain ⟨_, h⟩ := ite_none_eq h0; clear h0
    rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    cases a with
    | imm _ => cases h
    | var t =>
      cases b with
      | var _ => cases h
      | imm ashrBv =>
        cases ha with | var hmt => cases hb with | imm =>
        obtain ⟨hashr_n, ha1⟩ := ite_not_none_eq h; clear h
        have hashr : ashrBv.toNat < w := Nat.blt_eq.mp hashr_n
        obtain ⟨⟨x, shl⟩, hshl, ha2⟩ := Option.bind_eq_some_iff.mp ha1; clear ha1
        obtain ⟨hle_b, h1⟩ := ite_else_none_eq ha2; clear ha2
        have hle : shl ≤ ashrBv.toNat := Nat.ble_eq.mp hle_b
        obtain ⟨vx, hmx, hvtEq⟩ := asShlVar?_ok hA.defs hshl hmt
        dsimp only [vals, Arg.val] at hwp
        simp only [OpCode.wp_ashr, lift2] at hwp
        rw [Nat.mod_eq_of_lt hashr, hvtEq, sbfx_shl_ashr_eq hle hashr vx] at hwp
        exact tryBitfieldArith_runBf_ok hA hrd hinf hbf .sbfx x (ashrBv.toNat - shl)
          (w - ashrBv.toNat) vx hmx hwp h1 fin fin32
  | sext srcW =>
    delta tryBitfieldArith at h
    obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h; clear h; dsimp only at h0
    obtain ⟨_, h⟩ := ite_none_eq h0; clear h0
    rcases args with ⟨a, ⟨⟩⟩; rcases args₁ with ⟨a₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, -⟩
    cases a with
    | imm _ => cases h
    | var t =>
      cases ha with | var hmt =>
      delta tryBitfieldArith.match_21 at h
      dsimp only [tryBitfieldArith._sparseCasesOn_21, List.cons.noConfusion,
        Ty.bits.noConfusion, List.noConfusion, Ty.noConfusion, id] at h
      cases hdt : st.defs.find? t with
      | none => rw [hdt] at h; cases h
      | some df =>
        rw [hdt] at h
        cases df <;> try (cases h; done)
        rename_i w' srcW' u
        dsimp only at h
        obtain ⟨hc1, ha1⟩ := ite_else_none_eq h; clear h
        have ⟨⟨hwEq, hsEq⟩, _⟩ : (w' = w ∧ srcW' = srcW) ∧ 0 < srcW := by
          simpa [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] using hc1
        cases hwEq; cases hsEq
        cases hdu : st.defs.find? u with
        | none => rw [hdu] at ha1; cases ha1
        | some dfu =>
          rw [hdu] at ha1
          cases dfu <;> try (cases ha1; done)
          rename_i w'' sk x lsb
          cases sk <;> try (cases ha1; done)
          dsimp only at ha1
          obtain ⟨hc2, ha2⟩ := ite_else_none_eq ha1; clear ha1
          have ⟨hwEq2, _⟩ : w'' = w ∧ lsb + srcW ≤ w := by
            simpa [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] using hc2
          cases hwEq2
          obtain ⟨vu, hmu, hvtEq⟩ := (hA.defs t _ hdt).2.2.2 _ hmt
          obtain ⟨vx, hmx, hvuEq⟩ := (hA.defs u _ hdu).2.2 vu hmu
          simp only [OpCode.wp_sext, vals, Arg.val] at hwp
          rw [hvtEq, hvuEq] at hwp
          exact tryBitfieldArith_runBf_ok hA hrd hinf hbf .sbfx x lsb srcW vx hmx hwp ha2
            fin fin32

private theorem shiftInvAluGo_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits w] → Prop} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool} {op : RmwOp} {a invT : Nat}
    {va vinv : BitVec w} (hA : Agree T G nv st s σ) (hrd : rd ∉ T.frame.scratch)
    (hinf : c.IsInfixAt (T.mach.prog host) k) (ha : ⟨.bits w, va, a⟩ ∈ G)
    (hinv : ⟨.bits w, vinv, invT⟩ ∈ G) (hP : P (op.eval va vinv, ()))
    (h : shiftInvAluGo T.toIsa st w op rd a invT = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta shiftInvAluGo at h
  obtain ⟨invFn, hfn, h0⟩ := Option.bind_eq_some_iff.mp h; clear h
  dsimp only at h0
  cases hd : st.defs.find? invT with
  | none => rw [hd] at h0; cases h0
  | some df =>
    rw [hd] at h0
    cases df <;> try (cases h0; done)
    rename_i w' xorOp u c64
    cases xorOp <;> try (cases h0; done)
    dsimp only at h0
    obtain ⟨hc, h1⟩ := ite_else_none_eq h0; clear h0
    have ⟨⟨hwOk, hwEq⟩, hcm1⟩ : ((w = 32 ∨ w = 64) ∧ w' = w) ∧ c64.setWidth w = ~~~0#w := by
      simpa [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] using hc
    cases hwEq
    obtain ⟨vu, hmu, hvinvEq⟩ := (hA.defs invT _ hd).2 vinv hinv
    have hxor1 : vu ^^^ (~~~0#w) = ~~~vu := by
      have hall : ∀ (m : Nat), (~~~0#m) = BitVec.allOnes m := fun m => by
        rcases m with _ | m <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi]
      rw [hall w]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    dsimp only [RmwOp.eval] at hvinvEq
    rw [hcm1, hxor1] at hvinvEq
    subst hvinvEq
    have hshOk : ∃ src sh kn,
        (asShiftOf? st.defs w u).getD (u, .lsl, 0) = (src, sh, kn) ∧
        ∃ vs : BitVec w, ⟨.bits w, vs, src⟩ ∈ G ∧ vu = sh.eval vs kn := by
      cases hsh : asShiftOf? st.defs w u with
      | none => exact ⟨u, .lsl, 0, rfl, vu, hmu, by simp [AluShift.eval]⟩
      | some p =>
        rcases p with ⟨src, sh, kn⟩
        obtain ⟨vs, hms, heq⟩ := asShiftOf?_ok hA.defs hsh hmu
        exact ⟨src, sh, kn, rfl, vs, hms, heq⟩
    obtain ⟨src, sh, kn, hgetD, vs, hms, rfl⟩ := hshOk
    rw [hgetD] at h1; dsimp only at h1
    obtain ⟨_, h2⟩ := ite_none_eq h1; clear h1
    obtain ⟨ra, hra, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
    obtain ⟨rb, hrb, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
    obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h4; clear h4
    rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨hra_s, hra_g⟩ := findGprFor_ok hA hra
    obtain ⟨hrb_s, hrb_g⟩ := findGprFor_ok hA hrb
    have hva := hra_g (.bits w) va ha
    have hvs := hrb_g (.bits w) vs hms
    refine T.gprSpec.shiftInvAlu_spec hfn hcall hra_s hrb_s hrd hva hvs hinf
      fun s' ⟨hwpS, hm⟩ hfr => ?_
    obtain ⟨hg, hz32⟩ := (RmwOp.wp_eval _ _ _ _).mp hwpS
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32ShiftInvAlu) = true
    · obtain ⟨hw32, hzu⟩ := Bool.and_eq_true_iff.mp hz
      obtain rfl := Nat.beq_eq.mp hw32
      exact fin32 hz rfl s' _ hP (hz32 rfl hzu) hm hfr
    · exact fin (Bool.eq_false_iff.mpr hz) s' _ hP hg hm hfr

private theorem tryShiftInvAlu_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {rd : T.Reg} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hrd : rd ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryShiftInvAlu T.toIsa st w code args rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta tryShiftInvAlu at h
  obtain ⟨⟨op, x, y⟩, hrv, h0⟩ := Option.bind_eq_some_iff.mp h; clear h
  obtain ⟨vx, vy, hx, hy, hP⟩ := rmwVarVar?_ok hargs hwp hrv
  dsimp only at h0
  rcases orElse_eq_some h0 with h1 | h2
  · exact shiftInvAluGo_ok hA hrd hinf hx hy hP h1 fin fin32
  · obtain ⟨hcomm, h3⟩ := ite_else_none_eq h2
    rw [RmwOp.eval_comm hcomm] at hP
    exact shiftInvAluGo_ok hA hrd hinf hy hx hP h3 fin fin32

private theorem optFindGpr_ok {G : VCtx} {nv w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {base? : Option Nat} {rb? : Option T.Reg}
    {vb : BitVec w} (hA : Agree T G nv st s σ)
    (hrb : (match base? with
      | some b => (findGprFor T.toIsa true st.regs (.var b)).map some
      | none => some none) = some rb?)
    (hvb : ∀ b, base? = some b → ⟨.bits w, vb, b⟩ ∈ G) :
    (∀ r, rb? = some r → r ∉ T.frame.scratch) ∧
    (∀ r, rb? = some r → GprHolds (T.mach.getGpr s r) (.bits w) vb) ∧
    rb?.isSome = base?.isSome := by
  cases base? with
  | none => cases hrb; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
  | some b =>
    obtain ⟨rb, hfb, rfl⟩ := Option.map_eq_some_iff.mp hrb
    obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hfb
    exact ⟨fun _ he => by cases he; exact hsb,
      fun _ he => by cases he; exact hgb _ _ (hvb b rfl), rfl⟩

public theorem tryLeaArith_ok {zl : Bool} {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hargs : TRel (ArgRel G) args₁ args) (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryLeaArith T.toIsa st code args dsts = some (c, clob, z32, saOut))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s' →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] saOut) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hI := hI
  cases ts with
  | nil => exact none_ne_some h
  | cons t0 ts0 =>
    cases ts0 with
    | cons _ _ => cases t0 <;> exact none_ne_some h
    | nil =>
      cases t0 with
      | bool | float _ | pair _ _ => exact none_ne_some h
      | bits w =>
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with
        | vec _ => exact none_ne_some h
        | gpr rd =>
          delta tryLeaArith at h; dsimp only at h
          obtain ⟨_, h0⟩ := ite_none_eq h; clear h
          have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
          have hkN : ∀ s', ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
              (killScrAddr [rd] none) s' := fun _ => by simp [killScrAddr, ScrAddrOk]
          have finNoSa : z32 = false → saOut = none → ∀ s' (rv : BitVec w), P (rv, ()) →
              GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
              T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
              T.mach.Run host (k + c.length) s' post := by
            rintro hz rfl s' rv hP hg hm hfr
            exact fin hz s' ⟨_, hP, TRel.cons hg .nil⟩ hm
              (by simpa [tupDstGprs] using hkN s') (by simpa [tupDstGprs] using hfr)
          have fin32NoSa : z32 = true → saOut = none → ∀ (hw : w = 32) s' (rv : BitVec w),
              P (rv, ()) → T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
              T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
              T.mach.Run host (k + c.length) s' post := by
            rintro hz rfl rfl s' rv hP hg hm hfr
            exact fin32 hz rfl rfl s' rv hP hg hm (hkN s') hfr
          rcases orElse_eq_some h0 with h | hsa
          case inr =>
            clear h0
            rcases orElse_eq_some hsa with hsa1 | hbfi
            · clear hsa; obtain ⟨⟨c', cl', z'⟩, hsh, heq⟩ := Option.map_eq_some_iff.mp hsa1
              clear hsa1; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              exact tryShiftAlu_ok hA hargs hrd hwp hinf hsh
                (fun hz s' _ hP hg hm hsa' hfr => fin hz s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr))
                (fun hz hw s' _ hP hg hm hsa' hfr => by
                  subst hw; exact fin32 hz rfl rfl s' _ hP hg hm hsa' hfr)
            clear hsa
            rcases orElse_eq_some hbfi with hbf | hsi
            · clear hbfi; obtain ⟨⟨c', cl', z'⟩, hbf', heq⟩ := Option.map_eq_some_iff.mp hbf
              clear hbf; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              exact tryBitfieldArith_ok hA hargs hrd hwp hinf hbf'
                (fun hz => finNoSa hz rfl) (fun hz => fin32NoSa hz rfl)
            · clear hbfi; obtain ⟨⟨c', cl', z'⟩, hsi', heq⟩ := Option.map_eq_some_iff.mp hsi
              clear hsi; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              exact tryShiftInvAlu_ok hA hargs hrd hwp hinf hsi'
                (fun hz => finNoSa hz rfl) (fun hz => fin32NoSa hz rfl)
          clear h0
          rcases orElse_eq_some h with h1 | hzext
          · clear h
            obtain ⟨⟨base?, idx, sc, disp⟩, he1, hbind⟩ := Option.bind_eq_some_iff.mp h1
            clear h1
            have hext : ∃ (rv : BitVec w) (vi : BitVec w), P (rv, ()) ∧ ⟨.bits w, vi, idx⟩ ∈ G ∧
                ∃ vb : BitVec w, (∀ b, base? = some b → ⟨.bits w, vb, b⟩ ∈ G) ∧
                rv = (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) +
                  disp.toBitVec.setWidth w := by
              by_cases h64 : w = 64
              · subst h64
                have h64b : Nat.beq 64 64 = true := rfl
                simp only [h64b, ↓reduceIte] at he1
                simpa [BitVec.setWidth_eq] using extractLea64_ok hA.defs hargs hwp he1
              · by_cases h32 : w = 32
                · subst h32
                  have h32b : Nat.beq 32 32 = true := rfl
                  have h64b : Nat.beq 32 64 = false := rfl
                  simp only [h64b, h32b, Bool.false_eq_true, ↓reduceIte] at he1
                  exact extractLea32_ok hA.defs hargs hwp he1
                · have h64b : Nat.beq w 64 = false :=
                    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h64)
                  have h32b : Nat.beq w 32 = false :=
                    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h32)
                  simp [h64b, h32b] at he1
            obtain ⟨rv, vi, hP, hi, vb, hvb, rfl⟩ := hext
            obtain ⟨rb?, hrb, hbind⟩ := Option.bind_eq_some_iff.mp hbind
            obtain ⟨ri, hri, hbind⟩ := Option.bind_eq_some_iff.mp hbind
            obtain ⟨hri_s, hri_g⟩ := findGprFor_ok hA hri
            have hvi : GprHolds (T.mach.getGpr s ri) (.bits w) vi := hri_g _ _ hi
            have hrb_ok := optFindGpr_ok hA hrb hvb
            cases hfn : T.gpr.leaArithScr? with
            | some fn =>
              rw [hfn] at hbind; dsimp only at hbind
              obtain ⟨⟨c', cl', sa'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
              clear hbind; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
              · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32LeaArith = true := by
                  simpa [Bool.and_eq_true, Nat.beq_eq] using hz
                refine T.gprSpecExt.leaArithScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨_, h32, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at h32
                exact fin32 hz rfl rfl s' _ hP (h32 rfl hz32) hm hsa' hfr
              · refine T.gprSpecExt.leaArithScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨hg, _, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin (Bool.eq_false_iff.mpr hz) s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr)
            | none =>
              rw [hfn] at hbind; dsimp only at hbind
              obtain ⟨⟨c', cl'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
              clear hbind; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
              · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32LeaArith = true := by
                  simpa [Bool.and_eq_true, Nat.beq_eq] using hz
                refine T.gprSpec.leaArith_zero32 hz32 hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin32NoSa hz rfl rfl s' _ hP hg hm hfr
              · refine T.gprSpec.leaArith_spec hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact finNoSa (Bool.eq_false_iff.mpr hz) rfl s' _ hP hg hm hfr
          · clear h; by_cases h64 : w = 64
            · subst h64; dsimp only [tryLeaArithZext] at hzext
              obtain ⟨⟨base?, idx, sh, disp⟩, he1, hbind⟩ := Option.bind_eq_some_iff.mp hzext
              clear hzext
              obtain ⟨rv, vi, hP, hi, vb, hvb, rfl⟩ :=
                extractLeaZext64_ok hA.defs hargs hwp he1
              obtain ⟨rb?, hrb, hbind⟩ := Option.bind_eq_some_iff.mp hbind
              obtain ⟨ri, hri, hbind⟩ := Option.bind_eq_some_iff.mp hbind
              obtain ⟨hri_s, hri_g⟩ := findGprFor_ok hA hri
              have hvi : GprHolds (T.mach.getGpr s ri) (.bits 32) vi := hri_g _ _ hi
              have hrb_ok := optFindGpr_ok hA hrb hvb
              cases hfn : T.gpr.leaArithZextScr? with
              | some fn =>
                rw [hfn] at hbind; dsimp only at hbind
                obtain ⟨⟨c', cl', sa'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
                clear hbind; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                refine T.gprSpecExt.leaArithZextScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨hg, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin rfl s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr)
              | none =>
                rw [hfn] at hbind; dsimp only at hbind
                obtain ⟨⟨c', cl'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
                clear hbind; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                refine T.gprSpec.leaArithZext_spec hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact finNoSa rfl rfl s' _ hP hg hm hfr
            · delta tryLeaArithZext tryLeaArithZext.match_9 at hzext
              dsimp only [tryLeaArithZext._sparseCasesOn_9,
                extractLeaZext64._sparseCasesOn_4] at hzext
              rw [dite_eq_right h64] at hzext
              cases hzext

private theorem tryReuseFlagCmp_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)}
    (h : tryReuseFlagCmp I st code args dsts = some res) : opTag code = 12 := by
  delta tryReuseFlagCmp at h
  cases hfl : st.flags <;> rw [hfl] at h
  · exact none_ne_some h
  · rename_i fl; cases fl
    revert h; cases code <;> intro h <;> first | rfl | exact none_ne_some h

private def ReuseFlagCmpPost (T : Target) (G : VCtx) (nv : Nat) {ts : List Ty}
    (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) (P : Tup Val ts → Prop)
    (flPost : Option FlagFact) (ex : Option T.Cond) (isZ : Bool)
    (scrOut : List (T.Reg × BitVec 64)) (saOut : Option (ScrAddr T.Reg))
    (s s' : T.mach.MData) : Prop :=
  (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
    (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
      AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
    (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
      rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
  FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
  T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
  ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s'

public theorem tryReuseFlagCmp_ok {G : VCtx} {nv k : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond}
    {isZ : Bool} {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryReuseFlagCmp T.toIsa st code args dsts =
      some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  change T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
    (ReuseFlagCmpPost T G nv dsts P flPost ex isZ scrOut saOut s) post
  cases code using OpCode.cases_cmp with
  | other _ hne => rw [tryReuseFlagCmp_tag h] at hne; cases hne
  | cmp co ty mty hmty =>
  cases hfl : st.flags with
  | none => dsimp only [tryReuseFlagCmp] at h; rw [hfl] at h; cases h
  | some fl =>
    cases fl with
    | cmp w lhs rhs eqNe =>
      cases ty with
      | bits n =>
        cases mty with
        | bool =>
          rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
          rcases dsts with ⟨pd, ⟨⟩⟩
          cases hargs with | cons ha hb => cases hb with | cons hb _ =>
          have hP : P (co.evalBits a₁.val b₁.val, ()) := by
            simpa [OpCode.wp_cmp, vals, liftCmp] using hwp
          delta tryReuseFlagCmp at h; rw [hfl] at h; dsimp only at h
          obtain ⟨⟨coBase, sa, sb⟩, hpair, h0⟩ := Option.bind_eq_some_iff.mp h; clear h
          obtain ⟨coUsed, hcoU, hbind0⟩ := Option.bind_eq_some_iff.mp h0; clear h0
          obtain ⟨heqNe, hbind⟩ := ite_not_none_eq hbind0; clear hbind0
          obtain ⟨cc, hcc, hpd⟩ := Option.bind_eq_some_iff.mp hbind; clear hbind
          have hflOk := hA.flags_ok; have hflLt := hA.flags_lt
          rw [hfl] at hflOk hflLt
          obtain ⟨hw, va, vb, hlhsAt, hlhs, hrhsAt, hrhs, hcmp⟩ := hflOk
          obtain ⟨va', vb', hsa, hsb, hbase⟩ :=
            reuseCmpPair_ok hw hA.defs hA.ctx_uniq hlhsAt hrhsAt ha hb hpair
          have heval : T.mach.evalCond s cc = co.evalBits a₁.val b₁.val := by
            rw [hbase]
            cases hc1 : (symArgEq sa lhs && symArgEq sb rhs)
            · rw [hc1] at hcoU
              cases hc2 : (symArgEq sa rhs && symArgEq sb lhs)
              · rw [hc2] at hcoU; cases hcoU
              · rw [hc2] at hcoU; cases hcoU
                simp only [Bool.and_eq_true, symArgEq_iff] at hc2
                obtain ⟨rfl, rfl⟩ := hc2
                rw [hcmp coBase.swap cc heqNe hcc, CmpOp.swap_evalBits,
                  symValAt_eq_symBits hsa hrhs, symValAt_eq_symBits hsb hlhs]
            · rw [hc1] at hcoU; cases hcoU
              simp only [Bool.and_eq_true, symArgEq_iff] at hc1
              obtain ⟨rfl, rfl⟩ := hc1
              rw [hcmp coBase cc heqNe hcc,
                symValAt_eq_symBits hsa hlhs, symValAt_eq_symBits hsb hrhs]
          clear hpair hcoU heqNe hcc hbase
          cases pd with
          | vec _ => cases hpd
          | flag cd =>
            dsimp only at hpd
            obtain ⟨hc, hpd'⟩ := ite_some_eq hpd; clear hpd
            simp only [Prod.mk.injEq] at hpd'
            rcases hpd' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rw [beq_iff_eq] at hc; subst hc
            intro hc' kont
            refine kont s ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP,
              .cons heval .nil, (fun h _ => by cases h), (fun _ hh => nomatch hh)⟩,
              ?_, hflLt, rfl, hA.scrConsts_ok, by
                cases hst : st.scrAddr with
                | none =>
                  simpa [killScrAddr, tupDstGprs, tupFlatMap, PDst.gprs, hst] using
                    hA.scrAddr_ok
                | some v =>
                  cases v <;>
                    simpa [killScrAddr, tupDstGprs, tupFlatMap, PDst.gprs, hst] using
                      hA.scrAddr_ok⟩
              ⟨(fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl)⟩
            exact ⟨hw, va, vb, hlhsAt, hlhs, hrhsAt, hrhs, hcmp⟩
          | gpr rd =>
            obtain ⟨⟨c0, cl0, scr0, sa0⟩, hop, hmap⟩ := Option.map_eq_some_iff.mp hpd; clear hpd
            simp only [Prod.mk.injEq] at hmap
            rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            intro hc' kont
            refine lowerOpAddrScr_ok hA (by simp [tupArgGprs, PArg.gprs]) hdg
              (.cons (by rfl : T.mach.PArgHolds s .bool (.flag cc) (T.mach.evalCond s cc)) .nil)
              (by dsimp only [OpCode.wp] :
                OpCode.wp (.copy .bool) (T.mach.evalCond s cc, ())
                  (fun r => r = (T.mach.evalCond s cc, ()))) hop hc' fun s' hres hfr => ?_
            rcases hres with ⟨⟨⟨b', ⟨⟩⟩, hb', hpd', hz', _, _, _, _⟩, hm, hscr, hsa⟩
            cases hb'; cases hpd' with | cons hd _ =>
            refine kont s' ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP, .cons (heval ▸ hd) .nil,
              fun hiz {t0} ht0 {rd'} hrd' => ?_, fun cc' hcc' => ?_⟩,
              ?_, hflLt.kill, hm, hscr, hsa⟩ hfr
            · obtain rfl : Ty.bool = t0 := (List.cons.inj ht0).1
              cases hrd'
              simp only [Bool.and_eq_true] at hiz
              exact heval ▸ hz' (ht := rfl) rfl hiz.1.1
                (fun {h1} hrd1 => by cases h1; exact (Option.isNone_iff_eq_none.mp hiz.2))
                (fun {w h1} => by cases h1) (Or.inr fun {co w pa pb pd h1} => by cases h1)
            · obtain ⟨hdis, hcc''⟩ := ite_some_eq hcc'
              subst hcc''
              exact ⟨rfl, _, rfl, (hfr.2.2 cc hdis).trans heval⟩
            · rw [← hfl]; exact hA.flags_ok.kill hfr
        | bits _ | float _ | pair _ _ =>
          dsimp only [tryReuseFlagCmp] at h; rw [hfl] at h; cases h
      | bool | float _ | pair _ _ =>
        dsimp only [tryReuseFlagCmp] at h; rw [hfl] at h; cases h


end Lemmas

/-- `tryShiftAlu` emits label-free code. -/
public theorem tryShiftAlu_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {sig ts : List Ty} {w : Nat} {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z : Bool}
    (h : tryShiftAlu I st w code args rd = some (c, cl, z)) : NoLab I c := by
  have hgo : ∀ op a t, shiftAluGo I st w op rd a t = some (c, cl, z) → NoLab I c := by
    intro op a t h
    delta shiftAluGo at h
    obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨⟨_, _⟩, hsa, heq⟩ := Option.map_eq_some_iff.mp h3; cases heq
    exact hcl.shiftAlu _ _ _ _ _ _ _ _ _ hsa
  delta tryShiftAlu at h
  obtain ⟨⟨op, x, y⟩, -, h0⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h0
  rcases orElse_eq_some h0 with h1 | h2
  · exact hgo _ _ _ h1
  · exact hgo _ _ _ (ite_else_none_eq h2).2

private theorem tryBitfieldArith_run_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {w : Nat} {rd : I.Reg} {c : List I.Directive} {cl : FlagMask} {z : Bool}
    {bfFn : BitfieldOp → Nat → I.Reg → Nat → Nat → I.Reg → Option (List I.Directive × FlagMask)}
    (hbf : I.gpr.bitfield? = some bfFn) (op : BitfieldOp) (x lsb width : Nat)
    (hgo : ((findGprFor I true st.regs (.var x)).bind fun rx =>
      (bfFn op w rx lsb width rd).map fun (c0, cl0) =>
        (c0, cl0, Nat.beq w 32 && I.gpr.zeroUpper32Bitfield)) = some (c, cl, z)) :
    NoLab I c := by
  obtain ⟨_, -, hgo1⟩ := Option.bind_eq_some_iff.mp hgo
  obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hgo1; cases heq
  exact hcl.bitfield bfFn _ _ _ _ _ _ _ _ hbf hcall

private theorem tryBitfieldArith_ubfx_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {w : Nat} {rd : I.Reg} {c : List I.Directive} {cl : FlagMask} {z : Bool}
    {bfFn : BitfieldOp → Nat → I.Reg → Nat → Nat → I.Reg → Option (List I.Directive × FlagMask)}
    (hbf : I.gpr.bitfield? = some bfFn) (t : Nat) (mask : BitVec w)
    (hu : (match st.defs.find? t with
      | some (.shiftVarImm w' .lsr x lsb) =>
        if Nat.beq w' w && Nat.blt lsb w then
          (lowMaskWidth? mask).bind fun mw =>
            (findGprFor I true st.regs (.var x)).bind fun rx =>
              (bfFn .ubfx w rx lsb (min mw (w - lsb)) rd).map fun (c0, cl0) =>
                (c0, cl0, Nat.beq w 32 && I.gpr.zeroUpper32Bitfield)
        else none
      | _ => none) = some (c, cl, z)) : NoLab I c := by
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at hu; cases hu
  | some df =>
    rw [hdt] at hu
    cases df <;> try (cases hu; done)
    rename_i sk _ _
    cases sk <;> try (cases hu; done)
    dsimp only at hu
    obtain ⟨_, hu1⟩ := ite_else_none_eq hu
    obtain ⟨_, -, hu2⟩ := Option.bind_eq_some_iff.mp hu1
    exact tryBitfieldArith_run_clean hcl hbf _ _ _ _ hu2

public theorem tryBitfieldArith_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {sig : List Ty} {w : Nat} {code : OpCode sig [.bits w]} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z : Bool}
    (h : tryBitfieldArith I st w code args rd = some (c, cl, z)) : NoLab I c := by
  cases code using OpCode.cases_bitfield_bits with
  | other _ hne => rw [tryBitfieldArith_tag h] at hne; cases hne
  | and =>
    delta tryBitfieldArith at h; obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := ite_none_eq h0; rcases args with ⟨a, b, ⟨⟩⟩
    cases a <;> cases b <;> first | exact tryBitfieldArith_ubfx_clean hcl hbf _ _ h | cases h
  | shl =>
    delta tryBitfieldArith at h; obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := ite_none_eq h0; rcases args with ⟨a, b, ⟨⟩⟩
    cases a with | imm _ => cases h | var t =>
    cases b with | var _ => cases h | imm _ =>
    obtain ⟨_, ha1⟩ := ite_none_eq h
    cases hdt : st.defs.find? t with | none => rw [hdt] at ha1; cases ha1 | some df =>
    rw [hdt] at ha1
    cases df with
    | andVarImm _ _ _ =>
      dsimp only at ha1; obtain ⟨_, ha2⟩ := ite_else_none_eq ha1
      obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp ha2
      exact tryBitfieldArith_run_clean hcl hbf _ _ _ _ h1
    | _ => exact none_ne_some ha1
  | ashr =>
    delta tryBitfieldArith at h; obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := ite_none_eq h0; rcases args with ⟨a, b, ⟨⟩⟩
    cases a with | imm _ => cases h | var _ =>
    cases b with | var _ => cases h | imm _ =>
    obtain ⟨_, ha1⟩ := ite_none_eq h; obtain ⟨⟨_, _⟩, -, ha2⟩ := Option.bind_eq_some_iff.mp ha1
    exact tryBitfieldArith_run_clean hcl hbf _ _ _ _ (ite_else_none_eq ha2).2
  | sext _ =>
    delta tryBitfieldArith at h; obtain ⟨bfFn, hbf, h0⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := ite_none_eq h0; rcases args with ⟨a, ⟨⟩⟩
    cases a with | imm _ => cases h | var t =>
    delta tryBitfieldArith.match_21 at h
    dsimp only [tryBitfieldArith._sparseCasesOn_21, List.cons.noConfusion,
      Ty.bits.noConfusion, List.noConfusion, Ty.noConfusion, id] at h
    cases hdt : st.defs.find? t with | none => rw [hdt] at h; cases h | some df =>
    rw [hdt] at h
    cases df with
    | truncVar _ _ u =>
      dsimp only at h; obtain ⟨_, ha1⟩ := ite_else_none_eq h
      cases hdu : st.defs.find? u with | none => rw [hdu] at ha1; cases ha1 | some dfu =>
      rw [hdu] at ha1
      cases dfu with
      | shiftVarImm _ sk _ _ =>
        cases sk with
        | lsr =>
          dsimp only at ha1
          exact tryBitfieldArith_run_clean hcl hbf _ _ _ _ (ite_else_none_eq ha1).2
        | _ => exact none_ne_some ha1
      | _ => exact none_ne_some ha1
    | _ => exact none_ne_some h

public theorem tryShiftInvAlu_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {sig ts : List Ty} {w : Nat} {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z : Bool}
    (h : tryShiftInvAlu I st w code args rd = some (c, cl, z)) : NoLab I c := by
  have hgo : ∀ op a invT, shiftInvAluGo I st w op rd a invT = some (c, cl, z) → NoLab I c := by
    intro op a invT h
    delta shiftInvAluGo at h
    obtain ⟨invFn, hfn, h0⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h0
    cases hd : st.defs.find? invT with
    | none => rw [hd] at h0; cases h0
    | some df =>
      rw [hd] at h0
      cases df <;> try (cases h0; done)
      rename_i xorOp _ _
      cases xorOp <;> try (cases h0; done)
      dsimp only at h0
      obtain ⟨_, h1⟩ := ite_else_none_eq h0
      generalize (asShiftOf? st.defs w _).getD (_, .lsl, 0) = p at h1
      rcases p with ⟨_, _, _⟩; dsimp only at h1
      obtain ⟨_, h2⟩ := ite_none_eq h1
      obtain ⟨_, -, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨_, -, h4⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h4; cases heq
      exact hcl.shiftInvAlu invFn _ _ _ _ _ _ _ _ _ hfn hcall
  delta tryShiftInvAlu at h
  obtain ⟨⟨op, x, y⟩, -, h0⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h0
  rcases orElse_eq_some h0 with h1 | h2
  · exact hgo _ _ _ h1
  · exact hgo _ _ _ (ite_else_none_eq h2).2

private theorem trySelectBitMaskSbfx_clean_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)}
    (h : trySelectBitMaskSbfx I st code args dsts = some res) : opTag code = 13 := by
  delta trySelectBitMaskSbfx at h
  cases hbf : I.gpr.bitfield? <;> rw [hbf] at h
  · exact none_ne_some h
  · revert h; cases code <;> intro h <;> first | rfl | exact none_ne_some h

public theorem trySelectBitMaskSbfx_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {z32 : Bool} {scr : List (I.Reg × BitVec 64)}
    (h : trySelectBitMaskSbfx I st code args dsts = some (c, cl, z32, scr)) : NoLab I c := by
  cases code using OpCode.cases_select with
  | other _ hne => rw [trySelectBitMaskSbfx_clean_tag h] at hne; cases hne
  | select t =>
  dsimp only [trySelectBitMaskSbfx] at h
  cases hbf : I.gpr.bitfield? with
  | none => rw [hbf] at h; cases h
  | some bfFn =>
    rw [hbf] at h
    cases t with | bool | float _ | pair _ _ => exact none_ne_some h | bits _ =>
    rcases args with ⟨ca, aa, ba, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
    cases ca with | imm _ => exact none_ne_some h | var b =>
    cases aa with | var _ => exact none_ne_some h | imm _ =>
    cases ba with | var _ => exact none_ne_some h | imm _ =>
    cases d0 with | vec _ => exact none_ne_some h | gpr rd =>
    dsimp only at h
    obtain ⟨_, h0⟩ := ite_none_eq h; obtain ⟨_, h1⟩ := ite_none_eq h0
    obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h h0 h1
    cases hdb : st.defs.find? b with | none => rw [hdb] at h2; cases h2 | some df =>
    rw [hdb] at h2
    cases df with
    | testBitVar _ _ x _ =>
      dsimp only at h2; obtain ⟨_, h3⟩ := ite_none_eq h2
      obtain ⟨_, -, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h2 h3
      have hrun : ∀ (w0 v lsb0 : Nat) (z0 : Bool),
          ((findGprFor I true st.regs (.var v)).bind fun rv =>
            (bfFn .sbfx w0 rv lsb0 1 rd).map fun (c0, cl0) => (c0, cl0, z0, ([] : List _))) =
              some (c, cl, z32, scr) → NoLab I c := by
        intro w0 v lsb0 z0 hgo
        obtain ⟨_, -, hgo1⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hgo1; cases heq
        exact hcl.bitfield bfFn _ _ _ _ _ _ _ _ hbf hcall
      rcases orElse_eq_some h4 with hf | hd
      · obtain ⟨_, hf1⟩ := ite_else_none_eq hf
        cases hdx : st.defs.find? x with | none => rw [hdx] at hf1; cases hf1 | some dfx =>
        rw [hdx] at hf1
        cases dfx with
        | truncVar _ _ u =>
          dsimp only at hf1; obtain ⟨_, hf2⟩ := ite_else_none_eq hf1
          cases hdu : st.defs.find? u with | none => rw [hdu] at hf2; cases hf2 | some dfu =>
          rw [hdu] at hf2
          cases dfu with
          | shiftVarImm _ sk _ _ =>
            cases sk with
            | lsr => dsimp only at hf2; exact hrun _ _ _ _ (ite_else_none_eq hf2).2
            | _ => exact none_ne_some hf2
          | _ => exact none_ne_some hf2
        | _ => exact none_ne_some hf1
      · exact hrun _ _ _ _ hd
    | _ => exact none_ne_some h2

private theorem tryShiftTestCmp_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {effCo : CmpOp} {w t : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {iz : Bool}
    (ht : tryShiftTestCmp I st effCo w t pd = some (c, cl, iz)) : NoLab I c := by
  delta tryShiftTestCmp at ht
  obtain ⟨_, ht1⟩ := ite_none_eq ht
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at ht1; cases ht1
  | some df =>
    rw [hdt] at ht1
    cases df <;> try (cases ht1; done)
    dsimp only at ht1
    obtain ⟨_, ht2⟩ := ite_none_eq ht1
    have hrun : ∀ ls u v, shiftTestRun I st (effCo == .ne) w pd ls u v = some (c, cl, iz) →
        NoLab I c := by
      intro ls u v hr
      delta shiftTestRun at hr
      obtain ⟨fn, hfn, hr1⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨_, _, _⟩, -, hr2⟩ := Option.bind_eq_some_iff.mp hr1
      obtain ⟨_, -, hr3⟩ := Option.bind_eq_some_iff.mp hr2
      obtain ⟨_, -, hr4⟩ := Option.bind_eq_some_iff.mp hr3
      obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hr4; cases heq
      exact hcl.shiftTest fn _ _ _ _ _ _ _ _ _ _ hfn hcall
    rcases orElse_eq_some ht2 with h1 | h2
    · exact hrun _ _ _ h1
    · exact hrun _ _ _ h2

private theorem cmnSumVarGo_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {effCo : CmpOp} {w x y sh0 : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {iz : Bool}
    (hs : cmnSumVarGo I st effCo w x y sh0 pd = some (c, cl, iz)) : NoLab I c := by
  delta cmnSumVarGo at hs
  cases hsh0 : !Nat.beq sh0 0
  · rw [hsh0] at hs; dsimp only at hs
    have hsh : ∀ ls u v, cmnSumShRun I st effCo w pd ls u v = some (c, cl, iz) → NoLab I c := by
      intro ls u v hr
      delta cmnSumShRun at hr
      obtain ⟨fn, hfn, hr1⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨_, _, _⟩, -, hr2⟩ := Option.bind_eq_some_iff.mp hr1
      obtain ⟨_, -, hr3⟩ := Option.bind_eq_some_iff.mp hr2
      obtain ⟨_, -, hr4⟩ := Option.bind_eq_some_iff.mp hr3
      obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hr4; cases heq
      exact hcl.shiftCmnZero fn _ _ _ _ _ _ _ _ _ _ hfn hcall
    rcases orElse_eq_some hs with h1 | hs1
    · exact hsh _ _ _ h1
    rcases orElse_eq_some hs1 with h2 | h3
    · exact hsh _ _ _ h2
    · obtain ⟨fn, hfn, h3a⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨_, -, h3b⟩ := Option.bind_eq_some_iff.mp h3a
      obtain ⟨_, -, h3c⟩ := Option.bind_eq_some_iff.mp h3b
      obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h3c; cases heq
      exact hcl.shiftCmnZero fn _ _ _ _ _ _ _ _ _ _ hfn hcall
  · rw [hsh0] at hs; dsimp only at hs
    obtain ⟨_, hs1⟩ := ite_none_eq hs
    obtain ⟨fn, hfn, hs2⟩ := Option.bind_eq_some_iff.mp hs1
    obtain ⟨_, -, hs3⟩ := Option.bind_eq_some_iff.mp hs2
    obtain ⟨_, -, hs4⟩ := Option.bind_eq_some_iff.mp hs3
    obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hs4; cases heq
    exact hcl.shiftCmnZero fn _ _ _ _ _ _ _ _ _ _ hfn hcall

private theorem tryCmnZeroCmp_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {effCo : CmpOp} {w t : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {iz : Bool}
    (hc : tryCmnZeroCmp I st effCo w t pd = some (c, cl, iz)) : NoLab I c := by
  have hcmnImm : ∀ x cImm, cmnImmGo I st effCo w x cImm pd = some (c, cl, iz) → NoLab I c := by
    intro x cImm hi
    delta cmnImmGo at hi
    obtain ⟨fn, hfn, hi1⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨_, -, hi2⟩ := Option.bind_eq_some_iff.mp hi1
    obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hi2; cases heq
    exact hcl.cmnImmZero fn _ _ _ _ _ _ _ hfn hcall
  delta tryCmnZeroCmp at hc
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at hc; cases hc
  | some df =>
    rw [hdt] at hc
    cases df <;> try (cases hc; done)
    · dsimp only at hc; exact hcmnImm _ _ (ite_else_none_eq hc).2
    · dsimp only at hc; exact cmnSumVarGo_clean hcl (ite_else_none_eq hc).2
    · rename_i op _ _
      cases op <;> try (cases hc; done)
      dsimp only at hc; exact cmnSumVarGo_clean hcl (ite_else_none_eq hc).2
    · rename_i op _ _
      cases op <;> try (cases hc; done)
      dsimp only at hc; exact hcmnImm _ _ (ite_else_none_eq hc).2

private theorem cmnNegRun_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {co : CmpOp} {w : Nat} {pd : PDst I.Reg I.VReg I.Cond .bool} {ls : Bool} {u v : Nat}
    {c : List I.Directive} {cl : FlagMask} {iz : Bool}
    (hn : cmnNegRun I st co w pd ls u v = some (c, cl, iz)) : NoLab I c := by
  delta cmnNegRun at hn
  obtain ⟨_, hn1⟩ := ite_none_eq hn
  obtain ⟨fn, hfn, hn2⟩ := Option.bind_eq_some_iff.mp hn1
  dsimp only at hn2
  cases hdv : st.defs.find? v with
  | none => rw [hdv] at hn2; cases hn2
  | some df =>
    rw [hdv] at hn2
    cases df <;> try (cases hn2; done)
    dsimp only at hn2
    obtain ⟨_, hn3⟩ := ite_none_eq hn2
    obtain ⟨_, hn4⟩ := ite_none_eq hn3
    obtain ⟨_, -, hn5⟩ := Option.bind_eq_some_iff.mp hn4
    obtain ⟨_, -, hn6⟩ := Option.bind_eq_some_iff.mp hn5
    obtain ⟨⟨_, _⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp hn6; cases heq
    exact hcl.shiftCmnNegEqNe fn _ _ _ _ _ _ _ _ _ _ hfn hcall

public theorem tryExtFuseCmp_clean {I : Isa} (hcl : LabelClean I) {st : SymState I} {co : CmpOp}
    {w : Nat} {a b : Arg VNat (.bits w)} {pd : PDst I.Reg I.VReg I.Cond .bool}
    {c : List I.Directive} {cl : FlagMask} {iz : Bool}
    (h : tryExtFuseCmp I st co w a b pd = some (c, cl, iz)) : NoLab I c := by
  delta tryExtFuseCmp at h
  obtain ⟨_, h0⟩ := ite_none_eq h; clear h
  cases a <;> cases b <;> try (cases h0; done)
  · dsimp only at h0
    rcases orElse_eq_some h0 with h1 | h2
    · exact cmnNegRun_clean hcl h1
    · exact cmnNegRun_clean hcl h2
  · dsimp only at h0
    rcases orElse_eq_some (ite_else_none_eq h0).2 with h1 | h2
    · exact tryShiftTestCmp_clean hcl h1
    · exact tryCmnZeroCmp_clean hcl h2
  · dsimp only at h0
    rcases orElse_eq_some (ite_else_none_eq h0).2 with h1 | h2
    · exact tryShiftTestCmp_clean hcl h1
    · exact tryCmnZeroCmp_clean hcl h2

end Rega
end LeanQbe.T
