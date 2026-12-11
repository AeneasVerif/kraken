module

import LeanQbe.T.CT.SmoothCT
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Core SmoothCT Omnisemantics & `PassLeakRefines` Unit Test Suite (`CtOmnisemanticsTest`)

End-to-end verification and `#assert_std3` audit of
`LeanQbe/T/CT/{Profile,Semantics,Refines,SmoothCT}`:
1. `DoitProfile` (`.portable`, `.x64Doit`, `.arm64Dit`) differentiation on `.clz`/`.cls`/`.ctz` vs
   `.popcnt`/`.udiv0`/`.fadd`/`.fneg`/`.fabs`/`.prefetch`/`.declassify`, `OpCode.isZeroLeak_iff`,
   and `ofBits_toBits` / `LeakEvent.decodePublicVal?` reconstruction across nested types.
2. Zero-overhead non-CT functional equivalence (`Func.wpCt_ignore_trace_iff`) on branching +
   variable-latency division code, plus interprocedural `Func.wpCt_shift_trace` and
   `Func.wpCt_balanced`.
3. `mapCallBrackets` Dyck balanced-parenthesis transformation (nested calls + abnormal `.exit`),
   `PassLeakRefines.refl`, `PassLeakRefines.renorm`, `PassLeakRefines.comp`, and a genuine `TFlat`
   optimization pass `pubSelectToBranchPass` converting `declassify`ed `.select` into `.jnz` proved
   sound via `PassLeakRefines.ofRel` + `LeakRel.toTransformer`.
4. Unified single-copy `Func.IsSmoothCT`, `Func.smoothCT_noninterference`, and
   `PassLeakRefines.preserves_isSmoothCT` / `PassLeakRefines.smoothCT_noninterference`.
5. Nondeterminism refinement-paradox immunity (positive secret-dependent oracle refinement &
   IEEE-754 NaN payload nondeterminism + negative unspecified/NaN declassification counterexamples).
6. Negative `secret_cannot_leak` impossibility proofs rejecting passes that convert un-declassified
   secret `.select` to `.jnz` or inject secret-dependent `.udiv0`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CtOmnisemanticsTest

open LeanQbe.T LeanQbe.T.CT

/-! ## 1. Hardware `DoitProfile`, `OpCode.leakEvents`, and `ofBits_toBits` Reconstruction -/

theorem profile_clz_portable_vs_arm64 (x : BitVec 64) :
    (OpCode.clz 64).isZeroLeak .portable = false ∧
    (OpCode.clz 64).isZeroLeak .x64Doit = false ∧
    (OpCode.clz 64).isZeroLeak .arm64Dit = true ∧
    (OpCode.clz 64).leakEvents .portable (x, ()) = [.varOp (.clz 64) [⟨64, x⟩]] ∧
    (OpCode.clz 64).leakEvents .arm64Dit (x, ()) = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem profile_popcnt_fneg_prefetch_declassify (p : BitVec 64) (b : Bool) :
    (OpCode.popcnt 64).isZeroLeak .arm64Dit = false ∧
    (OpCode.fneg f64).isZeroLeak .portable = true ∧
    (OpCode.fabs f64).isZeroLeak .portable = true ∧
    (OpCode.prefetch .t0).leakEvents .portable (p, ()) = [.prefetch p] ∧
    LeakEvent.decodePublicVal? (.pair .bool i64)
      (.publicVal (.pair .bool i64) (toBits (.pair .bool i64) (b, p))) = some (b, p) :=
  ⟨rfl, rfl, rfl, rfl, LeakEvent.decodePublicVal?_publicVal (.pair .bool i64) (b, p)⟩

/-! ## 2. Zero-Overhead `Func.wpCt_ignore_trace_iff` & Interprocedural `wpCt_shift_trace` -/

/-- Non-CT function using `.jnz`, `.udiv0`, and `.popcnt` (all total in `ObsSem.ctDefault`). -/
def nonCtBranchDiv : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ (op2 (.eq i64) (.var b) (.imm 0#64)) fun (isZero, ()) =>
    .jnz (.var isZero)
      (.let_ (op1 (.popcnt 64) (.var a)) fun (cnt, ()) => .ret (.var cnt, ()))
      (.let_ (op2 (.udiv0 64) (.var a) (.var b)) fun (q, ()) => .ret (.var q, ()))

theorem nonCtBranchDiv_wf : nonCtBranchDiv.Wf := by t_wf_reify

theorem nonCtBranchDiv_wp (Γ : Env) (a b : BitVec 64) (m : Mem 64) :
    nonCtBranchDiv.wp Γ (a, b, ()) m
      (fun (r, ()) m' => r = (if b == 0#64 then a.cpop else a / b) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, nonCtBranchDiv, wp, op1, op2, OpCode.eq, Op.wp, OpCode.wp, vals, Arg.val,
    i64, liftCmp, CmpOp.evalBits]
  constructor
  · intro h
    have hb : b = 0#64 := of_decide_eq_true h
    subst hb
    simp
  · intro h
    have hb : b ≠ 0#64 := of_decide_eq_false h
    simp [hb]

theorem nonCtBranchDiv_wpCt_roundtrip (prof : DoitProfile) (Γ : Env)
    (a b : BitVec 64) (m : Mem 64) (tr₀ : LeakTrace) :
    nonCtBranchDiv.wpCt prof (WpEnvG.ignoreTrace Γ) (a, b, ()) m tr₀
      (fun (r, ()) m' _ => r = (if b == 0#64 then a.cpop else a / b) ∧ m' = m)
      (fun _ _ _ _ _ => False) :=
  (Func.wpCt_ignore_trace_iff prof nonCtBranchDiv_wf).mpr (nonCtBranchDiv_wp Γ a b m)

/-- Interprocedural caller with a local `.group` join block and external `.call "tag"`. -/
def callerWithJoin : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (y, ()) =>
        .call "tag" (as := [i64]) (bs := [i64]) (.var y, ()) fun (z, ()) =>
        .ret (.var z, ())) .nil)
      (fun (J, ()) =>
        .let_ (op2 (.xor i64) (.var x) (.imm 7#64)) fun (x1, ()) =>
        .jump J (.var x1, ()))

theorem callerWithJoin_wf : callerWithJoin.Wf := by t_wf_reify

def tagEnv : WpEnvG LeakTrace :=
  WpEnvG.withSpec "tag" [i64] [i64] (detChoiceCallSpec [i64] i64 (fun (y, ()) _ => y + 1#64))

theorem tagEnv_ctWf : tagEnv.CtWf :=
  WpEnvG.withSpec_ctWf
    (detChoiceCallSpec_mono [i64] i64 _)
    (detChoiceCallSpec_shiftInv [i64] i64 _)
    (detChoiceCallSpec_balanced [i64] i64 _)
    WpEnvG.empty_ctWf

theorem callerWithJoin_shifted_and_balanced (x : BitVec 64) (m : Mem 64) (tr₀ : LeakTrace) :
    callerWithJoin.wpCt .portable tagEnv (x, ()) m tr₀
      (fun (r, ()) m' tr' =>
        r = (x ^^^ 7#64) + 1#64 ∧ m' = m ∧
          ∃ Δ, tr' = tr₀ ++ Δ ∧ IsRetTrace Δ ∧ Δ = [.call "tag", .retFn, .retFn])
      (fun _ _ _ _ _ => False) := by
  have hbase : callerWithJoin.wpCt .portable tagEnv (x, ()) m []
      (fun (r, ()) m' Δ =>
        r = (x ^^^ 7#64) + 1#64 ∧ m' = m ∧ Δ = [.call "tag", .retFn, .retFn])
      (fun _ _ _ _ _ => False) := by
    dsimp only [Func.wpCt, Func.wpGen, callerWithJoin, wpGen, op2, Op.wp, OpCode.wp, vals,
      Arg.val, ObsSem.ctDefault, OpCode.leakEvents]
    intro (J, ()) ⟨hJ, _⟩
    refine hJ (x ^^^ 7#64, ()) m [] ?_
    dsimp only [wpGen, vals, Arg.val, ObsSem.ctDefault, tagEnv, WpEnvG.withSpec,
      detChoiceCallSpec]
    refine ⟨fun (z, ()) m₁ tr₁ =>
        z = (x ^^^ 7#64) + 1#64 ∧ m₁ = m ∧ tr₁ = [.call "tag", .retFn],
      fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
    · simp
    · rintro ⟨z, ⟨⟩⟩ m₁ tr₁ ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  have hbal := Func.wpCt_balanced .portable tagEnv_ctWf callerWithJoin_wf (x, ()) m _ _ hbase
  have hsh : callerWithJoin.wpCt .portable tagEnv (x, ()) m (tr₀ ++ [])
      (fun (r, ()) m' tr' =>
        r = (x ^^^ 7#64) + 1#64 ∧ m' = m ∧
          ∃ Δ, tr' = tr₀ ++ Δ ∧ IsRetTrace Δ ∧ Δ = [.call "tag", .retFn, .retFn])
      (fun _ _ _ _ _ => False) :=
    (Func.wpCt_shift_trace .portable tagEnv_ctWf.shiftInv callerWithJoin_wf).mpr
      (Func.wpGen_conseq (ObsSem.ctDefault_mono .portable)
        (fun _ _ _ _ _ _ _ _ h => h) callerWithJoin_wf
        (fun (r, ()) m' Δ ⟨hret, hr, hm, hΔ⟩ => ⟨hr, hm, Δ, rfl, hret, hΔ⟩)
        (fun _ _ _ _ _ ⟨_, hf⟩ => hf) hbal)
  simpa only [List.append_nil] using hsh

/-! ## 3. `mapCallBrackets` Dyck Tests & `OpCode.declassify` Branch-Optimization Pass -/

theorem mapCallBrackets_nested_and_exit_test :
    let σCal : Sym → LeakTrace → LeakTrace
      | "inner" => fun Δ => .prefetch 64#64 :: Δ
      | "outer" => fun Δ => .prefetch 128#64 :: Δ
      | "abortFn" => fun Δ => .prefetch 256#64 :: Δ
      | _ => id
    mapCallBrackets σCal
      ([.load i64 8#64] ++
       [.call "outer", .store i64 16#64, .call "inner", .retFn, .retFn] ++
       [.call "abortFn", .exitFn "panic"]) =
      [.load i64 8#64,
       .call "outer", .prefetch 128#64, .store i64 16#64, .call "inner", .retFn, .retFn,
       .call "abortFn", .prefetch 256#64, .exitFn "panic"] := by
  intro σCal
  have hb0 : IsBalanced [.load i64 8#64] := rfl
  have hret : IsRetTrace [.store i64 16#64, .call "inner", .retFn, .retFn] :=
    ⟨[.store i64 16#64, .call "inner", .retFn], rfl, rfl⟩
  have hb1 : IsBalanced [.call "outer", .store i64 16#64, .call "inner", .retFn, .retFn] :=
    IsBalanced.call_ret "outer" hret
  have hex : IsExitTrace [.exitFn "panic"] := ⟨0, rfl⟩
  rw [mapCallBrackets_append_of_isBalanced σCal _ (hb0.append hb1),
    mapCallBrackets_append_of_isBalanced σCal _ hb0,
    mapCallBrackets_of_no_call_ret σCal (evs := [.load i64 8#64]) (fun _ h => by
      cases List.mem_singleton.mp h
      exact ⟨(fun _ hc => nomatch hc), fun hr => nomatch hr⟩),
    mapCallBrackets_call_ret σCal "outer" hret,
    mapCallBrackets_call_exit σCal "abortFn" hex]
  rfl

def matchDeclassifyBoolCode :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg K) sig → Option (Arg K .bool)
  | _, _, .declassify .bool, (c, ()) => some c
  | _, _, _, _ => none

def matchSelectVar0Code (t : Ty) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg K) sig → Option (Arg K t × Arg K t)
  | _, _, .select t', (.var 0, a, b, ()) =>
    if h : t' = t then some (h ▸ a, h ▸ b) else none
  | _, _, _, _ => none

def matchDeclassifyBool? {ts : List Ty} (op : Op K ts) : Option (Arg K .bool) :=
  matchDeclassifyBoolCode op.code op.args

def matchSelectVar0? (t : Ty) {ts : List Ty} (op : Op K ts) : Option (Arg K t × Arg K t) :=
  matchSelectVar0Code t op.code op.args

def isRetVar0 {t : Ty} : TFlat [t] → Bool
  | .ret args =>
    match args.1 with
    | .var 0 => true
    | _ => false
  | _ => false

/-- Executable `TFlat` micro-pass rewriting `pubC = declassify .bool c; r = select t pubC a b;
ret r` into `pubC = declassify .bool c; jnz pubC (ret a) (ret b)`. -/
def pubSelectToBranchFlat : {rs : List Ty} → TFlat rs → TFlat rs
  | [t], .let_ op1 (.let_ op2 k2) =>
    match matchDeclassifyBool? op1, matchSelectVar0? t op2, isRetVar0 k2 with
    | some c, some (a, b), true =>
      .let_ ⟨.declassify .bool, (c, ())⟩ (.jnz (.var 0) (.ret (a, ())) (.ret (b, ())))
    | _, _, _ => .let_ op1 (.let_ op2 k2)
  | _, tf => tf

def pubSelectToBranchPass {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (pubSelectToBranchFlat (reifyFunc f))

theorem pubSelectToBranchPass_wf {as rs : List Ty} (f : Func as rs) :
    (pubSelectToBranchPass f).Wf :=
  Func.wf_of_denote (pubSelectToBranchFlat (reifyFunc f)) rfl

private theorem matchDeclassifyBool?_eq_some {ts : List Ty} {op : Op K ts} {c : Arg K .bool}
    (h : matchDeclassifyBool? op = some c) :
    ∃ hts : ts = [.bool], hts ▸ op = (⟨.declassify .bool, (c, ())⟩ : Op K [.bool]) := by
  rcases op with ⟨code, args⟩
  dsimp only [matchDeclassifyBool?] at h
  cases code with
  | declassify td =>
    cases td with
    | bool =>
      rcases args with ⟨c', ⟨⟩⟩
      dsimp only [matchDeclassifyBoolCode] at h
      cases h
      exact ⟨rfl, rfl⟩
    | _ => simp [matchDeclassifyBoolCode] at h
  | _ => simp [matchDeclassifyBoolCode] at h

private theorem matchSelectVar0?_eq_some (t : Ty) {ts : List Ty} {op : Op K ts} {a b : Arg K t}
    (h : matchSelectVar0? t op = some (a, b)) :
    ∃ hts : ts = [t], hts ▸ op = (⟨.select t, (.var 0, a, b, ())⟩ : Op K [t]) := by
  rcases op with ⟨code, args⟩
  dsimp only [matchSelectVar0?] at h
  cases code with
  | select t' =>
    rcases args with ⟨c0, a', b', ⟨⟩⟩
    cases c0 with
    | var idx =>
      cases idx with
      | zero =>
        dsimp only [matchSelectVar0Code] at h
        by_cases ht : t' = t
        · subst ht
          simp only [↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · simp only [ht, ↓reduceDIte] at h
          nomatch h
      | succ _ => simp [matchSelectVar0Code] at h
    | imm _ => simp [matchSelectVar0Code] at h
  | _ => simp [matchSelectVar0Code] at h

private theorem isRetVar0_eq_true {t : Ty} {k : TFlat [t]} (h : isRetVar0 k = true) :
    k = .ret (.var 0, ()) := by
  cases k with
  | ret args =>
    rcases args with ⟨r0, ⟨⟩⟩
    cases r0 with
    | var idx =>
      cases idx with
      | zero => rfl
      | succ _ => nomatch h
    | imm _ => nomatch h
  | _ => nomatch h

private theorem castTy_self {V : Ty → Type} (t : Ty) (v : V t) : castTy t t v = some v := by
  induction t with
  | bool => rfl
  | bits _ | float _ => dsimp only [castTy]; simp
  | pair a b _ _ =>
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq1 =>
      cases h2 : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq2 =>
        have h1' : heq1 = rfl := rfl
        have h2' : heq2 = rfl := rfl
        rw [h1', h2']

private theorem wpCt_denote_declassify_select_ret0 (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {t : Ty} (Q : PostG LeakTrace [t]) (X : XPostG LeakTrace)
    (c : Arg K .bool) (a b : Arg K t) (vs : List ((s : Ty) × Val s)) (m : Mem 64)
    (h : wpGen (ObsSem.ctDefault prof) Γ Q X
      (denote Val (ContG LeakTrace)
        (.let_ ⟨.declassify .bool, (c, ())⟩
          (.let_ ⟨.select t, (.var 0, a, b, ())⟩ (.ret (.var 0, ()))))
        vs []) m []) :
    ∃ (vc : Arg Val .bool) (va vb : Arg Val t),
      denoteArg vs c = some vc ∧
      denoteArg (⟨.bool, vc.val⟩ :: vs) a = some va ∧
      denoteArg (⟨.bool, vc.val⟩ :: vs) b = some vb ∧
      Q (if vc.val = true then va.val else vb.val, ()) m
        [.publicVal .bool (toBits .bool vc.val), .retFn] := by
  dsimp only [denote, denoteArgs] at h
  cases hdc : denoteArg vs c with
  | none => rw [hdc] at h; exact False.elim h
  | some vc =>
    rw [hdc] at h
    dsimp only [wpGen, Op.wp, OpCode.wp, vals, ObsSem.ctDefault, OpCode.leakEvents, pushTup] at h
    have h0 : denoteArg (⟨.bool, vc.val⟩ :: vs) (.var 0) = some (.var vc.val) := rfl
    rw [h0] at h
    cases hda : denoteArg (⟨.bool, vc.val⟩ :: vs) a with
    | none => rw [hda] at h; exact False.elim h
    | some va =>
      rw [hda] at h
      cases hdb : denoteArg (⟨.bool, vc.val⟩ :: vs) b with
      | none => rw [hdb] at h; exact False.elim h
      | some vb =>
        rw [hdb] at h
        refine ⟨vc, va, vb, rfl, hda, hdb, ?_⟩
        generalize hb : vc.val = bv at h ⊢
        dsimp only [wpGen, Op.wp, OpCode.wp, vals, Arg.val, ObsSem.ctDefault, OpCode.leakEvents,
          pushTup, denoteArg, lookupV, listGet?] at h
        rw [castTy_self] at h
        dsimp only [wpGen, vals, Arg.val, ObsSem.ctDefault] at h
        cases bv <;> simpa [Arg.val] using h

/-- `pubSelectToBranchPass` satisfies `PassLeakRefines` across all `DoitProfile`s via
`PassLeakRefines.ofRel` (`LeakRel.toTransformer` + `LeakEvent.publicVal_toBits_inj`). -/
theorem pubSelectToBranchPass_leakRefines (prof : DoitProfile) :
    PassLeakRefines prof pubSelectToBranchPass := by
  refine PassLeakRefines.ofRel fun {as rs} f hf σCal => ?_
  match rs, f, hf with
  | [], f, hf =>
    refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
      fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
    refine (Func.renorm_wpCt_iff prof hf).mpr
      (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
    exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
      (fun _ _ _ _ _ _ _ _ h => h) hf
      (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
  | _ :: _ :: _, f, hf =>
    refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
      fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
    refine (Func.renorm_wpCt_iff prof hf).mpr
      (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
    exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
      (fun _ _ _ _ _ _ _ _ h => h) hf
      (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
  | [t], f, hf =>
    cases htf : reifyFunc f with
    | let_ op1 k1 =>
      cases k1 with
      | let_ op2 k2 =>
        cases hm1 : matchDeclassifyBool? op1 with
        | some c =>
          cases hm2 : matchSelectVar0? t op2 with
          | some ab =>
            rcases ab with ⟨a, b⟩
            cases hm3 : isRetVar0 k2 with
            | true =>
              let R : LeakTrace → LeakTrace → Prop := fun s tgt =>
                ∃ bv : Bool,
                  s = [.publicVal .bool (toBits .bool bv), .retFn] ∧
                  tgt = [.publicVal .bool (toBits .bool bv), .branch bv, .retFn]
              have hdet : ∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂ := by
                rintro s _ _ ⟨b₁, hs₁, rfl⟩ ⟨b₂, hs₂, rfl⟩
                have heq := hs₁.symm.trans hs₂
                injection heq with hpub _
                cases LeakEvent.publicVal_toBits_inj.mp hpub
                rfl
              refine ⟨R, hdet, fun Γ _ xs m tr₀ Q X hsrc => ?_⟩
              have hsrc' := (Func.renorm_wpCt_iff prof hf).mpr hsrc
              dsimp only [pubSelectToBranchPass, Func.renorm, Func.wpCt, Func.wpGen,
                denoteFunc] at hsrc' ⊢
              rw [htf] at hsrc' ⊢
              dsimp only [pubSelectToBranchFlat]
              rw [hm1, hm2, hm3]
              obtain ⟨rfl, rfl⟩ := matchDeclassifyBool?_eq_some hm1
              obtain ⟨rfl, rfl⟩ := matchSelectVar0?_eq_some t hm2
              have hk2 := isRetVar0_eq_true hm3
              subst hk2
              obtain ⟨vc, va, vb, hdc, hda, hdb, hsel⟩ :=
                wpCt_denote_declassify_select_ret0 prof Γ _ _ c a b (pushTup xs []) m hsrc'
              dsimp only [denote, denoteArgs]
              rw [hdc]
              dsimp only [wpGen, Op.wp, OpCode.wp, vals, ObsSem.ctDefault, OpCode.leakEvents,
                pushTup, denote, denoteArgs]
              have hlook0 :
                  denoteArg (⟨.bool, vc.val⟩ :: pushTup xs []) (.var 0) = some (.var vc.val) :=
                rfl
              rw [hlook0, hda, hdb]
              have hv0 : (Arg.var vc.val).val = vc.val := rfl
              dsimp only [wpGen, vals, ObsSem.ctDefault]
              rw [hv0]
              refine ⟨fun ht => ?_, fun hf_c => ?_⟩
              · have hq := hsel [.publicVal .bool (toBits .bool vc.val), .branch vc.val, .retFn]
                  ⟨vc.val, rfl, rfl⟩
                simpa [ht, List.append_assoc] using hq
              · have hq := hsel [.publicVal .bool (toBits .bool vc.val), .branch vc.val, .retFn]
                  ⟨vc.val, rfl, rfl⟩
                simpa [hf_c, List.append_assoc] using hq
            | false =>
              refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
                fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
                fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
              have hid : pubSelectToBranchFlat (reifyFunc f) = reifyFunc f := by
                rw [htf]; dsimp only [pubSelectToBranchFlat]; rw [hm1, hm2, hm3]
              change (denoteFunc (pubSelectToBranchFlat (reifyFunc f))).wpCt prof (Γ.mapLeak σCal)
                xs m tr₀ Q X
              rw [hid]
              refine (Func.renorm_wpCt_iff prof hf).mpr
                (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
              exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
                (fun _ _ _ _ _ _ _ _ h => h) hf
                (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
          | none =>
            refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
              fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
              fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
            have hid : pubSelectToBranchFlat (reifyFunc f) = reifyFunc f := by
              rw [htf]; dsimp only [pubSelectToBranchFlat]; rw [hm1, hm2]
            change (denoteFunc (pubSelectToBranchFlat (reifyFunc f))).wpCt prof (Γ.mapLeak σCal)
              xs m tr₀ Q X
            rw [hid]
            refine (Func.renorm_wpCt_iff prof hf).mpr
              (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
            exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
              (fun _ _ _ _ _ _ _ _ h => h) hf
              (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
        | none =>
          refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
            fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
            fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
          have hid : pubSelectToBranchFlat (reifyFunc f) = reifyFunc f := by
            rw [htf]; dsimp only [pubSelectToBranchFlat]; rw [hm1]
          change (denoteFunc (pubSelectToBranchFlat (reifyFunc f))).wpCt prof (Γ.mapLeak σCal)
            xs m tr₀ Q X
          rw [hid]
          refine (Func.renorm_wpCt_iff prof hf).mpr
            (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
          exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
            (fun _ _ _ _ _ _ _ _ h => h) hf
            (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
      | _ =>
        refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
          fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
          fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
        have hid : pubSelectToBranchFlat (reifyFunc f) = reifyFunc f := by rw [htf]; rfl
        change (denoteFunc (pubSelectToBranchFlat (reifyFunc f))).wpCt prof (Γ.mapLeak σCal)
          xs m tr₀ Q X
        rw [hid]
        refine (Func.renorm_wpCt_iff prof hf).mpr
          (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
        exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
          (fun _ _ _ _ _ _ _ _ h => h) hf
          (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc
    | _ =>
      refine ⟨fun s tgt => tgt = mapCallBrackets σCal s,
        fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
        fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
      have hid : pubSelectToBranchFlat (reifyFunc f) = reifyFunc f := by rw [htf]; rfl
      change (denoteFunc (pubSelectToBranchFlat (reifyFunc f))).wpCt prof (Γ.mapLeak σCal)
        xs m tr₀ Q X
      rw [hid]
      refine (Func.renorm_wpCt_iff prof hf).mpr
        (Func.wpCt_mapCallBrackets prof σCal hΓ hf ?_)
      exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
        (fun _ _ _ _ _ _ _ _ h => h) hf
        (fun _ _ _ hq => hq _ rfl) (fun _ _ _ _ _ hx => hx _ rfl) hsrc

/-- Two-stage composed pipeline `pubSelectToBranchPass ∘ Func.renorm` certified via
`PassLeakRefines.comp`. -/
theorem renorm_then_pubSelectToBranch_leakRefines (prof : DoitProfile) :
    PassLeakRefines prof (fun f => pubSelectToBranchPass (Func.renorm f)) :=
  PassLeakRefines.comp
    (fun f _ => Func.wf_of_denote (reifyFunc f) rfl)
    (PassLeakRefines.renorm prof)
    (pubSelectToBranchPass_leakRefines prof)

/-- Concrete `declassify`ed mux rewritten into a branch by `pubSelectToBranchPass`. -/
def declassifiedMux : Func [.bool, i64, i64] [i64] :=
  fun _ _ (c, a, b, ()) =>
    .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
    .let_ (op3 (.select i64) (.var pubC) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())

theorem declassifiedMux_wf : declassifiedMux.Wf := by t_wf_reify

theorem declassifiedMux_rewrites_to_jnz :
    pubSelectToBranchPass declassifiedMux =
      fun _ _ (c, a, b, ()) =>
        .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
        .jnz (.var pubC) (.ret (.var a, ())) (.ret (.var b, ())) := by
  t_kernel_rfl

theorem declassifiedMux_isSmoothCT (prof : DoitProfile) (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := Bool) (Sec := BitVec 64 × BitVec 64) prof Γ declassifiedMux
      (fun c (a, b) => (c, a, b, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun c (a, b) (r, ()) m' => r = (if c then a else b) ∧ m' = m₀)
      (fun c => [.publicVal .bool (toBits .bool c), .retFn]) := by
  rintro c ⟨a, b⟩ tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, declassifiedMux, wpGen, op1, op3, Op.wp, OpCode.wp, vals,
    Arg.val, ObsSem.ctDefault, OpCode.leakEvents]
  exact ⟨⟨rfl, rfl⟩, by simp⟩

/-- `pubSelectToBranchPass` preserves `Func.IsSmoothCT` on `declassifiedMux` even though it
genuinely replaced `.select` with `.jnz`! -/
theorem declassifiedMux_compiled_isSmoothCT (prof : DoitProfile) (m₀ : Mem 64) :
    ∃ σ : LeakTrace → LeakTrace,
      Func.IsSmoothCT (Pub := Bool) (Sec := BitVec 64 × BitVec 64) prof
        (WpEnvG.empty.mapLeak (fun _ => id))
        (pubSelectToBranchPass (Func.renorm declassifiedMux))
        (fun c (a, b) => (c, a, b, ()))
        (fun _ _ => m₀)
        (fun _ _ => True)
        (fun c (a, b) (r, ()) m' => r = (if c then a else b) ∧ m' = m₀)
        (σ ∘ fun c => [.publicVal .bool (toBits .bool c), .retFn]) :=
  PassLeakRefines.preserves_isSmoothCT (renorm_then_pubSelectToBranch_leakRefines prof)
    WpEnvG.empty_ctWf declassifiedMux_wf (fun _ => id)
    (declassifiedMux_isSmoothCT prof WpEnvG.empty m₀)

/-! ## 4. Unified `Func.IsSmoothCT` & Compiled 2-Run Noninterference on Secret Crypto Mux -/

/-- Branchless CT swap-and-mask kernel with a public prefetch address and 4 secret inputs. -/
def ctPrefetchMuxMask : Func [i64, .bool, i64, i64, i64] [i64] :=
  fun _ _ (pubPtr, secBit, secA, secB, secKey, ()) =>
    .let_ (op1 (.prefetch .t0) (.var pubPtr)) fun () =>
    .let_ (op3 (.select i64) (.var secBit) (.var secA) (.var secB)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var secKey)) fun (out, ()) =>
    .ret (.var out, ())

theorem ctPrefetchMuxMask_wf : ctPrefetchMuxMask.Wf := by t_wf_reify

theorem ctPrefetchMuxMask_isSmoothCT (prof : DoitProfile) (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsSmoothCT
      (Pub := BitVec 64)
      (Sec := Bool × BitVec 64 × BitVec 64 × BitVec 64)
      prof Γ ctPrefetchMuxMask
      (fun ptr (c, a, b, k) => (ptr, c, a, b, k, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (c, a, b, k) (r, ()) m' => r = (if c then a else b) ^^^ k ∧ m' = m₀)
      (fun ptr => [.prefetch ptr, .retFn]) := by
  rintro ptr ⟨c, a, b, k⟩ tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, ctPrefetchMuxMask, wpGen, op1, op2, op3, Op.wp, OpCode.wp,
    vals, Arg.val, i64, lift2, ObsSem.ctDefault, OpCode.leakEvents]
  exact ⟨⟨rfl, rfl⟩, by simp⟩

theorem ctPrefetchMuxMask_to_wp (Γ₀ : Env) (ptr : BitVec 64)
    (sec : Bool × BitVec 64 × BitVec 64 × BitVec 64) (m₀ : Mem 64) :
    ctPrefetchMuxMask.wp Γ₀ (ptr, sec.1, sec.2.1, sec.2.2.1, sec.2.2.2, ()) m₀
      (fun (r, ()) m' => r = (if sec.1 then sec.2.1 else sec.2.2.1) ^^^ sec.2.2.2 ∧ m' = m₀)
      (fun _ _ _ _ => False) :=
  Func.IsSmoothCT.to_wp ctPrefetchMuxMask_wf
    (ctPrefetchMuxMask_isSmoothCT .portable (WpEnvG.ignoreTrace Γ₀) m₀)
    (pub := ptr) (sec := sec) trivial

theorem ctPrefetchMuxMask_compiled_noninterference (prof : DoitProfile) (ptr : BitVec 64)
    (s₁ s₂ : Bool × BitVec 64 × BitVec 64 × BitVec 64) (m₀ : Mem 64) :
    ∃ L : LeakTrace,
      (pubSelectToBranchPass ctPrefetchMuxMask).wpCt prof
        (WpEnvG.empty.mapLeak (fun _ => id))
        (ptr, s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2, ()) m₀ []
        (fun (r, ()) m' tr' =>
          (r = (if s₁.1 then s₁.2.1 else s₁.2.2.1) ^^^ s₁.2.2.2 ∧ m' = m₀) ∧ tr' = [] ++ L)
        (fun _ _ _ _ _ => False) ∧
      (pubSelectToBranchPass ctPrefetchMuxMask).wpCt prof
        (WpEnvG.empty.mapLeak (fun _ => id))
        (ptr, s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, ()) m₀ []
        (fun (r, ()) m' tr' =>
          (r = (if s₂.1 then s₂.2.1 else s₂.2.2.1) ^^^ s₂.2.2.2 ∧ m' = m₀) ∧ tr' = [] ++ L)
        (fun _ _ _ _ _ => False) :=
  PassLeakRefines.smoothCT_noninterference (pubSelectToBranchPass_leakRefines prof)
    WpEnvG.empty_ctWf ctPrefetchMuxMask_wf (fun _ => id)
    (ctPrefetchMuxMask_isSmoothCT prof WpEnvG.empty m₀) (pub := ptr) trivial trivial []

/-! ## 5. Nondeterminism Refinement-Paradox Immunity (Positive & Negative Tests) -/

/-- CT kernel calling an unspecified scratch oracle `"pick_scratch"` with secret `sec`,
canceling the scratch value without leaking it (`(scratch &&& 0) ^^^ (sec ^^^ key)`). -/
def ctWithUnspecScratch : Func [i64, i64] [i64] :=
  fun _ _ (sec, key, ()) =>
    .call "pick_scratch" (as := [i64]) (bs := [i64]) (.var sec, ()) fun (scr, ()) =>
    .let_ (op2 (.and i64) (.var scr) (.imm 0#64)) fun (zeroed, ()) =>
    .let_ (op2 (.xor i64) (.var sec) (.var key)) fun (masked, ()) =>
    .let_ (op2 (.xor i64) (.var zeroed) (.var masked)) fun (out, ()) =>
    .ret (.var out, ())

theorem ctWithUnspecScratch_wf : ctWithUnspecScratch.Wf := by t_wf_reify

theorem ctWithUnspecScratch_isSmoothCT (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := Unit) (Sec := BitVec 64 × BitVec 64) .portable
      (WpEnvG.withSpec "pick_scratch" [i64] [i64] (unspecCallSpec [i64] i64 (fun _ => True)))
      ctWithUnspecScratch
      (fun _ (sec, key) => (sec, key, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (sec, key) (r, ()) m' => r = sec ^^^ key ∧ m' = m₀)
      (fun _ => [.call "pick_scratch", .retFn, .retFn]) := by
  rintro _ ⟨sec, key⟩ tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, ctWithUnspecScratch, wpGen, vals, Arg.val, ObsSem.ctDefault,
    WpEnvG.withSpec, unspecCallSpec]
  refine ⟨fun (scr, ()) m₁ tr₁ =>
      (∃ v : BitVec 64, scr = v) ∧ m₁ = m₀ ∧ tr₁ = tr₀ ++ [.call "pick_scratch", .retFn],
    fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
  · simp only [eq_self, and_self, ↓reduceDIte]
    intro v _
    exact ⟨⟨v, rfl⟩, trivial, by simp [List.append_assoc]⟩
  · rintro ⟨scr, ⟨⟩⟩ m₁ tr₁ ⟨⟨v, rfl⟩, rfl, rfl⟩
    dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, i64, lift2, ObsSem.ctDefault,
      OpCode.leakEvents]
    exact ⟨⟨by simp, rfl⟩, by simp⟩

/-- Refining `"pick_scratch"` with a **secret-dependent** deterministic value
`sec ^^^ 0xdeadbeef_cafebabe#64` preserves `Func.IsSmoothCT` with the exact same `pubLeak`! -/
theorem ctWithUnspecScratch_secret_refined_isSmoothCT (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := Unit) (Sec := BitVec 64 × BitVec 64) .portable
      (WpEnvG.withSpec "pick_scratch" [i64] [i64]
        (detChoiceCallSpec [i64] i64 (fun (s, ()) _ => s ^^^ 0xdeadbeef_cafebabe#64)))
      ctWithUnspecScratch
      (fun _ (sec, key) => (sec, key, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (sec, key) (r, ()) m' => r = sec ^^^ key ∧ m' = m₀)
      (fun _ => [.call "pick_scratch", .retFn, .retFn]) :=
  unspec_secret_refinement_preserves_isSmoothCT (fun _ _ => trivial) "pick_scratch"
    ctWithUnspecScratch_wf (ctWithUnspecScratch_isSmoothCT m₀)

/-- Positive IEEE-754 NaN payload nondeterminism test: executing `.fadd f64` on public NaN inputs
alongside branchless secret selection satisfies `Func.IsSmoothCT` across all NaN payloads. -/
def ctPublicNanWithSecretMux : Func [f64, f64, .bool, i64, i64] [i64] :=
  fun _ _ (px, py, c, a, b, ()) =>
    .let_ (op2 (.fadd f64) (.var px) (.var py)) fun (_nanVal, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (res, ()) =>
    .ret (.var res, ())

theorem ctPublicNanWithSecretMux_isSmoothCT (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsSmoothCT
      (Pub := BitVec 64 × BitVec 64)
      (Sec := Bool × BitVec 64 × BitVec 64)
      .portable Γ ctPublicNanWithSecretMux
      (fun (px, py) (c, a, b) => (px, py, c, a, b, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ (c, a, b) (r, ()) m' => r = (if c then a else b) ∧ m' = m₀)
      (fun (px, py) => [.varOp (.fadd f64) [⟨64, px⟩, ⟨64, py⟩], .retFn]) := by
  rintro ⟨px, py⟩ ⟨c, a, b⟩ tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, ctPublicNanWithSecretMux, wpGen, op2, op3, Op.wp, OpCode.wp,
    vals, Arg.val, f64, liftFloatRel2, floatResultWp,
    ObsSem.ctDefault, OpCode.leakEvents, toBits]
  by_cases hnan : (Float.Model.UnpackedFloat.add Fmt.d.format (unpackFloat Fmt.d px)
      (unpackFloat Fmt.d py)).isNaN = true
  · simp only [hnan, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append]
    intro _ _
    exact ⟨⟨rfl, trivial⟩, trivial⟩
  · simp only [hnan, List.append_nil, List.append_assoc, List.singleton_append]
    exact ⟨⟨rfl, trivial⟩, trivial⟩

/-- Secret-dependent NaN payload selection (`qNaNPos` vs `qNaNNeg` controlled by `secBit : Bool`)
remains valid under `floatResultWp_nan_secret_refine` across `f64`. -/
theorem nan_secret_payload_pick_valid (x y : BitVec 64) (hx : isFloatNaN .d x = true)
    (secBit : Bool)
    (hwp : floatResultWp .d
      (Float.Model.UnpackedFloat.add Fmt.d.format (unpackFloat .d x) (unpackFloat .d y))
      (fun r => isFloatNaN .d r = true)) :
    isFloatNaN .d (if secBit then Fmt.qNaNPos .d else Fmt.qNaNNeg .d) = true := by
  refine @floatResultWp_nan_secret_refine Bool .d
    (Float.Model.UnpackedFloat.add Fmt.d.format (unpackFloat .d x) (unpackFloat .d y))
    (Fmt.add_isNaN_of_left .d y hx)
    (fun b => if b then Fmt.qNaNPos .d else Fmt.qNaNNeg .d)
    (fun b => ?_) _ hwp secBit
  cases b
  · exact Fmt.isFloatNaN_qNaNNeg .d
  · exact Fmt.isFloatNaN_qNaNPos .d

/-- Negative counterexample 1: declassifying an unspecified 64-bit oracle output fails `IsSmoothCT`
for every `pubLeak`. -/
theorem neg_unspec_declassify_rejected (m₀ : Mem 64)
    (pubLeak : Unit → LeakTrace)
    (funcPost : Unit → Unit → Tup Val [i64] → Mem 64 → Prop) :
    ¬ Func.IsSmoothCT .portable
        (WpEnvG.withSpec "pick_u64" [] [i64] (unspecCallSpec [] i64 (fun _ => True)))
        (unspecDeclassifyFn "pick_u64" i64)
        (fun _ _ => ()) (fun _ _ => m₀) (fun _ _ => True) funcPost pubLeak :=
  unspec_declassify_not_isSmoothCT "pick_u64" (v₁ := 0#64) (v₂ := 1#64)
    trivial trivial (by decide) WpEnvG.empty (pub := ()) (sec := ()) trivial

/-- Negative counterexample 2: declassifying an IEEE-754 `f64` NaN sum fails `IsSmoothCT` for
every `pubLeak`. -/
theorem neg_float_nan_declassify_rejected (Γ : WpEnvG LeakTrace) (m₀ : Mem 64)
    (pubLeak : Unit → LeakTrace)
    (funcPost : Unit → Unit → Tup Val [f64] → Mem 64 → Prop) :
    ¬ Func.IsSmoothCT .portable Γ (floatDeclassifyAddFn .d)
        (fun _ _ => (Fmt.qNaNPos .d, Fmt.qNaNPos .d, ()))
        (fun _ _ => m₀) (fun _ _ => True) funcPost pubLeak :=
  float_nan_declassify_not_isSmoothCT .d Γ (pub := ()) (sec := ()) trivial
    (Fmt.add_isNaN_of_left .d (Fmt.qNaNPos .d) (Fmt.isFloatNaN_qNaNPos .d))

/-! ## 6. Negative `secret_cannot_leak` Pass Impossibility Proofs -/

/-- Buggy pass 1: rewrites un-declassified `ctSelectEq0` into `branchSelectEq0` (leaking `sec == 0`
via `.branch`). -/
def badSecretSelectPass {as rs : List Ty} (f : Func as rs) : Func as rs :=
  if h : as = [i64, i64, i64] ∧ rs = [i64] then
    h.1 ▸ h.2 ▸ branchSelectEq0
  else
    f

theorem neg_badSecretSelectPass_not_leakRefines (prof : DoitProfile) :
    ¬ PassLeakRefines prof badSecretSelectPass :=
  secret_select_to_branch_not_passLeakRefines prof badSecretSelectPass rfl

/-- Target of buggy pass 2: injects a dead variable-latency `.udiv0 64` on un-declassified `sec`. -/
def secretDivSelectEq0 : Func [i64, i64, i64] [i64] :=
  fun _ _ (sec, a, b, ()) =>
    .let_ (op2 (.udiv0 64) (.var sec) (.imm 3#64)) fun _dead =>
    .let_ (op2 (.eq i64) (.var sec) (.imm 0#64)) fun (isZero, ()) =>
    .let_ (op3 (.select i64) (.var isZero) (.var a) (.var b)) fun (res, ()) =>
    .ret (.var res, ())

def badInjectSecretDivPass {as rs : List Ty} (f : Func as rs) : Func as rs :=
  if h : as = [i64, i64, i64] ∧ rs = [i64] then
    h.1 ▸ h.2 ▸ secretDivSelectEq0
  else
    f

/-- Buggy pass 2 is provably rejected by `secret_cannot_leak_eq`: even a *dead* hardware `.udiv0`
on an un-declassified secret emits operand-dependent `.varOp` leakage! -/
theorem neg_badInjectSecretDivPass_not_leakRefines (prof : DoitProfile) :
    ¬ PassLeakRefines prof badInjectSecretDivPass := by
  have hct := ctSelectEq0_isSmoothCT prof WpEnvG.empty (∅ : Mem 64)
  refine secret_cannot_leak_eq WpEnvG.empty_ctWf ctSelectEq0_wf (fun _ => id) hct
    (pub := (10#64, 20#64)) (sec₁ := 0#64) (sec₂ := 1#64) trivial trivial
    (L₁ := [.varOp (.udiv0 64) [⟨64, 0#64⟩, ⟨64, 3#64⟩], .retFn])
    (L₂ := [.varOp (.udiv0 64) [⟨64, 1#64⟩, ⟨64, 3#64⟩], .retFn])
    (by decide) ?_ ?_
  · intro L h
    change secretDivSelectEq0.wpCt prof _ _ _ _ _ _ at h
    dsimp only [Func.wpCt, Func.wpGen, secretDivSelectEq0, wpGen, op2, op3, OpCode.eq, Op.wp,
      OpCode.wp, vals, Arg.val, i64, liftCmp, CmpOp.evalBits, ObsSem.ctDefault,
      OpCode.leakEvents] at h
    simp only [List.nil_append, List.append_nil, List.singleton_append] at h
    exact h.2.symm
  · intro L h
    change secretDivSelectEq0.wpCt prof _ _ _ _ _ _ at h
    dsimp only [Func.wpCt, Func.wpGen, secretDivSelectEq0, wpGen, op2, op3, OpCode.eq, Op.wp,
      OpCode.wp, vals, Arg.val, i64, liftCmp, CmpOp.evalBits, ObsSem.ctDefault,
      OpCode.leakEvents] at h
    simp only [List.nil_append, List.append_nil, List.singleton_append] at h
    exact h.2.symm

/-! ## 6b. Audit R65 `P1-1`: `ObsSem.ctDefault` / `Func.wpCt` Leaks `callTable` Index -/

/-- Duplicate-target table `⟨"t", ["f", "f"]⟩` dispatching on `idx` under `ObsSem.ctDefault`. -/
def dupTableDispatchCtFn : Func [i32] [i64] :=
  fun _ _ (idx, ()) =>
    .callTable ⟨"t", ["f", "f"]⟩ (as := []) (bs := [i64]) (.var idx) () fun (r, ()) =>
      .ret (.var r, ())

/-- Minimal `CtWf`-style callee spec for `"f"` returning `0#64` with trace delta `[.retFn]`. -/
def dupTableCtDefaultEnv : WpEnvG LeakTrace where
  call f as bs :=
    if h : f = "f" ∧ as = [] ∧ bs = [i64] then
      h.2.1 ▸ h.2.2 ▸ fun () m tr Q _ => Q (0#64, ()) m (tr ++ [.retFn])
    else fun _ _ _ _ _ => False

/-- Audit R65 `P1-1` regression under `ObsSem.ctDefault` (`Func.wpCt`): duplicate-target table
`⟨"t", ["f", "f"]⟩` with secret index `idx ∈ {0#32, 1#32}` produces distinct leakage traces
`[.callTable "t" 0#32, .call "f", .retFn, .retFn]` vs
`[.callTable "t" 1#32, .call "f", .retFn, .retFn]` and cannot satisfy a secret-independent trace. -/
theorem dupTableDispatch_secret_idx_not_wpCt_ct (prof : DoitProfile) (m₀ : Mem 64) :
    ¬ ∃ L : LeakTrace,
        dupTableDispatchCtFn.wpCt prof dupTableCtDefaultEnv (0#32, ()) m₀ []
          (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        dupTableDispatchCtFn.wpCt prof dupTableCtDefaultEnv (1#32, ()) m₀ []
          (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) := by
  rintro ⟨L, h0, h1⟩
  dsimp only [Func.wpCt, Func.wpGen, dupTableDispatchCtFn, wpGen, Arg.val, vals,
    ObsSem.ctDefault, dupTableCtDefaultEnv] at h0 h1
  rcases h0 with ⟨f0, hf0, P0, E0, hsp0, hk0, _⟩
  rcases h1 with ⟨f1, hf1, P1, E1, hsp1, hk1, _⟩
  have hf0' : f0 = "f" := Option.some.inj (by simpa using hf0.symm)
  have hf1' : f1 = "f" := Option.some.inj (by simpa using hf1.symm)
  subst hf0'; subst hf1'
  simp only [List.nil_append] at hsp0 hsp1
  have eq0 := hk0 (0#64, ()) m₀ _ hsp0
  have eq1 := hk1 (0#64, ()) m₀ _ hsp1
  simp only [List.cons_append, List.nil_append] at eq0 eq1
  have hne : ([LeakEvent.callTable "t" 0#32, .call "f", .retFn, .retFn] : LeakTrace) ≠
      [.callTable "t" 1#32, .call "f", .retFn, .retFn] := by decide
  exact hne (eq0.trans eq1.symm)

/-! ## 7. `#assert_std3` Assurance Audit (`<= std3` Across All Headline & Test Theorems) -/

-- `LeanQbe.T.CT.Profile`
#assert_std3 LeanQbe.T.CT.ofBits_toBits
#assert_std3 LeanQbe.T.CT.toBits_inj
#assert_std3 LeanQbe.T.CT.LeakEvent.decodePublicVal?_publicVal
#assert_std3 LeanQbe.T.CT.LeakEvent.publicVal_toBits_inj
#assert_std3 LeanQbe.T.OpCode.leakEvents_eq_nil_of_isZeroLeak
#assert_std3 LeanQbe.T.OpCode.isZeroLeak_iff
#assert_std3 LeanQbe.T.OpCode.isZeroLeak_of_portable
#assert_std3 LeanQbe.T.OpCode.leakEvents_no_call_ret

-- `LeanQbe.T.CT.Semantics`
#assert_std3 LeanQbe.T.ObsSem.ctDefault_mono
#assert_std3 LeanQbe.T.ObsSem.ctDefault_frameInv_true
#assert_std3 LeanQbe.T.Func.renorm_wpCt_iff
#assert_std3 LeanQbe.T.Func.wpCt_ignore_trace_iff
#assert_std3 LeanQbe.T.Func.wpCt_shift_trace
#assert_std3 LeanQbe.T.Func.wpCt_shiftInv
#assert_std3 LeanQbe.T.Func.wpCt_mono
#assert_std3 LeanQbe.T.Func.wpCt_balanced
#assert_std3 LeanQbe.T.WpEnvG.empty_ctWf
#assert_std3 LeanQbeTest.T.CtOmnisemanticsTest.dupTableDispatch_secret_idx_not_wpCt_ct

-- `LeanQbe.T.CT.Refines`
#assert_std3 LeanQbe.T.SpecG.mapLeak_shiftInv
#assert_std3 LeanQbe.T.WpEnvG.mapLeak_shiftInv
#assert_std3 LeanQbe.T.SpecG.mapLeak_comp
#assert_std3 LeanQbe.T.WpEnvG.mapLeak_comp
#assert_std3 LeanQbe.T.WpEnvG.mapLeak_id_refines
#assert_std3 LeanQbe.T.CT.mapCallBrackets_append_of_isBalanced
#assert_std3 LeanQbe.T.CT.mapCallBrackets_call_ret
#assert_std3 LeanQbe.T.CT.mapCallBrackets_call_exit
#assert_std3 LeanQbe.T.CT.mapCallBrackets_id
#assert_std3 LeanQbe.T.Func.wpCt_mapCallBrackets
#assert_std3 LeanQbe.T.CT.PassLeakRefines.refl
#assert_std3 LeanQbe.T.CT.PassLeakRefines.renorm
#assert_std3 LeanQbe.T.CT.PassLeakRefines.comp
#assert_std3 LeanQbe.T.CT.LeakRel.toTransformer
#assert_std3 LeanQbe.T.CT.LeakRel.toTransformer_spec
#assert_std3 LeanQbe.T.CT.PassLeakRefines.ofRel

-- `LeanQbe.T.CT.SmoothCT`
#assert_std3 LeanQbe.T.Func.IsSmoothCT.to_wp
#assert_std3 LeanQbe.T.Func.IsSmoothCT.refine_env
#assert_std3 LeanQbe.T.Func.smoothCT_noninterference
#assert_std3 LeanQbe.T.CT.PassLeakRefines.preserves_isSmoothCT
#assert_std3 LeanQbe.T.CT.PassLeakRefines.smoothCT_noninterference
#assert_std3 LeanQbe.T.CT.unspec_secret_refinement_preserves_isSmoothCT
#assert_std3 LeanQbe.T.CT.unspec_declassify_not_isSmoothCT
#assert_std3 LeanQbe.T.CT.Fmt.isFloatNaN_qNaNPos
#assert_std3 LeanQbe.T.CT.Fmt.isFloatNaN_qNaNNeg
#assert_std3 LeanQbe.T.CT.Fmt.qNaNPos_ne_qNaNNeg
#assert_std3 LeanQbe.T.CT.Fmt.add_isNaN_of_left
#assert_std3 LeanQbe.T.CT.floatResultWp_nan_secret_refine
#assert_std3 LeanQbe.T.CT.float_nan_declassify_not_isSmoothCT
#assert_std3 LeanQbe.T.CT.secret_cannot_leak
#assert_std3 LeanQbe.T.CT.secret_cannot_leak_eq
#assert_std3 LeanQbe.T.CT.secret_select_to_branch_not_passLeakRefines

-- `CtOmnisemanticsTest`
#assert_std3 profile_clz_portable_vs_arm64
#assert_std3 profile_popcnt_fneg_prefetch_declassify
#assert_std3 nonCtBranchDiv_wpCt_roundtrip
#assert_std3 callerWithJoin_shifted_and_balanced
#assert_std3 mapCallBrackets_nested_and_exit_test
#assert_std3 pubSelectToBranchPass_leakRefines
#assert_std3 renorm_then_pubSelectToBranch_leakRefines
#assert_std3 declassifiedMux_rewrites_to_jnz
#assert_std3 declassifiedMux_compiled_isSmoothCT
#assert_std3 ctPrefetchMuxMask_isSmoothCT
#assert_std3 ctPrefetchMuxMask_to_wp
#assert_std3 ctPrefetchMuxMask_compiled_noninterference
#assert_std3 ctWithUnspecScratch_secret_refined_isSmoothCT
#assert_std3 ctPublicNanWithSecretMux_isSmoothCT
#assert_std3 nan_secret_payload_pick_valid
#assert_std3 neg_unspec_declassify_rejected
#assert_std3 neg_float_nan_declassify_rejected
#assert_std3 neg_badSecretSelectPass_not_leakRefines
#assert_std3 neg_badInjectSecretDivPass_not_leakRefines

end LeanQbeTest.T.CtOmnisemanticsTest
end
