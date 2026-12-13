module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Helper Lemmas for `LeanQbe.T.ZeroPeel` (Part 4A: `widenFillExt` & Shared Tail/Fill WP)

Exports `mkDoWhileTail_wp`, `mkSmallFill_wp`, `widenFillExt_wp`, `widenFillExt_callsOk`,
`wfCheck_mkUnrollChain`, `wfCheck_mkConstUnrollChain`, `checkJoinEntry0_wp`, and
`checkTrueArmCounted_wp`.
-/

set_option autoImplicit false
namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel

open PassFlatKit (pushTup_singleton)

/-! ## Section 1: Shared Helpers (`checkTrueArmCounted_wp`, `mkDoWhileTail_wp`, `mkSmallFill_wp`) -/

public abbrev IvTy (is32 : Bool) : Ty := if is32 then i32 else i64

@[expose] public def mkFBTy : (is32 : Bool) → Bool → Arg K (IvTy is32) → FillBound
  | true => .b32
  | false => .b64

@[expose] public def bvToNatW : {is32 : Bool} → Val (IvTy is32) → Nat
  | true, v => v.toNat
  | false, v => v.toNat

public theorem bvToNatW_lt : ∀ {is32 : Bool} (v : Val (IvTy is32)),
    bvToNatW v < 2 ^ (if is32 then 32 else 64)
  | true, v => v.isLt
  | false, v => v.isLt

private def mkFB : (is32 : Bool) → Bool → Arg K (.bits (if is32 then 32 else 64)) → FillBound
  | true => .b32
  | false => .b64

private theorem checkTrueArmCounted_group_one {rs : List Ty} (is32 : Bool)
    (env : Array SymExt) (l : Nat) (ts1 : List Ty) (b1 k1 : TFlat rs) :
    checkTrueArmCounted is32 env l (.group (sig := [ts1]) (.cons b1 .nil) k1) =
      (zpJumps 0 b1 == 0 &&
        checkTrueArmCounted is32 (env ++ (ts1.map fun _ => .other).toArray) (l + 1) b1 &&
        checkJoinEntry0 is32 env (l + 1) k1) := rfl

private theorem checkTrueArmCounted_let {rs : List Ty} (is32 : Bool) (env : Array SymExt)
    (l : Nat) {ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    checkTrueArmCounted is32 env l (.let_ op k) =
      (isTotalPureOp op.code &&
        checkTrueArmCounted is32 (env ++ (evalSymOpExt is32 env op).toArray) l k) := rfl

private theorem checkTrueArmCounted_load {rs : List Ty} (is32 : Bool) (env : Array SymExt)
    (l : Nat) (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    checkTrueArmCounted is32 env l (.load t a k) =
      checkTrueArmCounted is32 (env.push .other) l k := rfl

private theorem checkTrueArmCounted_store {rs : List Ty} (is32 : Bool) (env : Array SymExt)
    (l : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    checkTrueArmCounted is32 env l (.store v a k) = checkTrueArmCounted is32 env l k := rfl

private theorem checkTrueArmCounted_jnz {rs : List Ty} (is32 : Bool) (env : Array SymExt)
    (l : Nat) (c : Arg K .bool) (t e : TFlat rs) :
    checkTrueArmCounted is32 env l (.jnz c t e) =
      (checkTrueArmCounted is32 env l t && checkTrueArmCounted is32 env l e) := rfl

public theorem opCode_wp_totalPure_det : {as rs : List Ty} → (c : OpCode as rs) →
    isTotalPureOp c = true → ∀ (args : Tup Val as) (p : Tup Val rs → Prop),
    c.wp args p →
    ∃ v : Tup Val rs, ∀ q : Tup Val rs → Prop, (q v → c.wp args q) ∧ (c.wp args q → q v)
  | _, _, .copy _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .add _, _, (_, _, ()), _, _ | _, _, .sub _, _, (_, _, ()), _, _
  | _, _, .mul _, _, (_, _, ()), _, _ | _, _, .shl _, _, (_, _, ()), _, _
  | _, _, .lshr _, _, (_, _, ()), _, _ | _, _, .ashr _, _, (_, _, ()), _, _
  | _, _, .rotl _, _, (_, _, ()), _, _ | _, _, .rotr _, _, (_, _, ()), _, _ =>
    ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .neg _, _, (_, ()), _, _ => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .and _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .or _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .xor _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .not _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .ternlog _ _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .fshl _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .fshr _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .clz _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .cls _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .rbit _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .ctz _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .popcnt _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .cmp _ _ _ rfl, _, (_, _, ()), _, _ => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .select _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .blend _ _ rfl, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .zext _ _, _, (_, ()), _, _ => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .sext _ _, _, (_, ()), _, _ => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .trunc _ _, _, (_, ()), _, _ => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .ofBool _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .addc _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .subb _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .umulw _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .smulw _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .udiv0 _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .sdiv0 _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .mkpair _ _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .unpair _ _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .bswap _, htot, _, _, _ | _, _, .udiv _, htot, _, _, _
  | _, _, .sdiv _, htot, _, _, _ | _, _, .urem _, htot, _, _, _
  | _, _, .srem _, htot, _, _, _ | _, _, .bitcast _ _ _, htot, _, _, _
  | _, _, .shufd _ _, htot, _, _, _ | _, _, .shufb _, htot, _, _, _
  | _, _, .alignr _ _, htot, _, _, _ | _, _, .blendw _ _, htot, _, _, _
  | _, _, .sha256rnds2, htot, _, _, _ | _, _, .sha256msg1, htot, _, _, _
  | _, _, .sha256msg2, htot, _, _, _ | _, _, .fadd _, htot, _, _, _
  | _, _, .fsub _, htot, _, _, _ | _, _, .fmul _, htot, _, _, _
  | _, _, .fdiv _, htot, _, _, _ | _, _, .ffma _, htot, _, _, _
  | _, _, .fsqrt _, htot, _, _, _ | _, _, .fneg _, htot, _, _, _
  | _, _, .fabs _, htot, _, _, _ | _, _, .fcmp _ _ _ _, htot, _, _, _
  | _, _, .fptoui _ _, htot, _, _, _ | _, _, .fptosi _ _, htot, _, _, _
  | _, _, .uitofp _ _, htot, _, _, _ | _, _, .sitofp _ _, htot, _, _, _
  | _, _, .fcvt _ _, htot, _, _, _ | _, _, .vfcvt _ _, htot, _, _, _
  | _, _, .prefetch _, htot, _, _, _
  | _, _, .urem0 _, htot, _, _, _ | _, _, .srem0 _, htot, _, _, _
  | _, _, .pcmpMask _ _, htot, _, _, _ | _, _, .vmovemask _, htot, _, _, _
  | _, _, .splat _ _, htot, _, _, _ | _, _, .insertLane _ _ _, htot, _, _, _
  | _, _, .extractLane _ _ _, htot, _, _, _ | _, _, .perm128 _ _, htot, _, _, _
  | _, _, .permd _ _, htot, _, _, _
  | _, _, .declassify _, htot, _, _, _ => by cases htot

public theorem totalPure_let_wp_step
    {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (if is32 then i32 else i64)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymExt} (hm : SymExtEnvMatch vsOuter is32 iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) (htot : isTotalPureOp op.code = true)
    {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter) op.args =
      some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymExtEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
        (env ++ (evalSymOpExt is32 env op).toArray) ∧
      (∀ Q' : Tup Val ts → Prop, Q' res → op.code.wp (vals valArgs) Q') := by
  obtain ⟨v, hDet⟩ := opCode_wp_totalPure_det op.code htot (vals valArgs) P hwp
  have hvEq : op.code.wp (vals valArgs) (fun r => r = v) := (hDet (fun r => r = v)).1 rfl
  obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm op hda hvEq
  subst hEq
  exact ⟨res, (hDet P).2 hwp, hm', fun Q' hQ => (hDet Q').1 hQ⟩

public theorem checkJoinEntry0_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (IvTy is32)}
    {nextBody : TFlat rs} {JLoop : Cont [IvTy is32]}
    {lsTgtTail : List ((ts : List Ty) × Cont ts)}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨IvTy is32, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → {ts1 : List Ty} → {J1 J2 : Cont ts1} →
    (∀ xs1 m1, J1 xs1 m1 → J2 xs1 m1) →
    (lsMid0 : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkJoinEntry0 is32 env (lsMid0.length + 1) tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (IvTy is32) (lsMid0.length + 1) vsLocal.length tf)
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkJoinEntry0_wp hNext k hJ12 lsMid0 hc.2 hm' hP
      rw [pushTup_length] at hRec; exact hRec
  | .load t a k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some a' =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkJoinEntry0_wp hNext k hJ12 lsMid0 hc hm' hk
  | .store v a k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]
    rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some v' =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some a' =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkJoinEntry0_wp hNext k hJ12 lsMid0 hc hEnv hwp.2⟩
  | .jnz c t e, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some c' =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkJoinEntry0_wp hNext t hJ12 lsMid0 hc.1 hEnv (hwp.1 ht),
        fun he => checkJoinEntry0_wp hNext e hJ12 lsMid0 hc.2 hEnv (hwp.2 he)⟩
  | .jump (ts := ts) j args, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hjEq0 : j = 0 := beq_iff_eq.mp hj0; subst hjEq0; dsimp only [inlineJumpTarget]
      have hNe : (0 == lsMid0.length + 1) = false := beq_false_of_ne (by omega)
      rw [ite_eq_right (by simp [hNe])]; rw [denote_jump_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) args with
      | none =>
        cases hLk : lookupL (⟨ts1, J1⟩ :: lsMid0 ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter) ts 0 with
        | none => rw [hLk] at hwp; exact False.elim (wp_hlt_false hwp)
        | some _ => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some args' =>
        rw [hda] at hwp; dsimp only [List.cons_append, lookupL, listGet?] at hwp ⊢
        cases hDec : listTyDecEq ts1 ts with
        | isFalse _ =>
          have : castListTy ts1 ts J1 = none := by dsimp only [castListTy]; rw [hDec]
          rw [this] at hwp; exact False.elim (wp_hlt_false hwp)
        | isTrue heq =>
          subst heq; rw [castListTy_self] at hwp ⊢; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
          exact hJ12 _ _ hwp
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == lsMid0.length + 1) = true
      · have hjEqT : j = lsMid0.length + 1 := beq_iff_eq.mp hjT; subst hjEqT
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, tsRest⟩
        · cases hc
        · cases t0 with
          | bits w =>
            cases tsRest with
            | cons _ _ => cases hc
            | nil =>
              rcases args with ⟨nextArg, ⟨⟩⟩
              dsimp only at hc; rw [Bool.and_eq_true] at hc
              have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc.1
              subst hw
              cases is32 with
              | true =>
                have hTs : [Ty.bits (if true = true then 32 else 64)] = [IvTy true] := rfl
                dsimp only [inlineJumpTarget]
                rw [ite_eq_left hjT, dite_eq_left hTs]
                rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
                have hLk : lookupL ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy true], JLoop⟩ :: lsOuter)
                    [Ty.bits (if true = true then 32 else 64)] (lsMid0.length + 1) =
                    some JLoop := by
                  have hLen : (⟨ts1, J1⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                  rw [← hLen, lookupL_append_drop]
                  dsimp only [lookupL, listGet?]; exact castListTy_self _ _
                cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
                | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some nextA =>
                  rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
                  dsimp only [vals] at hwp
                  have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                  have hJVal : JLoop (incLoopVal true iVal, ()) m := by
                    rw [sigma_val_eq hInc] at hwp; exact hwp
                  have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                      (ts := [IvTy true]) (nextArg, ()) = some (nextA, ()) := by
                    rw [denoteArgs_singleton_eq, hda]
                  refine denote_letBindTup_wp (ts := [IvTy true]) (nextArg, ()) []
                    (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
                  have hSh := denote_shiftTFlat Val Cont
                    (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                    [⟨IvTy true, nextA.val⟩] (vsLocal ++ [⟨IvTy true, iVal⟩]) vsOuter
                    ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)
                  rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                  rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                  dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                  rw [show (⟨IvTy true, nextA.val⟩ : (t : Ty) × Val t) =
                    ⟨IvTy true, incLoopVal true iVal⟩ from hInc]
                  have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                    (⟨IvTy true, incLoopVal true iVal⟩ :: vsOuter) []
                    (⟨ts1, J2⟩ :: lsMid0) lsTgtTail
                  rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                  rw [List.singleton_append, hShL]; exact hNext m hJVal
              | false =>
                have hTs : [Ty.bits (if false = true then 32 else 64)] = [IvTy false] := rfl
                dsimp only [inlineJumpTarget]
                rw [ite_eq_left hjT, dite_eq_left hTs]
                rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
                have hLk : lookupL ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy false], JLoop⟩ :: lsOuter)
                    [Ty.bits (if false = true then 32 else 64)] (lsMid0.length + 1) =
                    some JLoop := by
                  have hLen : (⟨ts1, J1⟩ :: lsMid0).length = lsMid0.length + 1 := rfl
                  rw [← hLen, lookupL_append_drop]
                  dsimp only [lookupL, listGet?]; exact castListTy_self _ _
                cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
                | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some nextA =>
                  rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
                  dsimp only [vals] at hwp
                  have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                  have hJVal : JLoop (incLoopVal false iVal, ()) m := by
                    rw [sigma_val_eq hInc] at hwp; exact hwp
                  have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                      (ts := [IvTy false]) (nextArg, ()) = some (nextA, ()) := by
                    rw [denoteArgs_singleton_eq, hda]
                  refine denote_letBindTup_wp (ts := [IvTy false]) (nextArg, ()) []
                    (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
                  have hSh := denote_shiftTFlat Val Cont
                    (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                    [⟨IvTy false, nextA.val⟩] (vsLocal ++ [⟨IvTy false, iVal⟩]) vsOuter
                    ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)
                  rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                  rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                  dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                  rw [show (⟨IvTy false, nextA.val⟩ : (t : Ty) × Val t) =
                    ⟨IvTy false, incLoopVal false iVal⟩ from hInc]
                  have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                    (⟨IvTy false, incLoopVal false iVal⟩ :: vsOuter) []
                    (⟨ts1, J2⟩ :: lsMid0) lsTgtTail
                  rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                  rw [List.singleton_append, hShL]; exact hNext m hJVal
          | bool | float _ | pair _ _ => cases hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .roAddr _ _, _, _, _, _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .call _ _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _ | .ret _, _, _, _, _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, _, _, _, _, hc, _, _
  | .group _ _, _, _, _, _, _, _, _, _, hc, _, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

public theorem checkTrueArmCounted_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (IvTy is32)}
    {nextBody : TFlat rs} {JLoop : Cont [IvTy is32]}
    {lsTgtTail : List ((ts : List Ty) × Cont ts)}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨IvTy is32, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → (lsMid : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkTrueArmCounted is32 env lsMid.length tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      (lsMid ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (IvTy is32) lsMid.length vsLocal.length tf)
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      (lsMid ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkTrueArmCounted_wp hNext k lsMid hc.2 hm' hP
      rw [pushTup_length] at hRec; exact hRec
  | .load t a k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some a' =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp
      refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkTrueArmCounted_wp hNext k lsMid hc hm' hk
  | .store v a k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; dsimp only [inlineJumpTarget]
    rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some v' =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some a' =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkTrueArmCounted_wp hNext k lsMid hc hEnv hwp.2⟩
  | .jnz c t e, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some c' =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkTrueArmCounted_wp hNext t lsMid hc.1 hEnv (hwp.1 ht),
        fun he => checkTrueArmCounted_wp hNext e lsMid hc.2 hEnv (hwp.2 he)⟩
  | .jump (ts := ts) j args, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hjT : (j == lsMid.length) = true := hc.1
    have hjEq : j = lsMid.length := beq_iff_eq.mp hjT; subst hjEq
    rcases ts with _ | ⟨t0, tsRest⟩
    · cases hc.2
    · cases t0 with
      | bits w =>
        cases tsRest with
        | cons _ _ => cases hc.2
        | nil =>
          rcases args with ⟨nextArg, ⟨⟩⟩
          have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
          have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc2.1
          subst hw
          cases is32 with
          | true =>
            have hTs : [Ty.bits (if true = true then 32 else 64)] = [IvTy true] := rfl
            dsimp only [inlineJumpTarget]; rw [ite_eq_left hjT, dite_eq_left hTs]
            rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
            have hLk : lookupL (lsMid ++ ⟨[IvTy true], JLoop⟩ :: lsOuter)
                [Ty.bits (if true = true then 32 else 64)] lsMid.length = some JLoop := by
              rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
            cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
            | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
            | some nextA =>
              rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
              have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
              have hJVal : JLoop (incLoopVal true iVal, ()) m := by
                rw [sigma_val_eq hInc] at hwp; exact hwp
              have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                  (ts := [IvTy true]) (nextArg, ()) = some (nextA, ()) := by
                rw [denoteArgs_singleton_eq, hda]
              refine denote_letBindTup_wp (ts := [IvTy true]) (nextArg, ()) []
                (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
              have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
                [⟨IvTy true, nextA.val⟩] (vsLocal ++ [⟨IvTy true, iVal⟩]) vsOuter
                (lsMid ++ lsTgtTail)
              rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
              rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
              dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
              rw [show (⟨IvTy true, nextA.val⟩ : (t : Ty) × Val t) =
                ⟨IvTy true, incLoopVal true iVal⟩ from hInc]
              have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                (⟨IvTy true, incLoopVal true iVal⟩ :: vsOuter) [] lsMid lsTgtTail
              rw [List.length_nil, List.nil_append, List.nil_append] at hShL
              rw [List.singleton_append, hShL]; exact hNext m hJVal
          | false =>
            have hTs : [Ty.bits (if false = true then 32 else 64)] = [IvTy false] := rfl
            dsimp only [inlineJumpTarget]; rw [ite_eq_left hjT, dite_eq_left hTs]
            rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
            have hLk : lookupL (lsMid ++ ⟨[IvTy false], JLoop⟩ :: lsOuter)
                [Ty.bits (if false = true then 32 else 64)] lsMid.length = some JLoop := by
              rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
            cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
            | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
            | some nextA =>
              rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
              have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
              have hJVal : JLoop (incLoopVal false iVal, ()) m := by
                rw [sigma_val_eq hInc] at hwp; exact hwp
              have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                  (ts := [IvTy false]) (nextArg, ()) = some (nextA, ()) := by
                rw [denoteArgs_singleton_eq, hda]
              refine denote_letBindTup_wp (ts := [IvTy false]) (nextArg, ()) []
                (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
              have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
                [⟨IvTy false, nextA.val⟩] (vsLocal ++ [⟨IvTy false, iVal⟩]) vsOuter
                (lsMid ++ lsTgtTail)
              rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
              rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
              dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
              rw [show (⟨IvTy false, nextA.val⟩ : (t : Ty) × Val t) =
                ⟨IvTy false, incLoopVal false iVal⟩ from hInc]
              have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                (⟨IvTy false, incLoopVal false iVal⟩ :: vsOuter) [] lsMid lsTgtTail
              rw [List.length_nil, List.nil_append, List.nil_append] at hShL
              rw [List.singleton_append, hShL]; exact hNext m hJVal
      | bool | float _ | pair _ _ => cases hc.2
  | .group (sig := [ts1]) (.cons b1 .nil) k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    rw [checkTrueArmCounted_group_one] at hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    let vsAll := vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter
    let lsSrc := lsMid ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter
    let lsTgt := lsMid ++ lsTgtTail
    let b1' := inlineJumpTarget nextBody (IvTy is32) (lsMid.length + 1)
      (vsLocal.length + ts1.length) b1
    let k' := inlineJumpTarget nextBody (IvTy is32) (lsMid.length + 1) vsLocal.length k
    change wp Γ Q X (denote Val Cont
      (.group (sig := [ts1]) (.cons b1' .nil) k') vsAll lsTgt) m
    let bodies1 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] := fun Js =>
      denoteB Val Cont (.cons b1 .nil) vsAll (pushTup Js lsSrc)
    let bodies2 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] := fun Js =>
      denoteB Val Cont (.cons b1' .nil) vsAll (pushTup Js lsTgt)
    have hG := ctx_diagV_of_vs (vs := vsAll)
    have hD1 := ctx_monoD_of_ls (ls := lsSrc)
    have hD2 := ctx_monoD_of_ls (ls := lsTgt)
    have hRV := ctxRel_refl_vs (vs := vsAll)
    have hRL1 := ctxRel_refl_ls (ls := lsSrc)
    have hRL2 := ctxRel_refl_ls (ls := lsTgt)
    have hWfB1 (Js₁ Js₂ : Tup Cont [ts1]) :
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vsAll)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) lsSrc)
          (bodies1 Js₁) (bodies1 Js₂) :=
      denoteB_wf (.cons b1 .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
    have hWfB2 (Js₁ Js₂ : Tup Cont [ts1]) :
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vsAll)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) lsTgt)
          (bodies2 Js₁) (bodies2 Js₂) :=
      denoteB_wf (.cons b1' .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL2)
    rw [denote_group_eq] at hwp ⊢
    rw [wp_group_iff hG hD1 hWfB1 (fun Js₁ Js₂ =>
      denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL1))] at hwp
    rw [wp_group_iff hG hD2 hWfB2 (fun Js₁ Js₂ =>
      denote_wf k' hRV (ctxRel_pushTup Js₁ Js₂ hRL2))]
    let J1 : Cont ts1 := (lfp Γ Q X bodies1).fst
    let J2 : Cont ts1 := (lfp Γ Q X bodies2).fst
    have hPush1 : pushTup (lfp Γ Q X bodies1) lsSrc = ⟨ts1, J1⟩ :: lsSrc := by
      cases hEq : lfp Γ Q X bodies1 with
      | mk jl u => cases u; dsimp only [J1]; rw [hEq]; rfl
    have hPush2 : pushTup (lfp Γ Q X bodies2) lsTgt = ⟨ts1, J2⟩ :: lsTgt := by
      cases hEq : lfp Γ Q X bodies2 with
      | mk jl u => cases u; dsimp only [J2]; rw [hEq]; rfl
    have hCl2 := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD2 hWfB2
    rw [closed_iff] at hCl2
    have hCl12 : Closed Γ Q X (bodies1 (J2, ())) (J2, ()) := by
      rw [closed_iff]
      intro _ i xs1 m1 hb1
      cases i with
      | here =>
        change wp Γ Q X (denote Val Cont b1 (pushTup xs1 vsAll)
          (pushTup (as := [ts1]) (J2, ()) lsSrc)) m1 at hb1
        have hEnv1 := symExtEnvMatch_push_other hEnv (ts := ts1) xs1 (ts1.map fun _ => .other)
          (by rw [List.length_map]) (fun _ hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
        have hb1' := checkTrueArmCounted_wp hNext b1 (⟨ts1, J2⟩ :: lsMid) hc.1.2 hEnv1
          (by rw [← pushTup_append_assoc]; exact hb1)
        rw [List.length_cons, pushTup_length] at hb1'
        exact hCl2 .here xs1 m1 (by
          change wp Γ Q X (denote Val Cont b1' (pushTup xs1 vsAll)
            (pushTup (lfp Γ Q X bodies2) lsTgt)) m1
          rw [hPush2]; dsimp only [vsAll, lsTgt]; rw [pushTup_append_assoc]; exact hb1')
      | there j => exact nomatch j
    have hJ12 : ∀ xs1 m1, J1 xs1 m1 → J2 xs1 m1 := fun xs1 m1 hj =>
      lfp_le hCl12 .here xs1 m1 hj
    rw [hPush1] at hwp; rw [hPush2]
    exact checkJoinEntry0_wp hNext k hJ12 lsMid hc.2 hEnv hwp
  | .group .nil _, _, _, _, _, hc, _, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, _, hc, _, _
  | .roAddr _ _, _, _, _, _, hc, _, _ | .fnAddr _ _, _, _, _, _, hc, _, _
  | .call _ _ _ _, _, _, _, _, hc, _, _ | .callTable _ _ _ _ _, _, _, _, _, hc, _, _
  | .callInd _ _ _ _, _, _, _, _, hc, _, _
  | .ret _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, hc, _, _ => by
    change false = true at hc; cases hc

mutual
private theorem zpJumps_shiftLabelsTFlat {rs : List Ty} (l dl nl : Nat) (hl : l ≤ dl) :
    (tf : TFlat rs) → zpJumps l (shiftLabelsTFlat (dl + 1) nl tf) = zpJumps l tf
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => by
    unfold shiftLabelsTFlat; dsimp only [zpJumps]; exact zpJumps_shiftLabelsTFlat l dl nl hl k
  | .jnz _ t e => by
    unfold shiftLabelsTFlat; dsimp only [zpJumps]
    rw [zpJumps_shiftLabelsTFlat l dl nl hl t, zpJumps_shiftLabelsTFlat l dl nl hl e]
  | .jump j _ => by
    unfold shiftLabelsTFlat; dsimp only [zpJumps]
    by_cases hj : j ≥ dl + 1
    · rw [ite_eq_left hj, beq_false_of_ne (by omega : j + nl ≠ l),
        beq_false_of_ne (by omega : j ≠ l)]
    · rw [ite_eq_right hj]
  | .ret _ | .exit _ _ | .hlt => by unfold shiftLabelsTFlat; rfl
  | .group (sig := sig) bs k => by
    unfold shiftLabelsTFlat; dsimp only [zpJumps]
    have hb := zpJumpsB_shiftLabelsTBlocks (l + sig.length) (dl + sig.length) nl (by omega) bs
    have hk := zpJumps_shiftLabelsTFlat (l + sig.length) (dl + sig.length) nl (by omega) k
    rw [show dl + 1 + sig.length = dl + sig.length + 1 by omega]; rw [hb, hk]

private theorem zpJumpsB_shiftLabelsTBlocks {rs : List Ty} (l dl nl : Nat) (hl : l ≤ dl) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    zpJumpsB l (shiftLabelsTBlocks (dl + 1) nl bs) = zpJumpsB l bs
  | _, .nil => by unfold shiftLabelsTBlocks; rfl
  | _, .cons b bs => by
    unfold shiftLabelsTBlocks; dsimp only [zpJumpsB]
    rw [zpJumps_shiftLabelsTFlat l dl nl hl b, zpJumpsB_shiftLabelsTBlocks l dl nl hl bs]
end

private theorem checkJoinEntry0_shiftLabels {rs : List Ty} (is32 : Bool) (dl nl : Nat)
    (hdl : 1 ≤ dl) : (tf : TFlat rs) → (env : Array SymExt) →
    checkJoinEntry0 is32 env dl (shiftLabelsTFlat (dl + 1) nl tf) = checkJoinEntry0 is32 env dl tf
  | .let_ _ k, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkJoinEntry0]
    rw [checkJoinEntry0_shiftLabels is32 dl nl hdl k]
  | .load _ _ k, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkJoinEntry0]
    exact checkJoinEntry0_shiftLabels is32 dl nl hdl k _
  | .store _ _ k, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkJoinEntry0]
    exact checkJoinEntry0_shiftLabels is32 dl nl hdl k _
  | .jnz _ t e, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkJoinEntry0]
    rw [checkJoinEntry0_shiftLabels is32 dl nl hdl t, checkJoinEntry0_shiftLabels is32 dl nl hdl e]
  | .jump j _, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkJoinEntry0]
    by_cases hj : j ≥ dl + 1
    · rw [ite_eq_left hj, beq_false_of_ne (by omega : j + nl ≠ 0),
        beq_false_of_ne (by omega : j + nl ≠ dl),
        beq_false_of_ne (by omega : j ≠ 0), beq_false_of_ne (by omega : j ≠ dl)]
    · rw [ite_eq_right hj]
  | .roAddr _ _, _ | .fnAddr _ _, _ | .call _ _ _ _ _, _ | .callTable _ _ _ _ _, _
  | .callInd _ _ _ _, _ | .stackalloc _ _ _ _ _, _
  | .ret _, _ | .exit _ _, _ | .hlt, _ | .group _ _, _ => by
    unfold shiftLabelsTFlat; rfl

private theorem checkTrueArmCounted_shiftLabels {rs : List Ty} (is32 : Bool) (dl nl : Nat) :
    (tf : TFlat rs) → (env : Array SymExt) →
    checkTrueArmCounted is32 env dl (shiftLabelsTFlat (dl + 1) nl tf) =
      checkTrueArmCounted is32 env dl tf
  | .let_ _ k, _ => by
    unfold shiftLabelsTFlat
    rw [checkTrueArmCounted_let, checkTrueArmCounted_let,
      checkTrueArmCounted_shiftLabels is32 dl nl k]
  | .load _ _ k, _ => by
    unfold shiftLabelsTFlat
    rw [checkTrueArmCounted_load, checkTrueArmCounted_load]
    exact checkTrueArmCounted_shiftLabels is32 dl nl k _
  | .store _ _ k, _ => by
    unfold shiftLabelsTFlat
    rw [checkTrueArmCounted_store, checkTrueArmCounted_store]
    exact checkTrueArmCounted_shiftLabels is32 dl nl k _
  | .jnz _ t e, _ => by
    unfold shiftLabelsTFlat
    rw [checkTrueArmCounted_jnz, checkTrueArmCounted_jnz,
      checkTrueArmCounted_shiftLabels is32 dl nl t, checkTrueArmCounted_shiftLabels is32 dl nl e]
  | .jump j _, _ => by
    unfold shiftLabelsTFlat; dsimp only [checkTrueArmCounted]
    by_cases hj : j ≥ dl + 1
    · rw [ite_eq_left hj, beq_false_of_ne (by omega : j + nl ≠ dl),
        beq_false_of_ne (by omega : j ≠ dl)]
    · rw [ite_eq_right hj]
  | .group (sig := [ts1]) (.cons b1 .nil) k1, _ => by
    unfold shiftLabelsTFlat shiftLabelsTBlocks shiftLabelsTBlocks
    rw [checkTrueArmCounted_group_one, checkTrueArmCounted_group_one]
    have h1 : ([ts1] : List (List Ty)).length = 1 := rfl
    rw [h1, zpJumps_shiftLabelsTFlat 0 (dl + 1) nl (by omega),
      checkTrueArmCounted_shiftLabels is32 (dl + 1) nl b1,
      checkJoinEntry0_shiftLabels is32 (dl + 1) nl (by omega) k1]
  | .group .nil _, _ | .group (.cons _ (.cons _ _)) _, _ | .roAddr _ _, _ | .fnAddr _ _, _
  | .call _ _ _ _ _, _ | .callTable _ _ _ _ _, _ | .callInd _ _ _ _, _ | .stackalloc _ _ _ _ _, _
  | .ret _, _ | .exit _ _, _ | .hlt, _ => by
    unfold shiftLabelsTFlat; rfl

public theorem mkDoWhileTail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (is32 : Bool) {w : Nat} (hw : w = if is32 then 32 else 64)
    (isLt : Bool) {bnd : Arg K (.bits w)} {bndA : Arg Val (.bits w)} {initA : Arg Val (.bits w)}
    (hdBnd : denoteArg vs bnd = some bndA)
    {body innerK : TFlat rs} {m : Mem 64}
    (hJmp0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hArm : checkTrueArmCounted is32 #[] 0 (stripJnzTrue body) = true)
    (hStepTrue : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hStepFalse : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hJInit :
      (lfp Γ Q X (fun Js : Tup Cont [[.bits w]] =>
        denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls))).fst
        (initA.val, ()) m)
    (hInner : ∀ (JLoop JDoWhile JExit : Cont [.bits w]),
      JLoop (initA.val, ()) m →
      (∀ i' m', JLoop (i', ()) m' →
        wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m') →
      (∀ (i' : BitVec w) (m' : Mem 64),
        (if isLt then i'.toNat < bndA.val.toNat else i'.toNat ≤ bndA.val.toNat) →
        JLoop (i', ()) m' → JDoWhile (i', ()) m') →
      (∀ (i' : BitVec w) (m' : Mem 64),
        ¬ (if isLt then i'.toNat < bndA.val.toNat else i'.toNat ≤ bndA.val.toNat) →
        JLoop (i', ()) m' → JExit (i', ()) m') →
      wp Γ Q X (denote Val Cont innerK vs
        (⟨[.bits w], JDoWhile⟩ :: ⟨[.bits w], JExit⟩ :: ls)) m) :
    wp Γ Q X (denote Val Cont (mkDoWhileTail w isLt bnd body innerK) vs ls) m := by
  have hWI : (w = 32 ∧ is32 = true) ∨ (w = 64 ∧ is32 = false) := by
    cases is32 <;> simp [hw]
  dsimp only [mkDoWhileTail]
  let exitBlk := stripJnzFalse body
  let dwBody := mkDoWhileBody w isLt bnd body
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let bodiesOrig : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  let bodiesExit : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) exitBlk .nil) vs (pushTup Js ls)
  have hWfBO : ∀ Js₁ Js₂, WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
      (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
      (bodiesOrig Js₁) (bodiesOrig Js₂) := fun Js₁ Js₂ =>
    denoteB_wf (.cons body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  have hWfBE : ∀ Js₁ Js₂, WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
      (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
      (bodiesExit Js₁) (bodiesExit Js₂) := fun Js₁ Js₂ =>
    denoteB_wf (.cons exitBlk .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq]
  rw [wp_group_iff hG hD hWfBE (fun Js₁ Js₂ =>
    denote_wf (.group (sig := [[.bits w]]) (.cons dwBody .nil) innerK) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JExit : Cont [.bits w] := (lfp Γ Q X bodiesExit).fst
  let ls1 := ⟨[.bits w], JExit⟩ :: ls
  have hPushExit : pushTup (lfp Γ Q X bodiesExit) ls = ls1 := by
    cases hEq : lfp Γ Q X bodiesExit with
    | mk je u => cases u; dsimp only [JExit, ls1]; rw [hEq]; rfl
  rw [hPushExit, denote_group_eq]
  have hD1 := ctx_monoD_of_ls (ls := ls1); have hRelL1 := ctxRel_refl_ls (ls := ls1)
  let bodiesDW : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) dwBody .nil) vs (pushTup Js ls1)
  have hWfBDW : ∀ Js₁ Js₂, WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
      (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls1)
      (bodiesDW Js₁) (bodiesDW Js₂) := fun Js₁ Js₂ =>
    denoteB_wf (.cons dwBody .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
  rw [wp_group_iff hG hD1 hWfBDW (fun Js₁ Js₂ =>
    denote_wf innerK hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))]
  let JDoWhile : Cont [.bits w] := (lfp Γ Q X bodiesDW).fst
  have hPushDW : pushTup (lfp Γ Q X bodiesDW) ls1 = ⟨[.bits w], JDoWhile⟩ :: ls1 := by
    cases hEq : lfp Γ Q X bodiesDW with | mk jd u => cases u; dsimp only [JDoWhile]; rw [hEq]; rfl
  rw [hPushDW]
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodiesOrig).fst
  have hPushOrig : pushTup (lfp Γ Q X bodiesOrig) ls = ⟨[.bits w], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodiesOrig with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hBodyStep : ∀ i' m', JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m' := by
    intro i' m' hJi
    have hUnr := lfp_unroll_single hG hD hWfBO (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs
      (pushTup (lfp Γ Q X bodiesOrig) ls)).get Member.here (i', ())) m' at hUnr
    rwa [hPushOrig, denoteB_cons_eq] at hUnr
  let cmpProp (i' : BitVec w) : Prop :=
    (if isLt then i'.toNat < bndA.val.toNat else i'.toNat ≤ bndA.val.toNat)
  have cmpProp_iff_bv : ∀ i' : BitVec w,
      ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) ↔
        cmpProp i' := fun i' => by
    dsimp only [cmpProp]; cases isLt <;> simp [BitVec.lt_def, BitVec.le_def]
  let KLoop : Cont [.bits w] := fun xs m' =>
    if (if isLt then decide (xs.1 < bndA.val) else decide (xs.1 ≤ bndA.val)) = true
    then JDoWhile xs m' else JExit xs m'
  have hClOrig : Closed Γ Q X (bodiesOrig (KLoop, ())) (KLoop, ()) := by
    rw [closed_iff]
    intro _ idx xs m' hB
    cases idx with
    | there j => exact nomatch j
    | here =>
      rcases xs with ⟨i', ⟨⟩⟩
      change wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], KLoop⟩ :: ls)) m' at hB
      change KLoop (i', ()) m'
      dsimp only [KLoop]
      by_cases hc : (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true
      · rw [ite_eq_left hc]
        have hClDW := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD1 hWfBDW
        rw [closed_iff] at hClDW
        refine hClDW .here (i', ()) m' ?_
        change wp Γ Q X (denote Val Cont dwBody (⟨.bits w, i'⟩ :: vs)
          (pushTup (lfp Γ Q X bodiesDW) ls1)) m'
        rw [hPushDW]
        have hStepTrueK := hStepTrue KLoop i' m' hc hB
        have hStepSh : wp Γ Q X (denote Val Cont (shiftLabelsTFlat 1 1 (stripJnzTrue body))
            (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], KLoop⟩ :: ls1)) m' := by
          have hSL := denote_shiftLabelsTFlat Val Cont (stripJnzTrue body)
            (⟨.bits w, i'⟩ :: vs) [⟨[.bits w], KLoop⟩] [⟨[.bits w], JExit⟩] ls
          rw [List.length_singleton, List.length_singleton, List.singleton_append,
            List.singleton_append] at hSL
          rw [hSL]; exact hStepTrueK
        let cmpOp : CmpOp := if isLt then .ult else .ule
        let nextB : TFlat rs :=
          .let_ (op2 (.cmp cmpOp (.bits w) .bool rfl) (.var 0) (tArgShift 1 bnd))
            (.jnz (.var 0)
              (.jump (ts := [.bits w]) 0 (.var 1, ()))
              (.jump (ts := [.bits w]) 1 (.var 1, ())))
        rcases hWI with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hArm' : checkTrueArmCounted true #[] 0
              (shiftLabelsTFlat 1 1 (stripJnzTrue body)) = true := by
            rw [checkTrueArmCounted_shiftLabels]; exact hArm
          refine checkTrueArmCounted_wp (lsTgtTail := ⟨[.bits 32], JDoWhile⟩ :: ls1) ?_
            (shiftLabelsTFlat 1 1 (stripJnzTrue body)) [] hArm' symExtEnvMatch_empty hStepSh
          intro m'' hKNext
          let iNext : BitVec 32 := incLoopVal true i'
          dsimp only [nextB, op2]; rw [denote_let_eq, denoteArgs_pair_eq]
          have hBndSh : denoteArg (⟨IvTy true, incLoopVal true i'⟩ :: vs) (tArgShift 1 bnd) =
              some bndA := by
            simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := [])
              [⟨IvTy true, incLoopVal true i'⟩] vs bnd).trans hdBnd
          rw [denoteArg_var0, hBndSh, wp_let]; dsimp only [Op.wp]
          refine liftOp_cmp_args_wp (Or.inl rfl) (o := cmpOp)
            (a := (.var iNext : Arg Val i32)) (b := bndA) ?_
          rw [show (Arg.var iNext : Arg Val i32).val = iNext from rfl]
          let cNext := cmpOp.evalBits iNext bndA.val
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
          dsimp only; rw [wp_jnz, show (Arg.var cNext : Arg Val Ty.bool).val = cNext from rfl]
          change (if (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) = true
            then JDoWhile (iNext, ()) m'' else JExit (iNext, ()) m'') at hKNext
          have hV1 : denoteArg (⟨Ty.bool, cNext⟩ :: ⟨IvTy true, incLoopVal true i'⟩ :: vs)
              (.var 1 : Arg K i32) = some (.var iNext) := rfl
          constructor
          · intro hcN
            have hcB : (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) =
                true := by
              dsimp only [cNext, cmpOp] at hcN
              cases isLt <;> dsimp only [CmpOp.evalBits] at hcN ⊢ <;> exact hcN
            rw [ite_eq_left hcB] at hKNext
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hV1]
            dsimp only; rw [wp_jump]; exact hKNext
          · intro hcN
            have hcF : (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) =
                false := by
              dsimp only [cNext, cmpOp] at hcN
              cases isLt <;> dsimp only [CmpOp.evalBits] at hcN ⊢ <;> exact hcN
            rw [ite_eq_right (by simp [hcF])] at hKNext
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hV1]
            dsimp only; rw [wp_jump]; exact hKNext
        · have hArm' : checkTrueArmCounted false #[] 0
              (shiftLabelsTFlat 1 1 (stripJnzTrue body)) = true := by
            rw [checkTrueArmCounted_shiftLabels]; exact hArm
          refine checkTrueArmCounted_wp (lsTgtTail := ⟨[.bits 64], JDoWhile⟩ :: ls1) ?_
            (shiftLabelsTFlat 1 1 (stripJnzTrue body)) [] hArm' symExtEnvMatch_empty hStepSh
          intro m'' hKNext
          let iNext : BitVec 64 := incLoopVal false i'
          dsimp only [nextB, op2]; rw [denote_let_eq, denoteArgs_pair_eq]
          have hBndSh : denoteArg (⟨IvTy false, incLoopVal false i'⟩ :: vs) (tArgShift 1 bnd) =
              some bndA := by
            simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := [])
              [⟨IvTy false, incLoopVal false i'⟩] vs bnd).trans hdBnd
          rw [denoteArg_var0, hBndSh, wp_let]; dsimp only [Op.wp]
          refine liftOp_cmp_args_wp (Or.inr rfl) (o := cmpOp)
            (a := (.var iNext : Arg Val i64)) (b := bndA) ?_
          rw [show (Arg.var iNext : Arg Val i64).val = iNext from rfl]
          let cNext := cmpOp.evalBits iNext bndA.val
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
          dsimp only; rw [wp_jnz, show (Arg.var cNext : Arg Val Ty.bool).val = cNext from rfl]
          change (if (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) = true
            then JDoWhile (iNext, ()) m'' else JExit (iNext, ()) m'') at hKNext
          have hV1 : denoteArg (⟨Ty.bool, cNext⟩ :: ⟨IvTy false, incLoopVal false i'⟩ :: vs)
              (.var 1 : Arg K i64) = some (.var iNext) := rfl
          constructor
          · intro hcN
            have hcB : (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) =
                true := by
              dsimp only [cNext, cmpOp] at hcN
              cases isLt <;> dsimp only [CmpOp.evalBits] at hcN ⊢ <;> exact hcN
            rw [ite_eq_left hcB] at hKNext
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hV1]
            dsimp only; rw [wp_jump]; exact hKNext
          · intro hcN
            have hcF : (if isLt then decide (iNext < bndA.val) else decide (iNext ≤ bndA.val)) =
                false := by
              dsimp only [cNext, cmpOp] at hcN
              cases isLt <;> dsimp only [CmpOp.evalBits] at hcN ⊢ <;> exact hcN
            rw [ite_eq_right (by simp [hcF])] at hKNext
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hV1]
            dsimp only; rw [wp_jump]; exact hKNext
      · rw [ite_eq_right hc]
        have hClE := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD hWfBE
        rw [closed_iff] at hClE
        refine hClE .here (i', ()) m' ?_
        change wp Γ Q X (denote Val Cont exitBlk (⟨.bits w, i'⟩ :: vs)
          (pushTup (lfp Γ Q X bodiesExit) ls)) m'
        rw [hPushExit]
        have hFlsK := hStepFalse KLoop i' m' hc hB
        have hUnK := denote_unshiftLabelsTFlat Val Cont KLoop exitBlk (⟨.bits w, i'⟩ :: vs) [] ls
          hJmp0
        have hUnE := denote_unshiftLabelsTFlat Val Cont JExit exitBlk (⟨.bits w, i'⟩ :: vs) [] ls
          hJmp0
        rw [List.length_nil, List.nil_append, List.nil_append] at hUnK hUnE
        dsimp only [ls1]; rw [← hUnE, hUnK]; exact hFlsK
  have hToK : ∀ (i' : BitVec w) (m' : Mem 64), JLoop (i', ()) m' → KLoop (i', ()) m' :=
    fun i' m' hj => lfp_le hClOrig .here (i', ()) m' hj
  have hLoopTrue : ∀ (i' : BitVec w) (m' : Mem 64), cmpProp i' → JLoop (i', ()) m' →
      JDoWhile (i', ()) m' := fun i' m' hc hJ => by
    have hK := hToK i' m' hJ
    dsimp only [KLoop] at hK; rw [ite_eq_left ((cmpProp_iff_bv i').2 hc)] at hK; exact hK
  have hLoopFalse : ∀ (i' : BitVec w) (m' : Mem 64), ¬ cmpProp i' → JLoop (i', ()) m' →
      JExit (i', ()) m' := fun i' m' hc hJ => by
    have hK := hToK i' m' hJ
    have hnf : ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) :=
      fun h => hc ((cmpProp_iff_bv i').1 h)
    dsimp only [KLoop] at hK; rw [ite_eq_right (by simp [hnf])] at hK; exact hK
  exact hInner JLoop JDoWhile JExit hJInit hBodyStep hLoopTrue hLoopFalse

public theorem sigma_atom_bytes_eq {t1 t2 : Ty} {v1 : Val t1} {v2 : Val t2}
    (h : (⟨t1, v1⟩ : (u : Ty) × Val u) = ⟨t2, v2⟩) :
    t1.bytes = t2.bytes ∧
    Int.toBytes t1.bytes (BitVec.setWidth (8 * t1.bytes) (toBits t1 v1)).toInt =
      Int.toBytes t2.bytes (BitVec.setWidth (8 * t2.bytes) (toBits t2 v2)).toInt := by
  cases h; exact ⟨rfl, rfl⟩

public theorem mkSmallFill_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {w : Nat} (hw : w = if is32 then 32 else 64)
    {isLt : Bool} (initVal bndVal : BitVec w) {trip : Nat} {st : StoreSpec} {sc : ScalarStream}
    {body : TFlat rs} {m : Mem 64} {JLoop : Cont [.bits w]}
    (hTrip : constTripCount? w isLt initVal bndVal = some trip)
    (hTripPos : 1 ≤ trip) (hBytesSmall : trip * (1 <<< st.shift) ≤ 2 ^ 32)
    (hMatch : StreamMatchesSpec vs sc st)
    (hJmp0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hJInit : JLoop (initVal, ()) m)
    (hStepSc : ∀ (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true →
      JLoop (i', ()) m' →
      storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
      JLoop (i' + BitVec.ofNat w 1, ())
        (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom))
    (hFalseExit : ∀ (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true) →
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body)
        (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m') :
    wp Γ Q X (denote Val Cont (mkSmallFill w initVal trip st (stripJnzFalse body)) vs ls) m := by
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [hw]
  have hTripSpec :
      (isLt = false → bndVal.toNat + 1 < 2 ^ w) ∧
      (if isLt then initVal.toNat + trip = bndVal.toNat
       else initVal.toNat + trip = bndVal.toNat + 1) := by
    dsimp only [constTripCount?] at hTrip
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTrip ⊢
    · split at hTrip
      · rename_i h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        cases hTrip; exact ⟨fun _ => h.2, by omega⟩
      · cases hTrip
    · split at hTrip
      · cases hTrip; exact ⟨fun _ => by contradiction, by omega⟩
      · cases hTrip
  let hiCut : Nat := if isLt then bndVal.toNat else bndVal.toNat + 1
  have hCutLt : hiCut < 2 ^ w := by
    dsimp only [hiCut]; cases isLt with
    | true => exact bndVal.isLt
    | false => exact hTripSpec.1 rfl
  have hSumCut : initVal.toNat + trip = hiCut := by
    dsimp only [hiCut]; cases isLt <;> simpa using hTripSpec.2
  have hCmpStep : ∀ i' : BitVec w, i'.toNat < hiCut →
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true := by
    intro i' hi; dsimp only [hiCut] at hi
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; exact hi
  have hShPos : 1 ≤ 1 <<< st.shift := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  let iTrip := initVal + BitVec.ofNat w trip
  have hTripLtW : trip < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (by rcases hwEq with rfl | rfl <;> omega : 32 ≤ w)
    have : trip ≤ trip * (1 <<< st.shift) := Nat.le_mul_of_pos_right trip hShPos
    rcases hwEq with rfl | rfl <;> omega
  have hITripNat : iTrip.toNat = hiCut := by
    dsimp only [iTrip]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTripLtW, hSumCut,
      Nat.mod_eq_of_lt hCutLt]
  have hExitFalse :
      ¬ ((if isLt then decide (iTrip < bndVal) else decide (iTrip ≤ bndVal)) = true) := by
    dsimp only [hiCut] at hITripNat
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hITripNat ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; omega
  have hShLe3 : st.shift ≤ 3 := hMatch.2.2.1 ▸ sc.hShLe
  have hTripLe32 : trip ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.le_mul_of_pos_right trip hShPos) hBytesSmall
  have hBndSc : trip * sc.tAtom.bytes ≤ 2 ^ 64 := by
    rw [sc.hBytesEq, hMatch.2.2.1]
    have h8 : 2 ^ st.shift ≤ 8 := by
      have : st.shift = 0 ∨ st.shift = 1 ∨ st.shift = 2 ∨ st.shift = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    exact Nat.le_trans (Nat.mul_le_mul hTripLe32 h8) (by decide)
  obtain ⟨hOkAll, hJEnd⟩ := runSingleScalarMem_step hwEq sc hiCut hCutLt
    (fun i' m' hi hJi => hStepSc i' m' (hCmpStep i' hi) hJi)
    initVal m hJInit trip (by omega) hBndSc
  let ptr0 := sc.ptr (bv64OfW initVal)
  let k64 := 8 >>> st.shift
  let n64 := trip / k64
  let rem := trip % k64
  have hk64Pos : 1 ≤ k64 := by
    dsimp only [k64]; have : st.shift = 0 ∨ st.shift = 1 ∨ st.shift = 2 ∨ st.shift = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hSplitTrip : n64 * k64 + rem = trip := by
    simpa [Nat.mul_comm] using Nat.div_add_mod trip k64
  let memFinal := m.storeBytes ptr0 (List.replicate trip sc.atomBytes).flatten
  have hEndRun : ∀ (baseVs extra1 extra2 : List ((t : Ty) × Val t)),
      baseVs.length + (extra1.length + extra2.length) = (extra2 ++ extra1 ++ baseVs).length →
      wp Γ Q X (denote Val Cont
        (TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 (baseVs.length + (extra1.length + extra2.length))
            (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        (extra2 ++ (extra1 ++ baseVs) ++ vs) ls) memFinal := by
    intro baseVs extra1 extra2 hL
    dsimp only [op1]; rw [denote_let_eq, denoteArgs_singleton_eq]
    have hImm : denoteArg (extra2 ++ (extra1 ++ baseVs) ++ vs)
        (.imm iTrip : Arg K (.bits w)) = some (.imm iTrip) := rfl
    rw [hImm, wp_let]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
    dsimp only [vals, Arg.val, pushTup]
    have hSh := denote_shiftTFlat Val Cont (unshiftLabelsTFlat 0 (stripJnzFalse body))
      [⟨.bits w, iTrip⟩] (extra2 ++ extra1 ++ baseVs) vs ls
    rw [List.length_singleton, List.singleton_append, List.cons_append] at hSh
    rw [show (⟨.bits w, iTrip⟩ :: (extra2 ++ (extra1 ++ baseVs) ++ vs)) =
        ⟨.bits w, iTrip⟩ :: (extra2 ++ extra1 ++ baseVs ++ vs) by simp [List.append_assoc]]
    rw [hL, hSh]
    have hUn := denote_unshiftLabelsTFlat Val Cont JLoop (stripJnzFalse body)
      ([⟨.bits w, iTrip⟩] ++ vs) [] ls hJmp0
    rw [List.length_nil, List.nil_append, List.nil_append, List.singleton_append] at hUn
    rw [List.nil_append, hUn]; exact hFalseExit iTrip memFinal hExitFalse hJEnd
  have hStoresRun : ∀ (baseVs : List ((t : Ty) × Val t)),
      lookupV (baseVs ++ vs) i64 0 = some ptr0 →
      wp Γ Q X (denote Val Cont
        (mkConstStoreRun i64 st.fill64 8 n64 0 0 fun p1 off1 =>
          match st.shift with
          | 0 => mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1 rem p1 off1 fun p2 _ =>
              TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 (baseVs.length + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body)))
          | 1 => mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2 rem p1 off1 fun p2 _ =>
              TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 (baseVs.length + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body)))
          | 2 => mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4 rem p1 off1 fun p2 _ =>
              TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 (baseVs.length + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body)))
          | _ => mkConstStoreRun i64 st.fill64 8 rem p1 off1 fun p2 _ =>
              TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 (baseVs.length + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        (baseVs ++ vs) ls) m := by
    intro baseVs hPtr0
    have hn64Mul : n64 * k64 ≤ trip := by omega
    have hkEq8 : k64 * sc.tAtom.bytes = 8 := by
      dsimp only [k64]; rw [← hMatch.2.2.1]; exact sc.hK64Mul
    have hOkWide : ∀ j < n64, storeOk m i64 (ptr0 + BitVec.ofNat 64 (0 + 8 * j)) := by
      simpa only [Nat.zero_add] using storeOk_split_8 m sc.tAtom ptr0 n64 k64 hkEq8
        sc.bytes_pos (fun j hj => hOkAll j (Nat.lt_of_lt_of_le hj hn64Mul))
    have hn64Le : n64 ≤ trip := Nat.div_le_self _ _
    have hn64Bnd8 : 0 + n64 * 8 ≤ 2 ^ 64 := by
      have : n64 * 8 ≤ trip * 8 := Nat.mul_le_mul_right 8 hn64Le
      omega
    refine mkConstStoreRun_wp i64 st.fill64 8 rfl (by decide) n64 0 0 (baseVs ++ vs) ls hPtr0
      hn64Bnd8 hOkWide _ ?_
    intro extra1
    have hPtr1 : lookupV ((extra1 ++ baseVs) ++ vs) i64 extra1.length = some ptr0 := by
      rw [List.append_assoc]; simpa only [Nat.zero_add] using
        (lookupV_append_extra extra1 (baseVs ++ vs)).trans hPtr0
    let mem1 := m.storeBytes (ptr0 + BitVec.ofNat 64 0)
      (List.replicate n64 (Int.toBytes 8 (BitVec.setWidth (8 * 8)
        (toBits i64 st.fill64)).toInt)).flatten
    have hMem1Eq : mem1 = m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten := by
      dsimp only [mem1, k64]
      rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      have hSw : BitVec.setWidth (8 * 8) (toBits i64 st.fill64) = st.fill64 := rfl
      rw [hSw, ← hMatch.2.2.2, ← sc.hWideBytes, ← hMatch.2.2.1, flatten_replicate_flatten]
      rfl
    have hMem1Dom : ∀ j < (List.replicate (n64 * k64) sc.atomBytes).flatten.length,
        (m.get? (ptr0 + BitVec.ofNat 64 j)).isSome = true := by
      intro j hj
      have hjLen : (List.replicate (n64 * k64) sc.atomBytes).flatten.length =
          (n64 * k64) * sc.tAtom.bytes := by
        rw [length_flatten_replicate, sc.atomBytes_length]
      rw [hjLen] at hj
      have hq : j / sc.tAtom.bytes < n64 * k64 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmem := (storeOk_iff_forall_mem m sc.tAtom _).1
        (hOkAll _ (Nat.lt_of_lt_of_le hq hn64Mul)) (j % sc.tAtom.bytes) (Nat.mod_lt _ sc.bytes_pos)
      have hsp : sc.tAtom.bytes * (j / sc.tAtom.bytes) + j % sc.tAtom.bytes = j :=
        Nat.div_add_mod j sc.tAtom.bytes
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hsp] at hmem
    have hRemStep : ∀ (tRem : Ty) (vRem : Val tRem) (stride : Nat),
        (⟨sc.tAtom, sc.fillAtom⟩ : (u : Ty) × Val u) = ⟨tRem, vRem⟩ →
        stride = tRem.bytes →
        wp Γ Q X (denote Val Cont
          (mkConstStoreRun tRem vRem stride rem (0 + extra1.length) (0 + n64 * 8)
            fun p2 _ =>
              TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 (baseVs.length + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
          (extra1 ++ baseVs ++ vs) ls) mem1 := by
      intro tRem vRem stride hSig hStr
      subst hStr
      obtain ⟨hTBytes, hAbEq⟩ := sigma_atom_bytes_eq hSig
      have hBytesPosR : 0 < tRem.bytes := by rw [← hTBytes]; exact sc.bytes_pos
      have hn64B : n64 * 8 = (n64 * k64) * sc.tAtom.bytes := by
        rw [← hkEq8, Nat.mul_assoc]
      have hOkRem : ∀ j < rem,
          storeOk mem1 tRem (ptr0 + BitVec.ofNat 64 (n64 * 8 + tRem.bytes * j)) := by
        intro j hj
        rw [hMem1Eq, storeOk_storeBytes_iff m ptr0 _ hMem1Dom]
        rw [storeOk_iff_forall_mem, ← hTBytes, ← storeOk_iff_forall_mem]
        rw [hn64B, Nat.mul_comm (n64 * k64) sc.tAtom.bytes, ← Nat.mul_add]
        exact hOkAll (n64 * k64 + j) (by rw [← hSplitTrip]; omega)
      have hBndR : n64 * 8 + rem * tRem.bytes ≤ 2 ^ 64 := by
        rw [hn64B, hTBytes, ← Nat.add_mul, hSplitTrip, ← hTBytes]; exact hBndSc
      rw [Nat.zero_add, Nat.zero_add]
      refine mkConstStoreRun_wp tRem vRem tRem.bytes rfl hBytesPosR rem extra1.length (n64 * 8)
        (extra1 ++ baseVs ++ vs) ls hPtr1 hBndR hOkRem _ ?_
      intro extra2
      have hAbR : Int.toBytes tRem.bytes
          (BitVec.setWidth (8 * tRem.bytes) (toBits tRem vRem)).toInt = sc.atomBytes := by
        simpa [ScalarStream.atomBytes] using hAbEq.symm
      rw [hAbR, hMem1Eq]
      have hLen1 : (List.replicate (n64 * k64) sc.atomBytes).flatten.length = n64 * 8 := by
        rw [length_flatten_replicate, sc.atomBytes_length, Nat.mul_assoc, hkEq8]
      have hLB : (List.replicate (n64 * k64) sc.atomBytes).flatten.length +
          (List.replicate rem sc.atomBytes).flatten.length ≤ 2 ^ 64 := by
        rw [hLen1, length_flatten_replicate, sc.atomBytes_length, hTBytes]; exact hBndR
      rw [← hLen1, storeBytes_append _ _ _ _ hLB, ← List.flatten_append, ← list_replicate_add,
        hSplitTrip, ← List.append_assoc extra2 (extra1 ++ baseVs) vs]
      exact hEndRun baseVs extra1 extra2 (by simp [List.length_append]; omega)
    have hSpF := splatVal64_shift_bytes sc.fillAtom
      (by simpa [hMatch.2.2.1, hMatch.2.2.2] using sc.hSplat)
    rw [← List.append_assoc extra1 baseVs vs]
    change wp Γ Q X _ mem1
    cases hSh : st.shift with
    | zero => exact hRemStep (.bits 8) (st.fill64.setWidth 8) 1 (hSpF.1 hSh) rfl
    | succ s1 =>
      cases s1 with
      | zero => exact hRemStep (.bits 16) (st.fill64.setWidth 16) 2 (hSpF.2.1 hSh) rfl
      | succ s2 =>
        cases s2 with
        | zero => exact hRemStep (.bits 32) (st.fill64.setWidth 32) 4 (hSpF.2.2.1 hSh) rfl
        | succ s3 =>
          have hGe3 : st.shift ≥ 3 := by omega
          have ⟨hEq3, hSig⟩ := hSpF.2.2.2 hGe3
          exact hRemStep i64 st.fill64 8 hSig rfl
  dsimp only [mkSmallFill]; dsimp only [op2]
  have hInit64 : (initVal.setWidth 64) = bv64OfW initVal := rfl
  cases hOff : st.off? with
  | none =>
    have hO0 : sc.oVal = 0#64 := by
      have hm2 := hMatch.2.1; dsimp only [offVal] at hm2; rw [hOff] at hm2
      exact (Option.some.inj hm2).symm
    rw [denote_let_eq, denoteArgs_pair_eq, hMatch.1]
    have hImm : denoteArg vs (.imm (initVal.setWidth 64 <<< st.shift) : Arg K i64) =
        some (.imm (initVal.setWidth 64 <<< st.shift)) := rfl
    rw [hImm, wp_let]; dsimp only [Op.wp]
    refine liftOp_add64_args_wp (a := sc.baseA) (b := .imm (initVal.setWidth 64 <<< st.shift)) ?_
    have hPtrEq : sc.baseA.val +
        (Arg.imm (initVal.setWidth 64 <<< st.shift) : Arg Val i64).val = ptr0 := by
      dsimp only [Arg.val, ptr0, ScalarStream.ptr, bv64OfW]
      rw [hO0, BitVec.add_zero, hMatch.2.2.1]
    dsimp only [pushTup]; rw [hPtrEq]
    exact hStoresRun [⟨i64, ptr0⟩] rfl
  | some off =>
    have hm2 := hMatch.2.1; dsimp only [offVal] at hm2; rw [hOff] at hm2
    obtain ⟨offA, hdO, haO⟩ := Option.map_eq_some_iff.mp hm2
    rw [denote_let_eq, denoteArgs_pair_eq, hdO]
    have hImm : denoteArg vs (.imm (initVal.setWidth 64) : Arg K i64) =
        some (.imm (initVal.setWidth 64)) := rfl
    rw [hImm, wp_let]; dsimp only [Op.wp]
    refine liftOp_add64_args_wp (a := offA) (b := .imm (initVal.setWidth 64)) ?_
    dsimp only [pushTup]
    rw [show offA.val = sc.oVal from haO]
    change wp Γ Q X (denote Val Cont _ (⟨i64, sc.oVal + initVal.setWidth 64⟩ :: vs) ls) m
    by_cases hS0 : st.shift = 0
    · rw [ite_eq_left (by simp [hS0]), denote_let_eq, denoteArgs_pair_eq]
      have hBase1 : denoteArg (⟨i64, sc.oVal + initVal.setWidth 64⟩ :: vs)
          (tArgShift 1 st.base) = some sc.baseA := by
        simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := [])
          [⟨i64, sc.oVal + initVal.setWidth 64⟩] vs st.base).trans hMatch.1
      rw [hBase1, denoteArg_var0, wp_let]; dsimp only [Op.wp]
      refine liftOp_add64_args_wp (a := sc.baseA) (b := .var (sc.oVal + initVal.setWidth 64)) ?_
      have hPtrEq : sc.baseA.val + (Arg.var (sc.oVal + initVal.setWidth 64) : Arg Val i64).val =
          ptr0 := by
        dsimp only [Arg.val, ptr0, ScalarStream.ptr, bv64OfW]
        rw [hMatch.2.2.1, hS0, BitVec.shiftLeft_zero, BitVec.add_comm sc.oVal]
      dsimp only [pushTup]; rw [hPtrEq]
      have hB2 : (⟨i64, ptr0⟩ :: ⟨i64, sc.oVal + initVal.setWidth 64⟩ :: vs) =
          [⟨i64, ptr0⟩, ⟨i64, sc.oVal + initVal.setWidth 64⟩] ++ vs := rfl
      rw [hB2]
      exact hStoresRun [⟨i64, ptr0⟩, ⟨i64, sc.oVal + initVal.setWidth 64⟩] rfl
    · rw [ite_eq_right (beq_false_of_ne hS0 ▸ Bool.false_ne_true)]
      rw [denote_let_eq, denoteArgs_pair_eq, denoteArg_var0]
      have hImmS : denoteArg (⟨i64, sc.oVal + initVal.setWidth 64⟩ :: vs)
          (.imm (BitVec.ofNat 64 st.shift) : Arg K i64) =
          some (.imm (BitVec.ofNat 64 st.shift)) := rfl
      rw [hImmS, wp_let]; dsimp only [Op.wp]
      refine liftOp_shl_args_wp (a := .var (sc.oVal + initVal.setWidth 64))
        (s := BitVec.ofNat 64 st.shift) ?_
      have hMod : (BitVec.ofNat 64 st.shift).toNat % 64 = st.shift := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp only [Arg.val, pushTup]; rw [hMod]
      rw [denote_let_eq, denoteArgs_pair_eq]
      have hBase2 : denoteArg (⟨i64, (sc.oVal + initVal.setWidth 64) <<< st.shift⟩ ::
          ⟨i64, sc.oVal + initVal.setWidth 64⟩ :: vs) (tArgShift 2 st.base) = some sc.baseA := by
        simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := [])
          [⟨i64, (sc.oVal + initVal.setWidth 64) <<< st.shift⟩,
           ⟨i64, sc.oVal + initVal.setWidth 64⟩] vs st.base).trans hMatch.1
      rw [hBase2, denoteArg_var0, wp_let]; dsimp only [Op.wp]
      refine liftOp_add64_args_wp (a := sc.baseA)
        (b := .var ((sc.oVal + initVal.setWidth 64) <<< st.shift)) ?_
      have hPtrEq : sc.baseA.val +
          (Arg.var ((sc.oVal + initVal.setWidth 64) <<< st.shift) : Arg Val i64).val = ptr0 := by
        dsimp only [Arg.val, ptr0, ScalarStream.ptr, bv64OfW]
        rw [hMatch.2.2.1, BitVec.add_comm sc.oVal]
      dsimp only [pushTup]; rw [hPtrEq]
      exact hStoresRun [⟨i64, ptr0⟩, ⟨i64, (sc.oVal + initVal.setWidth 64) <<< st.shift⟩,
        ⟨i64, sc.oVal + initVal.setWidth 64⟩] rfl

/-! ## Section 1B: `widenFillExt_wp` & `widenFillExt_callsOk` -/

private theorem checkJump0Inc1Ext_checkTrueArm {rs : List Ty} {is32 : Bool} :
    (cont : TFlat rs) → (env : Array SymExt) →
    checkJump0Inc1Ext is32 env cont = true → checkTrueArmCounted is32 env 0 cont = true
  | .let_ op k, env, h => by
    dsimp only [checkJump0Inc1Ext] at h; rw [Bool.and_eq_true] at h
    dsimp only [checkTrueArmCounted]; rw [Bool.and_eq_true]
    exact ⟨h.1, checkJump0Inc1Ext_checkTrueArm k _ h.2⟩
  | .jump (ts := ts) j args, env, h => by
    cases j with
    | succ _ => simp [checkJump0Inc1Ext] at h
    | zero =>
      rcases ts with _ | ⟨t0, _ | _⟩
      · simp [checkJump0Inc1Ext] at h
      · cases t0 with
        | bits w =>
          rcases args with ⟨nextArg, ⟨⟩⟩
          exact h
        | bool | float _ | pair _ _ => cases h
      · simp [checkJump0Inc1Ext] at h
  | .roAddr _ _, _, h | .fnAddr _ _, _, h
  | .load _ _ _, _, h | .store _ _ _, _, h | .call _ _ _ _ _, _, h | .callInd _ _ _ _, _, h
  | .jnz _ _ _, _, h
  | .ret _, _, h | .exit _ _, _, h | .hlt, _, h | .group _ _, _, h => by cases h

private theorem matchMultiBodyTail_checkTrueArm {rs : List Ty} {is32 : Bool}
    {stores : List StoreSpec} :
    (t : TFlat rs) → (env : Array SymExt) → (acc : List StoreSpec) →
    matchMultiBodyTail is32 env acc t = some stores →
    checkTrueArmCounted is32 env 0 t = true
  | .let_ op k, env, acc, h => by
    dsimp only [matchMultiBodyTail] at h
    split at h
    · next hp =>
      dsimp only [checkTrueArmCounted]; rw [Bool.and_eq_true]
      exact ⟨hp, matchMultiBodyTail_checkTrueArm k _ acc h⟩
    · cases h
  | .store valArg addrArg cont, env, acc, h => by
    dsimp only [matchMultiBodyTail] at h
    split at h
    · cases h
    · cases valArg with
      | var _ => cases h
      | imm v =>
        cases hs : splatVal64 v with
        | none => simp [hs] at h
        | some sf =>
          cases ha : matchAddrExt is32 sf.1 (argToSym is32 env addrArg) with
          | none => simp [hs, ha] at h
          | some bo =>
            simp only [hs, ha] at h; split at h
            · next hc => exact checkJump0Inc1Ext_checkTrueArm cont env hc
            · exact matchMultiBodyTail_checkTrueArm cont env _ h
  | .roAddr _ _, _, _, h | .fnAddr _ _, _, _, h
  | .load _ _ _, _, _, h | .call _ _ _ _ _, _, _, h | .callInd _ _ _ _, _, _, h
  | .jnz _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h
  | .hlt, _, _, h | .group _ _, _, _, h => by cases h

private theorem matchMultiFillBody_checkTrueArm {rs : List Ty} {is32 : Bool}
    {fb : FillBound} {stores : List StoreSpec} :
    (tf : TFlat rs) → {env : Array SymExt} →
    matchMultiFillBody is32 env tf = some (fb, stores) →
    checkTrueArmCounted is32 env 0 (stripJnzTrue tf) = true
  | .let_ op k, env, h => by
    dsimp only [matchMultiFillBody] at h
    split at h
    · next hp =>
      dsimp only [stripJnzTrue, checkTrueArmCounted]; rw [Bool.and_eq_true]
      exact ⟨hp, matchMultiFillBody_checkTrueArm k h⟩
    · cases h
  | .jnz c t _, env, h => by
    dsimp only [matchMultiFillBody] at h
    cases hc : argToSym is32 env c <;> rw [hc] at h <;> first
      | cases h
      | (cases is32 <;> simp at h; exact matchMultiBodyTail_checkTrueArm t env [] h.1)
  | .roAddr _ _, _, h | .fnAddr _ _, _, h
  | .load _ _ _, _, h | .store _ _ _, _, h | .call _ _ _ _ _, _, h | .callInd _ _ _ _, _, h
  | .jump _ _, _, h
  | .ret _, _, h | .exit _ _, _, h | .hlt, _, h | .group _ _, _, h => by cases h

public theorem matchMultiFillBody_stripJnz_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (IvTy is32)} {fb : FillBound} {stores : List StoreSpec}
    {isLt : Bool} {bnd : Arg K (IvTy is32)} {bndA : Arg Val (IvTy is32)}
    (hFb : fb = mkFBTy is32 isLt bnd) (hBnd : denoteArg vsOuter bnd = some bndA) :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} →
    {m : Mem 64} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchMultiFillBody is32 env body = some (fb, stores) →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m →
    ((cmpBoundOk is32 isLt iVal bndA.val →
        wp Γ Q X (denote Val Cont (stripJnzTrue body)
          (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m) ∧
     (¬ cmpBoundOk is32 isLt iVal bndA.val →
        wp Γ Q X (denote Val Cont (stripJnzFalse body)
          (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m))
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchMultiFillBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue, stripJnzFalse]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none =>
        rw [hda] at hwp
        exact ⟨fun _ => False.elim (wp_hlt_false hwp), fun _ => False.elim (wp_hlt_false hwp)⟩
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        have hRec := matchMultiFillBody_stripJnz_wp hFb hBnd k hm' hm hP
        constructor
        · intro hc; rw [denote_let_eq, hda]; dsimp only [Op.wp]; rw [wp_let]
          refine hBack _ ?_; rw [pushTup_append_assoc]; exact hRec.1 hc
        · intro hc; rw [denote_let_eq, hda]; dsimp only [Op.wp]; rw [wp_let]
          refine hBack _ ?_; rw [pushTup_append_assoc]; exact hRec.2 hc
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c _ _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchMultiFillBody] at hm
    rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) c with
    | none =>
      rw [hdc] at hwp
      exact ⟨fun _ => False.elim (wp_hlt_false hwp), fun _ => False.elim (wp_hlt_false hwp)⟩
    | some cA =>
      rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
      have hRel := argToSym_correct hEnv c hdc
      cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;>
        first
        | cases hm
        | (cases is32 <;> simp at hm
           rcases hm with ⟨_, hpair⟩; cases hpair
           dsimp only [mkFBTy] at hFb; cases hFb
           rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
           dsimp only [stripJnzTrue, stripJnzFalse]
           refine ⟨fun hC => hwp.1 (by
               dsimp only [cmpBoundOk] at hC; rw [sigma_val_eq hCEq]; exact hC),
             fun hC => hwp.2 (Bool.eq_false_iff.mpr (by
               dsimp only [cmpBoundOk] at hC; rw [sigma_val_eq hCEq]; exact hC))⟩)
  | .roAddr _ _, _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, _, hm, _
  | .load _ _ _, _, _, _, _, hm, _ | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _ | .callInd _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchMultiFillBody] at hm; cases hm

private theorem widenFillExt_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {unrollN : Nat} (hu1 : 1 ≤ unrollN) (hu64 : unrollN ≤ 64)
    (is32 : Bool) {initArg : Arg K (.bits (if is32 then 32 else 64))} {isLt : Bool}
    {bnd : Arg K (.bits (if is32 then 32 else 64))} {stores : List StoreSpec}
    {body : TFlat rs} {m : Mem 64}
    (hwf1 : TFlat.wfCheck (pushTypes [.bits (if is32 then 32 else 64)] GOuter)
      (pushTypes [[.bits (if is32 then 32 else 64)]] DOuter) body = true)
    (hwf2 : TFlat.wfCheck (rs := rs) GOuter (pushTypes [[.bits (if is32 then 32 else 64)]] DOuter)
      (.jump (rs := rs) (ts := [.bits (if is32 then 32 else 64)]) 0 (initArg, ())) = true)
    (hm : matchMultiFillBody is32 #[] body = some (mkFB is32 isLt bnd, stores))
    (hzp0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hLen1 : 1 ≤ stores.length) (_hLen8 : stores.length ≤ 8)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits (if is32 then 32 else 64)]]) (.cons body .nil)
        (.jump (ts := [.bits (if is32 then 32 else 64)]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (mkMultiWideWrapper (if is32 then 32 else 64) isLt initArg bnd stores
        (computeMultiStepK unrollN stores) body) vs ls) m := by
  let w := if is32 then 32 else 64
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
  have hInitWf : checkArg GOuter (.bits w) initArg = true := by
    simpa [pushTypes, checkArgs, w] using hwf2.2
  have hmWf := matchMultiFillBody_wf (GOuter := GOuter)
    (D := [if is32 then i32 else i64] :: DOuter) (is32 := is32) body hEmpty
    (show body.wfCheck ([] ++ (if is32 then i32 else i64) :: GOuter)
        ([if is32 then i32 else i64] :: DOuter) = true by
      cases is32 <;> simpa [pushTypes] using hwf1) hm
  have hBndWf : checkArg GOuter (.bits w) bnd = true := by cases is32 <;> exact hmWf.1.2
  have hStep := computeMultiStepK_spec unrollN stores hu1 hu64 hLen1
    (fun s hs => (hmWf.2 s hs).2.2)
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hInitWf)
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
    at hwp
  let JLoopOrig : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[.bits w], JLoopOrig⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with
    | mk jl u => cases u; dsimp only [JLoopOrig]; rw [hEq]; rfl
  have hJInit : JLoopOrig (initA.val, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    dsimp only [vals, Arg.val] at hwp; rw [wp_jump] at hwp; exact hwp
  have hArm : checkTrueArmCounted is32 #[] 0 (stripJnzTrue body) = true :=
    matchMultiFillBody_checkTrueArm body hm
  have hStepT : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m' := by
    intro J i' m' hc hB
    cases is32
    · exact (matchMultiFillBody_stripJnz_wp (ls := ⟨[.bits w], J⟩ :: ls) rfl hdBnd body
        symExtEnvMatch_empty hm hB).1 hc
    · exact (matchMultiFillBody_stripJnz_wp (ls := ⟨[.bits w], J⟩ :: ls) rfl hdBnd body
        symExtEnvMatch_empty hm hB).1 hc
  have hStepF : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m' := by
    intro J i' m' hc hB
    cases is32
    · exact (matchMultiFillBody_stripJnz_wp (ls := ⟨[.bits w], J⟩ :: ls) rfl hdBnd body
        symExtEnvMatch_empty hm hB).2 hc
    · exact (matchMultiFillBody_stripJnz_wp (ls := ⟨[.bits w], J⟩ :: ls) rfl hdBnd body
        symExtEnvMatch_empty hm hB).2 hc
  dsimp only [mkMultiWideWrapper]
  refine mkDoWhileTail_wp is32 rfl isLt hdBnd hzp0 hArm hStepT hStepF hJInit ?_
  intro JLoop JDoWhile JExit hJI hBodyStep hLoopTrue hLoopFalse
  cases is32 with
  | true =>
    obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
      matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (is32 := true) (JLoop := JLoop) hCtxV body hEmpty
        (by simpa [pushTypes] using hwf1) hm
    dsimp only [mkFB] at hFb; cases hFb
    have hStepScal : ∀ (i' : BitVec 32) (m' : Mem 64),
        i'.toNat < bndA.val.toNat → JLoop (i', ()) m' →
        ScalarChainOk m' (bv64OfW i') ss ∧
        JLoop (i' + BitVec.ofNat 32 1, ()) (applyScalarChain m' (bv64OfW i') ss) := by
      intro i' m' hiLt hJi
      have hCmpT : cmpBoundOk true isLt i' bndA.val := by
        have hLe := Nat.le_of_lt hiLt
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      have hbm := hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmpT (hBodyStep i' m' hJi)
      dsimp only [incLoopVal] at hbm; simpa only [bv64OfW_32] using hbm
    exact widenFillExt_loop_wp hwEq hu1 hu64 isLt hdInit hdBnd hLen1 hStep hF2 hJI
      hLoopTrue hLoopFalse hStepScal
  | false =>
    obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
      matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (is32 := false) (JLoop := JLoop) hCtxV body hEmpty
        (by dsimp only [pushTypes] at hwf1; exact hwf1) hm
    dsimp only [mkFB] at hFb; cases hFb
    have hStepScal : ∀ (i' : BitVec 64) (m' : Mem 64),
        i'.toNat < bndA.val.toNat → JLoop (i', ()) m' →
        ScalarChainOk m' (bv64OfW i') ss ∧
        JLoop (i' + BitVec.ofNat 64 1, ()) (applyScalarChain m' (bv64OfW i') ss) := by
      intro i' m' hiLt hJi
      have hCmpT : cmpBoundOk false isLt i' bndA.val := by
        have hLe := Nat.le_of_lt hiLt
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      have hbm := hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmpT (hBodyStep i' m' hJi)
      dsimp only [incLoopVal] at hbm; simpa only [bv64OfW_64] using hbm
    exact widenFillExt_loop_wp hwEq hu1 hu64 isLt hdInit hdBnd hLen1 hStep hF2 hJI
      hLoopTrue hLoopFalse hStepScal

public theorem widenFillExt_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {constEnv : ConstEnv}
    (hConst : ∀ {t : Ty} (a : Arg K t) (v : Val t),
      resolveConstVal constEnv a = some v → ∃ a', denoteArg vs a = some a' ∧ a'.val = v)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hw : widenFillExt unrollN ts0 body k constEnv = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨hu1, hu64, hCase⟩ := widenFillExt_eq_some hw
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  rcases hCase with ⟨rfl, initArg, isLt, bnd, stores, rfl, hm, h1, h8, hSub⟩ |
      ⟨rfl, initArg, isLt, bnd, stores, rfl, hm, h1, h8, hzp0, rfl⟩
  · rcases hSub with ⟨st, rfl, hts⟩ | ⟨hzp0, rfl⟩
    · obtain ⟨hzp0, iv, bv, trip, hResI, hResB, hTrip, hTripPos, hBndSz, rfl⟩ :=
        trySmallConstFill_eq_some hts
      obtain ⟨initA, hdInit, hIV⟩ := hConst initArg iv hResI
      obtain ⟨bndA, hdBnd, hBV⟩ := hConst bnd bv hResB
      subst hIV; subst hBV
      have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
      have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
      have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
      let bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]] := fun Js =>
        denoteB Val Cont (.cons (ts := [i32]) body .nil) vs (pushTup Js ls)
      have hWfB (Js₁ Js₂ : Tup Cont [[i32]]) :
          WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
            (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
            (bodies Js₁) (bodies Js₂) :=
        denoteB_wf (.cons (ts := [i32]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
      rw [denote_group_eq] at hwp
      rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
        denote_wf (.jump (ts := [i32]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
        at hwp
      let JLoop : Cont [i32] := (lfp Γ Q X bodies).fst
      have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[i32], JLoop⟩ :: ls := by
        cases hEq : lfp Γ Q X bodies with
        | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
      have hJInit : JLoop (initA.val, ()) m := by
        rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
        dsimp only [vals, Arg.val] at hwp; rw [wp_jump] at hwp; exact hwp
      have hBodyStep : ∀ i' m', JLoop (i', ()) m' →
          wp Γ Q X (denote Val Cont body (⟨i32, i'⟩ :: vs) (⟨[i32], JLoop⟩ :: ls)) m' := by
        intro i' m' hJi
        have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
        change wp Γ Q X ((denoteB Val Cont (.cons (ts := [i32]) body .nil) vs
          (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
        rwa [hPushJs, denoteB_cons_eq] at hUnr
      obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
        matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
          (is32 := true) (JLoop := JLoop) hCtxV body hEmpty (by simpa [pushTypes] using hwf.1) hm
      cases hFb
      cases hF2 with
      | cons hM hNil =>
        cases hNil
        rename_i sc
        have hStepSc : ∀ (i' : BitVec 32) (m' : Mem 64),
            (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
            JLoop (i', ()) m' →
            storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
            JLoop (i' + BitVec.ofNat 32 1, ())
              (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom) := by
          intro i' m' hCmp hJi
          have hSc := hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmp
            (hBodyStep i' m' hJi)
          exact ⟨hSc.1.1, hSc.2⟩
        have hFlsExit : ∀ (i' : BitVec 32) (m' : Mem 64),
            ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
            JLoop (i', ()) m' →
            wp Γ Q X (denote Val Cont (stripJnzFalse body)
              (⟨i32, i'⟩ :: vs) (⟨[i32], JLoop⟩ :: ls)) m' := fun i' m' hCmp hJi =>
          (matchMultiFillBody_stripJnz_wp (ls := ⟨[i32], JLoop⟩ :: ls) rfl hdBnd body
            symExtEnvMatch_empty hm (hBodyStep i' m' hJi)).2 hCmp
        have hBytesSmall : trip * (1 <<< st.shift) ≤ 2 ^ 32 := by omega
        exact mkSmallFill_wp (is32 := true) rfl initA.val bndA.val hTrip hTripPos hBytesSmall hM
          hzp0 hJInit hStepSc hFlsExit
    · exact widenFillExt_wp_case hCtxV hu1 hu64 true hwf.1 hwf.2 hm hzp0 h1 h8 hwp
  · exact widenFillExt_wp_case hCtxV hu1 hu64 false hwf.1 hwf.2 hm hzp0
      (Nat.le_trans (by decide) h1) h8 hwp

private theorem mkSeqStoresGo_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fill64 : BitVec 64) (cont : Nat → TFlat rs)
    (hCont : ∀ d, PassFlatKit.callsOkTF allowed exits (cont d)) :
    ∀ (m r : Nat), PassFlatKit.callsOkTF allowed exits (mkSeqStoresGo fill64 m r cont)
  | m, 0 => hCont (m - 1)
  | m, r + 1 => by
    dsimp only [mkSeqStoresGo]
    simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
    exact mkSeqStoresGo_callsOk fill64 cont hCont (m + 1) r

private theorem mkSeqStores_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fill64 : BitVec 64) (cont : Nat → TFlat rs)
    (hCont : ∀ d, PassFlatKit.callsOkTF allowed exits (cont d)) :
    ∀ n64, PassFlatKit.callsOkTF allowed exits (mkSeqStores fill64 n64 cont)
  | 0 => trivial
  | r + 1 => mkSeqStoresGo_callsOk fill64 cont hCont 1 r

private theorem emitWideStreams_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w stepK : Nat) :
    (stores : List StoreSpec) → ∀ (d iD i64D : Nat),
      PassFlatKit.callsOkTF allowed exits (emitWideStreams (rs := rs) w stepK stores d iD i64D)
  | [], _, _, _ => trivial
  | st :: rest, d, iD, i64D => by
    dsimp only [emitWideStreams]
    have hAfterOff : ∀ d1 iD1 i64D1 idx,
        PassFlatKit.callsOkTF allowed exits
          (if (st.shift == 0) = true then
            TFlat.let_ (op2 (.add i64) (tArgShift d1 st.base) idx)
              (mkSeqStores (rs := rs) st.fill64 (stepK / (8 >>> st.shift)) (fun pushed =>
                emitWideStreams w stepK rest (d1 + 1 + pushed)
                  (iD1 + 1 + pushed) (i64D1 + 1 + pushed)))
          else
            TFlat.let_ (op2 (.shl i64) idx (.imm (BitVec.ofNat 64 st.shift)))
              (TFlat.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
                (mkSeqStores (rs := rs) st.fill64 (stepK / (8 >>> st.shift)) (fun pushed =>
                  emitWideStreams w stepK rest (d1 + 1 + 1 + pushed)
                    (iD1 + 1 + 1 + pushed) (i64D1 + 1 + 1 + pushed))))) := by
      intro d1 iD1 i64D1 _
      by_cases hs : (st.shift == 0) = true
      · rw [ite_eq_left hs]
        exact mkSeqStores_callsOk st.fill64 _ (fun _ => emitWideStreams_callsOk w stepK rest _ _ _)
          _
      · rw [ite_eq_right hs]
        exact mkSeqStores_callsOk st.fill64 _ (fun _ => emitWideStreams_callsOk w stepK rest _ _ _)
          _
    cases st.off?
    · exact hAfterOff d iD i64D _
    · exact hAfterOff _ _ _ _

private theorem mkPairChecks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w)) :
    (pairs : List ((Nat × Nat) × (Nat × Nat))) → (d : Nat) →
      PassFlatKit.callsOkTF allowed exits (mkPairChecks (rs := rs) w initArg pairs d)
  | [], _ => trivial
  | _ :: rest, d => ⟨mkPairChecks_callsOk w initArg rest (d + 3), trivial⟩

private theorem mkStreamBounds_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (initArg : Arg K (.bits w)) (rL iL : Nat) :
    (stores : List StoreSpec) → (d : Nat) → (ivs : List (Nat × Nat)) →
      PassFlatKit.callsOkTF allowed exits (mkStreamBounds (rs := rs) w initArg rL iL stores d ivs)
  | [], d, ivs => mkPairChecks_callsOk w initArg (allIdxPairs ivs) d
  | st :: rest, d, ivs => by
    dsimp only [mkStreamBounds]
    cases st.off? <;> cases hS : st.shift == 0 <;>
      simp only [Bool.false_eq_true, ite_true, ite_false,
        PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz,
        PassFlatKit.callsOkTF_jump, and_true] <;>
      exact mkStreamBounds_callsOk w initArg rL iL rest _ _

private theorem mkMultiWideWrapper_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (isLt : Bool) (initArg bound : Arg K (.bits w))
    (stores : List StoreSpec) (stepK : Nat) {body : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body) :
    PassFlatKit.callsOkTF allowed exits
      (mkMultiWideWrapper (rs := rs) w isLt initArg bound stores stepK body) := by
  dsimp only [mkMultiWideWrapper, mkMultiWideBody, mkDisjointCheckAfterStep]
  refine callsOk_mkDoWhileTail w isLt bound hb ?_
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
    PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
  refine ⟨by
    by_cases hw32 : (w == 32) = true
    · rw [ite_eq_left hw32]; exact emitWideStreams_callsOk w stepK _ _ _ _
    · rw [ite_eq_right hw32]; exact emitWideStreams_callsOk w stepK _ _ _ _, ?_⟩
  by_cases hsl : stores.length ≤ 1
  · rw [ite_eq_left hsl]; trivial
  · rw [ite_eq_right hsl]
    by_cases hw32 : w = 32
    · subst hw32; rw [dite_eq_left rfl]; exact mkStreamBounds_callsOk 32 _ _ _ _ _ _
    · rw [dite_eq_right hw32]
      by_cases hw64 : w = 64
      · subst hw64; rw [dite_eq_left rfl]; exact ⟨mkStreamBounds_callsOk 64 _ _ _ _ _ _, trivial⟩
      · rw [dite_eq_right hw64]; trivial

public theorem widenFillExt_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts0 : List Ty}
    {unrollN : Nat} {constEnv : ConstEnv} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hw : widenFillExt unrollN ts0 body k constEnv = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, hCase⟩ := widenFillExt_eq_some hw
  rcases hCase with ⟨rfl, initArg, isLt, bnd, stores, rfl, _, _, _, hSub⟩ |
      ⟨rfl, initArg, isLt, bnd, stores, rfl, _, _, _, _, rfl⟩
  · rcases hSub with ⟨st, rfl, hts⟩ | ⟨_, rfl⟩
    · exact callsOk_trySmallConstFill hb hts
    · exact mkMultiWideWrapper_callsOk 32 isLt initArg bnd stores _ hb
  · exact mkMultiWideWrapper_callsOk 64 isLt initArg bnd stores _ hb

/-! ## Section 2: `stripJnzTrue`, Join, & Chain Helpers -/

public theorem wfCheckB_cons_nil {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (ts : List Ty) (b : TFlat rs) :
    (TBlocks.cons (ts := ts) b .nil).wfCheck G D = b.wfCheck (pushTypes ts G) D := by
  rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true]

private theorem wfCheck_checkJoinEntry0 {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    {DPre DMid DPost : List (List Ty)} → 1 ≤ DPre.length →
    checkJoinEntry0 is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: DPost) = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkJoinEntry0 k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkJoinEntry0 k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) h1 hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkJoinEntry0 k h1 hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkJoinEntry0 t h1 hc.1 hwf.1.2⟩,
      wfCheck_checkJoinEntry0 e h1 hc.2 hwf.2⟩
  | .jump j args, _, _, DPre, DMid, DPost, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : j == 0
    · rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
      have hEq0 : j = 0 := beq_iff_eq.mp hj0; subst hEq0
      rcases DPre with _ | ⟨d0, dr⟩; · cases h1
      rw [List.cons_append, listGet?_cons_zero_eq] at hwf ⊢; exact hwf
    · rw [ite_eq_right (by simp [hj0])] at hc
      by_cases hjT : j == DPre.length
      · have hEqT : j = DPre.length := beq_iff_eq.mp hjT; subst hEqT
        rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
        have hL1 : listGet? (DPre ++ [if is32 then i32 else i64] :: DPost) DPre.length =
            some [if is32 then i32 else i64] := by
          rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
            listGet?_cons_zero_eq]
        have hL2 : listGet? (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) DPre.length =
            some [if is32 then i32 else i64] := by
          rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
            listGet?_cons_zero_eq]
        rw [hL1] at hwf; rw [hL2]; exact hwf
      · rw [ite_eq_right (by simp [hjT])] at hc; cases hc
  | .roAddr _ _, _, _, _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, _, _, _, hc, _ | .callInd _ _ _ _, _, _, _, _, _, _, hc, _
  | .ret _, _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, _, _, hc, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

public theorem wfCheck_checkTrueArmCounted {rs : List Ty} {GOuter : List Ty} {is32 : Bool} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    {DPre DMid DPost : List (List Ty)} →
    checkTrueArmCounted is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: DPost) = true →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter)
      (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkTrueArmCounted k (GLocal := pushTypes ts GLocal) (DMid := DMid)
      (DPost := DPost) hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rw [← pushTypes_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .load t _ k, GLocal, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    have hRec := wfCheck_checkTrueArmCounted k (GLocal := t :: GLocal) (DMid := DMid)
      (DPost := DPost) hc (by rw [List.cons_append]; exact hwf.2)
    rw [List.cons_append] at hRec
    exact ⟨hwf.1, hRec⟩
  | .store _ _ k, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkTrueArmCounted k hc hwf.2⟩
  | .jnz _ t e, _, _, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted t hc.1 hwf.1.2⟩,
      wfCheck_checkTrueArmCounted e hc.2 hwf.2⟩
  | .jump j _, _, _, DPre, DMid, DPost, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hEqT : j = DPre.length := beq_iff_eq.mp hc.1; subst hEqT
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
    have hL1 : listGet? (DPre ++ [if is32 then i32 else i64] :: DPost) DPre.length =
        some [if is32 then i32 else i64] := by
      rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
        listGet?_cons_zero_eq]
    have hL2 : listGet? (DPre ++ [if is32 then i32 else i64] :: (DMid ++ DPost)) DPre.length =
        some [if is32 then i32 else i64] := by
      rw [listGet?_append_drop DPre _ DPre.length (Nat.le_refl _), Nat.sub_self,
        listGet?_cons_zero_eq]
    rw [hL1] at hwf; rw [hL2]; exact hwf
  | .group (sig := [ts1]) (.cons b1 .nil) k, GLocal, env, DPre, DMid, DPost, hc, hwf => by
    rw [checkTrueArmCounted_group_one] at hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf ⊢
    have hb := wfCheck_checkTrueArmCounted b1 (GLocal := pushTypes ts1 GLocal)
      (DPre := ts1 :: DPre) (DMid := DMid) (DPost := DPost) hc.1.2
      (by rw [← pushTypes_append]; exact hwf.1)
    have hk := wfCheck_checkJoinEntry0 k (GLocal := GLocal) (DPre := ts1 :: DPre) (DMid := DMid)
      (DPost := DPost) (by simp) hc.2 (by simpa [pushTypes] using hwf.2)
    rw [← pushTypes_append] at hb
    exact ⟨hb, by simpa [pushTypes] using hk⟩
  | .group .nil _, _, _, _, _, _, hc, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, _, _, hc, _
  | .roAddr _ _, _, _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, _, _, hc, _ | .callInd _ _ _ _, _, _, _, _, _, hc, _
  | .ret _, _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, _, hc, _ | .hlt, _, _, _, _, _, hc, _ => by
    change false = true at hc; cases hc

public theorem wfCheck_mkUnrollChain {rs : List Ty} (stepBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hStep : stepBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    ∀ u : Nat, (mkUnrollChain stepBody ivTy u).wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true
  | 0 => by
    dsimp only [mkUnrollChain]
    rw [wfCheck_jump_eq, listGet?_cons_zero_eq]; dsimp only [checkArgs, checkArg, listGet?]
    cases listTyDecEq [ivTy] [ivTy] with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases tyDecEq ivTy ivTy with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl
  | u + 1 => by
    dsimp only [mkUnrollChain]
    exact wfCheck_inlineJumpTarget (mkUnrollChain stepBody ivTy u) ivTy
      (wfCheck_mkUnrollChain stepBody ivTy hStep u) stepBody [] [] hStep

private theorem checkArgs_cast_cons {G ts1 ts2 : List Ty} (h : ts1 = ts2)
    (a : Tup (Arg K) ts1) : checkArgs G (h ▸ a) = checkArgs G a := by
  subst h; rfl

private theorem wfCheck_checkJoinEntry0_elim {rs : List Ty} {GOuter : List Ty} {is32 : Bool}
    {nextBody : TFlat rs} {DPost : List (List Ty)}
    (hNext : nextBody.wfCheck (IvTy is32 :: GOuter) DPost = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} → {DPre : List (List Ty)} →
    1 ≤ DPre.length →
    checkJoinEntry0 is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ IvTy is32 :: GOuter) (DPre ++ [IvTy is32] :: DPost) = true →
    (inlineJumpTarget nextBody (IvTy is32) DPre.length GLocal.length tf).wfCheck
      (GLocal ++ IvTy is32 :: GOuter) (DPre ++ DPost) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := pushTypes ts GLocal)
      h1 hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .load t _ k, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := t :: GLocal)
      h1 hc (by rw [List.cons_append]; exact hwf.2)
    rwa [List.cons_append, List.length_cons] at hk
  | .store _ _ k, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkJoinEntry0_elim hNext k h1 hc hwf.2⟩
  | .jnz _ t e, _, _, _, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkJoinEntry0_elim hNext t h1 hc.1 hwf.1.2⟩,
      wfCheck_checkJoinEntry0_elim hNext e h1 hc.2 hwf.2⟩
  | .jump (ts := ts) j args, GLocal, _, DPre, h1, hc, hwf => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hEq0 : j = 0 := beq_iff_eq.mp hj0; subst hEq0
      dsimp only [inlineJumpTarget]
      rw [ite_eq_right (by simp [Nat.ne_of_lt h1])]
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf ⊢
      rcases DPre with _ | ⟨d0, dr⟩; · cases h1
      rw [List.cons_append, listGet?_cons_zero_eq] at hwf ⊢; exact hwf
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == DPre.length) = true
      · have hEqT : j = DPre.length := beq_iff_eq.mp hjT; subst hEqT
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, tsRest⟩
        · cases hc
        · cases t0 with
          | bits w =>
            cases tsRest with
            | cons _ _ => cases hc
            | nil =>
              dsimp only at hc; rw [Bool.and_eq_true] at hc
              have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc.1
              have hTs : [Ty.bits w] = [IvTy is32] := by cases is32 <;> subst hw <;> rfl
              dsimp only [inlineJumpTarget]
              rw [ite_eq_left hjT, dite_eq_left hTs]
              rw [wfCheck_jump_eq, Bool.and_eq_true,
                listGet?_append_drop DPre _ DPre.length (Nat.le_refl _),
                Nat.sub_self, listGet?_cons_zero_eq] at hwf
              have hAw : checkArgs (GLocal ++ IvTy is32 :: GOuter) (hTs ▸ args) = true := by
                rw [checkArgs_cast_cons]; exact hwf.2
              refine wfCheck_letBindTup (D := DPre ++ DPost) (hTs ▸ args) []
                (GLocal ++ IvTy is32 :: GOuter) _ hAw ?_
              have hSh := wfCheck_shiftTFlat [IvTy is32] (GLocal ++ [IvTy is32]) GOuter
                (DPre ++ DPost) (shiftLabelsTFlat 0 DPre.length nextBody)
              rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
              rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
              rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
              have hShL := wfCheck_shiftLabelsTFlat (IvTy is32 :: GOuter) [] DPre DPost nextBody
              rw [List.length_nil, List.nil_append, List.nil_append] at hShL
              rw [hShL]; exact hNext
          | bool | float _ | pair _ _ => cases hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .roAddr _ _, _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, _, hc, _ | .callInd _ _ _ _, _, _, _, _, hc, _
  | .ret _, _, _, _, _, hc, _
  | .exit _ _, _, _, _, _, hc, _ | .hlt, _, _, _, _, hc, _
  | .group _ _, _, _, _, _, hc, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

private theorem wfCheck_checkTrueArmCounted_elim {rs : List Ty} {GOuter : List Ty} {is32 : Bool}
    {nextBody : TFlat rs} {DPost : List (List Ty)}
    (hNext : nextBody.wfCheck (IvTy is32 :: GOuter) DPost = true) :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} → {DPre : List (List Ty)} →
    checkTrueArmCounted is32 env DPre.length tf = true →
    tf.wfCheck (GLocal ++ IvTy is32 :: GOuter) (DPre ++ [IvTy is32] :: DPost) = true →
    (inlineJumpTarget nextBody (IvTy is32) DPre.length GLocal.length tf).wfCheck
      (GLocal ++ IvTy is32 :: GOuter) (DPre ++ DPost) = true
  | .let_ (ts := ts) _ k, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkTrueArmCounted_elim hNext k (GLocal := pushTypes ts GLocal)
      hc.2 (by rw [← pushTypes_append]; exact hwf.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .load t _ k, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at hwf ⊢
    refine ⟨hwf.1, ?_⟩
    have hk := wfCheck_checkTrueArmCounted_elim hNext k (GLocal := t :: GLocal)
      hc (by rw [List.cons_append]; exact hwf.2)
    rwa [List.cons_append, List.length_cons] at hk
  | .store _ _ k, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, wfCheck_checkTrueArmCounted_elim hNext k hc hwf.2⟩
  | .jnz _ t e, _, _, _, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, wfCheck_checkTrueArmCounted_elim hNext t hc.1 hwf.1.2⟩,
      wfCheck_checkTrueArmCounted_elim hNext e hc.2 hwf.2⟩
  | .jump (ts := ts) j args, GLocal, _, DPre, hc, hwf => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hEqT : j = DPre.length := beq_iff_eq.mp hc.1; subst hEqT
    rcases ts with _ | ⟨t0, tsRest⟩
    · cases hc.2
    · cases t0 with
      | bits w =>
        cases tsRest with
        | cons _ _ => cases hc.2
        | nil =>
          have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
          have hw : w = if is32 then 32 else 64 := beq_iff_eq.mp hc2.1
          have hTs : [Ty.bits w] = [IvTy is32] := by cases is32 <;> subst hw <;> rfl
          dsimp only [inlineJumpTarget]
          rw [ite_eq_left hc.1, dite_eq_left hTs]
          rw [wfCheck_jump_eq, Bool.and_eq_true,
            listGet?_append_drop DPre _ DPre.length (Nat.le_refl _),
            Nat.sub_self, listGet?_cons_zero_eq] at hwf
          have hAw : checkArgs (GLocal ++ IvTy is32 :: GOuter) (hTs ▸ args) = true := by
            rw [checkArgs_cast_cons]; exact hwf.2
          refine wfCheck_letBindTup (D := DPre ++ DPost) (hTs ▸ args) []
            (GLocal ++ IvTy is32 :: GOuter) _ hAw ?_
          have hSh := wfCheck_shiftTFlat [IvTy is32] (GLocal ++ [IvTy is32]) GOuter
            (DPre ++ DPost) (shiftLabelsTFlat 0 DPre.length nextBody)
          rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
          rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
          rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
          have hShL := wfCheck_shiftLabelsTFlat (IvTy is32 :: GOuter) [] DPre DPost nextBody
          rw [List.length_nil, List.nil_append, List.nil_append] at hShL
          rw [hShL]; exact hNext
      | bool | float _ | pair _ _ => cases hc.2
  | .group (sig := [ts1]) (.cons b1 .nil) k, GLocal, env, DPre, hc, hwf => by
    rw [checkTrueArmCounted_group_one] at hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget, inlineJumpTargetB]
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf ⊢
    have hb := wfCheck_checkTrueArmCounted_elim hNext b1 (GLocal := pushTypes ts1 GLocal)
      (DPre := ts1 :: DPre) hc.1.2 (by rw [← pushTypes_append]; exact hwf.1)
    have hk := wfCheck_checkJoinEntry0_elim hNext k (GLocal := GLocal) (DPre := ts1 :: DPre)
      (by simp) hc.2 (by simpa [pushTypes] using hwf.2)
    rw [← pushTypes_append, pushTypes_length] at hb
    exact ⟨by simpa [pushTypes] using hb, by simpa [pushTypes] using hk⟩
  | .group .nil _, _, _, _, hc, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, hc, _
  | .roAddr _ _, _, _, _, hc, _ | .fnAddr _ _, _, _, _, hc, _
  | .call _ _ _ _ _, _, _, _, hc, _ | .callInd _ _ _ _, _, _, _, hc, _
  | .ret _, _, _, _, hc, _
  | .exit _ _, _, _, _, hc, _ | .hlt, _, _, _, hc, _ => by
    change false = true at hc; cases hc

public theorem wfCheck_mkConstUnrollChain {rs : List Ty} {is32 : Bool}
    {stepBody exitBody : TFlat rs} {GOuter : List Ty} {DOuter : List (List Ty)}
    (hArm : checkTrueArmCounted is32 #[] 0 stepBody = true)
    (hStep : stepBody.wfCheck (IvTy is32 :: GOuter) ([IvTy is32] :: DOuter) = true)
    (hExit : exitBody.wfCheck (IvTy is32 :: GOuter) DOuter = true) :
    ∀ u : Nat,
      (mkConstUnrollChain stepBody exitBody (IvTy is32) u).wfCheck
        (IvTy is32 :: GOuter) DOuter = true
  | 0 => hExit
  | u + 1 =>
    wfCheck_checkTrueArmCounted_elim (wfCheck_mkConstUnrollChain hArm hStep hExit u)
      stepBody (GLocal := []) (DPre := []) hArm hStep

end ZeroPeel
end LeanQbe.T
