module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Module
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.ZeroPeelAffineLemmas1
import LeanQbe.T.ZeroPeelAffineLemmas2
import LeanQbe.T.ZeroPeelAffineLemmas3
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.ZeroPeelLemmas2
import LeanQbe.T.ZeroPeelLemmas3
import LeanQbe.T.Wf
import LeanQbe.T.FlatLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Soundness & Well-Formedness of `LeanQbe.T.ZeroPeelAffine`

Proves `widenAffine_wf`, `widenAffine_wp`, and `widenAffine_callsOk` for `u32` affine/iota store
widening (`a[i] = k * (u32)i + varBias + c`).
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeelAffine
open PassFlatKit (pushTup_singleton)
open ZeroPeel (liftOp_add_wp liftOp_add_args_wp liftOp_sub_args_wp liftOp_mul_args_wp
  liftOp_cmp_args_wp liftOp_or_wp liftOp_or64_args_wp liftOp_shl_args_wp
  liftOp_zext32_wp liftOp_trunc64_32_wp liftOp_copy_wp
  denoteArg_var0 denoteArg_var1 lookupV_cons_succ
  lookupV_lvl_push lookupV_lvl_push2 lookupV_lvl_append lookupL_0 lookupL_1
  ByteDisj byteDisj_symm byteDisj_sub byteDisj_of_intervals
  storeBytes_preserves_dom storeMem_preserves_dom storeBytes_comm_disjoint)

private theorem mkAffInitAfterSpan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {initArg : Arg K (affIvTy is32)} {initA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {lsAll : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [affIvTy is32]} {rem64Lvl init32Lvl : Nat}
    {rem64 : BitVec 64} {init32 : BitVec 32}
    (hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop)
    (hdInit : denoteArg vsOuter initArg = some initA) (hm : Mem 64)
    (hJInit : JLoop (initA.val, ()) hm) (_hRem60 : rem64.toNat < 2 ^ 60)
    (sc : AffStream) (restSc : List AffStream) (st : AffStoreSpec) (rest : List AffStoreSpec)
    (_hRest : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) restSc rest)
    (vsLocal : List ((t : Ty) × Val t))
    (hRemLt : rem64Lvl < vsLocal.length) (hInit32Lt : init32Lvl < vsLocal.length)
    (_hRemV : lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - rem64Lvl) = some rem64)
    (hInit32V : lookupV (vsLocal ++ vsOuter) i32 (vsLocal.length - 1 - init32Lvl) = some init32)
    (cont : (dEnd : Nat) → Tup (Arg K) ((st :: rest).map fun _ => i64) → TFlat rs)
    (hCont : ∀ (extra : List ((t : Ty) × Val t))
        (curs : Tup (Arg K) ((st :: rest).map fun _ => i64)),
      PairCursOk (extra ++ vsLocal ++ vsOuter) curs (sc :: restSc)
        (fun s => s.pairAt (s.valAt init32)) →
      (∀ s ∈ sc :: restSc, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length curs)
        (extra ++ vsLocal ++ vsOuter) lsAll) hm)
    (ihRest : ∀ (vs8 : List ((t : Ty) × Val t)),
      rem64Lvl < vs8.length → init32Lvl < vs8.length →
      lookupV (vs8 ++ vsOuter) i64 (vs8.length - 1 - rem64Lvl) = some rem64 →
      lookupV (vs8 ++ vsOuter) i32 (vs8.length - 1 - init32Lvl) = some init32 →
      (cont8 : (dEnd : Nat) → Tup (Arg K) (rest.map fun _ => i64) → TFlat rs) →
      ((extra : List ((t : Ty) × Val t)) → (curs : Tup (Arg K) (rest.map fun _ => i64)) →
        PairCursOk (extra ++ vs8 ++ vsOuter) curs restSc (fun s => s.pairAt (s.valAt init32)) →
        (∀ s ∈ restSc, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
        wp Γ Q X (denote Val Cont (cont8 (extra ++ vs8).length curs)
          (extra ++ vs8 ++ vsOuter) lsAll) hm) →
      wp Γ Q X (denote Val Cont
        (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest vs8.length cont8)
        (vs8 ++ vsOuter) lsAll) hm)
    (hKSt : st.k = sc.k) {pre3 : List ((t : Ty) × Val t)}
    {v0Arg : Arg K i32} {v0A : Arg Val i32}
    (hdV0 : denoteArg ((pre3 ++ vsLocal) ++ vsOuter) v0Arg = some v0A)
    (hv0Eq : v0A.val = sc.valAt init32)
    (hRem3 : lookupV ((pre3 ++ vsLocal) ++ vsOuter) i64
      ((pre3 ++ vsLocal).length - 1 - rem64Lvl) = some rem64)
    {pre4 : List ((t : Ty) × Val t)} (hProd60 : rem64.toNat * sc.k.toNat < 2 ^ 60)
    (pre6 : List ((t : Ty) × Val t)) (spanArg : Arg K i64) (spanA : Arg Val i64)
    (hLen6Ge : (pre6 ++ (pre3 ++ vsLocal)).length ≥ (pre4 ++ (pre3 ++ vsLocal)).length + 1)
    (hdSpan : denoteArg ((pre6 ++ (pre3 ++ vsLocal)) ++ vsOuter) spanArg = some spanA)
    (hSpanNat : spanA.val.toNat = rem64.toNat * sc.k.toNat)
    (hv0_6 : lookupV ((pre6 ++ (pre3 ++ vsLocal)) ++ vsOuter) i64
      ((pre6 ++ (pre3 ++ vsLocal)).length - 1 - (pre4 ++ (pre3 ++ vsLocal)).length) =
      some ((sc.valAt init32).setWidth 64)) :
    wp Γ Q X (denote Val Cont
      (.let_ (op2 (.add i64)
          (.var ((pre6 ++ (pre3 ++ vsLocal)).length - 1 - (pre4 ++ (pre3 ++ vsLocal)).length))
          spanArg)
        (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var 0) (.imm 0xFFFFFFFF#64))
          (.jnz (.var 0)
            (let d7 := (pre6 ++ (pre3 ++ vsLocal)).length + 2
             .let_ (op2 (.add i32)
                (shiftArgAbove 0 (d7 - (pre3 ++ vsLocal).length) v0Arg) (.imm st.k))
               (.let_ (op1 (.zext 32 64) (.var 0))
                 (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                   (.let_ (op2 (.or i64)
                      (.var (d7 + 3 - 1 - (pre4 ++ (pre3 ++ vsLocal)).length)) (.var 0))
                     (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                       fun dEnd restCurs =>
                         cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
            (.jump (ts := [affIvTy is32]) 1
              (tArgShift ((pre6 ++ (pre3 ++ vsLocal)).length + 2) initArg, ())))))
      ((pre6 ++ (pre3 ++ vsLocal)) ++ vsOuter) lsAll) hm := by
  let v0 := sc.valAt init32
  let vs3 := pre3 ++ vsLocal
  let vs4 := pre4 ++ vs3
  let v0_64 := v0.setWidth 64
  let vs5 := (⟨i64, v0_64⟩ :: pre4) ++ vs3
  have hLen5 : vs5.length = vs4.length + 1 := rfl
  have hRem3Lt : rem64Lvl < vs3.length := by simp [vs3]; omega
  let vs6 := pre6 ++ vs3
  dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
  have hVV0_6 : denoteArg (vs6 ++ vsOuter) (.var (vs6.length - 1 - vs4.length) : Arg K i64) =
      some (.var v0_64) := by dsimp only [denoteArg]; rw [hv0_6]
  rw [hVV0_6, hdSpan, wp_let]; dsimp only [Op.wp]
  refine liftOp_add_args_wp (Or.inr rfl) (a := .var v0_64) (b := spanA) ?_
  rw [show (Arg.var v0_64 : Arg Val i64).val = v0_64 from rfl]
  let sum64 := v0_64 + spanA.val
  let vs6a := ⟨i64, sum64⟩ :: vs6
  dsimp only [pushTup]
  rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, denoteArg_var0, ← List.cons_append]
  have hImmF : denoteArg (vs6a ++ vsOuter) (.imm 0xFFFFFFFF#64 : Arg K i64) =
      some (.imm 0xFFFFFFFF#64) := rfl
  rw [hImmF, wp_let]; dsimp only [Op.wp]
  refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var sum64)
    (b := (.imm 0xFFFFFFFF#64 : Arg Val i64)) ?_
  rw [show (Arg.var sum64 : Arg Val i64).val = sum64 from rfl,
    show (Arg.imm 0xFFFFFFFF#64 : Arg Val i64).val = 0xFFFFFFFF#64 from rfl]
  let cOk := CmpOp.ule.evalBits sum64 0xFFFFFFFF#64
  let pre7 := ⟨Ty.bool, cOk⟩ :: ⟨i64, sum64⟩ :: pre6
  let vs7 := pre7 ++ vs3
  have hLen7 : vs7.length = vs6.length + 2 := by simp [vs7, pre7, vs6]
  have hPre7Len : pre7.length = vs6.length + 2 - vs3.length := by
    simp only [pre7, List.length_cons, vs6, List.length_append]; omega
  dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
  rw [show (⟨Ty.bool, cOk⟩ :: (vs6a ++ vsOuter)) = vs7 ++ vsOuter from rfl]
  dsimp only; rw [wp_jnz, show (Arg.var cOk : Arg Val Ty.bool).val = cOk from rfl]
  constructor
  · intro hcOkTrue
    have hcLe : sum64.toNat ≤ (0xFFFFFFFF#64 : BitVec 64).toNat := by
      dsimp only [cOk, CmpOp.evalBits] at hcOkTrue
      exact of_decide_eq_true (by unfold BitVec.ule at hcOkTrue; exact hcOkTrue)
    have hv0_64Nat : v0_64.toNat = v0.toNat := by
      dsimp only [v0_64]; rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans v0.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))]
    have hNoWrapSum : v0_64.toNat + spanA.val.toNat < 2 ^ 64 := by
      have h32 : (2 ^ 32 : Nat) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
      have h60 : (2 ^ 60 : Nat) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
      have h63 : (2 ^ 63 : Nat) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
      have := v0.isLt; omega
    have hSumEq : sum64.toNat = v0.toNat + rem64.toNat * sc.k.toNat := by
      dsimp only [sum64]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrapSum, hv0_64Nat, hSpanNat]
    have hNoCarryCur : v0.toNat + rem64.toNat * sc.k.toNat < 2 ^ 32 := by
      rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide] at hcLe
      omega
    have hdV0_7 : denoteArg (vs7 ++ vsOuter)
        (shiftArgAbove 0 (vs6.length + 2 - vs3.length) v0Arg) = some v0A := by
      rw [← hPre7Len, show vs7 ++ vsOuter = pre7 ++ (vs3 ++ vsOuter) from by
        simp [vs7, List.append_assoc]]
      exact (ZeroPeel.denoteArg_shiftArgAbove [] pre7 (vs3 ++ vsOuter) v0Arg).trans hdV0
    have hImmK7 : denoteArg (vs7 ++ vsOuter) (.imm st.k : Arg K i32) = some (.imm st.k) := rfl
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdV0_7, hImmK7, wp_let]
    dsimp only [Op.wp]; refine liftOp_add_args_wp (Or.inl rfl) (a := v0A) (b := .imm st.k) ?_
    rw [hv0Eq, show (Arg.imm st.k : Arg Val i32).val = sc.k from hKSt]
    let v1 := v0 + sc.k
    let vs8a := ⟨i32, v1⟩ :: vs7
    dsimp only [pushTup, op1]
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq, denoteArg_var0, wp_let]
    dsimp only [Op.wp]; refine liftOp_zext32_wp (a := .var v1) ?_
    let v1_64 := v1.setWidth 64
    let vs8b := ⟨i64, v1_64⟩ :: vs8a
    dsimp only [pushTup, op2]
    rw [show (⟨i64, (Arg.var v1 : Arg Val i32).val.setWidth 64⟩ ::
        (⟨i32, v1⟩ :: (vs7 ++ vsOuter))) =
      ⟨i64, v1_64⟩ :: (vs8a ++ vsOuter) from rfl]
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, denoteArg_var0]
    have hImm32 : denoteArg (vs8b ++ vsOuter) (.imm 32#64 : Arg K i64) = some (.imm 32#64) := rfl
    rw [show (⟨i64, v1_64⟩ :: (vs8a ++ vsOuter)) = vs8b ++ vsOuter from rfl, hImm32, wp_let]
    dsimp only [Op.wp]
    refine liftOp_shl_args_wp (a := .var v1_64) (s := 32#64) ?_
    let v1Sh := v1_64 <<< ((32#64 : BitVec 64).toNat % 64)
    let vs8c := ⟨i64, v1Sh⟩ :: vs8b
    dsimp only [pushTup, op2]
    have hv0_7 : lookupV (vs7 ++ vsOuter) i64 (vs7.length - 1 - vs4.length) = some v0_64 := by
      dsimp only [vs7, pre7]; rw [List.cons_append, List.cons_append]
      exact lookupV_lvl_push2 (u1 := Ty.bool) (y1 := cOk) (u2 := i64) (y2 := sum64)
        (by exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLen6Ge) hv0_6
    have hv0_8c : lookupV (vs8c ++ vsOuter) i64
        (vs6.length + 2 + 3 - 1 - vs4.length) = some v0_64 := by
      rw [← hLen7]
      have hv0_7lt : vs4.length < vs7.length := by
        rw [hLen7]; dsimp only [vs6, vs4, vs3]; omega
      have hv0_8bLt : vs4.length < (⟨i64, v1_64⟩ :: ⟨i32, v1⟩ :: vs7).length := by
        rw [List.length_cons, List.length_cons]; omega
      have h3 := lookupV_lvl_push (u := i64) (y := v1Sh) hv0_8bLt
        (lookupV_lvl_push2 (u1 := i64) (y1 := v1_64) (u2 := i32) (y2 := v1) hv0_7lt hv0_7)
      simpa [vs8c, vs8b, vs8a, List.length_cons, Nat.add_assoc] using h3
    rw [show (⟨i64, (Arg.var v1_64 : Arg Val i64).val <<< ((32#64 : BitVec 64).toNat % 64)⟩ ::
      (vs8b ++ vsOuter)) = ⟨i64, v1Sh⟩ :: (vs8b ++ vsOuter) from rfl]
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, denoteArg_var0]
    have hVV0_8c : denoteArg (vs8c ++ vsOuter)
        (.var (vs6.length + 2 + 3 - 1 - vs4.length) : Arg K i64) = some (.var v0_64) := by
      dsimp only [denoteArg]; rw [hv0_8c]
    rw [show (⟨i64, v1Sh⟩ :: (vs8b ++ vsOuter)) = vs8c ++ vsOuter from rfl, hVV0_8c, wp_let]
    dsimp only [Op.wp]
    refine liftOp_or64_args_wp (a := .var v0_64) (b := .var v1Sh) ?_
    have hCurEq : (Arg.var v0_64 : Arg Val i64).val ||| (Arg.var v1Sh : Arg Val i64).val =
        sc.pairAt v0 := rfl
    rw [hCurEq]
    let pre8 := [⟨i64, sc.pairAt v0⟩, ⟨i64, v1Sh⟩, ⟨i64, v1_64⟩, ⟨i32, v1⟩] ++ pre7
    let vs8 := pre8 ++ vs3
    have hLen8 : vs8.length = vs6.length + 2 + 4 := by simp [vs8, pre8, pre7, vs6]
    dsimp only [pushTup]; rw [← List.cons_append]
    have hPre8Eq : (⟨i64, sc.pairAt v0⟩ :: vs8c) = vs8 := rfl
    rw [hPre8Eq]
    have hRem8 : lookupV (vs8 ++ vsOuter) i64 (vs8.length - 1 - rem64Lvl) = some rem64 := by
      rw [show vs8 = pre8 ++ vs3 by rfl]; exact lookupV_lvl_append pre8 hRem3Lt hRem3
    have hInit32_3 : lookupV (vs3 ++ vsOuter) i32 (vs3.length - 1 - init32Lvl) = some init32 :=
      lookupV_lvl_append pre3 hInit32Lt hInit32V
    have hLocLe3 : vsLocal.length ≤ vs3.length := by
      dsimp only [vs3]; rw [List.length_append]; omega
    have hInit32_8 : lookupV (vs8 ++ vsOuter) i32 (vs8.length - 1 - init32Lvl) = some init32 := by
      rw [show vs8 = pre8 ++ vs3 by rfl]; exact lookupV_lvl_append pre8 (by omega) hInit32_3
    have hCur8 : lookupV (vs8 ++ vsOuter) i64 (vs8.length - 1 - (vs6.length + 2 + 3)) =
        some (sc.pairAt v0) := by
      dsimp only [vs8, pre8]; rw [hLen8, List.cons_append,
        show vs6.length + 2 + 4 - 1 - (vs6.length + 2 + 3) = 0 by omega]; rfl
    have hRem8Lt : rem64Lvl < vs8.length := by
      simp only [vs8, pre8, pre7, vs3, List.length_append]; omega
    have hInit32_8Lt : init32Lvl < vs8.length := by
      simp only [vs8, pre8, pre7, vs3, List.length_append]; omega
    change wp Γ Q X (denote Val Cont
      (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (vs6.length + 2 + 4)
        fun dEnd restCurs => cont dEnd (.var (dEnd - 1 - (vs6.length + 2 + 3)), restCurs))
      (vs8 ++ vsOuter) lsAll) hm
    rw [← hLen8]
    refine ihRest vs8 hRem8Lt hInit32_8Lt hRem8 hInit32_8 _ ?_
    intro extraRec restCurs hPairRest hNoCarryRest
    have hCurRec : lookupV ((extraRec ++ vs8) ++ vsOuter) i64
        ((extraRec ++ vs8).length - 1 - (vs6.length + 2 + 3)) = some (sc.pairAt v0) :=
      lookupV_lvl_append extraRec (by rw [hLen8]; omega) hCur8
    have hdCurRec : denoteArg ((extraRec ++ vs8) ++ vsOuter)
        (.var ((extraRec ++ vs8).length - 1 - (vs6.length + 2 + 3)) : Arg K i64) =
        some (.var (sc.pairAt v0)) := by dsimp only [denoteArg]; rw [hCurRec]
    let extraAll := extraRec ++ pre8 ++ pre3
    have hAppAll : extraAll ++ vsLocal = extraRec ++ vs8 := by
      simp [extraAll, vs8, vs3, List.append_assoc]
    let curPair : Tup (Arg K) (List.map (fun _ => i64) (st :: rest)) :=
      (.var ((extraRec ++ vs8).length - 1 - (vs6.length + 2 + 3)), restCurs)
    have hPairAll : PairCursOk (extraAll ++ vsLocal ++ vsOuter) curPair
        (sc :: restSc) (fun s => s.pairAt (s.valAt init32)) := by
      dsimp only [curPair, List.map, PairCursOk]
      refine ⟨⟨(.var (sc.pairAt v0)), ?_, rfl⟩, ?_⟩
      · simpa only [hAppAll] using hdCurRec
      · simpa only [hAppAll] using hPairRest
    have hNoCarryAll : ∀ s ∈ sc :: restSc,
        (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32 := by
      intro s hs; cases hs with
      | head => exact hNoCarryCur
      | tail _ ht => exact hNoCarryRest s ht
    have hC := hCont extraAll _ hPairAll hNoCarryAll
    simpa only [hAppAll, List.append_assoc] using hC
  · intro _
    have hInitSh : denoteArg (vs7 ++ vsOuter) (tArgShift (vs6.length + 2) initArg) =
        some initA := by
      rw [← hLen7]
      simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs7 vsOuter
        initArg).trans hdInit
    rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh]
    dsimp only; rw [wp_jump]; exact hJInit

private theorem mkAffInitBuildCur_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {initArg : Arg K (affIvTy is32)} {initA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {lsAll : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [affIvTy is32]} {rem64Lvl init32Lvl : Nat}
    {rem64 : BitVec 64} {init32 : BitVec 32}
    (hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop)
    (hdInit : denoteArg vsOuter initArg = some initA) (hm : Mem 64)
    (hJInit : JLoop (initA.val, ()) hm) (hRem60 : rem64.toNat < 2 ^ 60)
    (sc : AffStream) (restSc : List AffStream) (st : AffStoreSpec) (rest : List AffStoreSpec)
    (hRest : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) restSc rest)
    (vsLocal : List ((t : Ty) × Val t))
    (hRemLt : rem64Lvl < vsLocal.length) (hInit32Lt : init32Lvl < vsLocal.length)
    (hRemV : lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - rem64Lvl) = some rem64)
    (hInit32V : lookupV (vsLocal ++ vsOuter) i32 (vsLocal.length - 1 - init32Lvl) = some init32)
    (cont : (dEnd : Nat) → Tup (Arg K) ((st :: rest).map fun _ => i64) → TFlat rs)
    (hCont : ∀ (extra : List ((t : Ty) × Val t))
        (curs : Tup (Arg K) ((st :: rest).map fun _ => i64)),
      PairCursOk (extra ++ vsLocal ++ vsOuter) curs (sc :: restSc)
        (fun s => s.pairAt (s.valAt init32)) →
      (∀ s ∈ sc :: restSc, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length curs)
        (extra ++ vsLocal ++ vsOuter) lsAll) hm)
    (ihRest : ∀ (vs8 : List ((t : Ty) × Val t)),
      rem64Lvl < vs8.length → init32Lvl < vs8.length →
      lookupV (vs8 ++ vsOuter) i64 (vs8.length - 1 - rem64Lvl) = some rem64 →
      lookupV (vs8 ++ vsOuter) i32 (vs8.length - 1 - init32Lvl) = some init32 →
      (cont8 : (dEnd : Nat) → Tup (Arg K) (rest.map fun _ => i64) → TFlat rs) →
      ((extra : List ((t : Ty) × Val t)) → (curs : Tup (Arg K) (rest.map fun _ => i64)) →
        PairCursOk (extra ++ vs8 ++ vsOuter) curs restSc (fun s => s.pairAt (s.valAt init32)) →
        (∀ s ∈ restSc, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
        wp Γ Q X (denote Val Cont (cont8 (extra ++ vs8).length curs)
          (extra ++ vs8 ++ vsOuter) lsAll) hm) →
      wp Γ Q X (denote Val Cont
        (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest vs8.length cont8)
        (vs8 ++ vsOuter) lsAll) hm)
    (hKSt : st.k = sc.k) (hKNe : sc.k ≠ 0#32)
    (pre3 : List ((t : Ty) × Val t)) (v0Arg : Arg K i32) (v0A : Arg Val i32)
    (hdV0 : denoteArg ((pre3 ++ vsLocal) ++ vsOuter) v0Arg = some v0A)
    (hv0Eq : v0A.val = sc.valAt init32)
    (hRem3 : lookupV ((pre3 ++ vsLocal) ++ vsOuter) i64
      ((pre3 ++ vsLocal).length - 1 - rem64Lvl) = some rem64) :
    wp Γ Q X (denote Val Cont
      (let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
         .let_ (op1 (.zext 32 64) v0Sh)
           (let v0_64Lvl := d4; let d5 := d4 + 1
            let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
              .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
                (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var 0) (.imm 0xFFFFFFFF#64))
                  (.jnz (.var 0)
                    (let d7 := d6 + 2
                     .let_ (op2 (.add i32)
                        (shiftArgAbove 0 (d7 - (pre3 ++ vsLocal).length) v0Arg) (.imm st.k))
                       (.let_ (op1 (.zext 32 64) (.var 0))
                         (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                           (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                             (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                               fun dEnd restCurs =>
                                 cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                    (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
            if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
            else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
                (.imm (BitVec.ofNat 64 st.k.toNat)))
              (afterSpan (d5 + 1) (.var 0)))
       if st.k == 1#32 then afterMaxCheck (pre3 ++ vsLocal).length v0Arg
       else
         let maxRem := (2 ^ 32 - 1) / st.k.toNat
         .let_ (op2 (.cmp .ule i64 .bool rfl) (.var ((pre3 ++ vsLocal).length - 1 - rem64Lvl))
             (.imm (BitVec.ofNat 64 maxRem)))
           (.jnz (.var 0)
             (afterMaxCheck ((pre3 ++ vsLocal).length + 1) (shiftArgAbove 0 1 v0Arg))
             (.jump (ts := [affIvTy is32]) 1
               (tArgShift ((pre3 ++ vsLocal).length + 1) initArg, ()))))
      ((pre3 ++ vsLocal) ++ vsOuter) lsAll) hm := by
  let v0 := sc.valAt init32
  let vs3 := pre3 ++ vsLocal
  have hRem3Lt : rem64Lvl < vs3.length := by simp [vs3]; omega
  have afterMaxCheckWP : ∀ (pre4 : List ((t : Ty) × Val t)) (v0Sh : Arg K i32),
      denoteArg ((pre4 ++ vs3) ++ vsOuter) v0Sh = some v0A →
      (rem64.toNat * sc.k.toNat < 2 ^ 60) → (rem64.toNat * sc.k.toNat < 2 ^ 64) →
      wp Γ Q X (denote Val Cont
        (.let_ (op1 (.zext 32 64) v0Sh)
          (let v0_64Lvl := (pre4 ++ vs3).length; let d5 := (pre4 ++ vs3).length + 1
           let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
             .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
               (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var 0) (.imm 0xFFFFFFFF#64))
                 (.jnz (.var 0)
                   (let d7 := d6 + 2
                    .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - vs3.length) v0Arg) (.imm st.k))
                      (.let_ (op1 (.zext 32 64) (.var 0))
                        (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                          (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                            (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                              fun dEnd restCurs =>
                                cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                   (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
           if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
           else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
               (.imm (BitVec.ofNat 64 st.k.toNat)))
             (afterSpan (d5 + 1) (.var 0))))
        ((pre4 ++ vs3) ++ vsOuter) lsAll) hm := by
    intro pre4 v0Sh hdV0Sh hProd60 hProd64
    let vs4 := pre4 ++ vs3
    have hRem4 : lookupV (vs4 ++ vsOuter) i64 (vs4.length - 1 - rem64Lvl) = some rem64 :=
      lookupV_lvl_append pre4 hRem3Lt hRem3
    have hRem4Lt : rem64Lvl < vs4.length := by simp [vs4]; omega
    dsimp only [op1]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq, hdV0Sh, wp_let]
    dsimp only [Op.wp]; refine liftOp_zext32_wp (a := v0A) ?_
    dsimp only [pushTup]; rw [hv0Eq]
    let v0_64 := v0.setWidth 64
    let pre5 := ⟨i64, v0_64⟩ :: pre4
    let vs5 := pre5 ++ vs3
    have hLen5 : vs5.length = vs4.length + 1 := rfl
    have hv0_64_5 : lookupV (vs5 ++ vsOuter) i64 (vs5.length - 1 - vs4.length) = some v0_64 := by
      dsimp only [vs5, pre5]
      rw [List.cons_append, show (⟨i64, v0_64⟩ :: (pre4 ++ vs3)).length - 1 - vs4.length = 0 by
        dsimp only [vs4]; simp only [List.length_cons, List.length_append]; omega]
      exact lookupV_append_head (V := Val) [] (vs4 ++ vsOuter) (t := i64) v0_64
    have hRem5 : lookupV (vs5 ++ vsOuter) i64 (vs5.length - 1 - rem64Lvl) = some rem64 := by
      dsimp only [vs5, pre5]; rw [List.cons_append]
      exact lookupV_lvl_push (u := i64) (y := v0_64) hRem4Lt hRem4
    have afterSpanWP := mkAffInitAfterSpan_wp hL1 hdInit hm hJInit hRem60 sc restSc st rest
      hRest vsLocal hRemLt hInit32Lt hRemV hInit32V cont hCont ihRest hKSt hdV0 hv0Eq hRem3
      (pre4 := pre4) hProd60
    by_cases hK1 : st.k == 1#32
    · rw [ite_eq_left (by simp [hK1])]
      have hk1Val : sc.k = 1#32 := by rw [← hKSt]; exact beq_iff_eq.mp hK1
      have hSpanNat : rem64.toNat = rem64.toNat * sc.k.toNat := by simp [hk1Val]
      have hVRem5 : denoteArg (vs5 ++ vsOuter)
          (.var (vs4.length + 1 - 1 - rem64Lvl) : Arg K i64) = some (.var rem64) := by
        dsimp only [denoteArg]; rw [← hLen5, hRem5]
      change wp Γ Q X (denote Val Cont _ (vs5 ++ vsOuter) lsAll) hm
      rw [← hLen5]
      exact afterSpanWP pre5 (.var (vs4.length + 1 - 1 - rem64Lvl)) (.var rem64)
        (by rw [hLen5]; dsimp only [vs4, vs3]; omega) hVRem5 hSpanNat hv0_64_5
    · rw [ite_eq_right (by simp [hK1])]
      rw [← List.cons_append]
      change wp Γ Q X (denote Val Cont _ (vs5 ++ vsOuter) lsAll) hm
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVRem5 : denoteArg (vs5 ++ vsOuter)
          (.var (vs4.length + 1 - 1 - rem64Lvl) : Arg K i64) = some (.var rem64) := by
        dsimp only [denoteArg]; rw [← hLen5, hRem5]
      have hImmK5 : denoteArg (vs5 ++ vsOuter) (.imm (BitVec.ofNat 64 st.k.toNat) : Arg K i64) =
          some (.imm (BitVec.ofNat 64 st.k.toNat)) := rfl
      rw [hVRem5, hImmK5, wp_let]; dsimp only [Op.wp]
      refine liftOp_mul_args_wp (Or.inr rfl) (a := .var rem64)
        (b := (.imm (BitVec.ofNat 64 st.k.toNat) : Arg Val i64)) ?_
      rw [show (Arg.var rem64 : Arg Val i64).val = rem64 from rfl,
        show (Arg.imm (BitVec.ofNat 64 st.k.toNat) : Arg Val i64).val =
          BitVec.ofNat 64 st.k.toNat from rfl]
      let spanVal : BitVec 64 := rem64 * BitVec.ofNat 64 st.k.toNat
      let pre6 := ⟨i64, spanVal⟩ :: pre5
      let vs6 := pre6 ++ vs3
      have hLen6 : vs6.length = vs4.length + 1 + 1 := rfl
      have hLen6' : vs6.length = vs5.length + 1 := by rw [hLen6, hLen5]
      have hv0_6 : lookupV (vs6 ++ vsOuter) i64 (vs6.length - 1 - vs4.length) = some v0_64 := by
        dsimp only [vs6, pre6]; rw [List.cons_append]
        exact lookupV_lvl_push (u := i64) (y := spanVal) (by rw [hLen5]; omega) hv0_64_5
      have hSpanNat : spanVal.toNat = rem64.toNat * sc.k.toNat := by
        dsimp only [spanVal]
        have hk64 : st.k.toNat < 2 ^ 64 := Nat.lt_trans st.k.isLt
          (Nat.pow_lt_pow_right (by decide) (by decide))
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hKSt,
          Nat.mod_eq_of_lt hProd64]
      dsimp only [pushTup]; rw [← List.cons_append]
      change wp Γ Q X (denote Val Cont _ (vs6 ++ vsOuter) lsAll) hm
      rw [← hLen6]
      exact afterSpanWP pre6 (.var 0) (.var spanVal) (by rw [hLen6]; dsimp only [vs4, vs3]; omega)
        (denoteArg_var0 _ _) hSpanNat hv0_6
  by_cases hK1 : st.k == 1#32
  · rw [ite_eq_left (by simp [hK1])]
    have hk1Val : sc.k = 1#32 := by rw [← hKSt]; exact beq_iff_eq.mp hK1
    have hP60 : rem64.toNat * sc.k.toNat < 2 ^ 60 := by simpa [hk1Val] using hRem60
    have hP64 : rem64.toNat * sc.k.toNat < 2 ^ 64 :=
      Nat.lt_trans hP60 (Nat.pow_lt_pow_right (by decide) (by decide))
    exact afterMaxCheckWP [] v0Arg (by simpa [vs3, List.append_assoc] using hdV0) hP60 hP64
  · rw [ite_eq_right (by simp [hK1])]
    dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
    have hVRem3 : denoteArg (vs3 ++ vsOuter) (.var (vs3.length - 1 - rem64Lvl) : Arg K i64) =
        some (.var rem64) := by dsimp only [denoteArg]; rw [hRem3]
    let maxRem := (2 ^ 32 - 1) / st.k.toNat
    have hImmMax : denoteArg (vs3 ++ vsOuter) (.imm (BitVec.ofNat 64 maxRem) : Arg K i64) =
        some (.imm (BitVec.ofNat 64 maxRem)) := rfl
    rw [hVRem3, hImmMax, wp_let]; dsimp only [Op.wp]
    refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var rem64)
      (b := (.imm (BitVec.ofNat 64 maxRem) : Arg Val i64)) ?_
    rw [show (Arg.var rem64 : Arg Val i64).val = rem64 from rfl,
      show (Arg.imm (BitVec.ofNat 64 maxRem) : Arg Val i64).val =
        BitVec.ofNat 64 maxRem from rfl]
    let cMax := CmpOp.ule.evalBits rem64 (BitVec.ofNat 64 maxRem)
    let pre4 : List ((t : Ty) × Val t) := [⟨Ty.bool, cMax⟩]
    let vs4 := pre4 ++ vs3
    have hLen4 : vs4.length = vs3.length + 1 := rfl
    dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
    rw [show (⟨Ty.bool, cMax⟩ :: (vs3 ++ vsOuter)) = vs4 ++ vsOuter from rfl]
    dsimp only; rw [wp_jnz, show (Arg.var cMax : Arg Val Ty.bool).val = cMax from rfl]
    constructor
    · intro hcMaxTrue
      have hRemLeMax : rem64.toNat ≤ maxRem := by
        dsimp only [cMax, CmpOp.evalBits] at hcMaxTrue
        have hle : rem64.toNat ≤ (BitVec.ofNat 64 maxRem).toNat :=
          of_decide_eq_true (by unfold BitVec.ule at hcMaxTrue; exact hcMaxTrue)
        have hMaxLt : maxRem < 2 ^ 64 := by
          dsimp only [maxRem]
          have hkPos : 1 ≤ st.k.toNat := Nat.pos_of_ne_zero (fun h0 =>
            hKNe (by rw [← hKSt]; exact BitVec.eq_of_toNat_eq h0))
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
            (Nat.lt_trans (by decide : 2 ^ 32 - 1 < 2 ^ 32)
              (Nat.pow_lt_pow_right (by decide) (by decide)))
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMaxLt] at hle
      have hP32 : rem64.toNat * sc.k.toNat < 2 ^ 32 := by
        have h1 : rem64.toNat * st.k.toNat ≤ maxRem * st.k.toNat :=
          Nat.mul_le_mul_right _ hRemLeMax
        have h2 : maxRem * st.k.toNat ≤ 2 ^ 32 - 1 := Nat.div_mul_le_self _ _
        rw [← hKSt]; omega
      have hP60 : rem64.toNat * sc.k.toNat < 2 ^ 60 :=
        Nat.lt_trans hP32 (Nat.pow_lt_pow_right (by decide) (by decide))
      have hP64 : rem64.toNat * sc.k.toNat < 2 ^ 64 :=
        Nat.lt_trans hP60 (Nat.pow_lt_pow_right (by decide) (by decide))
      have hdSh : denoteArg (vs4 ++ vsOuter) (shiftArgAbove 0 1 v0Arg) = some v0A := by
        rw [show vs4 ++ vsOuter = pre4 ++ (vs3 ++ vsOuter) from by simp [vs4, pre4]]
        exact (ZeroPeel.denoteArg_shiftArgAbove [] pre4 (vs3 ++ vsOuter) v0Arg).trans hdV0
      rw [← hLen4]
      exact afterMaxCheckWP pre4 (shiftArgAbove 0 1 v0Arg) hdSh hP60 hP64
    · intro _
      have hInitSh : denoteArg (vs4 ++ vsOuter) (tArgShift (vs3.length + 1) initArg) =
          some initA := by
        rw [← hLen4]
        simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs4 vsOuter
          initArg).trans hdInit
      rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh]
      dsimp only; rw [wp_jump]; exact hJInit

private theorem mkAffInitAndChecks_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {is32 : Bool} {initArg : Arg K (affIvTy is32)} {initA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {lsAll : List ((ts : List Ty) × Cont ts)}
    {JLoop : Cont [affIvTy is32]} {rem64Lvl init32Lvl : Nat}
    {rem64 : BitVec 64} {init32 : BitVec 32}
    (hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop)
    (hdInit : denoteArg vsOuter initArg = some initA) (hm : Mem 64)
    (hJInit : JLoop (initA.val, ()) hm) (hRem60 : rem64.toNat < 2 ^ 60) :
    (ss : List AffStream) → (stores : List AffStoreSpec) →
    ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) ss stores →
    (vsLocal : List ((t : Ty) × Val t)) →
    rem64Lvl < vsLocal.length → init32Lvl < vsLocal.length →
    lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1 - rem64Lvl) = some rem64 →
    lookupV (vsLocal ++ vsOuter) i32 (vsLocal.length - 1 - init32Lvl) = some init32 →
    (cont : (dEnd : Nat) → Tup (Arg K) (stores.map fun _ => i64) → TFlat rs) →
    ((extra : List ((t : Ty) × Val t)) → (curs : Tup (Arg K) (stores.map fun _ => i64)) →
      PairCursOk (extra ++ vsLocal ++ vsOuter) curs ss (fun s => s.pairAt (s.valAt init32)) →
      (∀ s ∈ ss, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
      wp Γ Q X (denote Val Cont (cont (extra ++ vsLocal).length curs)
        (extra ++ vsLocal ++ vsOuter) lsAll) hm) →
    wp Γ Q X (denote Val Cont
      (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores vsLocal.length cont)
      (vsLocal ++ vsOuter) lsAll) hm
  | [], [], .nil, vsLocal, _, _, _, _, cont, hCont => by
    dsimp only [mkAffInitAndChecks]
    exact hCont [] () trivial (fun _ h => nomatch h)
  | sc :: restSc, st :: rest, .cons hM hRest, vsLocal,
      hRemLt, hInit32Lt, hRemV, hInit32V, cont, hCont => by
    have hKSt : st.k = sc.k := hM.2.2.1.symm
    have hKNe : sc.k ≠ 0#32 := sc.hkNe
    let v0 := sc.valAt init32
    have ihRest : ∀ (vs8 : List ((t : Ty) × Val t)),
        rem64Lvl < vs8.length → init32Lvl < vs8.length →
        lookupV (vs8 ++ vsOuter) i64 (vs8.length - 1 - rem64Lvl) = some rem64 →
        lookupV (vs8 ++ vsOuter) i32 (vs8.length - 1 - init32Lvl) = some init32 →
        (cont8 : (dEnd : Nat) → Tup (Arg K) (rest.map fun _ => i64) → TFlat rs) →
        ((extra : List ((t : Ty) × Val t)) → (curs : Tup (Arg K) (rest.map fun _ => i64)) →
          PairCursOk (extra ++ vs8 ++ vsOuter) curs restSc (fun s => s.pairAt (s.valAt init32)) →
          (∀ s ∈ restSc, (s.valAt init32).toNat + rem64.toNat * s.k.toNat < 2 ^ 32) →
          wp Γ Q X (denote Val Cont (cont8 (extra ++ vs8).length curs)
            (extra ++ vs8 ++ vsOuter) lsAll) hm) →
        wp Γ Q X (denote Val Cont
          (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest vs8.length cont8)
          (vs8 ++ vsOuter) lsAll) hm :=
      fun vs8 hR8 hI8 hRV8 hIV8 cont8 hC8 =>
        mkAffInitAndChecks_wp hL1 hdInit hm hJInit hRem60 restSc rest hRest vs8
          hR8 hI8 hRV8 hIV8 cont8 hC8
    have buildCurWP := fun pre3 v0Arg v0A hdV0 hv0Eq hRem3 =>
      mkAffInitBuildCur_wp hL1 hdInit hm hJInit hRem60 sc restSc st rest hRest vsLocal
        hRemLt hInit32Lt hRemV hInit32V cont hCont ihRest hKSt hKNe pre3 v0Arg v0A hdV0 hv0Eq hRem3
    have stepConstWP : ∀ (kBuild : Nat → Arg K i32 → TFlat rs)
        (_hkBuild : ∀ (pre3 : List ((t : Ty) × Val t)) (v0Arg : Arg K i32) (v0A : Arg Val i32),
          denoteArg ((pre3 ++ vsLocal) ++ vsOuter) v0Arg = some v0A → v0A.val = v0 →
          lookupV ((pre3 ++ vsLocal) ++ vsOuter) i64
            ((pre3 ++ vsLocal).length - 1 - rem64Lvl) = some rem64 →
          wp Γ Q X (denote Val Cont (kBuild (pre3 ++ vsLocal).length v0Arg)
            ((pre3 ++ vsLocal) ++ vsOuter) lsAll) hm)
        (pre2 : List ((t : Ty) × Val t)) (term2 : Arg K i32) (t2A : Arg Val i32),
        denoteArg ((pre2 ++ vsLocal) ++ vsOuter) term2 = some t2A →
        t2A.val = sc.k * init32 + sc.varBias →
        lookupV ((pre2 ++ vsLocal) ++ vsOuter) i64
          ((pre2 ++ vsLocal).length - 1 - rem64Lvl) = some rem64 →
        wp Γ Q X (denote Val Cont
          (if st.c == 0#32 then kBuild (pre2 ++ vsLocal).length term2
           else .let_ (op2 (.add i32) term2 (.imm st.c))
             (kBuild ((pre2 ++ vsLocal).length + 1) (.var 0)))
          ((pre2 ++ vsLocal) ++ vsOuter) lsAll) hm := by
      intro kBuild hkBuild pre2 term2 t2A hdT2 ht2Eq hRem2
      let vs2 := pre2 ++ vsLocal
      by_cases hC0 : st.c == 0#32
      · rw [ite_eq_left (by simp [hC0])]
        have hcVal : sc.c = 0#32 := by rw [hM.2.2.2.2]; exact beq_iff_eq.mp hC0
        exact hkBuild pre2 term2 t2A hdT2
          (by dsimp only [v0, AffStream.valAt]; rw [ht2Eq, hcVal, BitVec.add_zero]) hRem2
      · rw [ite_eq_right (by simp [hC0])]
        dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdT2]
        have hImmC : denoteArg (vs2 ++ vsOuter) (.imm st.c : Arg K i32) = some (.imm st.c) := rfl
        rw [hImmC, wp_let]; dsimp only [Op.wp]
        refine liftOp_add_args_wp (Or.inl rfl) (a := t2A) (b := .imm st.c) ?_
        rw [ht2Eq, show (Arg.imm st.c : Arg Val i32).val = sc.c from hM.2.2.2.2.symm]
        let pre3 := ⟨i32, v0⟩ :: pre2
        let vs3 := pre3 ++ vsLocal
        have hLen3 : vs3.length = vs2.length + 1 := rfl
        have hRem3 : lookupV (vs3 ++ vsOuter) i64 (vs3.length - 1 - rem64Lvl) = some rem64 := by
          dsimp only [vs3, pre3]; rw [List.cons_append]
          exact lookupV_lvl_push (u := i32) (y := v0)
            (by simp only [List.length_append]; omega) hRem2
        dsimp only [pushTup]; rw [← List.cons_append]
        change wp Γ Q X (denote Val Cont (kBuild (vs2.length + 1) (.var 0))
          (vs3 ++ vsOuter) lsAll) hm
        rw [← hLen3]
        exact hkBuild pre3 (.var 0) (.var v0) (denoteArg_var0 _ _) rfl hRem3
    have stepVarWP : ∀ (kConst : Nat → Arg K i32 → TFlat rs)
        (_hkConst : ∀ (pre2 : List ((t : Ty) × Val t)) (term2 : Arg K i32) (t2A : Arg Val i32),
          denoteArg ((pre2 ++ vsLocal) ++ vsOuter) term2 = some t2A →
          t2A.val = sc.k * init32 + sc.varBias →
          lookupV ((pre2 ++ vsLocal) ++ vsOuter) i64
            ((pre2 ++ vsLocal).length - 1 - rem64Lvl) = some rem64 →
          wp Γ Q X (denote Val Cont (kConst (pre2 ++ vsLocal).length term2)
            ((pre2 ++ vsLocal) ++ vsOuter) lsAll) hm)
        (pre1 : List ((t : Ty) × Val t)) (term1 : Arg K i32) (t1A : Arg Val i32),
        denoteArg ((pre1 ++ vsLocal) ++ vsOuter) term1 = some t1A → t1A.val = sc.k * init32 →
        lookupV ((pre1 ++ vsLocal) ++ vsOuter) i64
          ((pre1 ++ vsLocal).length - 1 - rem64Lvl) = some rem64 →
        wp Γ Q X (denote Val Cont
          (match st.varIdx0? with
           | none => kConst (pre1 ++ vsLocal).length term1
           | some idx0 => .let_ (op2 (.add i32) term1 (.var ((pre1 ++ vsLocal).length + idx0)))
             (kConst ((pre1 ++ vsLocal).length + 1) (.var 0)))
          ((pre1 ++ vsLocal) ++ vsOuter) lsAll) hm := by
      intro kConst hkConst pre1 term1 t1A hdT1 ht1Eq hRem1
      let vs1 := pre1 ++ vsLocal
      cases hVar : st.varIdx0? with
      | none =>
        have hVb0 : sc.varBias = 0#32 := by
          have hm3 := hM.2.2.2.1; dsimp only [varBiasVal] at hm3; rw [hVar] at hm3
          exact (Option.some.inj hm3).symm
        exact hkConst pre1 term1 t1A hdT1 (by rw [ht1Eq, hVb0, BitVec.add_zero]) hRem1
      | some idx0 =>
        have hVbLk : lookupV vsOuter i32 idx0 = some sc.varBias := by
          have hm3 := hM.2.2.2.1; dsimp only [varBiasVal, denoteArg] at hm3; rw [hVar] at hm3
          cases hLk : lookupV vsOuter i32 idx0 <;> simp_all
        dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdT1]
        have hVVar : denoteArg (vs1 ++ vsOuter) (.var (vs1.length + idx0) : Arg K i32) =
            some (.var sc.varBias) := by
          dsimp only [denoteArg]; rw [lookupV_append_extra, hVbLk]
        rw [hVVar, wp_let]; dsimp only [Op.wp]
        refine liftOp_add_args_wp (Or.inl rfl) (a := t1A) (b := .var sc.varBias) ?_
        rw [ht1Eq]
        let pre2 := ⟨i32, sc.k * init32 + sc.varBias⟩ :: pre1
        let vs2 := pre2 ++ vsLocal
        have hLen2 : vs2.length = vs1.length + 1 := rfl
        have hRem2 : lookupV (vs2 ++ vsOuter) i64 (vs2.length - 1 - rem64Lvl) = some rem64 := by
          dsimp only [vs2, pre2]; rw [List.cons_append]
          exact lookupV_lvl_push (u := i32) (y := sc.k * init32 + sc.varBias)
            (by simp only [List.length_append]; omega) hRem1
        dsimp only [pushTup]; rw [← List.cons_append]
        change wp Γ Q X (denote Val Cont (kConst (vs1.length + 1) (.var 0))
          (vs2 ++ vsOuter) lsAll) hm
        rw [← hLen2]
        exact hkConst pre2 (.var 0) (.var _) (denoteArg_var0 _ _) rfl hRem2
    let buildCurFn : Nat → Arg K i32 → TFlat rs := fun d3 v0Arg =>
      let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
        .let_ (op1 (.zext 32 64) v0Sh)
          (let v0_64Lvl := d4; let d5 := d4 + 1
           let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
             .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
               (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var 0) (.imm 0xFFFFFFFF#64))
                 (.jnz (.var 0)
                   (let d7 := d6 + 2
                    .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - d3) v0Arg) (.imm st.k))
                      (.let_ (op1 (.zext 32 64) (.var 0))
                        (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                          (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                            (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                              fun dEnd restCurs =>
                                cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                   (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
           if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
           else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
               (.imm (BitVec.ofNat 64 st.k.toNat)))
             (afterSpan (d5 + 1) (.var 0)))
      if st.k == 1#32 then afterMaxCheck d3 v0Arg
      else
        let maxRem := (2 ^ 32 - 1) / st.k.toNat
        .let_ (op2 (.cmp .ule i64 .bool rfl) (.var (d3 - 1 - rem64Lvl))
            (.imm (BitVec.ofNat 64 maxRem)))
          (.jnz (.var 0) (afterMaxCheck (d3 + 1) (shiftArgAbove 0 1 v0Arg))
            (.jump (ts := [affIvTy is32]) 1 (tArgShift (d3 + 1) initArg, ())))
    let stepConstFn : Nat → Arg K i32 → TFlat rs := fun d2 term2 =>
      if st.c == 0#32 then buildCurFn d2 term2
      else .let_ (op2 (.add i32) term2 (.imm st.c)) (buildCurFn (d2 + 1) (.var 0))
    dsimp only [mkAffInitAndChecks]
    have hK0False : (st.k == 0#32) = false := beq_false_of_ne (by rwa [hKSt])
    rw [ite_eq_right (by simp [hK0False])]
    by_cases hK1 : st.k == 1#32
    · rw [ite_eq_left (by simp [hK1])]
      have hk1Val : sc.k = 1#32 := by rw [← hKSt]; exact beq_iff_eq.mp hK1
      have hVInit32 : denoteArg (vsLocal ++ vsOuter)
          (.var (vsLocal.length - 1 - init32Lvl) : Arg K i32) = some (.var init32) := by
        dsimp only [denoteArg]; rw [hInit32V]
      exact stepVarWP stepConstFn (stepConstWP buildCurFn buildCurWP) []
        (.var (vsLocal.length - 1 - init32Lvl)) (.var init32) hVInit32
        (by dsimp only [Arg.val]; rw [hk1Val, BitVec.one_mul]) hRemV
    · rw [ite_eq_right (by simp [hK1])]
      dsimp only [op2]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
      have hVInit32 : denoteArg (vsLocal ++ vsOuter)
          (.var (vsLocal.length - 1 - init32Lvl) : Arg K i32) = some (.var init32) := by
        dsimp only [denoteArg]; rw [hInit32V]
      have hImmK0 : denoteArg (vsLocal ++ vsOuter) (.imm st.k : Arg K i32) = some (.imm st.k) := rfl
      rw [hVInit32, hImmK0, wp_let]; dsimp only [Op.wp]
      refine liftOp_mul_args_wp (Or.inl rfl) (a := .var init32) (b := .imm st.k) ?_
      rw [show (Arg.var init32 : Arg Val i32).val = init32 from rfl,
        show (Arg.imm st.k : Arg Val i32).val = sc.k from hKSt]
      let pre1 : List ((t : Ty) × Val t) := [⟨i32, init32 * sc.k⟩]
      let vs1 := pre1 ++ vsLocal
      have hLen1 : vs1.length = vsLocal.length + 1 := rfl
      have hRem1 : lookupV (vs1 ++ vsOuter) i64 (vs1.length - 1 - rem64Lvl) = some rem64 := by
        dsimp only [vs1, pre1]; rw [List.cons_append]
        exact lookupV_lvl_push (u := i32) (y := init32 * sc.k) hRemLt hRemV
      dsimp only [pushTup]; rw [← List.cons_append]
      change wp Γ Q X (denote Val Cont _ (vs1 ++ vsOuter) lsAll) hm
      rw [← hLen1]
      exact stepVarWP stepConstFn (stepConstWP buildCurFn buildCurWP) pre1 (.var 0)
        (.var (init32 * sc.k)) (denoteArg_var0 _ _) (BitVec.mul_comm _ _) hRem1

private def affCmpBits (isLt : Bool) : {is32 : Bool} →
    Val (affIvTy is32) → Val (affIvTy is32) → Bool
  | true => fun (a b : BitVec 32) => (if isLt then CmpOp.ult else CmpOp.ule).evalBits a b
  | false => fun (a b : BitVec 64) => (if isLt then CmpOp.ult else CmpOp.ule).evalBits a b

private theorem affCmpBound_le {is32 : Bool} (isLt : Bool) (a b : Val (affIvTy is32))
    (hc : affCmpBits isLt a b = true) :
    (ZeroPeel.loopVal64 is32 a).toNat ≤ (ZeroPeel.loopVal64 is32 b).toNat := by
  cases is32 with
  | true =>
    change BitVec 32 at a b
    dsimp only [ZeroPeel.loopVal64, affCmpBits] at hc ⊢
    simp only [BitVec.toNat_setWidth]
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod a, hMod b]
    cases isLt <;> dsimp only [CmpOp.evalBits] at hc
    · exact of_decide_eq_true (by unfold BitVec.ule at hc; exact hc)
    · exact Nat.le_of_lt (of_decide_eq_true (by unfold BitVec.ult at hc; exact hc))
  | false =>
    change BitVec 64 at a b
    dsimp only [ZeroPeel.loopVal64, affCmpBits] at hc ⊢
    cases isLt <;> dsimp only [CmpOp.evalBits] at hc
    · exact of_decide_eq_true (by unfold BitVec.ule at hc; exact hc)
    · exact Nat.le_of_lt (of_decide_eq_true (by unfold BitVec.ult at hc; exact hc))

private theorem affIv_cmp_op_wp {is32 : Bool} (isLt : Bool) {hM : Ty.bool = (affIvTy is32).mask}
    {a b : Arg Val (affIvTy is32)} {K : Tup Val [.bool] → Prop}
    (hK : K (affCmpBits isLt a.val b.val, ())) :
    OpCode.wp (OpCode.cmp (if isLt then .ult else .ule) (affIvTy is32) .bool hM)
      (vals (a, b, ())) K := by
  cases is32 with
  | true => dsimp only [affCmpBits] at hK; exact liftOp_cmp_args_wp (Or.inl rfl) hK
  | false => dsimp only [affCmpBits] at hK; exact liftOp_cmp_args_wp (Or.inr rfl) hK

private theorem affIv_rem64_eq {is32 : Bool} (bnd init : Val (affIvTy is32))
    (hLe : (ZeroPeel.loopVal64 is32 init).toNat ≤ (ZeroPeel.loopVal64 is32 bnd).toNat) :
    (ZeroPeel.loopVal64 is32 (affSub bnd init)).toNat =
    (ZeroPeel.loopVal64 is32 bnd).toNat - (ZeroPeel.loopVal64 is32 init).toNat := by
  cases is32 with
  | true =>
    change BitVec 32 at bnd init
    dsimp only [affSub, ZeroPeel.loopVal64] at hLe ⊢
    simp only [BitVec.toNat_setWidth] at hLe ⊢
    have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
      Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hMod init, hMod bnd] at hLe
    rw [hMod (bnd - init), hMod bnd, hMod init, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe)]
  | false =>
    change BitVec 64 at bnd init
    dsimp only [affSub, ZeroPeel.loopVal64] at hLe ⊢
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe)

private theorem pairCursOk_denoteArgs {vs : List ((t : Ty) × Val t)} {f : AffStream → BitVec 64} :
    (stores : List AffStoreSpec) → (ss : List AffStream) → (hLen : ss.length = stores.length) →
    (curs : Tup (Arg K) (stores.map fun _ => i64)) →
    PairCursOk vs curs ss f →
    ∃ cursA, denoteArgs vs curs = some cursA ∧ vals cursA = mkAffCursVal stores ss hLen f
  | [], [], _, (), _ => ⟨(), rfl, rfl⟩
  | _ :: rest, _ :: restSs, hLen, (a, as), hP => by
    obtain ⟨⟨va, hda, hEq⟩, hRestP⟩ := hP
    obtain ⟨asA, hdas, hRestVals⟩ :=
      pairCursOk_denoteArgs rest restSs (Nat.succ.inj hLen) as hRestP
    exact ⟨(va, asA), by rw [ZeroPeel.denoteArgs_cons_eq, hda, hdas],
      by dsimp only [vals, mkAffCursVal]; exact Prod.ext hEq hRestVals⟩

private theorem mkAffineEntryCheck_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (is32 isLt : Bool) {u : Nat} (_hu1 : 1 ≤ u) (_hu4 : u ≤ 4)
    {initArg bound : Arg K (affIvTy is32)} {initA bndA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {stores : List AffStoreSpec} {ss : List AffStream}
    (hF2 : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) ss stores)
    (hLenSt : ss.length = stores.length)
    (hdInit : denoteArg vsOuter initArg = some initA)
    (hdBnd : denoteArg vsOuter bound = some bndA)
    {JWide : Cont (affWideSig is32 stores)} {JLoop : Cont [affIvTy is32]}
    (hm : Mem 64) (hJInit : JLoop (initA.val, ()) hm)
    (hPass : (ZeroPeel.loopVal64 is32 initA.val).toNat ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      (stores.length ≤ 1 ∨ ss.Pairwise (fun a b => ByteDisj
        (a.ptr (ZeroPeel.loopVal64 is32 initA.val))
        (4 * ((ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 initA.val).toNat))
        (b.ptr (ZeroPeel.loopVal64 is32 initA.val))
        (4 * ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
          (ZeroPeel.loopVal64 is32 initA.val).toNat)))) →
      (∀ s ∈ ss, (s.valAt (ZeroPeel.loopVal32 is32 initA.val)).toNat +
        ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
          (ZeroPeel.loopVal64 is32 initA.val).toNat) * s.k.toNat < 2 ^ 32) →
      JWide (initA.val, mkAffCursVal stores ss hLenSt
        (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 initA.val)))) hm) :
    wp Γ Q X (denote Val Cont (mkAffineEntryCheck is32 isLt initArg bound stores u) vsOuter
      (⟨affWideSig is32 stores, JWide⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls)) hm := by
  let JWide' : Cont (affIvTy is32 :: stores.map fun _ => i64) := fun y hm' => JWide y hm'
  let lsAll : List ((ts : List Ty) × Cont ts) :=
    ⟨affIvTy is32 :: stores.map fun _ => i64, JWide'⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls
  have hL1 : lookupL lsAll [affIvTy is32] 1 = some JLoop := lookupL_1 _ _ _
  have hL0 : lookupL lsAll (affIvTy is32 :: stores.map fun _ => i64) 0 =
      some JWide' := lookupL_0 _ _
  change wp Γ Q X (denote Val Cont (mkAffineEntryCheck is32 isLt initArg bound stores u)
    vsOuter lsAll) hm
  dsimp only [mkAffineEntryCheck, affWideSig, op2]
  rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hdInit, hdBnd, wp_let]
  dsimp only [Op.wp]
  refine affIv_cmp_op_wp isLt ?_
  let cInit := affCmpBits isLt initA.val bndA.val
  let vs1 : List ((t : Ty) × Val t) := [⟨Ty.bool, cInit⟩]
  dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
  rw [show (⟨Ty.bool, cInit⟩ :: vsOuter) = vs1 ++ vsOuter from rfl]
  dsimp only; rw [wp_jnz, show (Arg.var cInit : Arg Val Ty.bool).val = cInit from rfl]
  have hInitSh1 : denoteArg (vs1 ++ vsOuter) (tArgShift 1 initArg) = some initA := by
    simpa [vs1, tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs1 vsOuter
      initArg).trans hdInit
  constructor
  · intro hcInitTrue
    have hInitLe : (ZeroPeel.loopVal64 is32 initA.val).toNat ≤
        (ZeroPeel.loopVal64 is32 bndA.val).toNat :=
      affCmpBound_le isLt initA.val bndA.val hcInitTrue
    have hBndSh1 : denoteArg (vs1 ++ vsOuter) (tArgShift 1 bound) = some bndA := by
      simpa [vs1, tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs1 vsOuter
        bound).trans hdBnd
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, hBndSh1, hInitSh1, wp_let]
    dsimp only [Op.wp]
    refine affIv_liftOp_sub (a := bndA) (b := initA) ?_
    let rem := affSub bndA.val initA.val
    let vs2 : List ((t : Ty) × Val t) := ⟨affIvTy is32, rem⟩ :: vs1
    have hLen2 : vs2.length = 2 := rfl
    dsimp only [pushTup]
    rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq, denoteArg_var0, ← List.cons_append]
    dsimp only [denoteArg]
    rw [wp_let]; dsimp only [Op.wp]
    refine affIv_liftOp_cmp_uge (a := (.var rem : Arg Val (affIvTy is32)))
      (b := (.imm (affImm is32 (2 * u)) : Arg Val (affIvTy is32))) ?_
    rw [show (Arg.var rem : Arg Val (affIvTy is32)).val = rem from rfl,
      show (Arg.imm (affImm is32 (2 * u)) : Arg Val (affIvTy is32)).val =
        affImm is32 (2 * u) from rfl]
    let cStep := affUge rem (affImm is32 (2 * u))
    let vs3 : List ((t : Ty) × Val t) := ⟨Ty.bool, cStep⟩ :: vs2
    have hLen3 : vs3.length = 3 := rfl
    dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
    rw [show (⟨Ty.bool, cStep⟩ :: (vs2 ++ vsOuter)) = vs3 ++ vsOuter from rfl]
    dsimp only; rw [wp_jnz, show (Arg.var cStep : Arg Val Ty.bool).val = cStep from rfl]
    have hInitSh3 : denoteArg (vs3 ++ vsOuter) (tArgShift 3 initArg) = some initA := by
      simpa [vs3, vs2, vs1, tArgShift] using
        (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs3 vsOuter initArg).trans hdInit
    have afterPreWP : ∀ (vs5 : List ((t : Ty) × Val t)) (rem64Lvl init64Lvl init32Lvl : Nat)
        (rem64 : BitVec 64),
        vs5.length = 6 → rem64Lvl < 6 → init64Lvl < 6 → init32Lvl < 6 →
        rem64.toNat = (ZeroPeel.loopVal64 is32 bndA.val).toNat -
          (ZeroPeel.loopVal64 is32 initA.val).toNat →
        rem64.toNat < 2 ^ 60 →
        lookupV (vs5 ++ vsOuter) i64 (vs5.length - 1 - rem64Lvl) = some rem64 →
        lookupV (vs5 ++ vsOuter) i64 (vs5.length - 1 - init64Lvl) =
          some (ZeroPeel.loopVal64 is32 initA.val) →
        lookupV (vs5 ++ vsOuter) i32 (vs5.length - 1 - init32Lvl) =
          some (ZeroPeel.loopVal32 is32 initA.val) →
        wp Γ Q X (denote Val Cont
          (let finish (dEnd : Nat) : TFlat rs :=
             mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores dEnd fun dJump curs =>
               .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
           if stores.length ≤ 1 then finish 6
           else mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores 6 [] finish)
          (vs5 ++ vsOuter) lsAll) hm := by
      intro vs5 rem64Lvl init64Lvl init32Lvl rem64 hLen5 hRLt hI64Lt hI32Lt
        hRemNat hRem60 hRemV hI64V hI32V
      let finish (dEnd : Nat) : TFlat rs :=
        mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores dEnd fun dJump curs =>
          .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
      have finishWP : ∀ (extra : List ((t : Ty) × Val t)),
          (stores.length ≤ 1 ∨ ss.Pairwise (fun a b => ByteDisj
            (a.ptr (ZeroPeel.loopVal64 is32 initA.val)) (4 * rem64.toNat)
            (b.ptr (ZeroPeel.loopVal64 is32 initA.val)) (4 * rem64.toNat))) →
          wp Γ Q X (denote Val Cont (finish (extra ++ vs5).length)
            ((extra ++ vs5) ++ vsOuter) lsAll) hm := by
        intro extra hDisj
        dsimp only [finish]
        refine mkAffInitAndChecks_wp hL1 hdInit hm hJInit hRem60 ss stores hF2 (extra ++ vs5)
          (by simp [hLen5]; omega) (by simp [hLen5]; omega)
          (lookupV_lvl_append extra (by omega) hRemV)
          (lookupV_lvl_append extra (by omega) hI32V) _ ?_
        intro extraInit curs hPairCurs hNoCarry
        let vsJump := extraInit ++ (extra ++ vs5)
        have hCurs : ∃ cursA, denoteArgs (vsJump ++ vsOuter) curs = some cursA ∧
            vals cursA = mkAffCursVal stores ss hLenSt
              (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 initA.val))) :=
          pairCursOk_denoteArgs stores ss hLenSt curs
            (by simpa [vsJump, List.append_assoc] using hPairCurs)
        obtain ⟨cursA, hdCursA, hValsCursA⟩ := hCurs
        have hInitJump : denoteArg (vsJump ++ vsOuter) (tArgShift vsJump.length initArg) =
            some initA := by
          simpa [tArgShift] using (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vsJump vsOuter
            initArg).trans hdInit
        dsimp only [affWideSig]
        rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_cons_eq, hInitJump, hdCursA, hL0]
        dsimp only; rw [wp_jump]; dsimp only [vals]; rw [hValsCursA]
        refine hPass hInitLe ?_ ?_
        · simpa [hRemNat] using hDisj
        · intro s hs; simpa [← hRemNat] using hNoCarry s hs
      by_cases hS1 : stores.length ≤ 1
      · rw [ite_eq_left (by simp [hS1])]
        simpa [hLen5] using finishWP [] (Or.inl hS1)
      · rw [ite_eq_right (by simp [hS1])]
        rw [← hLen5]
        refine mkAffStreamBounds_wp hL1 hdInit hm hJInit hRem60 stores ss hF2 [] [] vs5
          (by rw [hLen5]; exact hRLt) (by rw [hLen5]; exact hI64Lt) hRemV hI64V .nil finish ?_
        intro extraBounds hPairDisj
        exact finishWP extraBounds (Or.inr (by simpa using hPairDisj))
    constructor
    · intro _
      cases is32 with
      | true =>
        dsimp only [mkAffineEntryCheck]; dsimp only [op1]
        rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq]
        have hV1 : denoteArg (vs3 ++ vsOuter) (.var 1 : Arg K i32) = some (.var rem) := rfl
        rw [hV1, wp_let]; dsimp only [Op.wp]
        refine liftOp_zext32_wp (a := .var rem) ?_
        let rem64 : BitVec 64 := (rem : BitVec 32).setWidth 64
        let vs4 : List ((t : Ty) × Val t) := ⟨i64, rem64⟩ :: vs3
        have hInitSh4 : denoteArg (vs4 ++ vsOuter) (tArgShift 4 initArg) = some initA := by
          simpa [vs4, vs3, vs2, vs1, tArgShift] using
            (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs4 vsOuter initArg).trans hdInit
        dsimp only [pushTup]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq]
        rw [show (⟨i64, (Arg.var rem : Arg Val i32).val.setWidth 64⟩ :: (vs3 ++ vsOuter)) =
          vs4 ++ vsOuter from rfl, hInitSh4, wp_let]; dsimp only [Op.wp]
        refine liftOp_zext32_wp (a := initA) ?_
        let init64 : BitVec 64 := initA.val.setWidth 64
        let vs5a : List ((t : Ty) × Val t) := ⟨i64, init64⟩ :: vs4
        have hInitSh5 : denoteArg (vs5a ++ vsOuter) (tArgShift 5 initArg) = some initA := by
          simpa [vs5a, vs4, vs3, vs2, vs1, tArgShift] using
            (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs5a vsOuter initArg).trans hdInit
        dsimp only [pushTup]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq]
        rw [show (⟨i64, init64⟩ :: (vs4 ++ vsOuter)) = vs5a ++ vsOuter from rfl, hInitSh5, wp_let]
        dsimp only [Op.wp]; refine liftOp_copy_wp (Or.inl rfl) (a := initA) ?_
        let vs5 : List ((t : Ty) × Val t) := ⟨i32, initA.val⟩ :: vs5a
        have hLen5 : vs5.length = 6 := rfl
        have hRemNat := affIv_rem64_eq bndA.val initA.val hInitLe
        have hRemNat' : rem64.toNat = (ZeroPeel.loopVal64 true bndA.val).toNat -
            (ZeroPeel.loopVal64 true initA.val).toNat := by
          simpa [rem64, rem, ZeroPeel.loopVal64] using hRemNat
        have hRem60 : rem64.toNat < 2 ^ 60 := by
          rw [hRemNat']; dsimp only [ZeroPeel.loopVal64]
          have : (2 ^ 32 : Nat) < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) (by decide)
          have hMod : ∀ z : BitVec 32, (z.setWidth 64).toNat = z.toNat := fun z => by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans z.isLt
              (Nat.pow_lt_pow_right (by decide) (by decide)))]
          rw [hMod bndA.val]; omega
        dsimp only [pushTup]; rw [← List.cons_append]
        exact afterPreWP vs5 3 4 5 rem64 hLen5 (by decide) (by decide) (by decide)
          hRemNat' hRem60 rfl rfl rfl
      | false =>
        dsimp only [mkAffineEntryCheck]
        rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_pair_eq]
        have hV1 : denoteArg (vs3 ++ vsOuter) (.var 1 : Arg K i64) = some (.var rem) := rfl
        have hImm60 : denoteArg (vs3 ++ vsOuter)
            (.imm (BitVec.ofNat 64 (2 ^ 60 - 1)) : Arg K i64) =
            some (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))) := rfl
        rw [hV1, hImm60, wp_let]; dsimp only [Op.wp]
        refine liftOp_cmp_args_wp (Or.inr rfl) (o := .ule) (a := .var rem)
          (b := (.imm (BitVec.ofNat 64 (2 ^ 60 - 1)) : Arg Val i64)) ?_
        rw [show (Arg.var rem : Arg Val i64).val = rem from rfl,
          show (Arg.imm (BitVec.ofNat 64 (2 ^ 60 - 1)) : Arg Val i64).val =
            BitVec.ofNat 64 (2 ^ 60 - 1) from rfl]
        let c60 := CmpOp.ule.evalBits rem (BitVec.ofNat 64 (2 ^ 60 - 1))
        let vs4 : List ((t : Ty) × Val t) := ⟨Ty.bool, c60⟩ :: vs3
        have hInitSh4 : denoteArg (vs4 ++ vsOuter) (tArgShift 4 initArg) = some initA := by
          simpa [vs4, vs3, vs2, vs1, tArgShift] using
            (ZeroPeel.denoteArg_shiftArgAbove (vsPre := []) vs4 vsOuter initArg).trans hdInit
        dsimp only [pushTup]; rw [ZeroPeel.denote_jnz_eq, denoteArg_var0]
        rw [show (⟨Ty.bool, c60⟩ :: (vs3 ++ vsOuter)) = vs4 ++ vsOuter from rfl]
        dsimp only; rw [wp_jnz, show (Arg.var c60 : Arg Val Ty.bool).val = c60 from rfl]
        constructor
        · intro hc60True
          have hRemNat := affIv_rem64_eq bndA.val initA.val hInitLe
          have hRemNat' : (rem : BitVec 64).toNat = (ZeroPeel.loopVal64 false bndA.val).toNat -
              (ZeroPeel.loopVal64 false initA.val).toNat := by
            simpa [rem, ZeroPeel.loopVal64] using hRemNat
          have hRem60 : (rem : BitVec 64).toNat < 2 ^ 60 := by
            dsimp only [c60, CmpOp.evalBits] at hc60True
            have hle : (rem : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 ^ 60 - 1)).toNat :=
              of_decide_eq_true (by unfold BitVec.ule at hc60True; exact hc60True)
            have hPow60 : 2 ^ 60 - 1 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPow60] at hle; omega
          dsimp only [op1]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq,
            hInitSh4, wp_let]; dsimp only [Op.wp]
          refine liftOp_copy_wp (Or.inr rfl) (a := initA) ?_
          let vs5a : List ((t : Ty) × Val t) := ⟨i64, initA.val⟩ :: vs4
          dsimp only [pushTup]; rw [ZeroPeel.denote_let_eq, ZeroPeel.denoteArgs_singleton_eq]
          have hV0_5a : denoteArg (vs5a ++ vsOuter) (.var 0 : Arg K i64) = some (.var initA.val) :=
            denoteArg_var0 _ _
          rw [show (⟨i64, initA.val⟩ :: (vs4 ++ vsOuter)) = vs5a ++ vsOuter from rfl, hV0_5a,
            wp_let]; dsimp only [Op.wp]
          refine liftOp_trunc64_32_wp (a := .var initA.val) ?_
          let vs5 : List ((t : Ty) × Val t) := ⟨i32, (initA.val : BitVec 64).setWidth 32⟩ :: vs5a
          have hLen5 : vs5.length = 6 := rfl
          dsimp only [pushTup]; rw [← List.cons_append]
          exact afterPreWP vs5 1 4 5 rem hLen5 (by decide) (by decide) (by decide)
            hRemNat' hRem60 rfl rfl rfl
        · intro _
          rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh4]
          dsimp only; rw [wp_jump]; exact hJInit
    · intro _
      rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh3]
      dsimp only; rw [wp_jump]; exact hJInit
  · intro _
    rw [ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq, hL1, hInitSh1]
    dsimp only; rw [wp_jump]; exact hJInit

private theorem mkAffineWideWrapper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (is32 isLt : Bool) {u : Nat} (hu1 : 1 ≤ u) (hu4 : u ≤ 4)
    {initArg bound : Arg K (affIvTy is32)} {initA bndA : Arg Val (affIvTy is32)}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {stores : List AffStoreSpec} {ss : List AffStream}
    (hF2 : ZeroPeel.PairForall (AffStreamMatchesSpec vsOuter) ss stores)
    (hLenSt : ss.length = stores.length)
    (hdInit : denoteArg vsOuter initArg = some initA)
    (hdBnd : denoteArg vsOuter bound = some bndA)
    {JLoop : Cont [affIvTy is32]} (hm : Mem 64) (hJInit : JLoop (initA.val, ()) hm)
    (hStepScal : ∀ (i' : Val (affIvTy is32)) (m' : Mem 64),
      (ZeroPeel.loopVal64 is32 i').toNat < (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      JLoop (i', ()) m' →
      AffScalarChainOk m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss ∧
      JLoop (ZeroPeel.incLoopVal is32 i', ())
        (applyAffScalarChain m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss)) :
    wp Γ Q X (Expr.group (sig := [affWideSig is32 stores])
      (fun Js => denoteB Val Cont (.cons (ts := affWideSig is32 stores)
          (mkAffineWideBody is32 bound stores u) .nil)
        vsOuter (pushTup Js (⟨[affIvTy is32], JLoop⟩ :: ls)))
      (fun Js => denote Val Cont (mkAffineEntryCheck is32 isLt initArg bound stores u)
        vsOuter (pushTup Js (⟨[affIvTy is32], JLoop⟩ :: ls)))) hm := by
  let wb := mkAffineWideBody (rs := rs) is32 bound stores u
  let kCheck := mkAffineEntryCheck (rs := rs) is32 isLt initArg bound stores u
  have hEqGroup :
      Expr.group (sig := [affWideSig is32 stores])
        (fun Js => denoteB Val Cont (.cons (ts := affWideSig is32 stores) wb .nil) vsOuter
          (pushTup Js (⟨[affIvTy is32], JLoop⟩ :: ls)))
        (fun Js => denote Val Cont kCheck vsOuter (pushTup Js (⟨[affIvTy is32], JLoop⟩ :: ls))) =
      Expr.group (sig := [affWideSig is32 stores])
        (fun Js : Tup Cont [affWideSig is32 stores] => Blocks.cons
          (fun xs => denote Val Cont wb (pushTup xs vsOuter)
            (⟨affWideSig is32 stores, Js.fst⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls))
          Blocks.nil)
        (fun Js => denote Val Cont kCheck vsOuter
          (⟨affWideSig is32 stores, Js.fst⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls)) := by
    congr 1 <;> funext Js <;> rcases Js with ⟨jw, ⟨⟩⟩ <;>
      · dsimp only [pushTup]; try rw [ZeroPeel.denoteB_cons_eq, ZeroPeel.denoteB_nil_eq]; rfl
  dsimp only [wb, kCheck] at hEqGroup ⊢; rw [hEqGroup]
  let DisjInv : Prop := stores.length ≤ 1 ∨
    ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.loopVal64 is32 initA.val))
      (4 * ((ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 initA.val).toNat))
      (b.ptr (ZeroPeel.loopVal64 is32 initA.val))
      (4 * ((ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 initA.val).toNat)))
  let NoCarryInv : Prop := ∀ s ∈ ss,
    (s.valAt (ZeroPeel.loopVal32 is32 initA.val)).toNat +
      ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
        (ZeroPeel.loopVal64 is32 initA.val).toNat) * s.k.toNat < 2 ^ 32
  have mkInvDisj : DisjInv → ∀ (i' : Val (affIvTy is32)),
      (ZeroPeel.loopVal64 is32 initA.val).toNat ≤ (ZeroPeel.loopVal64 is32 i').toNat →
      (ZeroPeel.loopVal64 is32 i').toNat + 2 * u ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      ss.Pairwise (fun a b => ByteDisj (a.ptr (ZeroPeel.loopVal64 is32 i')) (4 * (2 * u))
        (b.ptr (ZeroPeel.loopVal64 is32 i')) (4 * (2 * u))) := by
    intro hDI i' hInitLe hSumLe
    rcases hDI with hLe1 | hDisj
    · have hSsLen : ss.length ≤ 1 := by
        clear hStepScal hJInit; induction hF2 with
        | nil => simp
        | cons _ h _ => simp at hLe1 ⊢; cases h with | nil => simp | cons _ _ => simp at hLe1
      cases ss with
      | nil => exact .nil
      | cons x xs =>
        cases xs with | nil => exact List.pairwise_singleton _ _ | cons _ _ => simp at hSsLen
    · let done := (ZeroPeel.loopVal64 is32 i').toNat - (ZeroPeel.loopVal64 is32 initA.val).toNat
      have hL64 : ZeroPeel.loopVal64 is32 i' =
          ZeroPeel.loopVal64 is32 initA.val + BitVec.ofNat 64 done := by
        apply BitVec.eq_of_toNat_eq
        have hdlt : done < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (by omega) (ZeroPeel.loopVal64 is32 bndA.val).isLt
        have hSlt : (ZeroPeel.loopVal64 is32 initA.val).toNat + done < 2 ^ 64 := by
          have := (ZeroPeel.loopVal64 is32 bndA.val).isLt; omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdlt,
          Nat.mod_eq_of_lt hSlt]; omega
      refine hDisj.imp (fun {a b} hAB => ?_)
      rw [hL64, affStream_ptr_add, affStream_ptr_add]
      exact byteDisj_sub hAB (by omega) (by omega)
  let Inv : Nat → Tup Val (affWideSig is32 stores) → Mem 64 → Prop := fun n xs m' =>
    DisjInv ∧ NoCarryInv ∧
    (ZeroPeel.loopVal64 is32 initA.val).toNat ≤ (ZeroPeel.loopVal64 is32 xs.fst).toNat ∧
    (ZeroPeel.loopVal64 is32 xs.fst).toNat ≤ (ZeroPeel.loopVal64 is32 bndA.val).toNat ∧
    n = (ZeroPeel.loopVal64 is32 bndA.val).toNat - (ZeroPeel.loopVal64 is32 xs.fst).toNat ∧
    xs.snd = mkAffCursVal stores ss hLenSt
      (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 xs.fst))) ∧
    JLoop (xs.fst, ()) m'
  refine wp_loop
    (fun JWide xs => denote Val Cont wb (pushTup xs vsOuter)
      (⟨affWideSig is32 stores, JWide⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls))
    (fun JWide => denote Val Cont kCheck vsOuter
      (⟨affWideSig is32 stores, JWide⟩ :: ⟨[affIvTy is32], JLoop⟩ :: ls)) Inv ?_ ?_
  · intro JWide n xs m' ih ⟨hDI, hNC, hInitLe, hLe, hn, hCurs, hJL⟩
    exact mkAffineWideBody_iter_wp is32 hu1 hu4 hdBnd hF2 hLenSt hStepScal hNC
      (mkInvDisj hDI) JWide n xs m'
      (fun n' xs' m'' hlt hInv' => ih n' xs' m'' hlt ⟨hDI, hNC, hInv'⟩)
      ⟨hInitLe, hLe, hn, hCurs, hJL⟩
  · intro JWide hInv
    refine mkAffineEntryCheck_wp is32 isLt hu1 hu4 hF2 hLenSt hdInit hdBnd hm hJInit ?_
    intro hLe hDisj hNoCarry
    exact hInv ((ZeroPeel.loopVal64 is32 bndA.val).toNat -
        (ZeroPeel.loopVal64 is32 initA.val).toNat)
      (initA.val, mkAffCursVal stores ss hLenSt
        (fun s => s.pairAt (s.valAt (ZeroPeel.loopVal32 is32 initA.val)))) hm
      ⟨hDisj, hNoCarry, Nat.le_refl _, hLe, rfl, rfl, hJInit⟩

private theorem computeAffUnroll_bounds (unrollN nStreams : Nat)
    (hu1 : 1 ≤ unrollN) :
    1 ≤ computeAffUnroll unrollN nStreams ∧ computeAffUnroll unrollN nStreams ≤ 4 := by
  dsimp only [computeAffUnroll]
  by_cases h : nStreams ≤ 1
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

private theorem widenAffine_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {unrollN : Nat} (hu1 : 1 ≤ unrollN) (_hu64 : unrollN ≤ 64)
    (is32 : Bool) {initArg : Arg K (affIvTy is32)} {isLt : Bool}
    {bnd : Arg K (affIvTy is32)} {stores : List AffStoreSpec}
    {body : TFlat rs} {m : Mem 64}
    (hwf1 : TFlat.wfCheck (pushTypes [affIvTy is32] GOuter)
      (pushTypes [[affIvTy is32]] DOuter) body = true)
    (hwf2 : TFlat.wfCheck (rs := rs) GOuter (pushTypes [[affIvTy is32]] DOuter)
      (.jump (rs := rs) (ts := [affIvTy is32]) 0 (initArg, ())) = true)
    (hm : matchAffineBody is32 #[] body = some (affBoundEq is32 isLt bnd, stores))
    (_hLen1 : 1 ≤ stores.length) (_hLen8 : stores.length ≤ 8)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[affIvTy is32]]) (.cons body .nil)
        (.jump (ts := [affIvTy is32]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (.group (sig := [[affIvTy is32]]) (.cons body .nil)
        (mkAffineWideWrapper is32 isLt initArg bnd stores (computeAffUnroll unrollN stores.length)))
      vs ls) m := by
  have hG := ZeroPeel.ctx_diagV_of_vs (vs := vs)
  have hD := ZeroPeel.ctx_monoD_of_ls (ls := ls)
  have hRelV := ZeroPeel.ctxRel_refl_vs (vs := vs)
  have hRelL := ZeroPeel.ctxRel_refl_ls (ls := ls)
  have hEmpty : SymAffEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [ZeroPeel.wfCheck_jump_eq, Bool.and_eq_true] at hwf2
  have hInitWf : checkArg GOuter (affIvTy is32) initArg = true := by
    simpa [pushTypes, checkArgs] using hwf2.2
  have hBodyWf : body.wfCheck ([] ++ affIvTy is32 :: GOuter) ([affIvTy is32] :: DOuter) = true := by
    simpa [pushTypes] using hwf1
  have hmWf := matchAffineBody_wf body hEmpty hBodyWf hm
  have hBndWf : checkArg GOuter (affIvTy is32) bnd = true := by
    cases is32 <;> exact hmWf.1.2
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp
    (denoteArg_isSome_of_checkArg hCtxV hInitWf)
  let bodies : Tup Cont [[affIvTy is32]] → Blocks Val Cont rs [[affIvTy is32]] := fun Js =>
    denoteB Val Cont (.cons (ts := [affIvTy is32]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[affIvTy is32]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [affIvTy is32]) body .nil) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [ZeroPeel.denote_group_eq] at hwp ⊢
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [affIvTy is32]) 0 (initArg, ())) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (mkAffineWideWrapper is32 isLt initArg bnd stores
      (computeAffUnroll unrollN stores.length)) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JLoop : Cont [affIvTy is32] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[affIvTy is32], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initA.val, ()) m := by
    rw [hPushJs, ZeroPeel.denote_jump_eq, ZeroPeel.denoteArgs_singleton_eq,
      lookupL_0, hdInit] at hwp
    dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp; exact hwp
  obtain ⟨bndA, ss, hdBnd, hF2, hBodyMatched⟩ :=
    matchAffineBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
      (JLoop := JLoop) hCtxV body hEmpty hBodyWf hm
  have hLenSt : ss.length = stores.length := by
    clear hmWf hBodyWf hm hwp hJInit _hLen1 _hLen8 hBodyMatched
    induction hF2 with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hStepScal : ∀ (i' : Val (affIvTy is32)) (m' : Mem 64),
      (ZeroPeel.loopVal64 is32 i').toNat < (ZeroPeel.loopVal64 is32 bndA.val).toNat →
      JLoop (i', ()) m' →
      AffScalarChainOk m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss ∧
      JLoop (ZeroPeel.incLoopVal is32 i', ())
        (applyAffScalarChain m' (ZeroPeel.loopVal64 is32 i') (ZeroPeel.loopVal32 is32 i') ss) := by
    intro i' m' hiLt hJi
    have hUnr := ZeroPeel.lfp_unroll_single hG hD hWfB (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [affIvTy is32]) body .nil) vs
      (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
    rw [hPushJs, ZeroPeel.denoteB_cons_eq] at hUnr
    have hCmpT : ZeroPeel.cmpBoundOk is32 isLt i' bndA.val := by
      cases is32 with
      | true =>
        change BitVec 32 at i'; dsimp only [ZeroPeel.loopVal64] at hiLt
        simp only [BitVec.toNat_setWidth] at hiLt
        have hMod : ∀ z : BitVec 32, z.toNat % 2 ^ 64 = z.toNat := fun z =>
          Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (Nat.pow_lt_pow_right (by decide) (by decide)))
        rw [hMod i', hMod bndA.val] at hiLt
        have hLe := Nat.le_of_lt hiLt
        dsimp only [ZeroPeel.cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      | false =>
        change BitVec 64 at i'; dsimp only [ZeroPeel.loopVal64] at hiLt
        have hLe := Nat.le_of_lt hiLt
        dsimp only [ZeroPeel.cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
    exact hBodyMatched [] i' m' symAffEnvMatch_empty hCmpT hUnr
  obtain ⟨hu1', hu4'⟩ := computeAffUnroll_bounds unrollN stores.length hu1
  rw [hPushJs]; dsimp only [mkAffineWideWrapper]; rw [ZeroPeel.denote_group_eq]
  exact mkAffineWideWrapper_wp is32 isLt hu1' hu4' hF2 hLenSt hdInit hdBnd m hJInit hStepScal

public theorem widenAffine_wf {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {unrollN : Nat} {ts0 : List Ty} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (.cons (ts := ts0) body .nil) k) = true)
    (hw : widenAffine unrollN ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true :=
  widenAffine_wf_core hwf hw

public theorem widenAffine_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {unrollN : Nat} {ts0 : List Ty} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hw : widenAffine unrollN ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res :=
  widenAffine_callsOk_core hb hw

public theorem widenAffine_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hw : widenAffine unrollN ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨hu1, hu64, is32, isLt, initArg, bnd, stores, rfl, rfl, hm, hLen1, hLen8, rfl⟩ :=
    widenAffine_eq_some hw
  rw [ZeroPeel.wfCheck_group_eq, ZeroPeel.wfCheckB_cons_eq, ZeroPeel.wfCheckB_nil_eq,
    Bool.and_true, Bool.and_eq_true] at hwf
  exact widenAffine_wp_case hCtxV hu1 hu64 is32 hwf.1 hwf.2 hm hLen1 hLen8 hwp

end ZeroPeelAffine

end LeanQbe.T
