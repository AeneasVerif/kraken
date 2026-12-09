/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve

/-!
# `Vibesat.Sym.Proofs3`: FrameCalc WP Proofs for `vsb1_verify_and_emit`, `vsb1_symbreak_bytes`
& `ModuleOk vsb1HostEnv vsb1HostMod`

Completes the FrameCalc WP verification (`set_option framecalc.check true`, `<= std3`, `0` sorry)
of all 14 C0 functions of `vsb1HostMod`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC LeanQbe.T.FC.SliceCarve
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Common
open LeanQbe.T.Examples.Vibesat.Xor
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. Pure & Spatial Workspace Carving Helpers -/

public theorem cnf1Decoded_of_copy {cs outWs : List (BitVec 32)} {nv0 : Nat}
    {F0 : List (List Nat)} (hdec : Cnf1Decoded cs nv0 F0)
    (houtL : outWs.length = 16384) (hcsL : cs.length ≤ 16384)
    (htk : outWs.take (cs.getD 3 0#32).toNat = cs.take (cs.getD 3 0#32).toNat) :
    Cnf1Decoded outWs nv0 F0 := Common.cnf1Decoded_of_copy hdec houtL hcsL htk

public theorem array32_eq_bytes_s (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) :=
  Common.array32_eq_bytes p ws h

public theorem toNat_mod4_of_and3_s (n : BitVec 64) (h : n &&& 3#64 = 0#64) :
    n.toNat % 4 = 0 := Common.toNat_mod4_of_and3 n h
public theorem toNat_shr2_s (n : BitVec 64) : (n >>> (2 : BitVec 64)).toNat = n.toNat / 4 :=
  Common.toNat_shr2 n
public theorem toNat_mod4_of_and3_u32_s (w : BitVec 32) (h : w &&& 3#32 = 0#32) :
    w.toNat % 4 = 0 := Common.toNat_mod4_of_and3_u32 w h
public theorem toNat_shr2_u32_s (w : BitVec 32) :
    (w >>> (2 : BitVec 32)).toNat = w.toNat / 4 := Common.toNat_shr2_u32 w

public theorem carve_vsb1_work {work : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region work n ⋆ R) m) :
    ∃ out0 offs0 ord0 supp0 perm0 mark0 seen0 : List (BitVec 32),
      Vsb1SliceLens out0 offs0 ord0 supp0 perm0 mark0 seen0 ∧
      (Vsb1WorkSlices work out0 offs0 ord0 supp0 perm0 mark0 seen0 ⋆
        region (work + 458752#64) (n - 458752) ⋆ R) m :=
  Common.carve_wasm_cnf_work hn hfit hm

public theorem collapse_vsb1_work_tail {work : BitVec 64} {n : Nat}
    {outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (array (t := i32) work outWs ⋆ region (work + 65536#64) (n - 65536) ⋆ R) m :=
  Common.collapse_wasm_cnf_work_tail hn hfit hlens hm

public theorem collapse_vsb1_work_all {work : BitVec 64} {n : Nat}
    {outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (region work n ⋆ R) m := Common.collapse_wasm_cnf_work_all hn hfit hlens hm

/-! ## 2. `vsb1_verify_and_emit` WP Proof -/

private theorem rollback_copy_wp {Γ : Env} (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    {cnf cert work totWBv : BitVec 64}
    {cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    {nv0 : Nat} {F0 : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    (hcsL : cs.length ≤ 16384) (hdec : Cnf1Decoded cs nv0 F0)
    (htotEq : totWBv.toNat = (cs.getD 3 0#32).toNat)
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
        (mem' : Mem 64),
      Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' → (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
      (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧ (SatExists outCls ↔ SatExists F0)) →
      Q (r, ()) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
      (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ => .ret (Arg.imm 0, ())) m := by
  have htotLeCs : totWBv.toNat ≤ cs.length := by rw [htotEq]; exact hdec.2.2.2.2.2.1
  refine wp_call_of_spec _ _ (hCopy (work, cnf, totWBv, ()) m _ X
    ⟨outWs, cs, array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) ordWs ⋆ array (t := i32) (work + 196608#64) suppWs ⋆
      array (t := i32) (work + 262144#64) permWs ⋆ array (t := i32) (work + 327680#64) markWs ⋆
      array (t := i32) (work + 393216#64) seenWs ⋆ R,
      by unfold Vsb1WorkSlices at hm; framecalc using hm,
      by rw [hlens.1]; omega, htotLeCs, by rw [hlens.1]; decide, by omega, ?_⟩)
  intro outR mR houtRL htkR _ hmR
  sym => fsteps; tactic =>
    have houtRL16 : outR.length = 16384 := houtRL.trans hlens.1
    rw [htotEq] at htkR
    exact hQ 0#64 outR ordWs suppWs permWs markWs seenWs mR ⟨houtRL16, hlens.2⟩ (Or.inl rfl)
      (by unfold Vsb1WorkSlices; framecalc using hmR)
      ⟨nv0, F0, cnf1Decoded_of_copy hdec houtRL16 hcsL htkR, Iff.rfl⟩

private theorem rollback_reset_copy_wp {Γ : Env}
    (hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec) {cnf cert work nvBv totWBv : BitVec 64}
    {cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)}
    {nv0 : Nat} {F0 : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlens : Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs)
    (hnv8192 : nv0 ≤ 8192) (hnvEq : nvBv.toNat = nv0)
    (hcsL : cs.length ≤ 16384) (hdec : Cnf1Decoded cs nv0 F0)
    (htotEq : totWBv.toNat = (cs.getD 3 0#32).toNat)
    (hm : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
        (mem' : Mem 64),
      Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' → (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
      (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧ (SatExists outCls ↔ SatExists F0)) →
      Q (r, ()) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
      (Arg.var (work + 196608#64), Arg.var (work + 262144#64), Arg.var nvBv, ()) fun _ =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
          (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ => .ret (Arg.imm 0, ())) m := by
  refine wp_call_of_spec _ _ (hReset (work + 196608#64, work + 262144#64, nvBv, ()) m _ X
    ⟨suppWs, permWs, array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) ordWs ⋆ array (t := i32) (work + 327680#64) markWs ⋆
      array (t := i32) (work + 393216#64) seenWs ⋆ R,
      by unfold Vsb1WorkSlices at hm; framecalc using hm,
      by rw [hnvEq]; exact hnv8192, by rw [hnvEq, hlens.2.2.2.1]; omega,
      by rw [hnvEq, hlens.2.2.2.2.1]; omega,
      by rw [hlens.2.2.2.1]; decide, by rw [hlens.2.2.2.2.1]; decide, ?_⟩)
  intro suppR permR m1 hsuppRL hpermRL _ hm1
  exact rollback_copy_wp hCopy
    ⟨hlens.1, hlens.2.1, hlens.2.2.1, hsuppRL.trans hlens.2.2.2.1,
      hpermRL.trans hlens.2.2.2.2.1, hlens.2.2.2.2.2⟩
    hcsL hdec htotEq (by unfold Vsb1WorkSlices; framecalc using hm1) hQ

private structure Vsb1GenCtx (Γ : Env) (cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv : BitVec 64)
    (cs certs offsWs ord1 : List (BitVec 32)) (nv0 : Nat) (F0 : List (List Nat))
    (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec
  hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec
  hLoadGen : Γ.Has "vsb1_load_gen_perm" vsb1LoadGenPermSpec
  hCheckBij : Γ.Has "vsb1_check_bijective" vsb1CheckBijectiveSpec
  hCheckCls : Γ.Has "vsb1_check_gen_clauses" vsb1CheckGenClausesSpec
  hCheckPref : Γ.Has "vsb1_check_ord_prefix" vsb1CheckOrdPrefixSpec
  hEmitSbp : Γ.Has "vsb1_emit_sbp" vsb1EmitSbpSpec
  hcs16384 : cs.length ≤ 16384
  hnv8192 : nv0 ≤ 8192
  hcert32 : certs.length < 2 ^ 32
  htot4 : 4 ≤ (cs.getD 3 0#32).toNat
  htotCs : (cs.getD 3 0#32).toNat ≤ cs.length
  hnClsLe : (cs.getD 2 0#32).toNat ≤ 16384
  hnvBvNat : nvBv.toNat = nv0
  hnClsBvNat : nClsBv.toNat = (cs.getD 2 0#32).toNat
  htotWBvNat : totWBv.toNat = (cs.getD 3 0#32).toNat
  hnOrdNat : nOrdBv.toNat ≤ nv0
  hdec : Cnf1Decoded cs nv0 F0
  hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
    (offsWs.take (cs.getD 2 0#32).toNat) F0
  hordBnd : ∀ q < nOrdBv.toNat, (ord1.getD q 0#32).toNat < nv0
  hQ : ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
      (mem' : Mem 64),
    Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' → (r = 0#64 ∨ r = 1#64) →
    (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
    (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧ (SatExists outCls ↔ SatExists F0)) →
    Q (r, ()) mem'

private abbrev vsb1ChkCall (sym : Sym) (args : Tup (Arg Val) [i64, i64, i64, i64, i64, i64])
    (rb k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) sym args fun p =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
            args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
      .jnz (Arg.var p.fst) rb k

private abbrev vsb1GenCallsExpr (cnf cert work nvBv nClsBv totWBv nOrdBv cpos g
    sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv : BitVec 64)
    (J : Cont [i64, i64]) : Expr Val Cont [i64] :=
  let rb : Expr Val Cont [i64] :=
    .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
      (Arg.var (work + 196608#64), Arg.var (work + 262144#64), Arg.var nvBv, ()) fun _ =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_copy_u32"
        (Arg.var work, Arg.var cnf, Arg.var totWBv, ()) fun _ => .ret (Arg.imm 0, ())
  vsb1ChkCall "vsb1_load_gen_perm"
    (Arg.var cert, Arg.var sposBv, Arg.var nSuppBv, Arg.var nvBv,
      Arg.var (work + 196608#64), Arg.var (work + 262144#64), ()) rb <|
  vsb1ChkCall "vsb1_check_bijective"
    (Arg.var cert, Arg.var sposBv, Arg.var nSuppBv,
      Arg.var (work + 196608#64), Arg.var (work + 393216#64), Arg.var nvBv, ()) rb <|
  vsb1ChkCall "vsb1_check_gen_clauses"
    (Arg.var cnf, Arg.var nClsBv, Arg.var cert, Arg.var tposBv,
      Arg.var nTouchBv, Arg.var work, ()) rb <|
  vsb1ChkCall "vsb1_check_ord_prefix"
    (Arg.var (work + 131072#64), Arg.var nOrdBv, Arg.var cert, Arg.var iposBv,
      Arg.var sbpLenBv, Arg.var (work + 196608#64), ()) rb <|
  vsb1ChkCall "vsb1_emit_sbp"
    (Arg.var work, Arg.var (work + 131072#64), Arg.var cert, Arg.var iposBv,
      Arg.var sbpLenBv, Arg.var (work + 262144#64), ()) rb <|
  .call (as := [i64, i64, i64]) (bs := [i64]) "vsb1_reset_perm"
    (Arg.var (work + 196608#64), Arg.var (work + 262144#64), Arg.var nvBv, ()) fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cpos, Arg.var needBv, ()) } fun p =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var g, Arg.imm 1, ()) } fun p_1 =>
    .jump J (Arg.var p.fst, Arg.var p_1.fst, ())

private theorem vsb1_gen_calls_wp {Γ : Env}
    {cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv cpos g : BitVec 64}
    {sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv : BitVec 64}
    {cs certs offsWs ord1 outL suppL permL markL seenL : List (BitVec 32)}
    {nv0 curMv : Nat} {F0 Facc : List (List Nat)}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64, i64]}
    (ctx : Vsb1GenCtx Γ cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv cs certs offsWs ord1
      nv0 F0 R Q X)
    (hlL : Vsb1SliceLens outL offsWs ord1 suppL permL markL seenL) (hgLt : g.toNat < nGensBv.toNat)
    (hdecL : Cnf1Decoded outL curMv Facc)
    (hinvL : Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv Facc)
    (hidL : ∀ v < nv0, suppL.getD v 0#32 = 0#32 ∧ (permL.getD v 0#32).toNat = 2 * v)
    (hmzL : ∀ x < 2 * nv0, markL.getD x 0#32 = 0#32)
    (hml : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vsb1WorkSlices work outL offsWs ord1 suppL permL markL seenL ⋆ R) ml)
    (hsposNat : sposBv.toNat = cpos.toNat + 3)
    (htposNat : tposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat)
    (hiposNat : iposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat)
    (hneedFit : cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat + sbpLenBv.toNat ≤
      certs.length)
    (ih : ∀ ys m', (nGensBv.toNat - ys.2.1.toNat < nGensBv.toNat - g.toNat) →
      (∃ (outL' suppL' permL' markL' seenL' : List (BitVec 32)) (curMv' : Nat)
        (Facc' : List (List Nat)),
        Vsb1SliceLens outL' offsWs ord1 suppL' permL' markL' seenL' ∧
        ys.2.1.toNat ≤ nGensBv.toNat ∧ Cnf1Decoded outL' curMv' Facc' ∧
        Vsb1StreamInv nv0 ((ord1.take nOrdBv.toNat).map BitVec.toNat) F0 curMv' Facc' ∧
        (∀ v < nv0, suppL'.getD v 0#32 = 0#32 ∧ (permL'.getD v 0#32).toNat = 2 * v) ∧
        (∀ x < 2 * nv0, markL'.getD x 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work outL' offsWs ord1 suppL' permL' markL' seenL' ⋆ R) m') → J ys m') :
    wp Γ Q X (vsb1GenCallsExpr cnf cert work nvBv nClsBv totWBv nOrdBv cpos g
      sposBv tposBv iposBv nSuppBv nTouchBv sbpLenBv needBv J) ml := by
  have hcert60 : certs.length < 2 ^ 60 := by have := ctx.hcert32; omega
  have hnv8192 := ctx.hnv8192; have hnvBvNat := ctx.hnvBvNat
  refine wp_call_of_spec _ _ (ctx.hLoadGen
    (cert, sposBv, nSuppBv, nvBv, work + 196608#64, work + 262144#64, ()) ml _ X
    ⟨certs, suppL, permL, array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
      array (t := i32) (work + 65536#64) offsWs ⋆ array (t := i32) (work + 131072#64) ord1 ⋆
      array (t := i32) (work + 327680#64) markL ⋆ array (t := i32) (work + 393216#64) seenL ⋆ R,
      by unfold Vsb1WorkSlices at hml; framecalc using hml, by omega,
      by rw [hnvBvNat]; exact hnv8192, by rw [hnvBvNat, hlL.2.2.2.1]; omega,
      by rw [hnvBvNat, hlL.2.2.2.2.1]; omega, hcert60, by rw [hlL.2.2.2.1]; decide,
      by rw [hlL.2.2.2.2.1]; decide, by rw [hnvBvNat]; exact hidL, ?_⟩)
  intro rLoad suppG permG mG hsuppGL hpermGL hrLoad01 hmG hloadOk; clear hml
  sym =>
    fsteps
    · tactic =>
        exact rollback_reset_copy_wp ctx.hReset ctx.hCopy
          ⟨hlL.1, hlL.2.1, hlL.2.2.1, hsuppGL.trans hlL.2.2.2.1,
            hpermGL.trans hlL.2.2.2.2.1, hlL.2.2.2.2.2⟩
          hnv8192 hnvBvNat ctx.hcs16384 ctx.hdec ctx.htotWBvNat
          (by unfold Vsb1WorkSlices; framecalc using hmG) ctx.hQ
    · ftactic =>
        have ⟨hpermGBnd, hidG⟩ :=
          hloadOk (by rcases hrLoad01 with rfl | rfl <;> first | contradiction | rfl)
        rw [hnvBvNat] at hpermGBnd hidG
        refine wp_call_of_spec _ _ (ctx.hCheckBij
          (cert, sposBv, nSuppBv, work + 196608#64, work + 393216#64, nvBv, ()) mG _ X
          ⟨certs, suppG, seenL, array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
            array (t := i32) (work + 65536#64) offsWs ⋆ array (t := i32) (work + 131072#64) ord1 ⋆
            array (t := i32) (work + 262144#64) permG ⋆
            array (t := i32) (work + 327680#64) markL ⋆ R,
            by framecalc using hmG, by omega, by rw [hnvBvNat]; exact hnv8192,
            by rw [hsuppGL, hnvBvNat, hlL.2.2.2.1]; omega,
            by rw [hnvBvNat, hlL.2.2.2.2.2.2]; omega, hcert60,
            by rw [hsuppGL, hlL.2.2.2.1]; decide, by rw [hlL.2.2.2.2.2.2]; decide, ?_⟩)
        intro rBij seenG mB hseenGL hrBij01 hmB; clear hmG
        have hlGB : Vsb1SliceLens outL offsWs ord1 suppG permG markL seenG :=
          ⟨hlL.1, hlL.2.1, hlL.2.2.1, hsuppGL.trans hlL.2.2.2.1,
            hpermGL.trans hlL.2.2.2.2.1, hlL.2.2.2.2.2.1, hseenGL.trans hlL.2.2.2.2.2.2⟩
        sym =>
          fsteps
          · tactic =>
              exact rollback_reset_copy_wp ctx.hReset ctx.hCopy hlGB hnv8192 hnvBvNat
                ctx.hcs16384 ctx.hdec ctx.htotWBvNat
                (by unfold Vsb1WorkSlices; framecalc using hmB) ctx.hQ
          · ftactic =>
              refine wp_call_of_spec _ _ (ctx.hCheckCls
                (cnf, nClsBv, cert, tposBv, nTouchBv, work, ()) mB _ X
                ⟨cs, certs, outL, offsWs, ord1, suppG, permG, markL, seenG,
                  nv0, (cs.getD 3 0#32).toNat, F0, R,
                  by unfold Vsb1WorkSlices; framecalc using hmB, hlGB, hnv8192,
                  by rw [ctx.hnClsBvNat]; exact ctx.hnClsLe, ctx.htot4, ctx.htotCs,
                  by have := ctx.hcs16384; omega,
                  by omega, hcert60, by rw [ctx.hnClsBvNat]; exact ctx.hscan,
                  hpermGBnd, hidG, hmzL, ?_⟩)
              intro rCls markG mC hmarkGL16 hrCls01 hmzG hmC hclsOk; clear hmB
              have hlGC : Vsb1SliceLens outL offsWs ord1 suppG permG markG seenG :=
                ⟨hlGB.1, hlGB.2.1, hlGB.2.2.1, hlGB.2.2.2.1, hlGB.2.2.2.2.1, hmarkGL16,
                  hlGB.2.2.2.2.2.2⟩
              sym =>
                fsteps
                · tactic =>
                    exact rollback_reset_copy_wp ctx.hReset ctx.hCopy hlGC hnv8192 hnvBvNat
                      ctx.hcs16384 ctx.hdec ctx.htotWBvNat hmC ctx.hQ
                · ftactic =>
                    have hpresG :=
                      hclsOk (by rcases hrCls01 with rfl | rfl <;> first | contradiction | rfl)
                    have _ := ctx.hnOrdNat
                    refine wp_call_of_spec _ _ (ctx.hCheckPref
                      (work + 131072#64, nOrdBv, cert, iposBv, sbpLenBv,
                        work + 196608#64, ()) mC _ X
                      ⟨ord1, certs, suppG, permG, nv0,
                        array (t := i32) cnf cs ⋆ array (t := i32) work outL ⋆
                          array (t := i32) (work + 65536#64) offsWs ⋆
                          array (t := i32) (work + 262144#64) permG ⋆
                          array (t := i32) (work + 327680#64) markG ⋆
                          array (t := i32) (work + 393216#64) seenG ⋆ R,
                        by unfold Vsb1WorkSlices at hmC; framecalc using hmC,
                        by rw [hlGC.2.2.1]; omega, by omega, by rw [hlGC.2.2.2.1]; omega,
                        by rw [hlGC.2.2.2.2.1]; omega, by rw [hlGC.2.2.1]; decide, hcert60,
                        by rw [hlGC.2.2.2.1]; decide, ctx.hordBnd, hidG, ?_⟩)
                    intro rPref hrPref01 hprefOk
                    sym =>
                      fsteps
                      · tactic =>
                          exact rollback_reset_copy_wp ctx.hReset ctx.hCopy hlGC hnv8192 hnvBvNat
                            ctx.hcs16384 ctx.hdec ctx.htotWBvNat hmC ctx.hQ
                      · ftactic =>
                          obtain ⟨hsbp1, _, hidxSl, hordPref⟩ := hprefOk
                            (by rcases hrPref01 with rfl | rfl <;> first | contradiction | rfl)
                          refine wp_call_of_spec _ _ (ctx.hEmitSbp
                            (work, work + 131072#64, cert, iposBv, sbpLenBv,
                              work + 262144#64, ()) mC _ X
                            ⟨outL, ord1, certs, permG, nv0, curMv, nOrdBv.toNat, Facc,
                              array (t := i32) cnf cs ⋆
                                array (t := i32) (work + 65536#64) offsWs ⋆
                                array (t := i32) (work + 196608#64) suppG ⋆
                                array (t := i32) (work + 327680#64) markG ⋆
                                array (t := i32) (work + 393216#64) seenG ⋆ R,
                              by unfold Vsb1WorkSlices at hmC
                                 framecalc using hmC,
                              hlGC.1, hlGC.2.2.1, hlGC.2.2.2.2.1, by omega, by omega, hcert60,
                              hsbp1, hinvL.mv_le, hnv8192, hdecL, ctx.hordBnd, hpermGBnd, hidxSl,
                              ?_⟩)
                          intro rEmit outNext mE houtNextL hrEmit01 hmE hemitOk; clear hmC
                          have hlGE : Vsb1SliceLens outNext offsWs ord1 suppG permG markG seenG :=
                            ⟨houtNextL, hlGC.2⟩
                          sym =>
                            fsteps
                            · tactic =>
                                exact rollback_reset_copy_wp ctx.hReset ctx.hCopy hlGE hnv8192
                                  hnvBvNat ctx.hcs16384 ctx.hdec ctx.htotWBvNat
                                  (by unfold Vsb1WorkSlices
                                      framecalc using hmE) ctx.hQ
                            · ftactic =>
                                have hdecNext := hemitOk
                                  (by rcases hrEmit01 with rfl | rfl <;>
                                        first | contradiction | rfl)
                                refine wp_call_of_spec _ _ (ctx.hReset
                                  (work + 196608#64, work + 262144#64, nvBv, ()) mE _ X
                                  ⟨suppG, permG, array (t := i32) work outNext ⋆
                                    array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                                    array (t := i32) (work + 65536#64) offsWs ⋆
                                    array (t := i32) (work + 131072#64) ord1 ⋆
                                    array (t := i32) (work + 327680#64) markG ⋆
                                    array (t := i32) (work + 393216#64) seenG ⋆ R,
                                    by framecalc using hmE, by rw [hnvBvNat]; exact hnv8192,
                                    by rw [hlGE.2.2.2.1, hnvBvNat]; omega,
                                    by rw [hlGE.2.2.2.2.1, hnvBvNat]; omega,
                                    by rw [hlGE.2.2.2.1]; decide, by rw [hlGE.2.2.2.2.1]; decide,
                                    ?_⟩)
                                intro suppN permN mN hsuppNL hpermNL hidN hmN; clear hmE
                                have hg1 : (g + 1).toNat = g.toNat + 1 := bv64_add_toNat g 1
                                  (by show g.toNat + 1 < 2 ^ 64; omega)
                                sym =>
                                  fsteps
                                  · tactic => omega
                                  · tactic =>
                                      rw [hnvBvNat] at hidN
                                      let pairs :=
                                        decodeSbpPairs ord1 certs permG iposBv.toNat sbpLenBv.toNat
                                      have hpB : ∀ p ∈ pairs, p.1 < nv0 ∧ p.2 < 2 * nv0 := by
                                        intro p hp
                                        rcases List.mem_map.mp hp with ⟨idx, hidx, rfl⟩
                                        have hu := ctx.hordBnd _ (hidxSl idx hidx)
                                        exact ⟨hu, hpermGBnd _ hu⟩
                                      exact ⟨outNext, suppN, permN, markG, seenG,
                                        curMv + sbpAuxCount pairs,
                                        Facc ++ sbpGenClauses curMv pairs,
                                        ⟨houtNextL, hlGE.2.1, hlGE.2.2.1,
                                          hsuppNL.trans hlGE.2.2.2.1,
                                          hpermNL.trans hlGE.2.2.2.2.1, hlGE.2.2.2.2.2⟩,
                                        by omega, hdecNext,
                                        vsb1StreamInv_step hinvL hpresG hordPref hpB, hidN, hmzG,
                                        by unfold Vsb1WorkSlices
                                           framecalc using hmN⟩

public theorem vsb1_verify_and_emit_wp (Γ : Env)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec)
    (hReset : Γ.Has "vsb1_reset_perm" vsb1ResetPermSpec)
    (hCheckOrd : Γ.Has "vsb1_check_ord" vsb1CheckOrdSpec)
    (hLoadGen : Γ.Has "vsb1_load_gen_perm" vsb1LoadGenPermSpec)
    (hCheckBij : Γ.Has "vsb1_check_bijective" vsb1CheckBijectiveSpec)
    (hCheckCls : Γ.Has "vsb1_check_gen_clauses" vsb1CheckGenClausesSpec)
    (hCheckPref : Γ.Has "vsb1_check_ord_prefix" vsb1CheckOrdPrefixSpec)
    (hEmitSbp : Γ.Has "vsb1_emit_sbp" vsb1EmitSbpSpec) :
    ∀ xs m Q X, vsb1VerifyAndEmitSpec xs m Q X →
      Func.wp Γ vsb1_verify_and_emit_body xs m Q X := by
  rintro ⟨cnf, cert, cwords, work, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, ordWs, suppWs, permWs, markWs, seenWs,
      nv0, F0, R, hm, hlens, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  obtain ⟨hcs4, _, htot4, htotCs, hnClsLe, _, hnvBvNat, hnClsBvNat, htotWBvNat⟩ :=
    Common.cnf1_hdr_bvs hlens.2.1 hdec hscan
  have hcert60 : certs.length < 2 ^ 60 := by omega
  unfold Func.wp vsb1_verify_and_emit_body
  sym =>
    fsteps_nogrp; ftactic =>
      let nvBv := BitVec.setWidth 64 (cs[4 / 4]'(by omega))
      let nClsBv := BitVec.setWidth 64 (cs[8 / 4]'(by omega))
      let totWBv := BitVec.setWidth 64 (cs[12 / 4]'(by omega))
      change nvBv.toNat = nv0 at hnvBvNat
      change nClsBv.toNat = (cs.getD 2 0#32).toNat at hnClsBvNat
      change totWBv.toNat = (cs.getD 3 0#32).toNat at htotWBvNat
      refine wp_call_of_spec _ _ (hCopy (work, cnf, totWBv, ()) mem _ X
        ⟨outWs, cs, array (t := i32) cert certs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
          array (t := i32) (work + 131072#64) ordWs ⋆ array (t := i32) (work + 196608#64) suppWs ⋆
          array (t := i32) (work + 262144#64) permWs ⋆ array (t := i32) (work + 327680#64) markWs ⋆
          array (t := i32) (work + 393216#64) seenWs ⋆ R,
          by unfold Vsb1WorkSlices at hm; framecalc using hm,
          by rw [htotWBvNat, hlens.1]; omega, by rw [htotWBvNat]; exact htotCs,
          by rw [hlens.1]; decide, by omega, ?_⟩)
      intro out0 m0 hout0L htk0 _ hm0; clear hm
      have hout0L16 : out0.length = 16384 := hout0L.trans hlens.1
      rw [htotWBvNat] at htk0
      have hdec0 := cnf1Decoded_of_copy hdec hout0L16 hcs16384 htk0
      have hm0w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work out0 offsWs ordWs suppWs permWs markWs seenWs ⋆ R) m0 := by
        unfold Vsb1WorkSlices; framecalc using hm0
      have retInit0 : Q (0#64, ()) m0 :=
        hQ 0#64 out0 ordWs suppWs permWs markWs seenWs m0 ⟨hout0L16, hlens.2⟩ (Or.inl rfl)
          hm0w ⟨nv0, F0, hdec0, Iff.rfl⟩
      have hQ_box := And.intro trivial hQ; clear hm0 hout0L htk0 hQ
      sym =>
        fsteps_nogrp; ftactic =>
          rename_i hc4 _ _ hnOrdLeNv0
          have hQ := hQ_box.2; clear hQ_box
          have hcert4 : 4 ≤ certs.length := by change ¬ cwords.toNat < 4 at hc4; omega
          let nOrdBv := BitVec.setWidth 64 (certs[4 / 4]'(by omega))
          let nGensBv := BitVec.setWidth 64 (certs[8 / 4]'(by omega))
          simp only [getElem_eq_getD_u32, bv32_toNat_mod64, show (4 : Nat) / 4 = 1 from rfl]
            at hnOrdLeNv0
          have hnOrdNat : nOrdBv.toNat ≤ nv0 := by
            dsimp only [nOrdBv]
            rw [bv_setWidth64_toNat, getElem_eq_getD_u32 certs _ (by omega),
              show (4 : Nat) / 4 = 1 from rfl]; omega
          have h4OrdCond := hc
          simp only [getElem_eq_getD_u32, show (4 : Nat) / 4 = 1 from rfl,
            show (4 : BitVec 64).toNat = 4 from rfl] at h4OrdCond
          have _ := (certs.getD 1 0#32).isLt
          have h4OrdLe : 4 + nOrdBv.toNat ≤ certs.length := by
            dsimp only [nOrdBv]
            rw [bv_setWidth64_toNat, getElem_eq_getD_u32 certs _ (by omega),
              show (4 : Nat) / 4 = 1 from rfl]; omega
          refine wp_call_of_spec _ _ (hCheckOrd
            (cert, nOrdBv, nvBv, work + 131072#64, work + 393216#64, ()) m0 _ X
            ⟨certs, ordWs, seenWs, array (t := i32) work out0 ⋆ array (t := i32) cnf cs ⋆
              array (t := i32) (work + 65536#64) offsWs ⋆
              array (t := i32) (work + 196608#64) suppWs ⋆
              array (t := i32) (work + 262144#64) permWs ⋆
              array (t := i32) (work + 327680#64) markWs ⋆ R,
              by unfold Vsb1WorkSlices at hm0w; framecalc using hm0w,
              h4OrdLe, by rw [hlens.2.2.1]; omega, by rw [hnvBvNat, hlens.2.2.2.2.2.2]; omega,
              hcert60, by rw [hlens.2.2.1]; decide, by rw [hlens.2.2.2.2.2.2]; decide, ?_⟩)
          intro rOrd ord1 seen1 m1 hord1L hseen1L hrOrd01 hm1 hordOk
          clear hm0w retInit0
          sym =>
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 out0 ord1 suppWs permWs markWs seen1 m1
                  ⟨hout0L16, hlens.2.1, hord1L.trans hlens.2.2.1, hlens.2.2.2.1, hlens.2.2.2.2.1,
                    hlens.2.2.2.2.2.1, hseen1L.trans hlens.2.2.2.2.2.2⟩
                  (Or.inl rfl) (by unfold Vsb1WorkSlices; framecalc using hm1)
                  ⟨nv0, F0, hdec0, Iff.rfl⟩
            · ftactic =>
                have hrOrd1 : rOrd = 1#64 := by
                  rcases hrOrd01 with rfl | rfl; exact absurd rfl hc; rfl
                have hordBnd : ∀ q < nOrdBv.toNat, (ord1.getD q 0#32).toNat < nv0 := by
                  rw [← hnvBvNat]; exact hordOk hrOrd1
                have h2nvEq : (nvBv * 2#64).toNat = 2 * nv0 := by
                  rw [BitVec.toNat_mul, hnvBvNat, show (2#64).toNat = 2 from rfl]; omega
                refine wp_call_of_spec _ _ (hReset
                  (work + 196608#64, work + 262144#64, nvBv, ()) m1 _ X
                  ⟨suppWs, permWs, array (t := i32) cert certs ⋆ array (t := i32) work out0 ⋆
                    array (t := i32) (work + 131072#64) ord1 ⋆
                    array (t := i32) (work + 393216#64) seen1 ⋆ array (t := i32) cnf cs ⋆
                    array (t := i32) (work + 65536#64) offsWs ⋆
                    array (t := i32) (work + 327680#64) markWs ⋆ R,
                    by framecalc using hm1, by rw [hnvBvNat]; exact hnv8192,
                    by rw [hnvBvNat, hlens.2.2.2.1]; omega,
                    by rw [hnvBvNat, hlens.2.2.2.2.1]; omega,
                    by rw [hlens.2.2.2.1]; decide, by rw [hlens.2.2.2.2.1]; decide, ?_⟩)
                intro supp1 perm1 m2 hsupp1L hperm1L hid1 hm2; clear hm1
                sym =>
                  fsteps; ftactic =>
                    refine wp_call_of_spec _ _ (hZero
                      (work + 327680#64, nvBv * 2#64, ()) m2 _ X
                      ⟨markWs, array (t := i32) (work + 196608#64) supp1 ⋆
                        array (t := i32) (work + 262144#64) perm1 ⋆ array (t := i32) cert certs ⋆
                        array (t := i32) work out0 ⋆ array (t := i32) (work + 131072#64) ord1 ⋆
                        array (t := i32) (work + 393216#64) seen1 ⋆ array (t := i32) cnf cs ⋆
                        array (t := i32) (work + 65536#64) offsWs ⋆ R,
                        by framecalc using hm2, by rw [h2nvEq, hlens.2.2.2.2.2.1]; omega,
                        by rw [hlens.2.2.2.2.2.1]; decide, ?_⟩)
                    intro mark1 m3 hmark1L hmark1Z hm3; clear hm2
                    rw [h2nvEq] at hmark1Z; rw [hnvBvNat] at hid1
                    sym =>
                      fsteps_nogrp; ftactic =>
                        have hctx : Vsb1GenCtx Γ cnf cert work nvBv nClsBv totWBv nOrdBv nGensBv
                            cs certs offsWs ord1 nv0 F0 R Q X :=
                          ⟨hCopy, hReset, hLoadGen, hCheckBij, hCheckCls, hCheckPref, hEmitSbp,
                           hcs16384, hnv8192, hcert32, htot4, htotCs, hnClsLe, hnvBvNat, hnClsBvNat,
                           htotWBvNat, hnOrdNat, hdec, hscan, hordBnd, hQ⟩
                        let ordList := (ord1.take nOrdBv.toNat).map BitVec.toNat
                        have hlInit : Vsb1SliceLens out0 offsWs ord1 supp1 perm1 mark1 seen1 :=
                          ⟨hout0L16, hlens.2.1, hord1L.trans hlens.2.2.1,
                            hsupp1L.trans hlens.2.2.2.1, hperm1L.trans hlens.2.2.2.2.1,
                            hmark1L.trans hlens.2.2.2.2.2.1, hseen1L.trans hlens.2.2.2.2.2.2⟩
                        have hinvInit :=
                          vsb1StreamInv_init ordList (scanClausesRel_varsBounded hcs4 hscan)
                        have hm3' : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                            Vsb1WorkSlices work out0 offsWs ord1 supp1 perm1 mark1 seen1 ⋆ R) m3 :=
                          by unfold Vsb1WorkSlices; framecalc using hm3
                        clear hordOk h2nvEq hout0L16 hord1L hseen1L hsupp1L hperm1L hmark1L hm3
                        refine wp_loop_inv (ts := [i64, i64])
                          (fun (_, g, ()) ml =>
                            ∃ (outL suppL permL markL seenL : List (BitVec 32))
                              (curMv : Nat) (Facc : List (List Nat)),
                              Vsb1SliceLens outL offsWs ord1 suppL permL markL seenL ∧
                              g.toNat ≤ nGensBv.toNat ∧ Cnf1Decoded outL curMv Facc ∧
                              Vsb1StreamInv nv0 ordList F0 curMv Facc ∧
                              (∀ v < nv0, suppL.getD v 0#32 = 0#32 ∧
                                (permL.getD v 0#32).toNat = 2 * v) ∧
                              (∀ x < 2 * nv0, markL.getD x 0#32 = 0#32) ∧
                              (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                                Vsb1WorkSlices work outL offsWs ord1
                                  suppL permL markL seenL ⋆ R) ml)
                          (fun (_, g, ()) _ => nGensBv.toNat - g.toNat)
                          (fun J hJ => ?_) (fun J (cpos, g, ()) ml hg ih => ?_)
                        · sym => fsteps_nogrp; tactic =>
                            exact ⟨out0, supp1, perm1, mark1, seen1, nv0, F0,
                              hlInit, Nat.zero_le _, hdec0, hinvInit, hid1, hmark1Z, hm3'⟩
                        · clear hlInit hinvInit hdec0 hid1 hmark1Z hm3'
                          rcases hg with ⟨outL, suppL, permL, markL, seenL, curMv, Facc,
                            hlL, hgLe, hdecL, hinvL, hidL, hmzL, hml⟩
                          have hrb :=
                            rollback_copy_wp (X := X) hCopy hlL hcs16384 hdec htotWBvNat hml hQ
                          dsimp only [Blocks.get]
                          by_cases hgLt : g.toNat < nGensBv.toNat
                          · sym =>
                              fsteps
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · tactic => exact hrb
                              · ftactic =>
                                  have hcposLe : ¬ cwords.toNat < cpos.toNat := ‹_›
                                  have hcposRem : ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 <
                                      (3 : BitVec 64).toNat := ‹_›
                                  have hcpos3 : cpos.toNat + 3 ≤ certs.length := by
                                    change ¬ (2 ^ 64 - cpos.toNat + cwords.toNat) % 2 ^ 64 < 3
                                      at hcposRem
                                    omega
                                  have hb2 : ¬ (cs[4 / 4]'(by omega)).toNat % 2 ^ 64 <
                                    certs[(cpos.toNat + 0) % 2 ^ 64 *
                                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                                  have hb3 : ¬ (cs[8 / 4]'(by omega)).toNat % 2 ^ 64 <
                                    certs[(cpos.toNat + 1) % 2 ^ 64 *
                                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                                  have hb5 : ¬ (64 : BitVec 64).toNat <
                                    certs[(cpos.toNat + 2) % 2 ^ 64 *
                                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                                  simp only [getElem_eq_getD_u32, bv32_toNat_mod64,
                                    show (4 : Nat) / 4 = 1 from rfl,
                                    show (8 : Nat) / 4 = 2 from rfl,
                                    (by omega : (cpos.toNat + 0) % 2 ^ 64 * (4 % 2 ^ 64) %
                                      2 ^ 64 / 4 = cpos.toNat),
                                    (by omega : (cpos.toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
                                      2 ^ 64 / 4 = cpos.toNat + 1),
                                    (by omega : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) %
                                      2 ^ 64 / 4 = cpos.toNat + 2),
                                    show (2 : BitVec 64).toNat = 2 from rfl,
                                    show (3 : BitVec 64).toNat = 3 from rfl,
                                    show (64 : BitVec 64).toNat = 64 from rfl] at hb2 hb3 hb5 hc
                                  have hidxC0Eq : ((cpos + 0#64) * 4#64).toNat / 4 = cpos.toNat :=
                                    by rw [idx32_add_bv cpos 0#64
                                        (by change cpos.toNat + 0 < 2 ^ 60; omega)]
                                       change cpos.toNat + 0 = cpos.toNat; omega
                                  have hidxC1Eq :
                                      ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 := by
                                    rw [idx32_add_bv cpos 1#64
                                      (by change cpos.toNat + 1 < 2 ^ 60; omega)]; rfl
                                  have hidxC2Eq :
                                      ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 := by
                                    rw [idx32_add_bv cpos 2#64
                                      (by change cpos.toNat + 2 < 2 ^ 60; omega)]; rfl
                                  let nSuppBv := BitVec.setWidth 64
                                    (certs[((cpos + 0#64) * 4#64).toNat / 4]'(by omega))
                                  let nTouchBv := BitVec.setWidth 64
                                    (certs[((cpos + 1#64) * 4#64).toNat / 4]'(by omega))
                                  let sbpLenBv := BitVec.setWidth 64
                                    (certs[((cpos + 2#64) * 4#64).toNat / 4]'(by omega))
                                  have hnS0 : nSuppBv.toNat = (certs.getD cpos.toNat 0#32).toNat :=
                                    by dsimp only [nSuppBv]; rw [bv_setWidth64_toNat,
                                        getElem_idx_eq_getD certs (by omega) (by omega) hidxC0Eq]
                                  have hnT0 :
                                      nTouchBv.toNat = (certs.getD (cpos.toNat + 1) 0#32).toNat :=
                                    by dsimp only [nTouchBv]; rw [bv_setWidth64_toNat,
                                        getElem_idx_eq_getD certs (by omega) (by omega) hidxC1Eq]
                                  have hsL0 :
                                      sbpLenBv.toNat = (certs.getD (cpos.toNat + 2) 0#32).toNat :=
                                    by dsimp only [sbpLenBv]; rw [bv_setWidth64_toNat,
                                        getElem_idx_eq_getD certs (by omega) (by omega) hidxC2Eq]
                                  let sposBv := cpos + 3#64
                                  let tposBv := sposBv + nSuppBv * 2#64
                                  let iposBv := tposBv + nTouchBv * 2#64
                                  let needBv := 3#64 + nSuppBv * 2#64 + nTouchBv * 2#64 + sbpLenBv
                                  have hsposNat : sposBv.toNat = cpos.toNat + 3 :=
                                    bv64_add_toNat cpos 3#64
                                      (by show cpos.toNat + 3 < 2 ^ 64; omega)
                                  have htposNat :
                                      tposBv.toNat = cpos.toNat + 3 + 2 * nSuppBv.toNat := by
                                    have hmS := bv64_mul2_toNat nSuppBv (by omega)
                                    dsimp only [tposBv]
                                    rw [bv64_add_toNat sposBv _ (by omega), hsposNat, hmS]
                                  have hiposNat : iposBv.toNat =
                                      cpos.toNat + 3 + 2 * nSuppBv.toNat + 2 * nTouchBv.toNat := by
                                    have hmT := bv64_mul2_toNat nTouchBv (by omega)
                                    dsimp only [iposBv]
                                    rw [bv64_add_toNat tposBv _ (by omega), htposNat, hmT]
                                  have hneedFit : cpos.toNat + 3 + 2 * nSuppBv.toNat +
                                      2 * nTouchBv.toNat + sbpLenBv.toNat ≤ certs.length := by
                                    omega
                                  exact vsb1_gen_calls_wp (needBv := needBv) hctx hlL hgLt hdecL
                                    hinvL hidL hmzL hml hsposNat htposNat hiposNat hneedFit
                                    (fun ys m' hmeas hinv => ih ys m' hmeas hinv)
                          · sym =>
                              fsteps_nogrp
                              · tactic => exact hrb
                              · tactic =>
                                  exact hQ 1#64 outL ord1 suppL permL markL seenL ml hlL
                                    (Or.inr rfl) hml
                                    ⟨curMv, Facc, hdecL, vsb1StreamInv_equisat hinvL⟩

/-! ## 3. `vsb1_symbreak_bytes` WP Proof & `ModuleOk vsb1HostEnv vsb1HostMod` -/

public theorem vsb1_symbreak_bytes_wp (Γ : Env)
    (hScan : Γ.Has "vsb1_scan_clauses" vsb1ScanClausesSpec)
    (hCopy : Γ.Has "vsb1_copy_u32" vsb1CopySpec)
    (hWasm : Γ.Has "vibesat_wasm_symbreak" vsb1WasmExternSpec)
    (hVer : Γ.Has "vsb1_verify_and_emit" vsb1VerifyAndEmitSpec) :
    ∀ xs m Q X, vsb1SymbreakBytesSpec xs m Q X →
      Func.wp Γ vsb1_symbreak_bytes_body xs m Q X := by
  rintro xs mem Q X ⟨bs1, bs2, R, hm, hlen1, _, hfit1, _, hfitW, hQ⟩
  refine wasm_cnf_bytes_driver_wp
    (TailAt := fun (ic, crt, cw, ow, ()) e₂ =>
      e₂ = .call (as := [i64, i64, i64, i64]) (bs := [i64]) "vsb1_verify_and_emit"
        (Arg.var ic, Arg.var crt, Arg.var cw, Arg.var ow, ()) fun _ => .ret (Arg.imm 1, ()))
    (fun hxs => by
      subst hxs; unfold vsb1_symbreak_bytes_body wasm_cnf_bytes_driver_body
      prove_wasm_cnf_driver_rel; rfl)
    hScan hCopy hWasm hm hlen1 hfit1 hfitW
    (fun m' hm' => hQ 0#64 m' (Or.inl rfl) (fun _ => hm') (fun h => absurd h (by decide)))
    (fun mF inWs out1 inNv inCls hn1M hinBytes hout1L hinDec hout1Dec hmTail =>
      hQ 1#64 mF (Or.inr rfl) (fun h => absurd h (by decide))
        (fun _ => ⟨hn1M, inWs, out1, inNv, inNv, inCls, inCls,
          hinBytes, hout1L, hinDec, hout1Dec, Iff.rfl, hmTail⟩))
    (fun htail ctx => by
      subst htail
      refine wp_call_of_spec _ _ (hVer _ _ _ X
        ⟨ctx.inWs, ctx.certWs, ctx.out1, ctx.offs1, ctx.s2, ctx.s3, ctx.s4, ctx.s5, ctx.s6,
          ctx.inNv, ctx.inCls, ctx.R_tail, ctx.hm4, ctx.hlens2, ctx.hcwords, ctx.hcert32,
          ctx.hinWsLe, ctx.hnv8192, ctx.hinDec, ctx.hscanRel, ?_⟩)
      intro _ outF ordF suppF permF markF seenF m5 hlensF _ hm5 ⟨outNv, outCls, houtDecF, heqF⟩
      exact hQ 1#64 m5 (Or.inr rfl) (fun h => absurd h (by decide))
        (fun _ => ⟨ctx.hn1M, ctx.inWs, outF, ctx.inNv, outNv, ctx.inCls, outCls,
          ctx.hinBytes, hlensF.1, ctx.hinDec, houtDecF, heqF, ctx.finishOut hlensF hm5⟩))

@[expose] public def vsb1HostEnv : Env
  | "vibesat_wasm_symbreak",
      [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32], [.bits 32, .bits 64, .bits 32] =>
      vsb1WasmExternSpec
  | "vsb1_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1CopySpec
  | "vsb1_zero_u32", [.bits 64, .bits 64], [.bits 64] => vsb1ZeroSpec
  | "vsb1_reset_perm", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1ResetPermSpec
  | "vsb1_scan_clauses", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vsb1ScanClausesSpec
  | "vsb1_check_ord", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckOrdSpec
  | "vsb1_load_gen_perm",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1LoadGenPermSpec
  | "vsb1_check_bijective",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckBijectiveSpec
  | "vsb1_check_untouched", [.bits 64, .bits 64, .bits 64], [.bits 64] => vsb1CheckUntouchedSpec
  | "vsb1_check_subsumed", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckSubsumedSpec
  | "vsb1_check_gen_clauses",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckGenClausesSpec
  | "vsb1_check_ord_prefix",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1CheckOrdPrefixSpec
  | "vsb1_emit_sbp", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1EmitSbpSpec
  | "vsb1_verify_and_emit", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1VerifyAndEmitSpec
  | "vsb1_symbreak_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vsb1SymbreakBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem vsb1HostMod_acyclic : vsb1HostMod.checkAcyclic = true := by t_kernel_rfl

public theorem vsb1HostMod_ok : ModuleOk vsb1HostEnv vsb1HostMod := by
  have idHas : ∀ {f : Sym} {as bs : List Ty}, Env.Has vsb1HostEnv f (vsb1HostEnv f as bs) :=
    fun _ _ _ _ h => h
  refine Module.moduleOk_of_checkAcyclic vsb1HostMod_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [vsb1HostMod, vsb1_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact vsb1_copy_u32_wf
    · exact vsb1_zero_u32_wf
    · exact vsb1_reset_perm_wf
    · exact vsb1_scan_clauses_wf
    · exact vsb1_check_ord_wf
    · exact vsb1_load_gen_perm_wf
    · exact vsb1_check_bijective_wf
    · exact vsb1_check_untouched_wf
    · exact vsb1_check_subsumed_wf
    · exact vsb1_check_gen_clauses_wf
    · exact vsb1_check_ord_prefix_wf
    · exact vsb1_emit_sbp_wf
    · exact vsb1_verify_and_emit_wf
    · exact vsb1_symbreak_bytes_wf
  · simp only [vsb1HostMod, vsb1_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact vsb1_copy_u32_wp vsb1HostEnv
    · exact vsb1_zero_u32_wp vsb1HostEnv
    · exact vsb1_reset_perm_wp vsb1HostEnv
    · exact vsb1_scan_clauses_wp vsb1HostEnv
    · exact vsb1_check_ord_wp vsb1HostEnv idHas
    · exact vsb1_load_gen_perm_wp vsb1HostEnv
    · exact vsb1_check_bijective_wp vsb1HostEnv idHas
    · exact vsb1_check_untouched_wp vsb1HostEnv
    · exact vsb1_check_subsumed_wp vsb1HostEnv
    · exact vsb1_check_gen_clauses_wp vsb1HostEnv idHas idHas
    · exact vsb1_check_ord_prefix_wp vsb1HostEnv
    · exact vsb1_emit_sbp_wp vsb1HostEnv
    · exact vsb1_verify_and_emit_wp vsb1HostEnv idHas idHas idHas idHas idHas idHas idHas idHas
        idHas
    · exact vsb1_symbreak_bytes_wp vsb1HostEnv idHas idHas idHas idHas

end LeanQbe.T.Examples.Vibesat.Sym
