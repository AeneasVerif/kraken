/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CertModeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Crp
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared `LIA1` (`Cutsat`) Sub-Checker & Core Entry WP Proofs (`Cpc.CheckCore.Proofs.Sub.Cutsat`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for the final 4 C0 functions of `Cpc.CheckCore.Src.SubAcCrpLia`:
1. `cpc_match_lia_cutsat_atom_wp` (`cpcMatchLiaCutsatAtomSpec`)
2. `cpc_check_sub_lia_cutsat_wp` (`cpcCheckSubLiaCutsatSpec`)
3. `cpc_check_phase1_core_bytes_wp` (`cpcCheckPhase1CoreBytesSpec`)
4. `cpc_check_sundance_core_bytes_wp` (`cpcCheckSundanceCoreBytesSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `Cutsat` Word-Stream, Accumulator, & Memory Helpers -/

private theorem wp_jnz_err_cs {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {eF : Expr Val Cont [i64]} (herr : Q (0#64, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) :
    wp Γ Q X (.jnz cond (.ret (Arg.imm 0, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

local macro "guard_cs0" herr:term "," h:ident : tactic =>
  `(tactic| (c0_hstraight; refine wp_jnz_err_cs $herr fun $h => ?_))

private theorem bytesOf_i64_eq_bytes64_cs :
    ∀ ws : List (BitVec 64), bytesOf (t := i64) ws = bytes64 ws
  | [] => rfl
  | w :: ws => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws =
      Int.toBytes 8 w.toInt ++ bytes64 ws
    rw [bytesOf_i64_eq_bytes64_cs ws]

private theorem cpcWorkAt_eq_cs (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

private theorem bytes_split_two_ordered_cs (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)
  have hp2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      a + BitVec.ofNat 64 o2 := by rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem lia_mem_pack {in0Ptr certPtr workPtr lpPtr lcPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {ws : CpcWork}
    {auxOff lpOff lpLen lcOff lcLen swLen remScr : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hlpPtr : lpPtr = certPtr + BitVec.ofNat 64 (auxOff + lpOff))
    (hlcPtr : lcPtr = certPtr + BitVec.ofNat 64 (auxOff + lcOff))
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr)
    (hm1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m1) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ Rlia : Mem 64 → Prop,
      pb.length = lpLen ∧ cb.length = lcLen ∧
      (bytes lpPtr pb ⋆ bytes lcPtr cb ⋆ region scrBase swLen ⋆ Rlia) m1 ∧
      ∀ mF : Mem 64,
        (bytes lpPtr pb ⋆ bytes lcPtr cb ⋆ region scrBase swLen ⋆ Rlia) mF →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF := by
  dsimp only
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hcert2Ex : ∃ Fc0 : Mem 64 → Prop,
      bytes certPtr cert =
        (bytes lpPtr ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
         bytes lcPtr ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) := by
    rcases hdisj with h12 | h21
    · rcases bytes_split_two_ordered_cs certPtr cert (auxOff + lpOff) lpLen
        (auxOff + lcOff) lcLen (by omega) hlcEnd (by omega) with ⟨Fc0, h⟩
      rw [← hlpPtr, ← hlcPtr] at h; exact ⟨Fc0, h⟩
    · rcases bytes_split_two_ordered_cs certPtr cert (auxOff + lcOff) lcLen
        (auxOff + lpOff) lpLen (by omega) hlpEnd (by omega) with ⟨Fc0, h⟩
      rw [← hlpPtr, ← hlcPtr] at h
      refine ⟨Fc0, ?_⟩; rw [h]; funext mx; apply propext
      exact ⟨fun hx => by framecalc using hx, fun hx => by framecalc using hx⟩
  rcases hcert2Ex with ⟨Fc0, hcert2⟩
  let Rws := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hspSw := region_split_eq (a := scrBase) (n1 := swLen) (n2 := remScr - swLen)
    (n := remScr) (by omega) (by dsimp [scrBase] at *; omega)
  have hpbL : ((cert.drop (auxOff + lpOff)).take lpLen).length = lpLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hcbL : ((cert.drop (auxOff + lcOff)).take lcLen).length = lcLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  refine ⟨Fc0 ⋆ region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
      bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F,
    hpbL, hcbL, ?_, fun mF hmF => ?_⟩
  · have h1 := hm1; rw [cpcWorkAt_eq_cs, hspSw, hcert2] at h1
    dsimp only [Rws, scrBase]; framecalc using h1
  · let pTail := scrBase + BitVec.ofNat 64 swLen
    have h1 : (bytes workPtr ws.state.toBytes ⋆
        ((region scrBase swLen ⋆ region pTail (remScr - swLen)) ⋆
         (bytes lpPtr ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          bytes lcPtr ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
         Rws ⋆ bytes in0Ptr in0 ⋆ F)) mF := by dsimp only [pTail]; framecalc using hmF
    dsimp only [pTail] at h1; rw [← hspSw, ← hcert2] at h1
    rw [cpcWorkAt_eq_cs]; exact sep_cast h1 (by dsimp only [scrBase, Rws]; ac_rfl)

private theorem parseTermsW_len (ws : List (BitVec 64)) :
    ∀ (off n : Nat), (Cutsat.parseTermsW ws off n).length = n
  | _, 0 => rfl
  | off, n + 1 => by simp [Cutsat.parseTermsW, parseTermsW_len ws (off + 2) n]

private theorem parseTermsW_getElem (ws : List (BitVec 64)) :
    ∀ (off n j : Nat) (hj : j < n),
      (Cutsat.parseTermsW ws off n)[j]'(by rw [parseTermsW_len]; exact hj) =
        ((ws.getD (off + 2 * j) 0#64).toNat, (ws.getD (off + 2 * j + 1) 0#64).toInt)
  | _, 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | off, n + 1, 0, _ => by simp [Cutsat.parseTermsW]
  | off, n + 1, j + 1, hj => by
    simp only [Cutsat.parseTermsW, List.getElem_cons_succ,
      parseTermsW_getElem ws (off + 2) n j (Nat.lt_of_succ_lt_succ hj)]
    rw [show off + 2 + 2 * j = off + 2 * (j + 1) by omega]

private theorem parseTermsW_subslice (ws : List (BitVec 64)) (posW nt : Nat) :
    ∀ (k rem : Nat), k + rem = nt → posW + 3 + 2 * nt ≤ ws.length →
      Cutsat.parseTermsW ((ws.drop posW).take (3 + 2 * nt)) (3 + 2 * k) rem =
        Cutsat.parseTermsW ws (posW + 3 + 2 * k) rem
  | _, 0, _, _ => rfl
  | k, rem + 1, hsum, hbnd => by
    let sub := (ws.drop posW).take (3 + 2 * nt)
    have h0 : sub.getD (3 + 2 * k) 0#64 = ws.getD (posW + 3 + 2 * k) 0#64 := by
      dsimp [sub]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show posW + (3 + 2 * k) = posW + 3 + 2 * k by omega]
    have h1 : sub.getD (3 + 2 * k + 1) 0#64 = ws.getD (posW + 3 + 2 * k + 1) 0#64 := by
      dsimp [sub]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show posW + (3 + 2 * k + 1) = posW + 3 + 2 * k + 1 by omega]
    unfold Cutsat.parseTermsW; dsimp only
    rw [h0, h1, show 3 + 2 * k + 2 = 3 + 2 * (k + 1) by omega,
      show posW + 3 + 2 * k + 2 = posW + 3 + 2 * (k + 1) by omega,
      parseTermsW_subslice ws posW nt (k + 1) rem (by omega) hbnd]

private theorem parseHypsW_one_inv {hypWs : List (BitVec 64)} {nVars : Nat} {h : Cutsat.LiaHyp}
    (hp : Cutsat.parseHypsW hypWs nVars 0 1 = some ([h], hypWs.length)) :
    let hw0 := hypWs.getD 0 0#64
    let nt := hw0.toNat / 256
    hypWs.length = 3 + 2 * nt ∧
    h = ⟨hw0.toNat % 256, (hypWs.getD 2 0#64).toNat, (hypWs.getD 1 0#64).toInt,
         Cutsat.parseTermsW hypWs 3 nt⟩ ∧
    (∀ p ∈ h.terms, p.1 < nVars) := by
  dsimp only; unfold Cutsat.parseHypsW at hp
  split at hp
  · dsimp only at hp
    split at hp
    · (try dsimp only at hp)
      split at hp
      · rename_i hall
        simp only [Cutsat.parseHypsW, Nat.zero_add, Option.some.injEq, Prod.mk.injEq,
          List.cons.injEq, and_true] at hp
        rcases hp with ⟨rfl, hlen⟩
        refine ⟨hlen.symm, rfl, fun p hpMem => ?_⟩
        exact of_decide_eq_true (List.all_eq_true.mp hall p hpMem)
      · cases hp
    · cases hp
  · cases hp

private theorem parseHypsW_len (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (off n : Nat) (hs : List Cutsat.LiaHyp) (endOff : Nat),
      Cutsat.parseHypsW ws nVars off n = some (hs, endOff) → hs.length = n
  | _, 0, hs, _, hp => by
    simp only [Cutsat.parseHypsW, Option.some.injEq, Prod.mk.injEq] at hp
    rw [← hp.1]; rfl
  | off, n + 1, hs, endOff, hp => by
    unfold Cutsat.parseHypsW at hp
    split at hp
    · dsimp only at hp
      split at hp
      · (try dsimp only at hp)
        split at hp
        · cases hrec : Cutsat.parseHypsW ws nVars
            (off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) n with
          | none => rw [hrec] at hp; cases hp
          | some pr =>
            rcases pr with ⟨rest, eo⟩
            rw [hrec] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rw [← hp.1, List.length_cons, parseHypsW_len ws nVars _ n rest eo hrec]
        · cases hp
      · cases hp
    · cases hp

private theorem parseHypsW_step {ws : List (BitVec 64)} {nVars posW rem endOff : Nat}
    {remHyps : List Cutsat.LiaHyp}
    (hp : Cutsat.parseHypsW ws nVars posW (rem + 1) = some (remHyps, endOff)) :
    posW + 3 ≤ ws.length ∧
    let hw0 := ws.getD posW 0#64
    let nt := hw0.toNat / 256
    posW + 3 + 2 * nt ≤ ws.length ∧
    ∃ (h : Cutsat.LiaHyp) (tailHyps : List Cutsat.LiaHyp),
      remHyps = h :: tailHyps ∧
      Cutsat.parseHypsW ((ws.drop posW).take (3 + 2 * nt)) nVars 0 1 = some ([h], 3 + 2 * nt) ∧
      Cutsat.parseHypsW ws nVars (posW + 3 + 2 * nt) rem = some (tailHyps, endOff) := by
  unfold Cutsat.parseHypsW at hp
  split at hp
  · rename_i h3
    dsimp only at hp ⊢
    refine ⟨h3, ?_⟩
    split at hp
    · rename_i hcnd
      (try dsimp only at hp)
      refine ⟨hcnd.2.2, ?_⟩
      split at hp
      · rename_i hall
        cases hrec : Cutsat.parseHypsW ws nVars
            (posW + 3 + 2 * ((ws.getD posW 0#64).toNat / 256)) rem with
        | none => rw [hrec] at hp; cases hp
        | some pr =>
          rcases pr with ⟨tailHyps, eo⟩
          rw [hrec] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨hremEq, heoEq⟩
          subst hremEq heoEq
          let nt := (ws.getD posW 0#64).toNat / 256
          let sub := (ws.drop posW).take (3 + 2 * nt)
          have hsubL : sub.length = 3 + 2 * nt := by simp [sub]; omega
          have hgd : ∀ i < 3, sub.getD i 0#64 = ws.getD (posW + i) 0#64 := fun i hi => by
            dsimp [sub]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          have hgd0 : sub.getD 0 0#64 = ws.getD posW 0#64 := by simpa using hgd 0 (by decide)
          have hgd1 : sub.getD 1 0#64 = ws.getD (posW + 1) 0#64 := hgd 1 (by decide)
          have hgd2 : sub.getD 2 0#64 = ws.getD (posW + 2) 0#64 := hgd 2 (by decide)
          have htermsEq : Cutsat.parseTermsW sub 3 nt = Cutsat.parseTermsW ws (posW + 3) nt := by
            simpa using parseTermsW_subslice ws posW nt 0 nt (Nat.zero_add nt) hcnd.2.2
          refine ⟨_, tailHyps, rfl, ?_, rfl⟩
          unfold Cutsat.parseHypsW
          have h0_3 : 0 + 3 ≤ sub.length := by omega
          rw [ite_eq_left h0_3]; (try dsimp only)
          rw [hgd0, hgd1, hgd2]
          have hcndSub : (ws.getD posW 0#64).toNat % 256 ≤ 2 ∧
              ((ws.getD posW 0#64).toNat % 256 = 2 → 0 < (ws.getD (posW + 2) 0#64).toNat) ∧
              0 + 3 + 2 * nt ≤ sub.length := ⟨hcnd.1, hcnd.2.1, by omega⟩
          rw [ite_eq_left hcndSub]; (try dsimp only)
          rw [htermsEq, ite_eq_left hall]
          simp only [Cutsat.parseHypsW, Nat.zero_add, nt]
      · cases hp
    · cases hp
  · cases hp

private theorem evalTermsList_append_single (ctx : Int.Internal.Linear.Context) (c : Int)
    (ts : List (Nat × Int)) (v : Nat) (k : Int) :
    Cutsat.evalTermsList ctx c (ts ++ [(v, k)]) =
      Cutsat.evalTermsList ctx c ts + k * ctx.get v := by
  induction ts with
  | nil => simp [Cutsat.evalTermsList]; omega
  | cons p rest ih =>
    rcases p with ⟨v0, k0⟩
    simp only [List.cons_append, Cutsat.evalTermsList, ih]; omega

/-! ## 2. Pure Accumulator Lemmas & `cpc_match_lia_cutsat_atom_wp` -/

private theorem gd_eq_cs {α : Type} (l : List α) (i : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem gd_ne_cs {α : Type} (l : List α) (i j : Nat) (x d : α) (hne : i ≠ j) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem map_set_cs {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [ih]

private theorem gd_map_cs {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

private theorem list_sum_map_range_zero :
    ∀ (n : Nat) (g : Nat → Int), (∀ k < n, g k = 0) → ((List.range n).map g).sum = 0
  | 0, _, _ => rfl
  | n + 1, g, h => by
    rw [List.range_succ, List.map_append, List.sum_append,
      list_sum_map_range_zero n g (fun k hk => h k (by omega)),
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h n (by omega)]
    rfl

private theorem list_map_range_congr (n : Nat) {f g : Nat → Int} (h : ∀ k < n, f k = g k) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

private theorem list_sum_map_range_add_at (g : Nat → Int) :
    ∀ (n k0 : Nat) (δ : Int), k0 < n →
      ((List.range n).map fun k => if k = k0 then g k + δ else g k).sum =
        ((List.range n).map g).sum + δ
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k0, δ, hk => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hkn : k0 = n
    · subst hkn
      rw [list_map_range_congr k0 (g := g) (fun k hk' => by simp [show k ≠ k0 by omega])]
      simp only [↓reduceIte, Int.add_assoc]
    · rw [list_sum_map_range_add_at g n k0 δ (by omega)]
      simp only [Ne.symm hkn, ↓reduceIte]; omega

private theorem laei_zero_cs (varVal : Nat → Int) {acc : List Int}
    (h0 : 0 < acc.length) (hz : ∀ i < acc.length, acc.getD i 0 = 0) :
    linAccEvalInt varVal acc = 0 := by
  unfold linAccEvalInt
  rw [hz 0 h0, list_sum_map_range_zero _ _ fun k hk => by
    rw [hz (k + 1) (by omega), Int.zero_mul]]
  rfl

private theorem laei_add0_cs (varVal : Nat → Int) {acc : List Int} {d : Int}
    (h0 : 0 < acc.length) :
    linAccEvalInt varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalInt varVal acc + d := by
  unfold linAccEvalInt
  rw [List.length_set, gd_eq_cs _ 0 _ 0 h0,
    list_map_range_congr _ (fun k _ => by rw [gd_ne_cs _ 0 (k + 1) _ 0 (by omega)])]
  omega

private theorem laei_addV_cs (varVal : Nat → Int) {acc : List Int} {v : Nat} {d : Int}
    (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalInt varVal (acc.set v (acc.getD v 0 + d)) =
      linAccEvalInt varVal acc + d * varVal v := by
  unfold linAccEvalInt
  rw [List.length_set, gd_ne_cs _ v 0 _ 0 (by omega)]
  let g : Nat → Int := fun k => acc.getD (k + 1) 0 * varVal (k + 1)
  rw [list_map_range_congr (acc.length - 1)
      (g := fun k => if k = v - 1 then g k + d * varVal v else g k)
      (fun k _ => by
        by_cases hkv : k = v - 1 <;> simp only [hkv, ↓reduceIte] <;> dsimp only [g]
        · rw [show v - 1 + 1 = v by omega, gd_eq_cs _ v _ 0 hvLt, Int.add_mul]
        · rw [gd_ne_cs _ v (k + 1) _ 0 (by omega)]),
    list_sum_map_range_add_at g (acc.length - 1) (v - 1) (d * varVal v) (by omega)]
  dsimp only [g]; omega

private theorem bv64_sub_toInt_cs {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 62) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_mul8_cs {v : BitVec 64} (hv : 8 * v.toNat < 2 ^ 64) :
    v * (8 : Val i64) = BitVec.ofNat 64 (8 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (v * 8#64).toNat = (BitVec.ofNat 64 (8 * v.toNat)).toNat
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]; omega

private theorem wp_load_acc64_cs {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m := by
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hk
  exact FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i64) (by decide) hi hm) hk

private abbrev CsAccMem (p0 pC pW pS : BitVec 64) (in0 cert : List UInt8)
    (st : CpcState) (nv1 scrLen : Nat) (accWs : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
    array (t := i64) pS accWs ⋆
    region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆ F

private theorem cs_mem_of_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hscr : 8 * nv1 + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nv1 ∧
      CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m := by
  have hreg : (region pS scrLen ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m := by framecalc using hm
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := nv1) (by omega) (by omega) hreg
  exact ⟨accWs, hlen, by unfold CsAccMem; framecalc using hm1⟩

private theorem cs_mem_to_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {accWs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} (hscr : 8 * nv1 + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (haL : accWs.length = nv1)
    (hm : CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m := by
  unfold CsAccMem at hm
  have hmA : (array64 pS accWs ⋆
      (region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F))) m := by
    rw [array64_eq_array]; framecalc using hm
  have hreg : (region pS (8 * nv1) ⋆
      (region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F))) m :=
    sep_mono (P := array64 pS accWs) (P' := region pS (8 * nv1))
      (fun _ h => array64_to_region_len haL (by omega) h) hmA
  have h2 : ((region pS (8 * nv1) ⋆
      region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1)) ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m := by framecalc using hreg
  rw [region_merge_of_sum (n := scrLen) rfl (by omega) (by omega)] at h2
  framecalc using h2

private theorem cs_mem_focus_arr {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nv1 scrLen : Nat} {accWs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} :
    CsAccMem p0 pC pW pS in0 cert st nv1 scrLen accWs F m ↔
      (array (t := i64) pS accWs ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
          region (pS + BitVec.ofNat 64 (8 * nv1)) (scrLen - 8 * nv1) ⋆ F)) m := by
  unfold CsAccMem
  exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem validateNodeTableMode?_at_cs (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) (syR : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms syR rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
      ∀ k (hk : k < rs.length), ∃ pref info,
        pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
        out[acc.size + k]? = some info ∧
        validateNodeRecMode? mode pool lits sorts syms syR pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    cases mode <;> simp [validateNodeTableMode?, validateNodeTable?] at h
    all_goals (subst h; exact ⟨⟨Nat.le_refl _, fun _ hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
  | r :: rs, acc, out, h => by
    have hcons : (match validateNodeRecMode? mode pool lits sorts syms syR acc r with
        | none => none
        | some info =>
          validateNodeTableMode? mode pool lits sorts syms syR rs (acc.push info)) =
        some out := by
      cases mode
      · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?] at h ⊢; exact h
      · exact h
    cases hr : validateNodeRecMode? mode pool lits sorts syms syR acc r with
    | none => simp [hr] at hcons
    | some info =>
      simp only [hr] at hcons
      rcases validateNodeTableMode?_at_cs mode pool lits sorts syms syR rs (acc.push info) out
        hcons with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
            Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

private theorem cmp_rhs_int_of_rawDagCtx {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har : nr.ar = .inline2)
    (ha0Int : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int)
    {op : NodeOp} (ho : nr.op = op.toUInt16)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨ op = .eq) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int := by
  have hneT : op ≠ .dtTester := by rintro rfl; simp at hcmp
  have hneU : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rw [ho]; intro h; apply hneT; have h1 := congrArg NodeOp.ofUInt16? h
    rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1; exact Option.some.inj h1
  rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har with
    ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · exact absurd hbad hneU
  have hinv := rawDagCtx_inv hctx
  have haSz : aNd.size = (⟨p, c⟩ : DagView).nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodeP := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvt := hctx.2.2.2.1
  have htables : ∃ pSorts pSyms pNodes,
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
        some pNodes ∧
      validateNodeTableMode? wfMode c.poolX c.litsX aSr aSy (p.syms ++ c.symsX) c.nodesX.toList
        pNodes = some aNd := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with ⟨_, pSorts, pSyms, pNodes, hvp, _, _,
        hnC, _, _, _, _, _, _, _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP, _, _⟩
      exact ⟨pSorts, pSyms, pNodes, by simpa only [validateNodeTableMode?] using hnP,
        by simpa only [validateNodeTableMode?] using hnC⟩
    | fullDtQuant =>
      simp only [validateDagTablesMode?] at hvt
      cases hcWfB : c.wellFramedB
      · simp [hcWfB] at hvt
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        cases hvp : validateProbTablesMode? .fullDtQuant p with
        | none => simp [hvp] at hvt
        | some pt =>
          rcases pt with ⟨pSorts, pSyms, pNodes⟩; simp only [hvp] at hvt
          cases hsC : resolveSortTableMode? .fullDtQuant c.sortsX.toList pSorts with
          | none => simp [hsC] at hvt
          | some aS =>
            simp only [hsC] at hvt
            cases hsyC : resolveSymTableMode? .fullDtQuant c.poolX aS c.symsX.toList pSyms with
            | none => simp [hsyC] at hvt
            | some aSy' =>
              simp only [hsyC] at hvt
              cases hnC : validateNodeTableMode? .fullDtQuant c.poolX c.litsX aS aSy'
                  (p.syms ++ c.symsX) c.nodesX.toList pNodes with
              | none => simp [hnC] at hvt
              | some aN =>
                simp only [hnC] at hvt
                rcases Prod.mk.inj (Option.some.inj hvt) with ⟨rfl, hp2⟩
                rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                simp only [validateProbTablesMode?] at hvp
                cases hpWfB : p.wellFramedB
                · simp [hpWfB] at hvp
                · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Bind.bind, Option.bind] at hvp
                  cases hsP : resolveSortTableMode? .fullDtQuant p.sorts.toList #[] with
                  | none => simp [hsP] at hvp
                  | some pS =>
                    simp only [hsP] at hvp
                    cases hsyP : resolveSymTableMode? .fullDtQuant p.pool pS p.syms.toList #[] with
                    | none => simp [hsyP] at hvp
                    | some pSy =>
                      simp only [hsyP] at hvp
                      cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt
                      · simp [hdtB] at hvp
                      · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp
                        cases hnP : validateNodeTableMode? .fullDtQuant p.pool p.lits pS pSy p.syms
                            p.nodes.toList #[] with
                        | none => simp [hnP] at hvp
                        | some pN =>
                          simp only [hnP] at hvp
                          cases habB : (allBoolNodeIdsB pN p.asserts.toList &&
                              allBoolNodeIdsB pN p.lemmas.toList)
                          · simp [habB] at hvp
                          · simp only [habB, ↓reduceIte] at hvp
                            rcases Prod.mk.inj (Option.some.inj hvp) with ⟨rfl, hp3⟩
                            rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
                            exact ⟨pS, pSy, pN, hnP, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP, hnC⟩
  rcases validateNodeTableMode?_at_cs wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP with ⟨_, hpNodesSz0, hpItems⟩
  rcases validateNodeTableMode?_at_cs wfMode c.poolX c.litsX aSr aSy (p.syms ++ c.symsX)
    c.nodesX.toList pNodes aNd hnC with ⟨hpfxPN, _, hcItems⟩
  have hpNodesSz : pNodes.size = p.nodes.size := by simpa using hpNodesSz0
  have hloc : ∃ (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
      (syR : Array SymRec) (pref : Array ValidNodeInfo) (info : ValidNodeInfo),
      pref.size = nid ∧
      (∀ cid (hc : cid < pref.size), pref[cid].sort = (⟨p, c⟩ : DagView).nodeSortExt cid) ∧
      validateNodeRecMode? wfMode ((⟨p, c⟩ : DagView).poolForNode nid)
        ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms syR pref nr = some info := by
    by_cases hlt : nid < p.nodes.size
    · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hpfxP, _, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hvn
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      have hpfxAll := arrayPrefix_trans hpfxP hpfxPN
      refine ⟨pSorts, pSyms, p.syms, pref, info, hpsz, fun cid hc => ?_,
        by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
      rw [← arrayPrefix_getElem hpfxAll (by omega), (hnodeP cid (by omega)).2.1]
    · have hltX : nid - p.nodes.size < c.nodesX.size := by
        dsimp only [DagView.nNodes] at hnid; omega
      rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, hpsz, hpfxAll, _, hvn⟩
      rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz
      rw [Array.getElem_toList] at hvn
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      refine ⟨aSr, aSy, p.syms ++ c.symsX, pref, info, hpsz, fun cid hc => ?_,
        by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
      rw [← arrayPrefix_getElem hpfxAll (by omega), (hnodeP cid (by omega)).2.1]
  rcases hloc with ⟨sorts, syms, _syR, pref, info, hpsz, hpS, hvnM⟩
  have hv : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid)
      ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms pref nr = some info := by
    cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har]
          at hvnM
        have hneB : (op == .dtTester) = false := by cases op <;> first | exact (hneT rfl).elim | rfl
        simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
      · simp [hS] at hvnM
  have h0P : nr.a0.toNat < pref.size := by omega
  have h1P : nr.a1.toNat < pref.size := by omega
  unfold validateNodeRec? at hv
  by_cases hS : nr.sortId.toNat < sorts.size
  · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har] at hv
    have hs1Eq : (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
      rcases hcmp with rfl | rfl | rfl | rfl | rfl <;> (
        dsimp only [isNonOpNodeTag] at hv
        simp only [Bool.false_or] at hv
        split at hv
        · contradiction
        · split at hv
          · rename_i hchk
            unfold checkOpTypingB at hchk
            simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort,
              Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
            rw [hpS nr.a0.toNat h0P, hpS nr.a1.toNat h1P] at hchk
            first | exact hchk.1.2.trans hchk.1.1.symm | exact hchk.1
          · contradiction)
    exact hs1Eq.trans ha0Int
  · simp [hS] at hv

private theorem cutsat_holds_of_acc_zero {d : DagView} {vmapTids : List UInt32}
    {h : Cutsat.LiaHyp} {atomTid curTid : Nat} {effNeg neg : Bool}
    {nr : NodeRec} {nVars rel tight : Nat} {aTid bTid : UInt32} {accF : List (BitVec 64)}
    (hvmapLen : vmapTids.length = nVars)
    (haFL : accF.length = nVars + 1) (hzF : ∀ i < nVars + 1, accF.getD i 0#64 = 0#64)
    (hvars : ∀ p ∈ h.terms, p.1 < nVars)
    (hunw : (curTid = atomTid ∧ effNeg = neg) ∨
      (∃ inner, subUnwrapNot? d atomTid = some inner ∧ inner ≠ noneId ∧
        curTid = inner.toNat ∧ effNeg = !neg))
    (hcurLt : curTid < d.nNodes) (hnr : d.nodeRec? curTid = some nr) (har2 : nr.ar = .inline2)
    (ha0S : d.nodeSortExt nr.a0.toNat = .int) (ha1S : d.nodeSortExt nr.a1.toNat = .int)
    (hcmp :
      (nr.op = NodeOp.intLe.toUInt16 ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = NodeOp.intLt.toUInt16 ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = NodeOp.intGe.toUInt16 ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.intGt.toUInt16 ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ rel = 2 ∧ aTid = nr.a0 ∧ bTid = nr.a1))
    (htightOk :
      (h.kind = 0 ∧ ((rel = 1 ∧ tight = 1) ∨ ((rel = 0 ∨ rel = 2) ∧ tight = 0))) ∨
      (h.kind = 1 ∧ rel = 2 ∧ tight = 0))
    (hsum : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
      IsIntHom d ival →
      (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
      linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accF.map BitVec.toInt) +
        Cutsat.evalTermsList ctx h.const h.terms =
        (if tight = 1 then (1 : Int) else 0) + ival aTid.toNat - ival bTid.toNat) :
    DagAtomImpliesCutsatHyp d vmapTids neg atomTid h := by
  have hzInt : ∀ i < (accF.map BitVec.toInt).length, (accF.map BitVec.toInt).getD i 0 = 0 := by
    intro i hi; simp only [List.length_map, haFL] at hi
    rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map_cs BitVec.toInt accF i 0#64,
      hzF i hi]
  refine ⟨fun p hp => by rw [hvmapLen]; exact hvars p hp, fun ival ctx hih hctxV => ?_⟩
  have hopOk : IsIntCmpOp nr.op := by
    rcases hcmp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
  refine ⟨curTid, effNeg, nr, hunw, hcurLt, hnr, har2, ha0S, ha1S, hopOk, fun hAtom => ?_⟩
  have hden := hsum ival ctx hih hctxV
  rw [laei_zero_cs _ (by simp [haFL]) hzInt, Int.zero_add] at hden
  have hrel : (rel = 0 ∧ ival aTid.toNat ≤ ival bTid.toNat) ∨
      (rel = 1 ∧ ival aTid.toNat < ival bTid.toNat) ∨
      (rel = 2 ∧ ival aTid.toNat = ival bTid.toNat) := by
    rcases hcmp with
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨hop, rfl, rfl, rfl, rfl⟩ <;> (
      simp [hop, NodeOp.toUInt16] at hAtom
      try exact Or.inl ⟨rfl, by omega⟩
      try exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      try exact Or.inr (Or.inr ⟨rfl, hAtom⟩))
  unfold Cutsat.LiaHyp.holds; dsimp only
  rcases htightOk with ⟨hk0, ⟨rfl, rfl⟩ | ⟨hr02, rfl⟩⟩ | ⟨hk1, rfl, rfl⟩
  · rw [hk0, hden]; simp only [↓reduceIte]
    rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> omega
  · rw [hk0, hden]; simp only [show (0 = 1) ↔ False by decide, ↓reduceIte]
    rcases hr02 with rfl | rfl <;> (rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
  · rw [hk1, hden]; simp only [show (1 = 0) ↔ False by decide, show (0 = 1) ↔ False by decide,
      ↓reduceIte]
    rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> omega

local macro "step_cs_rel_and_tight" in0:ident "," cert:ident "," d:ident "," curBv:ident ","
    nr:ident "," hbNr:ident "," negBv:ident "," effNeg:ident "," hneg01:term ","
    hctx:ident "," hcurLt:ident "," hnr:ident "," har2:ident "," ha0S:ident ","
    hopRaw:ident "," hkindBv:ident "," hkindLe1:ident "," h:ident "," hhEq:ident ","
    hret0_m:ident "," relBv:ident "," aBv:ident "," bBv:ident "," tightBv:ident ","
    haEq:ident "," hbEq:ident "," ha1S:ident "," hcmp:ident ","
    ht01:ident "," htightOk:ident : tactic =>
  `(tactic| (
    have huA0 : UInt32.ofBitVec (rawNodeRec $in0 $cert ($curBv).toNat).a0 = ($nr).a0 := by
      rw [($hbNr).2.2.2.2.1, UInt32.ofBitVec_toBitVec]
    have huA1 : UInt32.ofBitVec (rawNodeRec $in0 $cert ($curBv).toNat).a1 = ($nr).a1 := by
      rw [($hbNr).2.2.2.2.2.1, UInt32.ofBitVec_toBitVec]
    have hnegB : ∀ (h0 : $negBv = 0#64), $effNeg = false := fun h0 => by simp [$effNeg:ident, h0]
    have hnegNB : ∀ (hne : $negBv ≠ 0#64), $effNeg = true := fun hne =>
      Or.elim $hneg01 (fun h0 => absurd h0 hne) (fun h1 => by simp [$effNeg:ident, h1])
    refine wp_join_grp_mem (ts := [i32, i32, i32])
      (fun (rB, aB, bB, ()) =>
        (UInt32.ofBitVec aB = ($nr).a0 ∨ UInt32.ofBitVec aB = ($nr).a1) ∧
        (UInt32.ofBitVec bB = ($nr).a0 ∨ UInt32.ofBitVec bB = ($nr).a1) ∧
        ($d).nodeSortExt ($nr).a1.toNat = .int ∧
        ((($nr).op = NodeOp.intLe.toUInt16 ∧
            (($effNeg = false ∧ rB.toNat = 0 ∧
                UInt32.ofBitVec aB = ($nr).a0 ∧ UInt32.ofBitVec bB = ($nr).a1) ∨
             ($effNeg = true ∧ rB.toNat = 1 ∧
                UInt32.ofBitVec aB = ($nr).a1 ∧ UInt32.ofBitVec bB = ($nr).a0))) ∨
         (($nr).op = NodeOp.intLt.toUInt16 ∧
            (($effNeg = false ∧ rB.toNat = 1 ∧
                UInt32.ofBitVec aB = ($nr).a0 ∧ UInt32.ofBitVec bB = ($nr).a1) ∨
             ($effNeg = true ∧ rB.toNat = 0 ∧
                UInt32.ofBitVec aB = ($nr).a1 ∧ UInt32.ofBitVec bB = ($nr).a0))) ∨
         (($nr).op = NodeOp.intGe.toUInt16 ∧
            (($effNeg = false ∧ rB.toNat = 0 ∧
                UInt32.ofBitVec aB = ($nr).a1 ∧ UInt32.ofBitVec bB = ($nr).a0) ∨
             ($effNeg = true ∧ rB.toNat = 1 ∧
                UInt32.ofBitVec aB = ($nr).a0 ∧ UInt32.ofBitVec bB = ($nr).a1))) ∨
         (($nr).op = NodeOp.intGt.toUInt16 ∧
            (($effNeg = false ∧ rB.toNat = 1 ∧
                UInt32.ofBitVec aB = ($nr).a1 ∧ UInt32.ofBitVec bB = ($nr).a0) ∨
             ($effNeg = true ∧ rB.toNat = 0 ∧
                UInt32.ofBitVec aB = ($nr).a0 ∧ UInt32.ofBitVec bB = ($nr).a1))) ∨
         (($nr).op = NodeOp.eq.toUInt16 ∧ $effNeg = false ∧ rB.toNat = 2 ∧
            UInt32.ofBitVec aB = ($nr).a0 ∧ UInt32.ofBitVec bB = ($nr).a1)))
      (fun ⟨$relBv, $aBv, $bBv, ⟨⟩⟩ ⟨$haEq, $hbEq, $ha1S, $hcmp⟩ => ?_)
      (fun _ hJrel => by
        c0_hstraight; refine wp_jnz_split' (fun hopLeB => ?_) (fun _ => ?_)
        · have ho : ($nr).op = NodeOp.intLe.toUInt16 := by
            have h1 := congrArg BitVec.toNat (of_decide_eq_true hopLeB)
            rw [($hopRaw)] at h1; exact UInt16.toNat_inj.mp h1
          have hs1 := cmp_rhs_int_of_rawDagCtx $hctx $hcurLt $hnr $har2 $ha0S ho (by simp)
          refine wp_join_grp_mem (fun xs => _) (fun xs h' => by c0_hfast_nobound; exact hJrel xs h')
            fun _ hJb => ?_
          c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
          · c0_hfast_nogrp_nobound
            exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
              Or.inl ⟨ho, Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩⟩⟩
          · c0_hfast_nogrp_nobound
            exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
              Or.inl ⟨ho, Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA1, huA0⟩⟩⟩
        · refine wp_join_grp_mem (fun xs => _) (fun xs h' => by c0_hfast_nobound; exact hJrel xs h')
            fun _ hJr1 => ?_
          c0_hstraight; refine wp_jnz_split' (fun hopLtB => ?_) (fun _ => ?_)
          · have ho : ($nr).op = NodeOp.intLt.toUInt16 := by
              have h1 := congrArg BitVec.toNat (of_decide_eq_true hopLtB)
              rw [($hopRaw)] at h1; exact UInt16.toNat_inj.mp h1
            have hs1 := cmp_rhs_int_of_rawDagCtx $hctx $hcurLt $hnr $har2 $ha0S ho (by simp)
            refine wp_join_grp_mem (fun xs => _)
              (fun xs h' => by c0_hfast_nobound; exact hJr1 xs h') fun _ hJb => ?_
            c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
            · c0_hfast_nogrp_nobound
              exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                Or.inr (Or.inl ⟨ho, Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩⟩)⟩
            · c0_hfast_nogrp_nobound
              exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
                Or.inr (Or.inl ⟨ho, Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA1, huA0⟩⟩)⟩
          · refine wp_join_grp_mem (fun xs => _)
              (fun xs h' => by c0_hfast_nobound; exact hJr1 xs h') fun _ hJr2 => ?_
            c0_hstraight; refine wp_jnz_split' (fun hopGeB => ?_) (fun _ => ?_)
            · have ho : ($nr).op = NodeOp.intGe.toUInt16 := by
                have h1 := congrArg BitVec.toNat (of_decide_eq_true hopGeB)
                rw [($hopRaw)] at h1; exact UInt16.toNat_inj.mp h1
              have hs1 := cmp_rhs_int_of_rawDagCtx $hctx $hcurLt $hnr $har2 $ha0S ho (by simp)
              refine wp_join_grp_mem (fun xs => _)
                (fun xs h' => by c0_hfast_nobound; exact hJr2 xs h') fun _ hJb => ?_
              c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
              · c0_hfast_nogrp_nobound
                exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
                  Or.inr (Or.inr (Or.inl ⟨ho,
                    Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩))⟩
              · c0_hfast_nogrp_nobound
                exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                  Or.inr (Or.inr (Or.inl ⟨ho,
                    Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA0, huA1⟩⟩))⟩
            · refine wp_join_grp_mem (fun xs => _)
                (fun xs h' => by c0_hfast_nobound; exact hJr2 xs h') fun _ hJr3 => ?_
              c0_hstraight; refine wp_jnz_split' (fun hopGtB => ?_) (fun _ => ?_)
              · have ho : ($nr).op = NodeOp.intGt.toUInt16 := by
                  have h1 := congrArg BitVec.toNat (of_decide_eq_true hopGtB)
                  rw [($hopRaw)] at h1; exact UInt16.toNat_inj.mp h1
                have hs1 := cmp_rhs_int_of_rawDagCtx $hctx $hcurLt $hnr $har2 $ha0S ho (by simp)
                refine wp_join_grp_mem (fun xs => _)
                  (fun xs h' => by c0_hfast_nobound; exact hJr3 xs h') fun _ hJb => ?_
                c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
                · c0_hfast_nogrp_nobound
                  exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hs1,
                    Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                      Or.inl ⟨hnegB (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩)))⟩
                · c0_hfast_nogrp_nobound
                  exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                    Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                      Or.inr ⟨hnegNB (of_decide_eq_false hneB), rfl, huA0, huA1⟩⟩)))⟩
              · c0_hstraight
                refine wp_jnz_split' (fun hopEqB => ?_)
                  (fun _ => by c0_hfast_nobound; exact $hret0_m)
                c0_hstraight
                refine wp_jnz_split' (fun hn0B => ?_)
                  (fun _ => by c0_hfast_nobound; exact $hret0_m)
                have ho : ($nr).op = NodeOp.eq.toUInt16 := by
                  have h1 := congrArg BitVec.toNat (of_decide_eq_true hopEqB)
                  rw [($hopRaw)] at h1; exact UInt16.toNat_inj.mp h1
                have hs1 := cmp_rhs_int_of_rawDagCtx $hctx $hcurLt $hnr $har2 $ha0S ho (by simp)
                c0_hfast_nogrp_nobound
                exact hJr3 (2#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hs1,
                  Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨ho, hnegB (of_decide_eq_true hn0B), rfl, huA0, huA1⟩)))⟩)
    refine wp_join_grp_mem (ts := [i32])
      (fun (tB, ()) =>
        (tB = 0#32 ∨ tB = 1#32) ∧
        ((($h).kind = 0 ∧ ((($relBv).toNat = 1 ∧ tB.toNat = 1) ∨
            ((($relBv).toNat = 0 ∨ ($relBv).toNat = 2) ∧ tB.toNat = 0))) ∨
         (($h).kind = 1 ∧ ($relBv).toNat = 2 ∧ tB.toNat = 0)))
      (fun ⟨$tightBv, ⟨⟩⟩ ⟨$ht01, $htightOk⟩ => ?_)
      (fun _ hJtight => by
        c0_hstraight; refine wp_jnz_split' (fun hk0B => ?_) (fun hkNe0B => ?_)
        · have hk0 : ($h).kind = 0 := by
            have h0 : ($hkindBv).toNat = 0 := congrArg BitVec.toNat (of_decide_eq_true hk0B)
            rw [($hhEq)]; exact h0
          refine wp_join_grp_mem (fun xs => _)
            (fun xs h' => by c0_hfast_nobound; exact hJtight xs h') fun _ hJt0 => ?_
          c0_hstraight; refine wp_jnz_split' (fun hr1B => ?_) (fun _ => ?_)
          · c0_hfast_nogrp_nobound
            have hr1 : ($relBv).toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hr1B)
            exact hJt0 (1#32, ()) ⟨Or.inr rfl, Or.inl ⟨hk0, Or.inl ⟨hr1, rfl⟩⟩⟩
          · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hr0B => ?_)
            · guard_cs0 $hret0_m, hr2B; c0_hfast_nogrp_nobound
              have hr2 : ($relBv).toNat = 2 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr2B)
              exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl ⟨hk0, Or.inr ⟨Or.inr hr2, rfl⟩⟩⟩
            · c0_hfast_nogrp_nobound
              have hr0 : ($relBv).toNat = 0 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr0B)
              exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl ⟨hk0, Or.inr ⟨Or.inl hr0, rfl⟩⟩⟩
        · have hk1 : ($h).kind = 1 := by
            have hne : ($hkindBv).toNat ≠ 0 := fun hz =>
              (of_decide_eq_false hkNe0B) (BitVec.eq_of_toNat_eq hz)
            have := $hkindLe1; rw [($hhEq)]; omega
          guard_cs0 $hret0_m, hr2B; c0_hfast_nogrp_nobound
          have hr2 : ($relBv).toNat = 2 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr2B)
          exact hJtight (0#32, ()) ⟨Or.inl rfl, Or.inr ⟨hk1, hr2, rfl⟩⟩)))

private theorem wp_cs_sub_and_zero {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {ntVal hypPtr nVarsVal scratchPtr nv1Val in0Ptr certPtr workPtr : Val i64}
    {in0 cert : List UInt8} {st : CpcState} {d : DagView} {vmapTids : List UInt32}
    {hypWs : List (BitVec 64)} {h : Cutsat.LiaHyp}
    {nVars hypOff scrLen : Nat} {rhs : (Nat → Int) → Int}
    {F : Mem 64 → Prop} {acc4 : List (BitVec 64)} {m4 : Mem 64}
    (hvmapLen : vmapTids.length = nVars)
    (hntVal : ntVal.toNat = h.terms.length)
    (hnVarsVal : nVarsVal.toNat = nVars)
    (hnv1Val : nv1Val.toNat = nVars + 1)
    (hhypLenNt : hypWs.length = 3 + 2 * ((hypWs.getD 0 0#64).toNat / 256))
    (htermsLen : h.terms.length = (hypWs.getD 0 0#64).toNat / 256)
    (htermsEq : h.terms = Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256))
    (hhypPtr : hypPtr = certPtr + BitVec.ofNat 64 hypOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hhypBnd : hypOff + 8 * hypWs.length ≤ cert.length)
    (hhypBo : bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length))
    (hscrMin : 8 * (nVars + 1) + 64 ≤ scrLen)
    (hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64)
    (ha4L : acc4.length = nVars + 1)
    (hm4 : CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen acc4 F m4)
    (hacc4B : ∀ i < nVars + 1,
      -0x10000000000000 < (acc4.getD i 0#64).toInt ∧
      (acc4.getD i 0#64).toInt < 0x10000000000000)
    (hsum0 : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
      IsIntHom d ival →
      (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
      linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc4.map BitVec.toInt) +
        Cutsat.evalTermsList ctx h.const (h.terms.take 0) = rhs ival)
    (hret0_acc : ∀ (accWs : List (BitVec 64)) (m' : Mem 64), accWs.length = nVars + 1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accWs F m' →
      Q (0#64, ()) m')
    (hDone : ∀ (accF : List (BitVec 64)) (mF : Mem 64),
      accF.length = nVars + 1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accF F mF →
      (∀ i < nVars + 1, accF.getD i 0#64 = 0#64) →
      (∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
        IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accF.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const h.terms = rhs ival) →
      Q (1#64, ()) mF) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => .cons (fun (p_1 : Tup Val [i64]) =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p_1.1, Arg.var ntVal, ())) fun p =>
        .jnz (Arg.var p.1)
          (.let_ (Op.mk (.shl i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.imm 3, Arg.var p.1, ())) fun p =>
           .let_ (Op.mk (.shl i64) (Arg.var p.1, Arg.imm 3, ())) fun p =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
             (Arg.var hypPtr, Arg.var p.1, ()) fun p =>
           .let_ (Op.mk (.shl i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p_2 =>
           .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p_2.1, ())) fun p_3 =>
           .let_ (Op.mk (.shl i64) (Arg.var p_3.1, Arg.imm 3, ())) fun p_4 =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
             (Arg.var hypPtr, Arg.var p_4.1, ()) fun p_5 =>
           .let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p.1, Arg.var nVarsVal, ())) fun p_6 =>
           .jnz (Arg.var p_6.1) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun p_7 =>
              .let_ (Op.mk (.cmp .sle i64 .bool rfl) (Arg.var p_5.1, Arg.var p_7.1, ())) fun p_8 =>
              .jnz (Arg.var p_8.1) (.ret (Arg.imm 0, ()))
                (.let_ (Op.mk (.cmp .sge i64 .bool rfl)
                   (Arg.var p_5.1, Arg.imm 4503599627370496, ())) fun p_9 =>
                 .jnz (Arg.var p_9.1) (.ret (Arg.imm 0, ()))
                   (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p_10 =>
                    .let_ (Op.mk (.mul i64) (Arg.var p_10.1, Arg.imm 8, ())) fun p_11 =>
                    .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_11.1, ())) fun p_12 =>
                    .load i64 (Arg.var p_12.1) fun ld =>
                      .let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var p_5.1, ())) fun p_13 =>
                      .let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun p_14 =>
                      .let_ (Op.mk (.cmp .sle i64 .bool rfl)
                        (Arg.var p_13.1, Arg.var p_14.1, ())) fun p_15 =>
                      .jnz (Arg.var p_15.1) (.ret (Arg.imm 0, ()))
                        (.let_ (Op.mk (.cmp .sge i64 .bool rfl)
                           (Arg.var p_13.1, Arg.imm 4503599627370496, ())) fun p_16 =>
                         .jnz (Arg.var p_16.1) (.ret (Arg.imm 0, ()))
                           (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p_17 =>
                            .let_ (Op.mk (.mul i64) (Arg.var p_17.1, Arg.imm 8, ())) fun p_18 =>
                            .let_ (Op.mk (.add i64)
                              (Arg.var scratchPtr, Arg.var p_18.1, ())) fun p_19 =>
                            .store (t := i64) (Arg.var p_13.1) (Arg.var p_19.1)
                              (.let_ (Op.mk (.add i64) (Arg.var p_1.1, Arg.imm 1, ())) fun p_20 =>
                               .jump Js.1 (Arg.var p_20.1, ()))))))))
          (.group (sig := [[i64]])
            (fun Js => .cons (fun (p : Tup Val [i64]) =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.1, Arg.var nv1Val, ())) fun p_2 =>
              .jnz (Arg.var p_2.1)
                (.let_ (Op.mk (.mul i64) (Arg.var p.1, Arg.imm 8, ())) fun p_3 =>
                 .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_3.1, ())) fun p_4 =>
                 .load i64 (Arg.var p_4.1) fun ld =>
                   .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_5 =>
                   .jnz (Arg.var p_5.1) (.ret (Arg.imm 0, ()))
                     (.let_ (Op.mk (.add i64) (Arg.var p.1, Arg.imm 1, ())) fun p =>
                      .jump Js.1 (Arg.var p.1, ())))
                (.ret (Arg.imm 1, ()))) .nil)
            fun Js => .jump Js.1 (Arg.imm 0, ()))) .nil)
      fun Js => .jump Js.1 (Arg.imm 0, ())) m4 := by
  have hnv1Fit : 8 * (nVars + 1) < 2 ^ 64 := by omega
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) mlJ =>
      j.toNat ≤ h.terms.length ∧
      ∃ accJ : List (BitVec 64), accJ.length = nVars + 1 ∧
        CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st (nVars + 1) scrLen accJ F mlJ ∧
        (∀ i < nVars + 1,
          -0x10000000000000 < (accJ.getD i 0#64).toInt ∧
          (accJ.getD i 0#64).toInt < 0x10000000000000) ∧
        ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
          IsIntHom d ival →
          (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
          linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accJ.map BitVec.toInt) +
            Cutsat.evalTermsList ctx h.const (h.terms.take j.toNat) = rhs ival)
    (fun (j, ()) _ => h.terms.length - j.toNat)
    (fun _ hJj0 => by
      c0_hfast_nogrp_nobound
      exact hJj0 (0#64, ()) m4 ⟨Nat.zero_le _, acc4, ha4L, hm4, hacc4B, hsum0⟩)
    (fun _ ⟨j, ⟨⟩⟩ mlJ ⟨hjLe, accJ, haJL, hmJ, haccJB, hsumJ⟩ ihJ => ?_)
  (try dsimp only [Blocks.get_here]); c0_hstraight
  refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < h.terms.length := by
      dsimp only [Arg.val] at hjLtB; rw [BitVec.ult, decide_eq_true_eq, hntVal] at hjLtB
      exact hjLtB
    have hj3Lt : 3 + 2 * j.toNat < hypWs.length := by omega
    have hj4Lt : 4 + 2 * j.toNat < hypWs.length := by omega
    have hoff3 : (((3 : Val i64) + (j <<< (OfNat.ofNat 1 : Nat))) <<<
        (OfNat.ofNat 3 : Nat)).toNat = 8 * (3 + 2 * j.toNat) := by
      change ((3#64 + (j <<< (1 : Nat))) <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hoff4 : (((4 : Val i64) + (j <<< (OfNat.ofNat 1 : Nat))) <<<
        (OfNat.ofNat 3 : Nat)).toNat = 8 * (4 + 2 * j.toNat) := by
      change ((4#64 + (j <<< (1 : Nat))) <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hmJCert : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ array (t := i64) scratchPtr accJ ⋆
          region (scratchPtr + BitVec.ofNat 64 (8 * (nVars + 1))) (scrLen - 8 * (nVars + 1)) ⋆
          F)) mlJ := by
      unfold CsAccMem at hmJ; framecalc using hmJ
    c0_hstraight
    refine wp_call_aux_rd64 hAux64 hypOff hmJCert hhypPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoff3]; omega) ?_
    dsimp only [Arg.val]
    rw [hoff3, auxRd64_slice_i64_crp hhypBnd hhypBo hj3Lt]
    c0_hstraight
    refine wp_call_aux_rd64 hAux64 hypOff hmJCert hhypPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoff4]; omega) ?_
    dsimp only [Arg.val]
    rw [hoff4, auxRd64_slice_i64_crp hhypBnd hhypBo hj4Lt]
    let tvBv := hypWs[3 + 2 * j.toNat]'hj3Lt
    let tcBv := hypWs[4 + 2 * j.toNat]'hj4Lt
    guard_cs0 (hret0_acc accJ mlJ haJL hmJ), htvLtB
    guard_cs0 (hret0_acc accJ mlJ haJL hmJ), htcLoB
    guard_cs0 (hret0_acc accJ mlJ haJL hmJ), htcHiB
    have htvLt : tvBv.toNat < nVars := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at htvLtB
      rw [BitVec.ule, decide_eq_false_iff_not, hnVarsVal] at htvLtB
      change ¬ nVars ≤ tvBv.toNat at htvLtB; omega
    have htv1N : (tvBv + (1 : Val i64)).toNat = tvBv.toNat + 1 := by
      change (tvBv + 1#64).toNat = _
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have htcLo : -0x10000000000000 < tcBv.toInt :=
      bv64_gt_neg52 (by dsimp only [Arg.val] at htcLoB; exact htcLoB)
    have htcHi : tcBv.toInt < 0x10000000000000 :=
      bv64_lt_pos52 (by dsimp only [Arg.val] at htcHiB; exact htcHiB)
    c0_hstraight
    refine wp_load_acc64_cs scratchPtr (tvBv.toNat + 1) (by omega) (cs_mem_focus_arr.mp hmJ)
      (by dsimp only [Arg.val]; rw [bv64_mul8_cs (by rw [htv1N]; omega), htv1N]) ?_
    guard_cs0 (hret0_acc accJ mlJ haJL hmJ), hnvLoB
    guard_cs0 (hret0_acc accJ mlJ haJL hmJ), hnvHiB
    let nvVal := accJ.getD (tvBv.toNat + 1) 0#64 - tcBv
    have hnvLo : -0x10000000000000 < nvVal.toInt :=
      bv64_gt_neg52 (by dsimp only [Arg.val] at hnvLoB; exact hnvLoB)
    have hnvHi : nvVal.toInt < 0x10000000000000 :=
      bv64_lt_pos52 (by dsimp only [Arg.val] at hnvHiB; exact hnvHiB)
    have hcurB := haccJB (tvBv.toNat + 1) (by omega)
    have hnvSub : nvVal.toInt = (accJ.getD (tvBv.toNat + 1) 0#64).toInt - tcBv.toInt :=
      bv64_sub_toInt_cs (by omega) (by omega)
    c0_hstraight
    refine wp_store_acc64 scratchPtr (tvBv.toNat + 1) (by omega) (cs_mem_focus_arr.mp hmJ)
      (by dsimp only [Arg.val]; rw [bv64_mul8_cs (by rw [htv1N]; omega), htv1N])
      fun mlJ1 hmJ1 => ?_
    dsimp only [Arg.val] at hmJ1
    c0_hfast_nogrp_nobound
    have hj1 : (j + (1 : Val i64)).toNat = j.toNat + 1 := by
      change (j + 1#64).toNat = _
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have htermJ : h.terms[j.toNat]'hjLt = (tvBv.toNat, tcBv.toInt) := by
      have hjLt' : j.toNat < (hypWs.getD 0 0#64).toNat / 256 := by rwa [← htermsLen]
      have hget := parseTermsW_getElem hypWs 3 ((hypWs.getD 0 0#64).toNat / 256) j.toNat hjLt'
      have hlhs : h.terms[j.toNat]'hjLt =
          (Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256))[j.toNat]'
            (by rw [parseTermsW_len]; exact hjLt') := by simp [htermsEq]
      rw [hlhs, hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj3Lt,
        Option.getD_some, show 3 + 2 * j.toNat + 1 = 4 + 2 * j.toNat by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj4Lt, Option.getD_some]
    refine ihJ (j + (1 : Val i64), ()) mlJ1 (by dsimp only; rw [hj1]; omega)
      ⟨by rw [hj1]; omega, accJ.set (tvBv.toNat + 1) nvVal, by simp [haJL],
       cs_mem_focus_arr.mpr hmJ1, fun i hi => ?_, fun ival ctx hih hctxV => ?_⟩
    · by_cases hie : i = tvBv.toNat + 1
      · subst hie; rw [gd_eq_cs _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
      · rw [gd_ne_cs _ _ _ _ _ (Ne.symm hie)]; exact haccJB i hi
    · rw [hj1, List.take_succ_eq_append_getElem hjLt, htermJ, evalTermsList_append_single]
      have hmapJ : (accJ.set (tvBv.toNat + 1) nvVal).map BitVec.toInt =
          (accJ.map BitVec.toInt).set (tvBv.toNat + 1)
            ((accJ.map BitVec.toInt).getD (tvBv.toNat + 1) 0 + (-tcBv.toInt)) := by
        rw [map_set_cs, hnvSub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
          gd_map_cs BitVec.toInt accJ (tvBv.toNat + 1) 0#64]; rfl
      rw [hmapJ, laei_addV_cs _ (by omega) (by simp [haJL]; omega)]
      rw [show tvBv.toNat + 1 - 1 = tvBv.toNat by omega,
        ← hctxV tvBv.toNat (by rw [hvmapLen]; exact htvLt)]
      have hprev := hsumJ ival ctx hih hctxV
      have hcancel : (-tcBv.toInt) * ctx.get tvBv.toNat + tcBv.toInt * ctx.get tvBv.toNat = 0 :=
        by rw [← Int.add_mul, Int.add_left_neg, Int.zero_mul]
      omega
  · have hjEq : j.toNat = h.terms.length := by
      dsimp only [Arg.val] at hjGeB; rw [BitVec.ult, decide_eq_false_iff_not, hntVal] at hjGeB
      omega
    have hsumAll : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
        IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accJ.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const h.terms = rhs ival := by
      intro ival ctx hih hctxV
      simpa only [hjEq, List.take_length] using hsumJ ival ctx hih hctxV
    refine wp_loop_inv (ts := [i64])
      (fun (v, ()) mlV =>
        mlV = mlJ ∧ v.toNat ≤ nVars + 1 ∧ ∀ i < v.toNat, accJ.getD i 0#64 = 0#64)
      (fun (v, ()) _ => (nVars + 1) - v.toNat)
      (fun _ hJv => by
        c0_hfast_nogrp_nobound
        exact hJv (0#64, ()) mlJ ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun _ ⟨v, ⟨⟩⟩ mlV ⟨hmlEq, hvLe', hzV⟩ ihV => ?_)
    subst mlV; (try dsimp only [Blocks.get_here]); c0_hstraight
    refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
    · have hvLt : v.toNat < nVars + 1 := by
        dsimp only [Arg.val] at hvLtB; rw [BitVec.ult, decide_eq_true_eq, hnv1Val] at hvLtB
        exact hvLtB
      c0_hstraight
      refine wp_load_acc64_cs scratchPtr v.toNat (by omega) (cs_mem_focus_arr.mp hmJ)
        (by dsimp only [Arg.val]; rw [bv64_mul8_cs (by omega)]) ?_
      guard_cs0 (hret0_acc accJ mlJ haJL hmJ), hv0B
      have hv0 : accJ.getD v.toNat 0#64 = 0#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hv0B; exact hv0B)
      c0_hfast_nogrp_nobound
      have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := by
        change (v + 1#64).toNat = _
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ihV (v + (1 : Val i64), ()) mlJ (by dsimp only; rw [hv1]; omega)
        ⟨rfl, by rw [hv1]; omega, fun i hi => ?_⟩
      rw [hv1] at hi
      by_cases hie : i = v.toNat
      · subst hie; exact hv0
      · exact hzV i (by omega)
    · have hvEq' : v.toNat = nVars + 1 := by
        dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not, hnv1Val] at hvGeB
        omega
      rw [hvEq'] at hzV; c0_hfast_nobound
      exact hDone accJ mlJ haJL hmJ hzV hsumAll

local macro "step_cs_justify_hyps" pwords:ident "," nVarsBv:ident "," nHypsBv:ident ","
    hyps:ident "," hhypsLen:ident "," endOff:ident "," InvMem:ident "," d:ident ","
    premTerms:ident ","
    s:ident "," vmapTids:ident "," m1:ident "," hpwords2:ident "," hm1Inv:ident ","
    hparseAll:ident "," Q:ident "," herr0:ident "," certPtr:ident "," cert:ident ","
    in0Ptr:ident "," in0:ident "," workPtr:ident "," wl:ident "," remScr:ident ","
    ws:ident "," F:ident "," hAux64:ident "," auxOff:ident "," lpOffBv:ident ","
    hlpPtrEq:ident "," hcertFit:ident "," hpwordsBnd:ident "," hpwordsBo':ident ","
    hJust:ident "," wfMode:ident "," in0Len:ident "," certLen:ident "," workLen:ident ","
    p:ident "," rom:ident "," c:ident "," allSorts:ident "," allSyms:ident ","
    allNodes:ident "," stepIdx:ident "," pos:ident "," vmapOffBv:ident "," hstepPtr:ident ","
    hactCopy:ident "," hnvPos:ident "," hnvMax:ident "," hvmapPtrEq:ident ","
    hvmapBnd:ident "," hscrMin:ident "," hQ:ident "," hopcLia:ident "," hsFl1:ident ","
    hvmapOk:ident "," hparseP:ident "," hunsat:ident : tactic =>
  `(tactic| (
    c0_hstraight
    refine wp_loop_inv (ts := [i64, i64])
      (fun (posW, hi, ()) ml =>
        posW.toNat ≤ ($pwords).length ∧ hi.toNat ≤ ($nHypsBv).toNat ∧ $InvMem ml ∧
        Cutsat.parseHypsW $pwords ($nVarsBv).toNat posW.toNat (($nHypsBv).toNat - hi.toNat) =
          some (($hyps).drop hi.toNat, $endOff) ∧
        ∀ k (hk : k < hi.toNat) (hkL : k < ($hyps).length),
          DagClauseJustifies $d $premTerms ($s).header.concl
            (fun ft => DagAtomImpliesCutsatHyp $d $vmapTids false ft (($hyps)[k]'hkL))
            (fun ct => DagAtomImpliesCutsatHyp $d $vmapTids true ct (($hyps)[k]'hkL)))
      (fun (_, hi, ()) _ => ($nHypsBv).toNat - hi.toNat)
      (fun _ hJ0 => by
        c0_hfast_nogrp_nobound
        exact hJ0 (2#64, 0#64, ()) $m1
          ⟨$hpwords2, Nat.zero_le _, $hm1Inv, by simpa using $hparseAll,
           fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩)
      (fun _ ⟨posW, hi, ⟨⟩⟩ ml ⟨hposLe, hhiLe, hmL, hparseRem, hjustPrev⟩ ihH => ?_)
    (try dsimp only [Blocks.get_here]); c0_hstraight
    refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
    · have hhiLt : hi.toNat < ($nHypsBv).toNat := by
        dsimp only [Arg.val] at hhiLtB; simpa [BitVec.ult] using hhiLtB
      have herr0L : $Q (0#64, ()) ml := $herr0 ml hmL
      guard_cs0 herr0L, _hpos3B
      have hremSucc : ($nHypsBv).toNat - hi.toNat =
          (($nHypsBv).toNat - (hi.toNat + 1)) + 1 := by omega
      rw [hremSucc] at hparseRem
      rcases parseHypsW_step hparseRem with ⟨hpos3Le, hposNtLe, hCur, tailHyps, hdropCons,
        hparseSub, hparseNext⟩
      have hposLt : posW.toNat < ($pwords).length := by omega
      have hmCertL : (bytes $certPtr $cert ⋆
          (bytes $in0Ptr $in0 ⋆ CpcWork.At $workPtr $wl $remScr $ws ⋆ $F)) ml :=
        sep_cast hmL (by dsimp [$InvMem:ident]; ac_rfl)
      have hp8 : (posW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * posW.toNat := by
        change (posW <<< (3 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      c0_hstraight
      refine wp_call_aux_rd64 $hAux64 ($auxOff + ($lpOffBv).toNat) hmCertL $hlpPtrEq $hcertFit
        (by dsimp only [Arg.val]; rw [hp8]; omega) ?_
      dsimp only [Arg.val]
      rw [hp8, auxRd64_slice_i64_crp $hpwordsBnd $hpwordsBo' hposLt]
      guard_cs0 herr0L, _hk1B; guard_cs0 herr0L, _hntLeB; guard_cs0 herr0L, _hfitNtB
      let nt := (($pwords).getD posW.toNat 0#64).toNat / 256
      have hntEq : ((($pwords)[posW.toNat]'hposLt) >>> (OfNat.ofNat 8 : Nat)).toNat = nt := by
        change ((($pwords)[posW.toNat]'hposLt) >>> (8 : Nat)).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        dsimp [nt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposLt, Option.getD_some]
      let subWs := (($pwords).drop posW.toNat).take (3 + 2 * nt)
      have hposNtLe' : posW.toNat + (3 + 2 * nt) ≤ ($pwords).length := by
        dsimp [nt]; omega
      rcases bytesOf64_subslice_crp $hpwordsBnd $hpwordsBo' posW.toNat (3 + 2 * nt) hposNtLe' with
        ⟨hsubL, hsubBo⟩
      have hhypPtrSub : $certPtr + BitVec.ofNat 64 ($c).header.layout.auxOff + $lpOffBv +
          (posW <<< (OfNat.ofNat 3 : Nat)) =
          $certPtr + BitVec.ofNat 64 ($auxOff + ($lpOffBv).toNat + 8 * posW.toNat) := by
        rw [($hlpPtrEq), show (posW <<< (OfNat.ofNat 3 : Nat)) =
          BitVec.ofNat 64 (8 * posW.toNat) from
          BitVec.eq_of_toNat_eq (by rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
          ptr_add_ofNat_assoc]
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hJust
      refine ⟨$wfMode, $in0Ptr, $in0Len, $certPtr, $certLen, $workLen, $in0, $cert, $p, $rom, $c,
        $allSorts, $allSyms, $allNodes, $stepIdx, $pos, $ws, $s, $premTerms,
        $auxOff + ($vmapOffBv).toNat, $auxOff + ($lpOffBv).toNat + 8 * posW.toNat,
        subWs, hCur, $remScr, $F,
        $hstepPtr, $hactCopy, $hnvPos, $hnvMax, Nat.le_add_right _ _,
        $hvmapPtrEq, $hvmapBnd, hhypPtrSub, by rw [hsubL]; omega,
        by rw [hsubL]; omega, by rw [hsubL]; exact hsubBo,
        by rw [hsubL]; exact hparseSub, rfl, rfl, $hscrMin, hmL,
        fun rj mlJ hrj01 hmJ hrjOk => ?_⟩
      guard_cs0 ($herr0 mlJ hmJ), hrjNzB
      c0_hfast_nogrp_nobound
      have hjOk := hrjOk (hrj01.resolve_left
        (of_decide_eq_false (by dsimp only [Arg.val] at hrjNzB; exact hrjNzB)))
      have hnextPos : ((posW + (3 : Val i64)) +
          (((($pwords)[posW.toNat]'hposLt) >>> (OfNat.ofNat 8 : Nat)) <<<
            (OfNat.ofNat 1 : Nat))).toNat = posW.toNat + 3 + 2 * nt := by
        change ((posW + 3#64) +
          (((($pwords)[posW.toNat]'hposLt) >>> (8 : Nat)) <<< (1 : Nat))).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, hntEq,
          show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hhi1 : (hi + (1 : Val i64)).toNat = hi.toNat + 1 := by
        change (hi + 1#64).toNat = _
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hhiLtH : hi.toNat < ($hyps).length := by rw [($hhypsLen)]; exact hhiLt
      have hcurEq : ($hyps)[hi.toNat]'hhiLtH = hCur := by
        have hd := List.drop_eq_getElem_cons hhiLtH
        rw [hdropCons] at hd; exact (List.cons.inj hd).1.symm
      have htailEq : ($hyps).drop (hi.toNat + 1) = tailHyps := by
        have hd := List.drop_eq_getElem_cons hhiLtH
        rw [hdropCons] at hd; exact (List.cons.inj hd).2.symm
      refine ihH (_, hi + (1 : Val i64), ()) mlJ (by dsimp only; rw [hhi1]; omega)
        ⟨by rw [hnextPos]; exact hposNtLe, by rw [hhi1]; omega, hmJ,
         by rw [hnextPos, hhi1, htailEq]; exact hparseNext, fun k hk hkL => ?_⟩
      rw [hhi1] at hk
      by_cases hkl : k < hi.toNat
      · exact hjustPrev k hkl hkL
      · have hkEq : k = hi.toNat := by omega
        subst hkEq; rw [hcurEq]; exact hjOk
    · have hhiEq : hi.toNat = ($nHypsBv).toNat := by
        dsimp only [Arg.val] at hhiGeB
        have : ¬ hi.toNat < ($nHypsBv).toNat := by simpa [BitVec.ult] using hhiGeB
        omega
      guard_cs0 ($herr0 ml hmL), _hendEqB
      c0_hfast_nobound
      refine $hQ 1#64 ml (Or.inr rfl) hmL fun _ => ?_
      refine ⟨$hopcLia, $hsFl1, rfl, $pwords, ($nVarsBv).toNat, $hyps, $vmapTids,
        $hnvPos, by simp [$vmapTids:ident, auxVmapTids], $hvmapOk, $hparseP, $hunsat,
        fun h hhMem => ?_⟩
      rcases List.mem_iff_getElem.mp hhMem with ⟨k, hk, hkEq⟩
      rw [← hkEq]
      exact hjustPrev k (by rw [hhiEq, ← ($hhypsLen)]; exact hk) hk))

private theorem cs_step_arg_bounds {auxBytesVal : BitVec 32}
    {lpOffBv lpLenBv lcOffBv lcLenBv certPtr : BitVec 64} {auxOff : Nat}
    (hlpOLeB : (BitVec.setWidth 64 auxBytesVal).ult lpOffBv = false)
    (hlpLLeB : (BitVec.setWidth 64 auxBytesVal - lpOffBv).ult lpLenBv = false)
    (hlcOLeB : (BitVec.setWidth 64 auxBytesVal).ult lcOffBv = false)
    (hlcLLeB : (BitVec.setWidth 64 auxBytesVal - lcOffBv).ult lcLenBv = false)
    (hlpL8B : ((lpLenBv &&& 7#64) != 0#64) = false)
    (hlcL8B : ((lcLenBv &&& 7#64) != 0#64) = false)
    (hlpGe16B : lpLenBv.ult 16#64 = false)
    (hlcGe24B : lcLenBv.ult 24#64 = false) :
    let auxB := auxBytesVal.toNat
    lpOffBv.toNat ≤ auxB ∧ lpLenBv.toNat ≤ auxB - lpOffBv.toNat ∧
    lcOffBv.toNat ≤ auxB ∧ lcLenBv.toNat ≤ auxB - lcOffBv.toNat ∧
    lpLenBv.toNat % 8 = 0 ∧ lcLenBv.toNat % 8 = 0 ∧
    16 ≤ lpLenBv.toNat ∧ 24 ≤ lcLenBv.toNat ∧
    certPtr + BitVec.ofNat 64 auxOff + lpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) ∧
    certPtr + BitVec.ofNat 64 auxOff + lcOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) := by
  intro auxB
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxB := bv32_setWidth64_toNat _
  have hlpOLe : lpOffBv.toNat ≤ auxB := by
    have : ¬ auxB < lpOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hlpOLeB
    omega
  have hlpLLe : lpLenBv.toNat ≤ auxB - lpOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - lpOffBv).toNat = auxB - lpOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hlpOLe)), hauxN]
    have : ¬ (BitVec.setWidth 64 auxBytesVal - lpOffBv).toNat < lpLenBv.toNat := by
      simpa [BitVec.ult] using hlpLLeB
    omega
  have hlcOLe : lcOffBv.toNat ≤ auxB := by
    have : ¬ auxB < lcOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hlcOLeB
    omega
  have hlcLLe : lcLenBv.toNat ≤ auxB - lcOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - lcOffBv).toNat = auxB - lcOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hlcOLe)), hauxN]
    have : ¬ (BitVec.setWidth 64 auxBytesVal - lcOffBv).toNat < lcLenBv.toNat := by
      simpa [BitVec.ult] using hlcLLeB
    omega
  have hlpL8 : lpLenBv.toNat % 8 = 0 :=
    Common.toNat_mod8_of_and7 lpLenBv (bne_eq_false_iff_eq.mp hlpL8B)
  have hlcL8 : lcLenBv.toNat % 8 = 0 :=
    Common.toNat_mod8_of_and7 lcLenBv (bne_eq_false_iff_eq.mp hlcL8B)
  have hlpGe16 : 16 ≤ lpLenBv.toNat := by
    have : ¬ lpLenBv.toNat < 16 := by simpa [BitVec.ult] using hlpGe16B
    omega
  have hlcGe24 : 24 ≤ lcLenBv.toNat := by
    have : ¬ lcLenBv.toNat < 24 := by simpa [BitVec.ult] using hlcGe24B
    omega
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact ⟨hlpOLe, hlpLLe, hlcOLe, hlcLLe, hlpL8, hlcL8, hlpGe16, hlcGe24,
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat lpOffBv],
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat lcOffBv]⟩

public section

theorem cpc_match_lia_cutsat_atom_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hAcc : Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec) :
    ∀ xs m Q X, cpcMatchLiaCutsatAtomSpec xs m Q X →
      Func.wp Γ cpc_match_lia_cutsat_atom_body xs m Q X := by
  rintro ⟨workPtr, atomTid, negAndNv, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, vmapOff, hypOff, hypWs, h, scrLen, F,
     hctx, hwFit, hstEq, hnvGe1, hnvLe, hatomLt, hauxLeVmap, hvmPtr, hvmBnd,
     hhypPtr, hhypLen3, hhypBnd, hhypBo, hparseH, hscrGe, hscrMin, hscrEnd, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  let auxOff := c.header.layout.auxOff
  let neg := (negAndNv &&& 1#64) != 0#64
  let nVars := (negAndNv >>> 32).toNat
  let nv1 := nVars + 1
  have hnVarsLe : nVars ≤ 65536 := hnvLe
  have hnv1Def : nv1 = nVars + 1 := rfl
  let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars
  have hvmapLen : vmapTids.length = nVars := by simp [vmapTids, auxVmapTids]
  have hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64 := by rw [hscrEnd]; exact hwFit
  have hret0_reg : ∀ m',
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr scrLen ⋆ F) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0_m : Q (0#64, ()) m := hret0_reg m hm
  have hret0_acc : ∀ (accWs : List (BitVec 64)) (m' : Mem 64), accWs.length = nv1 →
      CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accWs F m' →
      Q (0#64, ()) m' :=
    fun _ m' haL hm' => hret0_reg m' (cs_mem_to_reg hscrMin hscrFit haL hm')
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have h1 := hdag.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : st.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = certPtr := by rw [hstEq]; rfl
  rcases parseHypsW_one_inv hparseH with ⟨hhypLenNt, hhStruct, hvarsLt⟩
  have hkindEq : h.kind = (hypWs.getD 0 0#64).toNat % 256 := by rw [hhStruct]
  have hconstEq : h.const = (hypWs.getD 1 0#64).toInt := by rw [hhStruct]
  have htermsEq : h.terms = Cutsat.parseTermsW hypWs 3 ((hypWs.getD 0 0#64).toNat / 256) := by
    rw [hhStruct]
  have htermsLen : h.terms.length = (hypWs.getD 0 0#64).toNat / 256 := by
    rw [htermsEq, parseTermsW_len]
  have hmSt : (bytes workPtr st.toBytes ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region scratchPtr scrLen ⋆ F)) m := by
    framecalc using hm
  have hmIn0Cert : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by framecalc using hm
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by
    unfold cpcBufs; simpa [sep_assoc] using hmIn0Cert
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ region scratchPtr scrLen ⋆ F)) m := by
    framecalc using hm
  unfold Func.wp cpc_match_lia_cutsat_atom_body
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hatomLt, hmIn0Cert, ?_⟩
  refine wp_join_grp_mem
    (fun (negBv, curBv, ()) =>
      curBv.toNat < d.nNodes ∧ (negBv = 0#64 ∨ negBv = 1#64) ∧
      ((curBv.toNat = atomTid.toNat ∧ (negBv != 0#64) = neg) ∨
       (∃ inner, subUnwrapNot? d atomTid.toNat = some inner ∧ inner ≠ noneId ∧
         curBv.toNat = inner.toNat ∧ (negBv != 0#64) = !neg)))
    (fun ⟨negBv, curBv, ⟨⟩⟩ ⟨hcurLt, hneg01, hunw⟩ => ?_)
    (fun _ hJunw => by
      have hneg01_init : (negAndNv &&& 1#64) = 0#64 ∨ (negAndNv &&& 1#64) = 1#64 := by
        have hm1 : (negAndNv &&& 1#64).toNat = negAndNv.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        by_cases h0 : negAndNv.toNat % 2 = 0
        · exact Or.inl (BitVec.eq_of_toNat_eq
            (by change (negAndNv &&& 1#64).toNat = 0; rw [hm1]; exact h0))
        · exact Or.inr (BitVec.eq_of_toNat_eq
            (by change (negAndNv &&& 1#64).toNat = 1; rw [hm1]; omega))
      c0_hstraight; refine wp_jnz_split' (fun hinNeB => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound
        dsimp only [Arg.val] at hinNeB
        cases hun : dagUnwrapNot? d atomTid.toNat with
        | none => rw [hun] at hinNeB; exact absurd rfl (bne_iff_ne.mp hinNeB)
        | some inner =>
          rw [hun] at hinNeB
          have hinNe : inner ≠ noneId := fun hEq => (bne_iff_ne.mp hinNeB) (by rw [hEq]; rfl)
          have hinLt : inner.toNat < d.nNodes := by
            unfold dagUnwrapNot? at hun
            cases hnrA : d.nodeRec? atomTid.toNat with
            | none => simp [hnrA] at hun
            | some nrA =>
              simp only [hnrA, Bool.and_eq_true, beq_iff_eq] at hun
              split at hun
              · rename_i harOp
                have ha0Eq : nrA.a0 = inner := Option.some.inj hun
                have harA : nrA.ar = .inline1 := by
                  have h1 := harOp.1
                  cases hca : nrA.ar <;> first | rfl | (rw [hca] at h1; cases h1)
                have ha0Lt := ((nodeRec_bounds_of_rawDagCtx hctx hatomLt
                  hnrA).2.2.2.2.2.2.2.2.2.2.2.1 harA).1
                rw [← ha0Eq]; exact Nat.lt_trans ha0Lt hatomLt
              · cases hun
          refine hJunw (_, _, ()) ⟨hinLt, ?_, Or.inr ⟨inner, hun, hinNe, rfl, ?_⟩⟩
          · change (1#64 - (negAndNv &&& 1#64)) = 0#64 ∨ (1#64 - (negAndNv &&& 1#64)) = 1#64
            rcases hneg01_init with h0 | h1
            · right; rw [h0]; rfl
            · left; rw [h1]; rfl
          · dsimp only [neg]
            change ((1#64 - (negAndNv &&& 1#64)) != 0#64) = !((negAndNv &&& 1#64) != 0#64)
            rcases hneg01_init with h0 | h1
            · rw [h0]; rfl
            · rw [h1]; rfl
      · c0_hfast_nogrp_nobound
        exact hJunw (_, _, ()) ⟨hatomLt, hneg01_init, Or.inl ⟨rfl, rfl⟩⟩)
  obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt hcurLt
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx hcurLt hnr
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨true, in0, cert, _, hdag, by rw [hnbEq]; exact hcurLt, hmBufs, ?_⟩
  obtain ⟨_, hmNr⟩ := focus_rawNodeRec hdag (by rw [hnbEq]; exact hcurLt) hmBufs
  let rawCur := rawNodeRec in0 cert curBv.toNat
  c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmNr (congrArg (_ + ·) rfl)
    (by rw [rawCur.toBytes_length]; decide) (by rw [rawCur.toBytes_length]; decide)
    rawCur.slice_op_ar ?_
  guard_cs0 hret0_m, har2B
  have har2 : nr.ar = .inline2 := by
    have h1 : rawCur.op_ar >>> 16 = 2#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at har2B; exact har2B)
    rw [hbNr.2.2.2.2.2.2.2.2.1] at h1
    have h2 := congrArg BitVec.toNat h1
    cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmNr (congrArg (_ + ·) rfl)
    (by rw [rawCur.toBytes_length]; decide) (by rw [rawCur.toBytes_length]; decide)
    rawCur.slice_op_ar ?_
  guard_cs0 hret0_m, hneDtB
  have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    intro hdt
    apply of_decide_eq_false (by dsimp only [Arg.val] at hneDtB; exact hneDtB)
    change (rawCur.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 NodeOp.dtTester.toUInt16.toNat
    rw [hbNr.2.2.2.2.2.2.2.1, hdt]
  have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
    rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · exact absurd hbad hneDt
    · exact ⟨Nat.lt_trans h0 hcurLt, Nat.lt_trans h1 hcurLt⟩
  refine wp_load_bytes_zero rfl (by decide) hmNr rfl
    (by rw [rawCur.toBytes_length]; decide) (by rw [rawCur.toBytes_length]; decide)
    rawCur.slice_a0 ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmNr (congrArg (_ + ·) rfl)
    (by rw [rawCur.toBytes_length]; decide) (by rw [rawCur.toBytes_length]; decide)
    rawCur.slice_a1 ?_
  have ha0Raw : rawCur.a0.toNat = nr.a0.toNat := by rw [hbNr.2.2.2.2.1]; rfl
  have hnp0 := hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
  refine ⟨true, in0, cert, _, hdag, by rw [ha0Raw, hnbEq]; exact ha0Lt,
    by rw [ha0Raw]; exact hnp0.1, hmBufs, ?_⟩
  guard_cs0 hret0_m, hspIntB
  have ha0S : d.nodeSortExt nr.a0.toNat = .int := by
    have h1 : rawNodeSpack in0 cert nr.a0.toNat = 0x0000000100000000#64 := by
      rw [← ha0Raw]
      exact bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hspIntB; exact hspIntB)
    exact hnp0.2.2.2.1.mp h1
  -- Read `hw0`, `hconst`, `hdiv` from `hyp_ptr`
  c0_hstraight
  refine wp_call_aux_rd64 hAux64 hypOff hmCert hhypPtr hcertFit
    (by change hypOff + 0 + 8 ≤ _; omega) ?_
  dsimp only [Arg.val]
  rw [show hypOff + (0 : Val i64).toNat = hypOff + 8 * 0 by rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo (by omega : 0 < hypWs.length)]
  refine wp_call_aux_rd64 hAux64 hypOff hmCert hhypPtr hcertFit
    (by change hypOff + 8 + 8 ≤ _; omega) ?_
  dsimp only [Arg.val]
  rw [show hypOff + (8 : Val i64).toNat = hypOff + 8 * 1 by rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo (by omega : 1 < hypWs.length)]
  refine wp_call_aux_rd64 hAux64 hypOff hmCert hhypPtr hcertFit
    (by change hypOff + 16 + 8 ≤ _; omega) ?_
  dsimp only [Arg.val]
  rw [show hypOff + (16 : Val i64).toNat = hypOff + 8 * 2 by rfl,
    auxRd64_slice_i64_crp hhypBnd hhypBo (by omega : 2 < hypWs.length)]
  guard_cs0 hret0_m, hkindLe1B; guard_cs0 hret0_m, _hdiv0B
  guard_cs0 hret0_m, hcstLoB; guard_cs0 hret0_m, hcstHiB
  have hgd0 : hypWs.getD 0 0#64 = hypWs[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hgd1 : hypWs.getD 1 0#64 = hypWs[1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  let hkindBv : Val i64 := (hypWs[0]'(by omega)) &&& (255 : Val i64)
  have hkindNat : hkindBv.toNat = (hypWs.getD 0 0#64).toNat % 256 := by
    dsimp [hkindBv]; rw [hgd0]
    change ((hypWs[0]'(by omega)) &&& 0xFF#64).toNat = _
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhKindEq : h.kind = hkindBv.toNat := hkindEq.trans hkindNat.symm
  have hkindLe1 : hkindBv.toNat ≤ 1 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hkindLe1B
    rw [BitVec.ult, decide_eq_false_iff_not] at hkindLe1B
    change ¬ 1 < hkindBv.toNat at hkindLe1B; omega
  have hcstLo : -0x10000000000000 < (hypWs[1]'(by omega)).toInt :=
    bv64_gt_neg52 (by dsimp only [Arg.val] at hcstLoB; exact hcstLoB)
  have hcstHi : (hypWs[1]'(by omega)).toInt < 0x10000000000000 :=
    bv64_lt_pos52 (by dsimp only [Arg.val] at hcstHiB; exact hcstHiB)
  have hopRaw : (rawCur.op_ar &&& 65535).toNat = nr.op.toNat := by
    change (rawCur.op_ar &&& 0xFFFF#32).toNat = _
    rw [hbNr.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
  let effNeg : Bool := negBv != 0#64
  step_cs_rel_and_tight in0, cert, d, curBv, nr, hbNr, negBv, effNeg, hneg01,
    hctx, hcurLt, hnr, har2, ha0S, hopRaw, hkindBv, hkindLe1, h, hhKindEq, hret0_m,
    relBv, aBv, bBv, tightBv, haEq, hbEq, ha1S, hcmp, ht01, htightOk
  -- Zero-initialize `acc[0..nVars]` (`nv1 = nVars + 1` words)
  have hnv1Bv : ((negAndNv >>> (OfNat.ofNat 32 : Nat)) + (1 : Val i64)).toNat = nv1 := by
    change ((negAndNv >>> (32 : Nat)) + 1#64).toNat = nVars + 1
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by change nVars + 1 < _; omega)]
  obtain ⟨accWs0, ha0L, hmAcc0⟩ := cs_mem_of_reg hscrMin hscrFit hm
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) ml =>
      v.toNat ≤ nv1 ∧
      ∃ accZ : List (BitVec 64), accZ.length = nv1 ∧
        CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen accZ F ml ∧
        ∀ i < v.toNat, accZ.getD i 0#64 = 0#64)
    (fun (v, ()) _ => nv1 - v.toNat)
    (fun _ hJv0 => by
      c0_hfast_nogrp_nobound
      exact hJv0 (0#64, ()) m
        ⟨Nat.zero_le _, accWs0, ha0L, hmAcc0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ ⟨v, ⟨⟩⟩ mlZ ⟨hvLe, accZ, haZL, hmZ, hzZ⟩ ihZ => ?_)
  (try dsimp only [Blocks.get_here]); c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : v.toNat < nv1 := by
      dsimp only [Arg.val] at hvLtB; rw [BitVec.ult, decide_eq_true_eq, hnv1Bv] at hvLtB
      exact hvLtB
    c0_hstraight
    refine wp_store_acc64 scratchPtr v.toNat (by omega) (cs_mem_focus_arr.mp hmZ)
      (by dsimp only [Arg.val]; rw [bv64_mul8_cs (by omega)]) fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    change (array (t := i64) scratchPtr (accZ.set v.toNat 0#64) ⋆ _) m1 at hm1
    c0_hfast_nogrp_nobound
    have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := by
      change (v + 1#64).toNat = _
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ihZ (v + (1 : Val i64), ()) m1 (by dsimp only; rw [hv1]; omega)
      ⟨by rw [hv1]; omega, accZ.set v.toNat 0#64, by simp [haZL],
       cs_mem_focus_arr.mpr hm1, fun i hi => ?_⟩
    rw [hv1] at hi
    by_cases hie : i = v.toNat
    · subst hie; exact gd_eq_cs _ _ _ _ (by omega)
    · rw [gd_ne_cs _ _ _ _ _ (Ne.symm hie)]; exact hzZ i (by omega)
  · have hvEq : v.toNat = nv1 := by
      dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not, hnv1Bv] at hvGeB
      omega
    rw [hvEq] at hzZ
    let acc1 := if tightBv = 1#32 then accZ.set 0 1#64 else accZ
    have ha1L : acc1.length = nv1 := by dsimp [acc1]; split <;> simp [haZL]
    have hacc1B : ∀ w ∈ acc1, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000 := by
      intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
      have hiN : i < nv1 := by rwa [ha1L] at hi
      have hget : acc1[i]'hi = acc1.getD i 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget]; dsimp only [acc1]
      split
      · by_cases hi0 : i = 0
        · subst hi0; rw [gd_eq_cs _ 0 _ _ (by omega)]; decide
        · rw [gd_ne_cs _ 0 i _ _ (Ne.symm hi0), hzZ i hiN]; decide
      · rw [hzZ i hiN]; decide
    have hacc1Ev : ∀ ival : Nat → Int,
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
          if tightBv.toNat = 1 then 1 else 0 := by
      intro ival
      have hzInt : ∀ i < (accZ.map BitVec.toInt).length, (accZ.map BitVec.toInt).getD i 0 = 0 := by
        intro i hi; simp only [List.length_map, haZL] at hi
        rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map_cs BitVec.toInt accZ i 0#64,
          hzZ i hi]
      rcases ht01 with ht0 | ht1
      · dsimp only [acc1]; simp only [ht0, show (0#32 = 1#32) ↔ False by decide,
          show ((0#32 : BitVec 32).toNat = 1) ↔ False by decide, ↓reduceIte]
        exact laei_zero_cs _ (by simp [haZL]; omega) hzInt
      · dsimp only [acc1]; simp only [ht1, show (1#32 : BitVec 32).toNat = 1 from rfl, ↓reduceIte]
        have hmap1 : (accZ.set 0 1#64).map BitVec.toInt =
            (accZ.map BitVec.toInt).set 0 ((accZ.map BitVec.toInt).getD 0 0 + 1) := by
          rw [map_set_cs, hzInt 0 (by simp [haZL]; omega)]; rfl
        rw [hmap1, laei_add0_cs _ (by simp [haZL]; omega),
          laei_zero_cs _ (by simp [haZL]; omega) hzInt, Int.zero_add]
    refine wp_join0
      (fun m1 => CsAccMem in0Ptr certPtr workPtr scratchPtr in0 cert st nv1 scrLen acc1 F m1)
      (fun _ m1 hm1 => ?_)
      (fun _ hJt1 => by
        c0_hstraight; refine wp_jnz_split' (fun ht1B => ?_) (fun htNe1B => ?_)
        · have ht1 : tightBv = 1#32 := of_decide_eq_true ht1B
          c0_hstraight
          refine wp_store_acc64 scratchPtr 0 (by omega) (cs_mem_focus_arr.mp hmZ)
            (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1
          change (array (t := i64) scratchPtr (accZ.set 0 1#64) ⋆ _) m1 at hm1
          c0_hfast_nogrp_nobound
          exact hJt1 m1 (by dsimp only [acc1]; simp only [ht1, ↓reduceIte]
                            exact cs_mem_focus_arr.mpr hm1)
        · have htNe1 : tightBv ≠ 1#32 := of_decide_eq_false htNe1B
          c0_hfast_nogrp_nobound
          exact hJt1 mlZ (by dsimp only [acc1]; simp only [htNe1, ↓reduceIte]; exact hmZ))
    (try dsimp only [Blocks.get_here])
    -- Call `cpc_lin_accum_expr` on `a` (`+1`) and `b` (`-1`)
    let nv1Bv : Val i64 := (negAndNv >>> (OfNat.ofNat 32 : Nat)) + (1 : Val i64)
    have hnv1Lo : (nv1Bv &&& 0xFFFFFFFF#64).toNat = nv1 := by
      rw [BitVec.toNat_and, hnv1Bv, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega
    have hnv1Hi : ((nv1Bv >>> 32) &&& 1#64).toNat = 0 := by
      have h0 : nv1Bv >>> 32 = 0#64 := BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ushiftRight, hnv1Bv, Nat.shiftRight_eq_div_pow]; change _ = 0; omega)
      rw [h0]; rfl
    have hnv1Fm : ((nv1Bv >>> 33) &&& 1#64) = 0#64 := by
      have h0 : nv1Bv >>> 33 = 0#64 := BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ushiftRight, hnv1Bv, Nat.shiftRight_eq_div_pow]; change _ = 0; omega)
      rw [h0]; rfl
    dsimp only [nv1Bv] at hnv1Lo hnv1Hi hnv1Fm
    have hvmPtrSub : vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + (vmapOff - auxOff)) := by
      rw [show auxOff + (vmapOff - auxOff) = vmapOff by omega]; exact hvmPtr
    have hvmDropEq : c.header.layout.auxOff + (vmapOff - auxOff) = vmapOff := by
      dsimp [auxOff]; omega
    have haLt : aBv.toNat < d.nNodes := by
      rcases haEq with h0 | h1
      · rw [show aBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0Lt
      · rw [show aBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1Lt
    have hbLt : bBv.toNat < d.nNodes := by
      rcases hbEq with h0 | h1
      · rw [show bBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0Lt
      · rw [show bBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1Lt
    have haSort : d.nodeSortExt aBv.toNat = .int := by
      rcases haEq with h0 | h1
      · rw [show aBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0S
      · rw [show aBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1S
    have hbSort : d.nodeSortExt bBv.toNat = .int := by
      rcases hbEq with h0 | h1
      · rw [show bBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0S
      · rw [show bBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1S
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAcc
    unfold cpcLinAccumExprSpec; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hnv1Fm)]
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff - auxOff, acc1, scrLen - 8 * nv1, F,
      hctx, hwFit, hstEq, by rw [hnv1Lo]; dsimp [nv1]; omega,
      by rw [hnv1Lo]; dsimp [nv1]; omega, by rw [hnv1Hi]; decide, haLt,
      by rw [hnv1Hi]; simp only [↓reduceIte]; exact haSort, hvmPtrSub,
      by rw [hnv1Lo, show auxOff + (vmapOff - auxOff) = vmapOff by omega,
        show 1 + nv1 = 2 + nVars by dsimp [nv1]; omega]; exact hvmBnd,
      by rw [hnv1Lo]; exact ha1L, hacc1B, hscrGe,
      by rw [hnv1Lo, ← hscrEnd]; omega,
      by simpa only [hnv1Lo] using hm1, fun ra acc2 m2 hra01 ha2L hm2 hraOk => ?_⟩
    rw [hnv1Lo] at ha2L hm2
    guard_cs0 (hret0_acc acc2 m2 ha2L hm2), hraNe
    rcases hraOk (hra01.resolve_left (of_decide_eq_false hraNe)) with ⟨hacc2B, hacc2Ev⟩
    rw [hnv1Hi] at hacc2Ev
    simp only [↓reduceIte, hnv1Lo, hvmDropEq,
      show nv1 - 1 = nVars from rfl] at hacc2Ev
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAcc
    unfold cpcLinAccumExprSpec; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hnv1Fm)]
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff - auxOff, acc2, scrLen - 8 * nv1, F,
      hctx, hwFit, hstEq, by rw [hnv1Lo]; dsimp [nv1]; omega,
      by rw [hnv1Lo]; dsimp [nv1]; omega, by rw [hnv1Hi]; decide, hbLt,
      by rw [hnv1Hi]; simp only [↓reduceIte]; exact hbSort, hvmPtrSub,
      by rw [hnv1Lo, show auxOff + (vmapOff - auxOff) = vmapOff by omega,
        show 1 + nv1 = 2 + nVars by dsimp [nv1]; omega]; exact hvmBnd,
      by rw [hnv1Lo]; exact ha2L, hacc2B, hscrGe,
      by rw [hnv1Lo, ← hscrEnd]; omega,
      by simpa only [hnv1Lo] using hm2, fun rb acc3 m3 hrb01 ha3L hm3 hrbOk => ?_⟩
    rw [hnv1Lo] at ha3L hm3
    guard_cs0 (hret0_acc acc3 m3 ha3L hm3), hrbNe
    rcases hrbOk (hrb01.resolve_left (of_decide_eq_false hrbNe)) with ⟨hacc3B, hacc3Ev⟩
    rw [hnv1Hi] at hacc3Ev
    simp only [↓reduceIte, hnv1Lo, hvmDropEq,
      show nv1 - 1 = nVars from rfl] at hacc3Ev
    have hacc3B_idx : ∀ i < nv1,
        -0x10000000000000 < (acc3.getD i 0#64).toInt ∧
        (acc3.getD i 0#64).toInt < 0x10000000000000 := by
      intro i hi; have hiL : i < acc3.length := by rwa [ha3L]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
      exact hacc3B _ (List.getElem_mem hiL)
    -- Subtract `hconst` from `acc[0]`
    c0_hstraight
    refine wp_load_acc64_cs scratchPtr 0 (by omega) (cs_mem_focus_arr.mp hm3)
      (by dsimp only [Arg.val]; simp) ?_
    guard_cs0 (hret0_acc acc3 m3 ha3L hm3), hcdLoB
    guard_cs0 (hret0_acc acc3 m3 ha3L hm3), hcdHiB
    let cdiffBv := acc3.getD 0 0#64 - hypWs[1]'(by omega)
    have hcdLo : -0x10000000000000 < cdiffBv.toInt :=
      bv64_gt_neg52 (by dsimp only [Arg.val] at hcdLoB; exact hcdLoB)
    have hcdHi : cdiffBv.toInt < 0x10000000000000 :=
      bv64_lt_pos52 (by dsimp only [Arg.val] at hcdHiB; exact hcdHiB)
    have ha3_0B := hacc3B_idx 0 (by dsimp [nv1]; omega)
    have hcdSub : cdiffBv.toInt = (acc3.getD 0 0#64).toInt - h.const := by
      dsimp [cdiffBv]; rw [hconstEq, hgd1]
      exact bv64_sub_toInt_cs (by omega) (by omega)
    c0_hstraight
    refine wp_store_acc64 scratchPtr 0 (by omega) (cs_mem_focus_arr.mp hm3)
      (by dsimp only [Arg.val]; simp) fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4
    let acc4 := acc3.set 0 cdiffBv
    have ha4L : acc4.length = nv1 := by simp [acc4, ha3L]
    have hacc4B : ∀ i < nv1,
        -0x10000000000000 < (acc4.getD i 0#64).toInt ∧
        (acc4.getD i 0#64).toInt < 0x10000000000000 := by
      intro i hi; dsimp only [acc4]
      by_cases hi0 : i = 0
      · subst hi0; rw [gd_eq_cs _ 0 _ _ (by omega)]; exact ⟨hcdLo, hcdHi⟩
      · rw [gd_ne_cs _ 0 i _ _ (Ne.symm hi0)]; exact hacc3B_idx i hi
    have hsum0 : ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
        IsIntHom d ival →
        (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
          (acc4.map BitVec.toInt) +
          Cutsat.evalTermsList ctx h.const (h.terms.take 0) =
          (if tightBv.toNat = 1 then (1 : Int) else 0) + ival aBv.toNat - ival bBv.toNat := by
      intro ival ctx hih _
      have hmap4 : acc4.map BitVec.toInt =
          (acc3.map BitVec.toInt).set 0 ((acc3.map BitVec.toInt).getD 0 0 + (-h.const)) := by
        dsimp only [acc4]
        rw [map_set_cs, hcdSub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
          gd_map_cs BitVec.toInt acc3 0 0#64]; rfl
      dsimp only [vmapTids]
      rw [List.take_zero, Cutsat.evalTermsList, hmap4,
        laei_add0_cs _ (by simp [ha3L]; dsimp [nv1]; omega),
        hacc3Ev ival hih, hacc2Ev ival hih, hacc1Ev ival]
      change _ + (1 : Int) * ival aBv.toNat + (-1 : Int) * ival bBv.toNat + (-h.const) +
        h.const = _
      omega
    have hntBv : ((hypWs[0]'(by omega)) >>> (OfNat.ofNat 8 : Nat)).toNat = h.terms.length := by
      change ((hypWs[0]'(by omega)) >>> (8 : Nat)).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hgd0, htermsLen]
    refine wp_cs_sub_and_zero hAux64 hvmapLen hntBv rfl hnv1Bv hhypLenNt htermsLen htermsEq
      hhypPtr hcertFit hhypBnd hhypBo hscrMin hscrFit ha4L (cs_mem_focus_arr.mpr hm4)
      hacc4B hsum0 hret0_acc
      fun accF mF haFL hmF hzF hsumAll =>
        hQ 1#64 mF (Or.inr rfl) (cs_mem_to_reg hscrMin hscrFit haFL hmF) fun _ =>
          cutsat_holds_of_acc_zero hvmapLen haFL hzF hvarsLt hunw hcurLt hnr har2
            ha0S ha1S hcmp htightOk hsumAll

/-! ## 3. `cpc_check_sub_lia_cutsat_wp` -/

theorem cpc_check_sub_lia_cutsat_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hValVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec)
    (hJust : Γ.Has "cpc_justify_lia_cutsat_hyp" cpcJustifyLiaCutsatHypSpec) :
    ∀ xs m Q X, cpcCheckSubLiaCutsatSpec xs m Q X →
      Func.wp Γ cpc_check_sub_lia_cutsat_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have hLia := has_lia_check_bytes hAgree
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, _, _, _, hstepBnd, _, hhdrMatch, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, hopcW, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    have := sh.opc_flags.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
    exact Nat.mod_eq_of_lt (by omega)
  let ch := certHdrAt cert; obtain ⟨_, hmSt0⟩ := cpcWork_state_sep_crp hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hauxEq : ch.aux_bytes.toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl; rw [← this, ← hinv.2.2.2.1]
  unfold Func.wp cpc_check_sub_lia_cutsat_body
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; c0_hstraight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight; refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  guard_cs0 herr0M, hopcB; guard_cs0 herr0M, hfl1B; guard_cs0 herr0M, hna4B
  have hopcLia : s.header.opc = StepOp.subLia.toUInt16 := by
    have h1 := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopcB; exact hopcB))
    change (sh.opc_flags &&& 0xFFFF#32).toNat = _ at h1
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hsFl1 : s.header.flags = 1 := by
    have h1 : (sh.opc_flags >>> 16) = 1#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl1B; exact hfl1B)
    apply UInt16.toNat_inj.mp; rw [hflagsNat, h1]; rfl
  have hsArg4 : s.header.nArg.toNat = 4 := by
    have h1 : sh.n_arg = 4#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hna4B; exact hna4B)
    rw [hnArgW, UInt32.toNat_ofBitVec, h1]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    have := sh.n_prem.isLt; change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, hnPremEq, Nat.mod_eq_of_lt (by omega)]
  have wpRdArg : ∀ {aIdx : Arg Val i64} {kOff : Nat} {cont : Tup Val [i32] → Expr Val Cont [i64]},
      kOff < 4 → aIdx.val.toNat = 4 + s.header.nPrem.toNat + kOff →
      wp Γ Q X (cont (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + kOff))), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := by
    intro aIdx kOff cont _ ha hk
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepSub, hcertFit,
      by rw [ha]; omega, hmCert0, ?_⟩; rwa [ha]
  c0_hstraight
  refine wpRdArg (kOff := 0) (by decide) (by dsimp only [Arg.val]; rw [haidxN]; omega) ?_
  c0_hstraight
  refine wpRdArg (kOff := 1) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  refine wpRdArg (kOff := 2) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (2 : Val i64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  refine wpRdArg (kOff := 3) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 0)))) = lpOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = lpLenBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = lcOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = lcLenBv
  guard_cs0 herr0M, _hlpO8B; guard_cs0 herr0M, _hlcO8B
  guard_cs0 herr0M, hlpOLeB; guard_cs0 herr0M, hlpLLeB
  guard_cs0 herr0M, hlcOLeB; guard_cs0 herr0M, hlcLLeB
  guard_cs0 herr0M, hlpL8B; guard_cs0 herr0M, hlcL8B
  guard_cs0 herr0M, hlpGe16B; guard_cs0 herr0M, hlcGe24B
  rcases cs_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hlpOLeB; exact hlpOLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hlpLLeB; exact hlpLLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hlcOLeB; exact hlcOLeB)
    (by dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hlcLLeB; exact hlcLLeB)
    (by dsimp only [Arg.val] at hlpL8B; exact hlpL8B)
    (by dsimp only [Arg.val] at hlcL8B; exact hlcL8B)
    (by dsimp only [Arg.val] at hlpGe16B; exact hlpGe16B)
    (by dsimp only [Arg.val] at hlcGe24B; exact hlcGe24B) with
    ⟨hlpOLe, hlpLLe, hlcOLe, hlcLLe, hlpL8, _hlcL8, hlpGe16, _hlcGe24, hlpPtrEq, hlcPtrEq⟩
  rw [hauxEq] at hlpOLe hlpLLe hlcOLe hlcLLe
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_grp_mem
    (fun _ => lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
      lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (fun _ hdisj => ?_)
    (fun _ hJdisj => by
      c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; apply hJdisj; left
        dsimp only [Arg.val] at h1B; simpa [BitVec.ule, hlpAddN] using h1B
      · c0_hstraight; refine wp_jnz_split' (fun h2B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact herr0M)
        c0_hfast_nogrp_nobound; apply hJdisj; right
        dsimp only [Arg.val] at h2B; simpa [BitVec.ule, hlcAddN] using h2B)
  let lpBytes := (cert.drop (auxOff + lpOffBv.toNat)).take lpLenBv.toNat
  have hlpBytesLen : lpBytes.length = 8 * (lpLenBv.toNat / 8) := by
    dsimp [lpBytes]; rw [List.length_take_of_le (by simp; omega)]; omega
  obtain ⟨pwords, hpwordsLen, hpwordsBo⟩ := Common.exists_words (lpLenBv.toNat / 8) lpBytes
    hlpBytesLen
  have hpwords8 : 8 * pwords.length = lpLenBv.toNat := by rw [hpwordsLen]; omega
  have hpwords2 : 2 ≤ pwords.length := by omega
  have hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (auxOff + lpOffBv.toNat)).take (8 * pwords.length) := by
    rw [bytesOf_i64_eq_bytes64_cs, hpwords8]; exact hpwordsBo
  have hpwordsBnd : auxOff + lpOffBv.toNat + 8 * pwords.length ≤ cert.length := by omega
  c0_hstraight
  refine wp_call_aux_rd64 hAux64 (auxOff + lpOffBv.toNat) hmCert0 hlpPtrEq hcertFit
    (by change _ + 0 + 8 ≤ _; omega) ?_
  dsimp only [Arg.val]
  rw [show auxOff + lpOffBv.toNat + (0 : Val i64).toNat = auxOff + lpOffBv.toNat + 8 * 0
        from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' (by omega : 0 < pwords.length)]
  refine wp_call_aux_rd64 hAux64 (auxOff + lpOffBv.toNat) hmCert0 hlpPtrEq hcertFit
    (by change _ + 8 + 8 ≤ _; omega) ?_
  dsimp only [Arg.val]
  rw [show auxOff + lpOffBv.toNat + (8 : Val i64).toNat = auxOff + lpOffBv.toNat + 8 * 1
        from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' (by omega : 1 < pwords.length)]
  guard_cs0 herr0M, _hmagB
  c0_hstraight
  generalize hnVarsDef : ((pwords[0]'(by omega)) >>> (OfNat.ofNat 32 : Nat)) = nVarsBv
  let nHypsBv := pwords[1]'(by omega)
  guard_cs0 herr0M, hnvNzB; guard_cs0 herr0M, hnvMaxB
  guard_cs0 herr0M, hnhNzB; guard_cs0 herr0M, hnhMaxB
  have hnvPos : 1 ≤ nVarsBv.toNat := by
    have hne : nVarsBv ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val] at hnvNzB; exact hnvNzB)
    have : nVarsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hnvMax : nVarsBv.toNat ≤ 65536 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnvMaxB
    have : ¬ 65536 < nVarsBv.toNat := by simpa [BitVec.ult] using hnvMaxB
    omega
  have hnhPos : 1 ≤ nHypsBv.toNat := by
    have hne : nHypsBv ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val] at hnhNzB; exact hnhNzB)
    have : nHypsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hnhMax : nHypsBv.toNat ≤ 65536 := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hnhMaxB
    have : ¬ 65536 < nHypsBv.toNat := by simpa [BitVec.ult] using hnhMaxB
    omega
  refine wp_join_grp_mem (ts := [i64]) (fun (endAb, ()) => endAb.toNat ≤ auxBytes)
    (fun ⟨endAb, ⟨⟩⟩ hendLe => ?_)
    (fun _ hJend => by
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hJend (lpOffBv + lpLenBv, ()) (by dsimp only; rw [hlpAddN]; omega))
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hJend (lcOffBv + lcLenBv, ()) (by dsimp only; rw [hlcAddN]; omega)))
  c0_hstraight
  generalize hvmDef : ((endAb + (7 : Val i64)) &&& ~~~(7 : Val i64)) = vmapOffBv
  guard_cs0 herr0M, hvmapOLeB; guard_cs0 herr0M, hvmapBndB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmapOLeB
    have : ¬ (BitVec.setWidth 64 ch.aux_bytes).toNat < vmapOffBv.toNat := by
      simpa [BitVec.ult] using hvmapOLeB
    rw [bv32_setWidth64_toNat, hauxEq] at this; omega
  have hvmapBnd : auxOff + vmapOffBv.toNat + 4 * (2 + nVarsBv.toNat) ≤ cert.length := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hvmapBndB
    have hsub : (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat = auxBytes - vmapOffBv.toNat :=
      by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
           (by rw [bv32_setWidth64_toNat, hauxEq]; exact hvmapOLe)), bv32_setWidth64_toNat, hauxEq]
    have hsh : (((2 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat =
        4 * (2 + nVarsBv.toNat) := by
      change ((2#64 + nVarsBv) <<< (2 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have : ¬ (BitVec.setWidth 64 ch.aux_bytes - vmapOffBv).toNat <
        (((2 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat := by
      simpa [BitVec.ult] using hvmapBndB
    omega
  have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    dsimp only [auxOff]; rw [← ptr_add_ofNat_assoc, Common.bv64_ofNat_toNat]
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨certPtr, cert, auxOff + vmapOffBv.toNat, _, hvmapPtrEq, hcertFit,
    by change _ + 0 + 4 ≤ _; omega, hmCert0, ?_⟩
  guard_cs0 herr0M, _hvm0B
  have hnv1N : (nVarsBv + (1 : Val i64)).toNat = nVarsBv.toNat + 1 := by
    change (nVarsBv + 1#64).toNat = _
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmValVm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ F)) m := by
    have h1 := hm; rw [cpcWorkAt_eq_cs] at h1; framecalc using h1
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValVmap
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws.state, vmapOffBv.toNat, _,
    hctx, hstEq, by rw [hnv1N]; change 1 ≤ _; omega, by rw [hnv1N]; omega, by decide,
    hvmapPtrEq, by rw [hnv1N, show 1 + (nVarsBv.toNat + 1) = 2 + nVarsBv.toNat by omega]
                   exact hvmapBnd,
    hmValVm, fun rvm hrvm01 hrvmOk => ?_⟩
  guard_cs0 herr0M, hrvmNzB
  have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat,
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int := by
    have h1 := hrvmOk (hrvm01.resolve_left
      (of_decide_eq_false (by dsimp only [Arg.val] at hrvmNzB; exact hrvmNzB)))
    simpa only [hnv1N, show (1 : Val i64).toNat = 1 from rfl,
      show (0 : Val i64) = 0#64 from rfl,
      show nVarsBv.toNat + 1 - 1 = nVarsBv.toNat by omega, ↓reduceIte] using h1
  c0_hstraight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight
  refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstWLen, hstScr]
  have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat =
      (remScr / 8) * 8 := by
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    have hsub : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltScr]; exact hscrOffLe)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltScr]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_grp_mem (ts := [i64])
    (fun (sw, ()) => sw.toNat ≤ remScr ∧ sw.toNat ≤ 0x40000000)
    (fun ⟨swBv, ⟨⟩⟩ ⟨hswLe, hswCap⟩ => ?_)
    (fun _ hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          c0_hfast_nogrp_nobound
          have h : 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB
            simpa [BitVec.ult] using hgtB
          rw [hrawSw] at h
          exact hJsw (0x40000000#64, ())
            ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.div_mul_le_self remScr 8)), Nat.le_refl _⟩)
        (fun hleB => by
          c0_hfast_nogrp_nobound
          have h : ¬ 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat := by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB
            simpa [BitVec.ult] using hleB
          exact hJsw (_, ()) ⟨by rw [hrawSw]; exact Nat.div_mul_le_self remScr 8,
            Nat.le_of_not_lt h⟩))
  guard_cs0 herr0M, hswMinB
  have hscrMin : 8 * (nVarsBv.toNat + 1) + 64 ≤ remScr := by
    dsimp only [Arg.val] at hswMinB
    have hneed : (((nVarsBv + (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)) +
        (64 : Val i64)).toNat = 8 * (nVarsBv.toNat + 1) + 64 := by
      have hnv1N' : (nVarsBv + 1#64).toNat = nVarsBv.toNat + 1 := hnv1N
      change (((nVarsBv + 1#64) <<< (3 : Nat)) + 64#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hnv1N', Nat.shiftLeft_eq,
        show (64#64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have : ¬ swBv.toNat < 8 * (nVarsBv.toNat + 1) + 64 := by
      rw [← hneed]; simpa [BitVec.ult] using hswMinB
    omega
  have hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64 := by
    have := workPtr.isLt; have := workLen.isLt
    have hscrLe : wl.scratchOff ≤ workLen.toNat := hscrOffLe
    change (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hlpEnd : auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length := by omega
  have hlcEnd : auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length := by omega
  obtain ⟨Rlia, hpbL, hcbL, hmLia, hUnfLia⟩ :=
    lia_mem_pack hlpPtrEq hlcPtrEq hlpEnd hlcEnd hdisj hcertFit hscrFit hswLe hm
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLia
  refine ⟨_, _, Rlia, hpbL.symm, hcbL.symm,
    by rw [hpbL]; omega, by rw [hcbL]; omega, by omega, hmLia,
    fun rLia m1 hrLia01 hm1 hrLiaOk => ?_⟩
  have hm1Inv : InvMem m1 := hUnfLia m1 hm1
  guard_cs0 (herr0 m1 hm1Inv), hrLia1B
  have hrLia1 : rLia = 1#64 :=
    bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hrLia1B; exact hrLia1B)
  obtain ⟨wsP, nVars0, hyps, hwsPBo, hparseP, hunsat⟩ := hrLiaOk hrLia1
  have hwsPEq : wsP = pwords := by
    apply bytesOf64_inj_crp
    rw [bytesOf_i64_eq_bytes64_cs, bytesOf_i64_eq_bytes64_cs, hwsPBo]; exact hpwordsBo.symm
  rw [hwsPEq] at hparseP
  -- Unpack `Cutsat.parseProbW pwords = some (nVars0, hyps)`
  have hprobUnp : nVars0 = nVarsBv.toNat ∧ hyps.length = nHypsBv.toNat ∧
      ∃ endOff, Cutsat.parseHypsW pwords nVarsBv.toNat 2 nHypsBv.toNat = some (hyps, endOff) := by
    unfold Cutsat.parseProbW at hparseP
    simp only [hpwords2, ↓reduceIte] at hparseP
    split at hparseP
    · cases hph : Cutsat.parseHypsW pwords ((pwords.getD 0 0#64).toNat / 2 ^ 32)
          2 (pwords.getD 1 0#64).toNat with
      | none => rw [hph] at hparseP; cases hparseP
      | some pr =>
        rcases pr with ⟨hs, eo⟩
        rw [hph] at hparseP; simp only [Option.some.injEq, Prod.mk.injEq] at hparseP
        rcases hparseP with ⟨hnvEq, rfl⟩
        have hgd0 : (pwords.getD 0 0#64).toNat / 2 ^ 32 = nVarsBv.toNat := by
          rw [← hnVarsDef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]
          change _ = ((pwords[0]'(by omega)) >>> (32 : Nat)).toNat
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hgd1 : pwords.getD 1 0#64 = nHypsBv := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hgd0] at hnvEq hph; rw [hgd1] at hph
        exact ⟨hnvEq.symm, parseHypsW_len pwords nVarsBv.toNat 2 nHypsBv.toNat hs eo hph, eo, hph⟩
    · cases hparseP
  rcases hprobUnp with ⟨hnv0Eq, hhypsLen, endOff, hparseAll⟩
  subst hnv0Eq
  have hpwordsBvN : (lpLenBv >>> (OfNat.ofNat 3 : Nat)).toNat = pwords.length := by
    change (lpLenBv >>> (3 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 nVarsBv.toNat
  step_cs_justify_hyps pwords, nVarsBv, nHypsBv, hyps, hhypsLen, endOff, InvMem, d, premTerms, s,
    vmapTids,
    m1, hpwords2, hm1Inv, hparseAll, Q, herr0, certPtr, cert, in0Ptr, in0, workPtr, wl, remScr,
    ws, F, hAux64, auxOff, lpOffBv, hlpPtrEq, hcertFit, hpwordsBnd, hpwordsBo', hJust, wfMode,
    in0Len, certLen, workLen, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos, vmapOffBv,
    hstepPtr, hactCopy, hnvPos, hnvMax, hvmapPtrEq, hvmapBnd, hscrMin, hQ, hopcLia, hsFl1,
    hvmapOk, hparseP, hunsat

/-! ## 4. Top-Level Entrypoints `cpc_check_phase1_core_bytes_wp` &
  `cpc_check_sundance_core_bytes_wp` -/

theorem cpc_check_phase1_core_bytes_wp (Γ : Env) (R0 : RawStepRulePred)
    (hValDag : Γ.Has "cpc_validate_dag" cpcValidateDagSpec)
    (hReplay : Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec R0)) :
    ∀ xs m Q X, cpcCheckPhase1CoreBytesSpec R0 xs m Q X →
      Func.wp Γ Entry.cpc_check_phase1_core_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp Entry.cpc_check_phase1_core_bytes_body
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValDag
  refine ⟨in0, cert, F, hin0Len, hcertLen, hm, fun rD m1 hrD01 hrD0 hrD1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split'
    (fun hzB => by
      have hz : rD = 0#64 := of_decide_eq_true (by dsimp only [Arg.val] at hzB; exact hzB)
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m1 (Or.inl rfl) (hrD0 hz) (fun h => absurd h (by decide)))
    (fun hnzB => ?_)
  have h1 : rD = 1#64 :=
    hrD01.resolve_left (of_decide_eq_false (by dsimp only [Arg.val] at hnzB; exact hnzB))
  rcases hrD1 h1 with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, _, _, ⟨hdagT, hvCert⟩, hmReady⟩
  rcases (DagView.wf_iff_validateTables (d := ⟨p, c⟩)).mp hdwf with ⟨aS, aSy, aN, hvt, _⟩
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplay
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    aS, aSy, aN, F, hdagT, hvCert, hsp, hdc, hvt, hmReady, fun rR m2 hrR01 hm2 hok => ?_⟩
  c0_hfast_nogrp_nobound
  exact hQ rR m2 hrR01 hm2 (fun h1R => ⟨p, rom, c, hsp, hdc, hpwf, hok h1R⟩)

theorem cpc_check_sundance_core_bytes_wp (Γ : Env) (R : BitVec 64 → RawStepRulePred)
    (hValCert : Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec)
    (hCarve : Γ.Has "cpc_carve_work" cpcCarveWorkSpec)
    (hReplayExt : Γ.Has "cpc_replay_loop_ext" (cpcReplayLoopExtSpec R)) :
    ∀ xs m Q X, cpcCheckSundanceCoreBytesSpec (R 7#64) xs m Q X →
      Func.wp Γ Entry.cpc_check_sundance_core_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp Entry.cpc_check_sundance_core_bytes_body
  have hmVal : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (region workPtr workLen.toNat ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValCert
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ F, hin0Len, hcertLen, hmVal,
    fun rC m1 hrC01 hm1 hrC1 => ?_⟩
  have hm1' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m1 :=
    sep_cast hm1 (by ac_rfl)
  c0_hstraight
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide)))
    (fun hnzC => ?_)
  have h1C : rC = 1#64 :=
    hrC01.resolve_left (of_decide_eq_false (by dsimp only [Arg.val] at hnzC; exact hnzC))
  rcases hrC1 h1C with ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdc, _, hdtWf, _⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert := by
    have hvU := hvCertM; unfold RawCertTablesValidMode at hvU
    rcases hvU with ⟨hvP, hcf, htotS, htotSy, htotN, _, _, _⟩
    unfold RawProbValidMode at hvP
    exact ⟨hvP.1.1, hin0Fit, by simp only [↓reduceIte]; exact ⟨hcf, hcertFit, htotS, htotSy, htotN⟩⟩
  rcases rawDagCtx_of_rawCertTablesValidMode hdagT hvCertM hsp hdc with
    ⟨allSorts, allSyms, allNodes, hctx⟩
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCarve
  refine ⟨in0, cert, p, rom, c, F, hin0Len, hcertLen, hdagT, hsp, hdc, hm1',
    fun rW m2 hrW01 hm2_0 hm2_1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split'
    (fun hzW => by
      have hz : rW = 0#64 := of_decide_eq_true (by dsimp only [Arg.val] at hzW; exact hzW)
      c0_hfast_nogrp_nobound; rw [hm2_0 hz]
      exact hQ 0#64 m1 (Or.inl rfl) hm1' (fun h => absurd h (by decide)))
    (fun hnzW => ?_)
  have h1W : rW = 1#64 :=
    hrW01.resolve_left (of_decide_eq_false (by dsimp only [Arg.val] at hnzW; exact hnzW))
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplayExt
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, F, hctx, hm2_1 h1W, fun rR m3 hrR01 hm3 hok => ?_⟩
  c0_hfast_nogrp_nobound
  exact hQ rR m3 hrR01 hm3 (fun h1R => ⟨p, rom, c, hsp, hdc, hdtWf (by decide), hok h1R⟩)

#assert_std3 cpc_match_lia_cutsat_atom_wp
#assert_std3 cpc_check_sub_lia_cutsat_wp
#assert_std3 cpc_check_phase1_core_bytes_wp
#assert_std3 cpc_check_sundance_core_bytes_wp

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
