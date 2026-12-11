/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.SolveEntry`: Master Byte Entrypoint WP Proof (`<= std3`)

Verifies `bwen_vsolv_solve_and_check_bytes` (`bwen_verified_solver.h:918-1052`) against
`bwenVsolvSolveAndCheckBytesSpec`:
1. Bidirectional `work` slab framing via `SolverHelpers.vsolv_work_slab_split` and `BWN1` buffer
   framing via `bwen_parse_prob_bytes`.
2. Certified Fenchel-duality witness (`BwenVsolvBytesWitness`) on return code `1#64`, covering
   direct `bwen_vsolv_solve_core` certification AND post-solve Gap-Safe pin-snapping + re-cert.
3. Unconditional Tier-1 code-level convergence witness (`BwenVsolvConvergeWitness`) across both
   early-certified and max-iters exits, including pin-snapping rollback restoration of `beta`.
4. Full completeness converse guaranteeing `ows.getD 6 0#64 = BitVec.ofNat 64 P.n` on valid
   aligned inputs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Wire, Alignment, Decoding, & Witness Helpers -/

private def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

local macro "clear_dead_joins" : tactic =>
  `(tactic| repeat first
    | clear ‹∀ (_ : PUnit) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val []) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 64]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bits 32]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.float Fmt.d]) (_ : Mem 64), _›
    | clear ‹∀ (_ : Tup Val [Ty.bool]) (_ : Mem 64), _›
    | clear ‹Cont []›
    | clear ‹Cont [Ty.bits 64]›
    | clear ‹Cont [Ty.bits 32]›
    | clear ‹Cont [Ty.float Fmt.d]›
    | clear ‹Cont [Ty.bool]›)

local macro "clear_dead_heaps" : tactic =>
  `(tactic| repeat first
    | clear ‹(_ ⋆ _) _›
    | clear ‹Mem 64›)

private theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

private theorem bytes_eq_of_at_eq {a : BitVec 64} {bs1 bs2 : List UInt8}
    (hlen : bs1.length = bs2.length) (h64 : bs1.length ≤ 2 ^ 64)
    (heq : bs1.At a = bs2.At a) : bs1 = bs2 := by
  have h1 : Mem.loadBytes (bs1.At a) a bs1.length = some bs1 :=
    loadBytes_sep_At (a := a) (bs := bs1) (R := emp) h64 (by rw [sep_emp])
  have h2 : Mem.loadBytes (bs2.At a) a bs2.length = some bs2 :=
    loadBytes_sep_At (a := a) (bs := bs2) (R := emp) (by omega) (by rw [sep_emp])
  rw [heq, hlen] at h1
  exact Option.some.inj (h1.symm.trans h2)

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem bytes64_replicate_zero (k : Nat) :
    bytes64 (List.replicate k 0#64) = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bytes64 (List.replicate k 0#64) = _
    have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0, ih, show 8 * (k + 1) = 8 * k + 8 by omega]
    simp only [List.replicate_succ, List.cons_append, List.nil_append]

private theorem zero_hdr_word6_of_replicate {wb : List UInt8} {ows : List (BitVec 64)}
    (hrep : wb = List.replicate wb.length 0)
    (hows : bytes64 ows = wb.take bwenOutHdrBytes) :
    ows.getD 6 0#64 = 0#64 := by
  have htk : wb.take bwenOutHdrBytes = List.replicate (min bwenOutHdrBytes wb.length) 0 := by
    conv => lhs; rw [hrep]
    exact List.take_replicate
  rw [htk] at hows
  have hlen : 8 * ows.length = min bwenOutHdrBytes wb.length := by
    have h1 := congrArg List.length hows
    rwa [bytes64_length_eq, List.length_replicate] at h1
  have heq : ows = List.replicate ows.length 0#64 :=
    bytes64_inj (by rw [hows, bytes64_replicate_zero, hlen])
  rw [heq]
  by_cases h6 : 6 < ows.length
  · rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem array64_split_null (p : BitVec 64) (ws : List (BitVec 64)) :
    array64 p ws =
      ((if p = 0#64 then emp else array64 p ws) ⋆
       (if p = 0#64 then array64 p ws else emp)) := by
  by_cases h : p = 0#64 <;> simp [h, emp_sep, sep_emp]

private theorem list_eq_of_getD {xs ys : List (BitVec 64)}
    (hlen : xs.length = ys.length)
    (hget : ∀ k, k < xs.length → xs.getD k 0#64 = ys.getD k 0#64) :
    xs = ys := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h1 := hget i hi1
  rwa [GrindCheckers.Common.getD_eq_getElem xs i 0#64 hi1,
    GrindCheckers.Common.getD_eq_getElem ys i 0#64 hi2] at h1

private theorem ptr_add_ne_zero {base : BitVec 64} {off len : Nat}
    (hoffPos : 0 < off) (hoffLt : off < len) (hnoWrap : base.toNat + len < 2 ^ 64) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [bv64_add_toNat base (BitVec.ofNat 64 off) (by rw [toNat_ofNat_lt64 (by omega)]; omega),
    toNat_ofNat_lt64 (by omega)] at h1
  change base.toNat + off = 0 at h1; omega

private theorem dite_none_eq_some {c : Prop} [Decidable c] {α : Type _} {f : c → α} {a : α}
    (h : (if hc : c then some (f hc) else none) = some a) :
    ∃ hc : c, f hc = a := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceDIte] at h; cases h

private theorem decodeProbWords_some_dims {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    (pws.getD 2 0#64).toNat = P.n ∧
    (pws.getD 3 0#64).toNat = P.p ∧
    (pws.getD 4 0#64).toNat = P.ng ∧
    1 ≤ P.n ∧ P.n ≤ bwenMaxDim ∧
    1 ≤ P.p ∧ P.p ≤ bwenMaxDim ∧
    P.ng ≤ P.p ∧
    bwenProbBytesSize P.n P.p P.ng = pws.length * 8 := by
  unfold decodeProbWords buildUnifiedProbFromValidated at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      obtain ⟨_, hPeq⟩ := dite_none_eq_some h
      subst hPeq
      exact ⟨by omega, rfl, rfl, rfl, hhdr.2.2.2.1, hhdr.2.2.2.2.1,
        hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.1,
        hhdr.2.2.2.2.2.2.2.2.2.2.symm⟩
    · cases h

private theorem parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hlenEq : pws.length =
      if ng = 0 then 8 + n * p + n + 5 * p
      else 8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8 + ng := by
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by dsimp only [ng] at h0; omega
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]; dsimp only [n, p, ng] at *; omega
    · have hgt : ps.nGroups.toNat > 0 := by dsimp only [ng] at h0; omega
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [n, p, ng] at *; omega
  have hCoreGe : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    by_cases h0 : ng = 0 <;> simp only [h0, ↓reduceIte] at hlenEq <;>
      dsimp only [n, p, ng] at hlenEq <;> omega
  refine ⟨by rw [hxW]; simp; omega, by rw [hyW]; simp; omega, by rw [hlpW]; simp; omega,
    by rw [hlnW]; simp; omega, by rw [hrhoW]; simp; omega, by rw [hloW]; simp; omega,
    by rw [hhiW]; simp; omega, fun hpos _ => ?_⟩
  have hne0 : ng ≠ 0 := by dsimp only [ng]; omega
  simp only [hne0, ↓reduceIte] at hlenEq
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
  have h2 := bwenAlign8_div8_mul8 (ng * 4)
  have hGpLen : ng + 1 ≤ 2 * (bwenAlign8 ((ng + 1) * 4) / 8) := by
    dsimp only [bwenAlign8] at h1 ⊢; omega
  have hGkLen : ng ≤ 2 * (bwenAlign8 (ng * 4) / 8) := by
    dsimp only [bwenAlign8] at h2 ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hgpW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgkW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgwW, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega

private theorem validatedProb_of_parsed_decode {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hlay : ParsedProbLayout bufPtr pws ps pb)
    (hdec : decodeProbWords pws = some P)
    (hnoWrap : bufPtr.toNat + (bytes64 pws).length < 2 ^ 64) :
    ValidatedProb ps pb P := by
  have hLens := parsedProbLayout_buf_lens hlay
  rw [bytes64_length_eq] at hnoWrap
  rcases hlay with ⟨_, _, _, _, hnE, hpE, hngE, hn1, hnM, hp1, hpM, hngP, hsz, _,
    hpX, hpY, hpLp, hpLn, hpRho, hpLo, hpHi,
    hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  unfold decodeProbWords buildUnifiedProbFromValidated probYOk probNonnegVecOk probBoxOk
    probGrpOk probGPtrFn probGKindOpt probGWFn at hdec
  split at hdec
  · cases hdec
  · dsimp only at hdec
    split at hdec
    · rename_i hge hhdr
      obtain ⟨hval, hPeq⟩ := dite_none_eq_some hdec
      subst hPeq
      have hPn : ps.n.toNat = (pws.getD 2 0#64).toNat := congrArg BitVec.toNat hnE
      have hPp : ps.p.toNat = (pws.getD 3 0#64).toNat := congrArg BitVec.toNat hpE
      have hPng : ps.nGroups.toNat = (pws.getD 4 0#64).toNat := congrArg BitVec.toNat hngE
      have hlenEq : pws.length =
          if ps.nGroups.toNat = 0 then
            8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat
          else
            8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat +
              bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
              bwenAlign8 (ps.nGroups.toNat * 4) / 8 + ps.nGroups.toNat := by
        have hsz' := hsz
        rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
        dsimp only [bwenWireHdrBytes] at hsz'
        by_cases h0 : ps.nGroups.toNat = 0
        · have hngt : ¬(ps.nGroups.toNat > 0) := by omega
          simp only [hngt, ↓reduceIte] at hsz'
          simp only [h0, ↓reduceIte]; omega
        · have hgt : ps.nGroups.toNat > 0 := by omega
          simp only [hgt, ↓reduceIte] at hsz'
          simp only [h0, ↓reduceIte]
          have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
          have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
          omega
      have hCoreGe : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
        by_cases h0 : ps.nGroups.toNat = 0 <;> simp only [h0, ↓reduceIte] at hlenEq <;> omega
      have hnpPos : 1 ≤ ps.n.toNat * ps.p.toNat := Nat.mul_le_mul hn1 hp1
      have hgetSlice : ∀ (off len k : Nat), k < len → off + len ≤ pws.length →
          ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
        intro off len k hk hfit
        rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take,
          List.getElem_drop, getElem_eq_getD pws 0#64 (by omega) rfl]
      have hfinMem : ∀ {m : Nat} {f : Fin m → Bool},
          (List.finRange m).all f = true → ∀ i : Fin m, f i = true :=
        fun h i => (List.all_eq_true.mp h) i (List.mem_finRange i)
      dsimp only [ValidatedProb]
      refine ⟨hPn, hPp, hPng,
        by rw [hpX]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpY]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpLp]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpLn]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpRho]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpLo]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        by rw [hpHi]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
        fun hpos => ?_,
        by rw [hLens.1, hPn, hPp], by rw [hLens.2.1, hPn],
        by rw [hLens.2.2.1, hPp], by rw [hLens.2.2.2.1, hPp],
        by rw [hLens.2.2.2.2.1, hPp], by rw [hLens.2.2.2.2.2.1, hPp],
        by rw [hLens.2.2.2.2.2.2.1, hPp],
        fun hpos => by
          have hl := hLens.2.2.2.2.2.2.2 (by omega) hngP
          rw [hPng] at hl; exact hl,
        fun i j => ?_, fun i => ?_, fun j => ?_, fun hpos => ?_, fun h0 => ?_⟩
      · have hpos' : ps.nGroups.toNat > 0 := by omega
        obtain ⟨hgp, hgk, hgw, _, _, _⟩ := hgPos hpos'
        have hne0 : ps.nGroups.toNat ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hlenEq
        have ha1 : 0 < bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 := by
          unfold bwenAlign8; omega
        have ha2 : 0 < bwenAlign8 (ps.nGroups.toNat * 4) / 8 := by
          unfold bwenAlign8; omega
        refine ⟨by rw [hgp]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
          by rw [hgk]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap,
          by rw [hgw]; exact ptr_add_ne_zero (by omega) (by omega) hnoWrap⟩
      · have hiLt : i.val < ps.n.toNat := by have := i.isLt; omega
        have hjLt : j.val < ps.p.toNat := by have := j.isLt; omega
        have hlt : j.val * ps.n.toNat + i.val < ps.n.toNat * ps.p.toNat := by
          have : (j.val + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at this; omega
        have hlt' : j.val * (pws.getD 2 0#64).toNat + i.val < ps.n.toNat * ps.p.toNat := by
          have := congrArg (fun x => j.val * x + i.val) hPn; omega
        have hw : pb.xWs.getD (j.val * (pws.getD 2 0#64).toNat + i.val) 0#64 =
            pws.getD (8 + j.val * (pws.getD 2 0#64).toNat + i.val) 0#64 := by
          rw [hxW, hgetSlice 8 (ps.n.toNat * ps.p.toNat) _ hlt' (by omega), Nat.add_assoc]
        exact ⟨by rw [hw]; exact hfinMem (hfinMem hval.1 i) j, by rw [hw]⟩
      · have hiLt : i.val < ps.n.toNat := by have := i.isLt; omega
        have hw : pb.yWs.getD i.val 0#64 =
            pws.getD (8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val) 0#64 := by
          rw [hyW, hgetSlice _ ps.n.toNat i.val hiLt (by omega), hPn, hPp]
        exact ⟨by rw [hw]; exact hfinMem hval.2.1 i, by rw [hw]⟩
      · have hjLt : j.val < ps.p.toNat := by have := j.isLt; omega
        let pv := (pws.getD 3 0#64).toNat
        let base := 8 + (pws.getD 2 0#64).toNat * pv + (pws.getD 2 0#64).toNat
        have hwLp : pb.lpWs.getD j.val 0#64 = pws.getD (base + j.val) 0#64 := by
          rw [hlpW, hgetSlice _ ps.p.toNat j.val hjLt (by omega), hPn, hPp]
        have hwLn : pb.lnWs.getD j.val 0#64 = pws.getD (base + pv + j.val) 0#64 := by
          rw [hlnW, hgetSlice _ ps.p.toNat j.val hjLt (by omega), hPn, hPp]
        have hwRh : pb.rhoWs.getD j.val 0#64 = pws.getD (base + pv + pv + j.val) 0#64 := by
          rw [hrhoW, hgetSlice _ ps.p.toNat j.val hjLt (by omega), hPn, hPp]
        let idxLo := base + pv + pv + pv + j.val
        let idxHi := base + pv + pv + pv + pv + j.val
        have hwLo : pb.loWs.getD j.val 0#64 = pws.getD idxLo 0#64 := by
          rw [hloW, hgetSlice _ ps.p.toNat j.val hjLt (by omega), hPn, hPp]
        have hwHi : pb.hiWs.getD j.val 0#64 = pws.getD idxHi 0#64 := by
          rw [hhiW, hgetSlice _ ps.p.toNat j.val hjLt (by omega), hPn, hPp]
        have hlp := Bool.and_eq_true_iff.mp (hfinMem hval.2.2.1 j)
        have hln := Bool.and_eq_true_iff.mp (hfinMem hval.2.2.2.1 j)
        have hrh := Bool.and_eq_true_iff.mp (hfinMem hval.2.2.2.2.1 j)
        have hbx := hfinMem hval.2.2.2.2.2.1 j
        rw [hwLp, hwLn, hwRh, hwLo, hwHi]
        refine ⟨hlp.1, rfl, hln.1, rfl, hrh.1, rfl, ?_, ?_⟩
        · change decodeLoBound (pws.getD idxLo 0#64) =
            some ((decodeLoBound (pws.getD idxLo 0#64)).getD none)
          change (match decodeLoBound (pws.getD idxLo 0#64), decodeHiBound (pws.getD idxHi 0#64)
            with | some l, some h => optBoundLe l h | _, _ => false) = true at hbx
          cases hlo : decodeLoBound (pws.getD idxLo 0#64)
          · rw [hlo] at hbx; cases hbx
          · rfl
        · change decodeHiBound (pws.getD idxHi 0#64) =
            some ((decodeHiBound (pws.getD idxHi 0#64)).getD none)
          change (match decodeLoBound (pws.getD idxLo 0#64), decodeHiBound (pws.getD idxHi 0#64)
            with | some l, some h => optBoundLe l h | _, _ => false) = true at hbx
          cases hlo : decodeLoBound (pws.getD idxLo 0#64) <;>
            cases hhi : decodeHiBound (pws.getD idxHi 0#64)
          · rw [hlo, hhi] at hbx; cases hbx
          · rw [hlo, hhi] at hbx; cases hbx
          · rw [hlo, hhi] at hbx; cases hbx
          · rfl
      · have hpos' : ps.nGroups.toNat > 0 := by omega
        have hne0 : ps.nGroups.toNat ≠ 0 := by omega
        have hne0b : ((pws.getD 4 0#64).toNat == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, ↓reduceIte] at hlenEq
        obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos'
        have ha1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
        have ha2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
        have hgrpAll := (Bool.and_eq_true_iff.mp hval.2.2.2.2.2.2).2
        refine ⟨fun k => ?_, fun g => ?_⟩
        · simp only [hne0b, Bool.false_eq_true, ↓reduceIte]
          have hklt : k.val < ps.nGroups.toNat + 1 := by
            have := k.isLt; unfold UnifiedProb.effNg at this
            simp only [hne0b, Bool.false_eq_true, ↓reduceIte] at this; omega
          rw [hgpW, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hklt,
            ← List.getD_eq_getElem?_getD,
            unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
              (by unfold bwenAlign8 at ha1 ⊢; omega) (by omega), hPn, hPp]
        · simp only [hne0b, Bool.false_eq_true, ↓reduceIte]
          have hglt : g.val < ps.nGroups.toNat := by
            have := g.isLt; unfold UnifiedProb.effNg at this
            simp only [hne0b, Bool.false_eq_true, ↓reduceIte] at this; omega
          let offGK := 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            bwenAlign8 (((pws.getD 4 0#64).toNat + 1) * 4) / 8
          have hgkEq : (pb.gKindWs.getD g.val 0#32).toNat = getU32Word pws offGK g.val := by
            rw [hgkW, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hglt,
              ← List.getD_eq_getElem?_getD,
              unpackU64ToU32_getD_eq_getU32Word pws _ _ g.val
                (by unfold bwenAlign8 at ha2 ⊢; omega) (by omega), hPn, hPp, hPng]
          have hgwEq : pb.gWws.getD g.val 0#64 =
              pws.getD (offGK + bwenAlign8 ((pws.getD 4 0#64).toNat * 4) / 8 + g.val) 0#64 := by
            rw [hgwW, hgetSlice _ ps.nGroups.toNat g.val hglt (by omega), hPn, hPp, hPng]
          have hg := hfinMem hgrpAll g
          have hg1 := Bool.and_eq_true_iff.mp hg
          have hgK := (Bool.and_eq_true_iff.mp hg1.1).2
          have hgW := hg1.2
          simp only [hne0b, Bool.false_eq_true, ↓reduceIte] at hgK hgW
          refine ⟨?_, ?_, by rw [hgwEq]⟩
          · rw [hgkEq]
            change decodeBlockKind (getU32Word pws offGK g.val) =
              some ((decodeBlockKind (getU32Word pws offGK g.val)).getD .bwen)
            change (decodeBlockKind (getU32Word pws offGK g.val)).isSome = true at hgK
            cases hdk : decodeBlockKind (getU32Word pws offGK g.val)
            · rw [hdk] at hgK; cases hgK
            · rfl
          · rw [hgwEq]; exact (Bool.and_eq_true_iff.mp hgW).1
      · have h0b : ((pws.getD 4 0#64).toNat == 0) = true := beq_iff_eq.mpr h0
        dsimp only [UnifiedProb.effNg]
        simp only [h0b, ↓reduceIte, beq_self_eq_true, Option.getD_some, and_self,
          implies_true, and_true]
        exact ⟨trivial, rfl⟩
    · cases hdec

private theorem decodeProbWords_of_parsed_validated_eq {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hpars : ParsedProbLayout bufPtr pws ps pb) (hval : ValidatedProb ps pb P) :
    decodeProbWords pws = some P := by
  obtain ⟨P', hn, hp, hng, hdec, hX, hY, hC, hGp, hGk⟩ :=
    decodeProbWords_of_parsed_validated hpars hval
  have hEq : P' = P := unifiedProb_eq_of_fields hn hp hng hX hY hC hGp hGk
  rwa [hEq] at hdec

private theorem tier1SolveConverges_of_cert_validated {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {betaWs : List (BitVec 64)} {tol Dlo Phi ghi : BitVec 64} {maxIters : Nat}
    (hVal : ValidatedProb ps pb P)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi) :
    Tier1SolveConverges P tol maxIters betaWs := by
  intro hng0 _ _ _ loVal hiVal hlo hhi hcurv _ βstar _ _ _ hstar _ _ _
  exact tier1_obj_sub_le_of_cert_validated hVal hng0 hw loVal hiVal hlo hhi hcurv hstar

private theorem sep_map_exists {α : Type} {P : Mem 64 → Prop} {P' : α → Mem 64 → Prop}
    {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m1, P m1 → ∃ a, P' a m1) (hm : (P ⋆ Q) m) :
    ∃ a, (P' a ⋆ Q) m :=
  sep_ex_l.mp (sep_mono h hm)

/-! ## 2. Struct Framing, Offset Arithmetic, & Rejoin Helpers -/

private theorem bwenVsolvCfgMem_eq_cells (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct) :
    BwenVsolvCfgMem cfgPtr cfg =
      (cell64 cfgPtr cfg.tol ⋆
       cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
       cell (t := i32) (cfgPtr + 16#64) cfg.enableScreen ⋆
       cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆
       cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆
       cell (t := i32) (cfgPtr + 28#64) cfg.reserved) := by
  unfold BwenVsolvCfgMem BwenVsolvCfgStruct.toWords
  change (cell64 cfgPtr cfg.tol ⋆
    (cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
      (cell64 (cfgPtr + 8#64 + 8#64) (u32PairToU64 cfg.enableScreen cfg.checkFreq) ⋆
        (cell64 (cfgPtr + 8#64 + 8#64 + 8#64) (u32PairToU64 cfg.warmStart cfg.reserved) ⋆
          emp)))) = _
  rw [show cfgPtr + 8#64 + 8#64 = cfgPtr + 16#64 by bv_omega,
      show cfgPtr + 16#64 + 8#64 = cfgPtr + 24#64 by bv_omega,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 16#64) cfg.enableScreen cfg.checkFreq,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 24#64) cfg.warmStart cfg.reserved,
      show cfgPtr + 16#64 + 4 = cfgPtr + 20#64 by bv_omega,
      show cfgPtr + 24#64 + 4 = cfgPtr + 28#64 by bv_omega, sep_emp]
  ac_rfl

private theorem bwenVsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
       array64 (stPtr + 72#64)
         [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]

private theorem vsolv_entry_ptrs_eq (workPtr nW pW : BitVec 64)
    (hpM : pW.toNat ≤ bwenMaxDim) :
    let hdrAndOut := bwenOutHdrBytes + pW.toNat * 8 + nW.toNat * 8 + bwenAlign8 pW.toNat
    let bHdrOut : BitVec 64 := (64 : BitVec 64) + pW * 8 + nW * 8 + ((pW + 7) &&& ~~~7)
    let bProbSz : BitVec 64 := ((104 : BitVec 64) + 7) &&& ~~~7
    let bCfgSz : BitVec 64 := ((32 : BitVec 64) + 7) &&& ~~~7
    workPtr + bHdrOut = workPtr + BitVec.ofNat 64 hdrAndOut ∧
    workPtr + bHdrOut + bProbSz = workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ∧
    workPtr + bHdrOut + bProbSz + bCfgSz = workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32) ∧
    workPtr + bHdrOut + 104 = workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ∧
    workPtr + bHdrOut + 104 + 32 = workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32) := by
  have hMax : bwenMaxDim = 1048576 := rfl
  have hap : ((pW + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
      BitVec.ofNat 64 (bwenAlign8 pW.toNat) :=
    bwenAlign8_bv_eq' pW (by omega)
  have h104 : (((104 : BitVec 64) + 7) &&& ~~~7) = (104 : BitVec 64) := rfl
  have h32 : (((32 : BitVec 64) + 7) &&& ~~~7) = (32 : BitVec 64) := rfl
  dsimp only
  rw [hap, h104, h32]
  have h1 : workPtr + ((64 : BitVec 64) + pW * 8 + nW * 8 + BitVec.ofNat 64 (bwenAlign8 pW.toNat)) =
      workPtr + BitVec.ofNat 64
        (bwenOutHdrBytes + pW.toNat * 8 + nW.toNat * 8 + bwenAlign8 pW.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bwenOutHdrBytes,
      Nat.add_mod_mod, Nat.mod_add_mod,
      show BitVec.toNat (64 : BitVec 64) = 64 from rfl,
      show BitVec.toNat (8 : BitVec 64) = 8 from rfl]
  have h2 : workPtr + ((64 : BitVec 64) + pW * 8 + nW * 8 +
        BitVec.ofNat 64 (bwenAlign8 pW.toNat)) + 104 =
      workPtr + BitVec.ofNat 64
        (bwenOutHdrBytes + pW.toNat * 8 + nW.toNat * 8 + bwenAlign8 pW.toNat + 104) := by
    rw [h1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod,
      show BitVec.toNat (104 : BitVec 64) = 104 from rfl]
  have h3 : workPtr + ((64 : BitVec 64) + pW * 8 + nW * 8 +
        BitVec.ofNat 64 (bwenAlign8 pW.toNat)) + 104 + 32 =
      workPtr + BitVec.ofNat 64
        (bwenOutHdrBytes + pW.toNat * 8 + nW.toNat * 8 + bwenAlign8 pW.toNat + 104 + 32) := by
    rw [h2, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod,
      show BitVec.toNat (32 : BitVec 64) = 32 from rfl]
  exact ⟨h1, h2, h3, h2, h3⟩

private theorem vsolv_slab_ptrs_ne_zero {workPtr : BitVec 64} {n p ng wlen : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hneed : bwenVsolvWorkBytes n p ng ≤ wlen)
    (hnoWrap : workPtr.toNat + wlen < 2 ^ 64) :
    let hdrAndOut := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
    workPtr + BitVec.ofNat 64 hdrAndOut ≠ 0#64 ∧
    workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ≠ 0#64 ∧
    workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32) ≠ 0#64 := by
  have hwb := bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hng
  dsimp only [bwenOutHdrBytes, bwenAlign8] at hwb ⊢
  refine ⟨ptr_add_ne_zero (by omega) (by omega) hnoWrap,
    ptr_add_ne_zero (by omega) (by omega) hnoWrap,
    ptr_add_ne_zero (by omega) (by omega) hnoWrap⟩

private abbrev NoC3 (probPtr plen auxPtr alen workPtr wlen : BitVec 64)
    (pb wb : List UInt8) : Prop :=
  workPtr ≠ 0#64 → probPtr ≠ 0#64 →
  workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
  ((workPtr ||| wlen) &&& 7#64) = 0#64 →
  ((probPtr ||| plen) &&& 7#64) = 0#64 →
  (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
  ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = pb → decodeProbWords pws = some P →
    bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length → False

private abbrev SolvePostQ (probPtr plen auxPtr alen workPtr wlen : BitVec 64)
    (pb ab wb : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
    wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
    (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
    (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
    ((∃ ows : List (BitVec 64),
        bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
      wb = List.replicate wb.length 0 →
      workPtr.toNat + wb.length < 2 ^ 64 →
      probPtr.toNat + pb.length < 2 ^ 64 →
      BwenVsolvConvergeWitness pb ab wb') →
    (workPtr ≠ 0#64 → probPtr ≠ 0#64 →
      workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
      ((workPtr ||| wlen) &&& 7#64) = 0#64 → ((probPtr ||| plen) &&& 7#64) = 0#64 →
      (alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64) →
      ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws = pb → decodeProbWords pws = some P →
        bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
        ∃ ows : List (BitVec 64),
          bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
    Q (rc, ()) m'

private def zeroOutHdr : List (BitVec 64) :=
  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64]

private theorem rejoin_unzeroed_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m :=
  hQ 0#64 wb m rfl (Or.inl rfl) hm (fun h => nomatch h)
    (fun ⟨_, hows, hne⟩ hrep _ _ => absurd (zero_hdr_word6_of_replicate hrep hows) hne)
    (fun h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb))

private theorem rejoin_w8_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hm' : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' := by
  have hlen : (zeroOutHdr ++ wws.drop 8).length = wws.length := by simp [zeroOutHdr]; omega
  have hcomb : (array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
      bytes workPtr (bytes64 (zeroOutHdr ++ wws.drop 8)) := by
    rw [← array64_eq_bytes workPtr _ (by omega), array64_append]; rfl
  refine hQ 0#64 (bytes64 (zeroOutHdr ++ wws.drop 8)) m'
    (by rw [bytes64_length_eq, hlen]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ _ _ _ => ?_)
    (fun h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb))
  · have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := sep_cast hm' (by ac_rfl)
    rw [hcomb] at hm1; exact sep_cast hm1 (by ac_rfl)
  · rw [bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at hows
    have heq : ows = zeroOutHdr := bytes64_inj hows
    rw [heq] at hne; exact absurd rfl hne

private abbrev EntryPtrs (workPtr probPtrW cfgPtrW stPtrW : BitVec 64) (n p : Nat) : Prop :=
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  probPtrW = workPtr + BitVec.ofNat 64 off ∧
  cfgPtrW = workPtr + BitVec.ofNat 64 (off + 104) ∧
  stPtrW = workPtr + BitVec.ofNat 64 (off + 104 + 32)

private abbrev FromProbHyp (probPtr workPtr : BitVec 64) (pb : List UInt8)
    (psP : BwenProbStruct) (pbP : ProbBufs) (RprobTail : Mem 64 → Prop) : Prop :=
  let off := bwenOutHdrBytes + psP.p.toNat * 8 + psP.n.toNat * 8 + bwenAlign8 psP.p.toNat
  ∀ m0, (ProbMem (workPtr + BitVec.ofNat 64 off) psP pbP ⋆ RprobTail) m0 →
    (bytes probPtr pb ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) psP ⋆ emp) m0

private abbrev SlabRevRawHyp (workPtr : BitVec 64) (wwsZ : List (BitVec 64))
    (n p ng : Nat) (Rtail : Mem 64 → Prop) : Prop :=
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  ∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
    (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
    hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' →
    (array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
      BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' ⋆
      VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) m' →
    ∃ wb' : List UInt8, wb'.length = wwsZ.length * 8 ∧ bytes workPtr wb' m' ∧
      wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
      (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs

private abbrev SlabRevStateHyp (workPtr : BitVec 64) (wwsZ : List (BitVec 64))
    (n p ng : Nat) (Rtail : Mem 64 → Prop) : Prop :=
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  ∀ (hdrWs' : List (BitVec 64)) (ps' : BwenProbStruct) (cfg' : BwenVsolvCfgStruct)
    (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
    hdrWs'.length = 8 → VsolvBufsWf n p ng st' sb' → VsolvPtrsAt workPtr n p ng st' →
    (array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
      VsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' sb' ⋆ Rtail) m' →
    ∃ wb' : List UInt8, wb'.length = wwsZ.length * 8 ∧ bytes workPtr wb' m' ∧
      wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
      (wb'.drop bwenOutHdrBytes).take (8 * p) = bytes64 sb'.betaWs

private theorem rejoin_slab_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wwsZ : List (BitVec 64)} {n p ng : Nat}
    {ps' : BwenProbStruct} {cfg' : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs}
    {R Rtail : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZL : wwsZ.length * 8 = wb.length) (hwf : VsolvBufsWf n p ng st' sb')
    (hRevRaw : SlabRevRawHyp workPtr wwsZ n p ng Rtail)
    (hm' :
      let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ array64 workPtr zeroOutHdr ⋆
        BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
        BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' ⋆
        VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' := by
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  have hm1 : ((array64 workPtr zeroOutHdr ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) ps' ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (off + 104)) cfg' ⋆
      BwenVsolvStateMem (workPtr + BitVec.ofNat 64 (off + 104 + 32)) st' ⋆
      VsolvWorkArraysMem workPtr n p ng sb' ⋆ Rtail) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [off] at hm' ⊢; exact sep_cast hm' (by ac_rfl)
  obtain ⟨⟨wb', hwbL, htake⟩, hmWb⟩ := sep_map_exists
    (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
        wb'.take bwenOutHdrBytes = bytes64 zeroOutHdr }) => bytes workPtr s.val)
    (fun mW hmW =>
      let ⟨wb', hwbL, hmWb', htake, _⟩ := hRevRaw zeroOutHdr ps' cfg' st' sb' mW rfl hwf hmW
      ⟨⟨wb', hwbL, htake⟩, hmWb'⟩)
    hm1
  refine hQ 0#64 wb' m' (by omega) (Or.inl rfl) (sep_cast hmWb (by ac_rfl)) (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ _ _ _ => ?_)
    (fun h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 h6 h7 pws P hbp hdec hwb))
  rw [htake] at hows; have heq : ows = zeroOutHdr := bytes64_inj hows
  rw [heq] at hne; exact absurd rfl hne

private theorem finish_solve_and_check {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {ps : BwenProbStruct} {pbP : ProbBufs} {cfg : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {finalCert : Bool}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZL : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws ps pbP)
    (hneed : bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wb.length)
    (htolEq : cfg.tol = vsolvEffTolBits aws)
    (hmaxEq : bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws)
    (hFromProb : FromProbHyp probPtr workPtr pb ps pbP RprobTail)
    (hRevState : SlabRevStateHyp workPtr wwsZ ps.n.toNat ps.p.toNat ps.nGroups.toNat Rtail)
    (hwf : VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb')
    (hptrs : VsolvPtrsAt workPtr ps.n.toNat ps.p.toNat ps.nGroups.toNat st')
    (hm' :
      let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
      (ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps pbP ⋆ RprobTail ⋆
        array64 workPtr [if finalCert then 1#64 else 0#64, st'.cert.D_lo, st'.cert.P_hi,
          st'.cert.gap_hi, st'.iters, st'.cert.screenedCount, ps.n, ps.p] ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆
        Rtail ⋆ bytes auxPtr ab ⋆ R) m')
    (hCert : finalCert = true →
      ∃ P : UnifiedProb, ValidatedProb ps pbP P ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi)
    (hConv :
      let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
      workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ≠ 0#64 →
      ∀ P : UnifiedProb, ValidatedProb ps pbP P →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) :
    Q (if finalCert then 1#64 else 0#64, ()) m' := by
  let hdrAndOut := bwenOutHdrBytes + ps.p.toNat * 8 + ps.n.toNat * 8 + bwenAlign8 ps.p.toNat
  let hdrWs' : List (BitVec 64) :=
    [if finalCert then 1#64 else 0#64, st'.cert.D_lo, st'.cert.P_hi,
      st'.cert.gap_hi, st'.iters, st'.cert.screenedCount, ps.n, ps.p]
  have hm1 : ((ProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps pbP ⋆ RprobTail) ⋆
      (array64 workPtr hdrWs' ⋆
        BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
        VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆
        Rtail ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [hdrAndOut, hdrWs'] at hm' ⊢; exact sep_cast hm' (by ac_rfl)
  have hm2 := sep_mono hFromProb hm1
  rw [sep_emp] at hm2
  have hm3 : ((array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
      VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆ Rtail) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [hdrAndOut, hdrWs'] at hm2 ⊢; exact sep_cast hm2 (by ac_rfl)
  obtain ⟨⟨wb', hwbL, htake, hbeta⟩, hmWb⟩ := sep_map_exists
    (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
        wb'.take bwenOutHdrBytes = bytes64 hdrWs' ∧
        (wb'.drop bwenOutHdrBytes).take (8 * ps.p.toNat) = bytes64 sb'.betaWs }) =>
      bytes workPtr s.val)
    (fun mW hmW =>
      let ⟨wb', hwbL, hmWb', htake, hbeta⟩ := hRevState hdrWs' ps cfg st' sb' mW rfl hwf hptrs hmW
      ⟨⟨wb', hwbL, htake, hbeta⟩, hmWb'⟩)
    hm3
  have hrc01 : (if finalCert then 1#64 else 0#64) = 0#64 ∨
      (if finalCert then 1#64 else 0#64) = 1#64 := by cases finalCert <;> simp
  refine hQ (if finalCert then 1#64 else 0#64) wb' m' (by omega) hrc01
    (sep_cast hmWb (by ac_rfl)) ?_ ?_ ?_
  · intro hrc1
    have hfc : finalCert = true := by
      cases finalCert
      · exact nomatch hrc1
      · rfl
    obtain ⟨P, hVal, hw⟩ := hCert hfc
    have hdecP := decodeProbWords_of_parsed_validated_eq hLayout hVal
    let hdr : OutHdr := ⟨1#64, st'.cert.D_lo, st'.cert.P_hi, st'.cert.gap_hi,
      st'.iters, st'.cert.screenedCount, ps.n, ps.p⟩
    have hhdrEq : hdrWs' = [1#64, st'.cert.D_lo, st'.cert.P_hi, st'.cert.gap_hi,
        st'.iters, st'.cert.screenedCount, ps.n, ps.p] := by dsimp only [hdrWs']; rw [hfc]; rfl
    refine ⟨pws, aws, hdrWs', sb'.betaWs, P, hdr, hpwsB, hdecP, hawsB, htake.symm,
      by rw [hhdrEq]; exact decodeOutHdr_of_words _ _ _ _ _ _ _ _ [], rfl, hVal.1, hVal.2.1,
      by rw [hwf.1, hVal.2.1], by rw [← hVal.2.1, hbeta], ?_⟩
    rw [← htolEq]; exact hw
  · intro _ _ hwNoWrap hpNoWrap pws' aws' P' hpB' hdecP' haB'
    have hpEq : pws' = pws := bytes64_inj (hpB'.trans hpwsB.symm)
    have haEq : aws' = aws := bytes64_inj (haB'.trans hawsB.symm)
    subst hpEq; subst haEq
    have hVal' : ValidatedProb ps pbP P' :=
      validatedProb_of_parsed_decode hLayout hdecP' (by rwa [hpwsB])
    have hn1 := hLayout.2.2.2.2.2.2.2.1; have hnM := hLayout.2.2.2.2.2.2.2.2.1
    have hp1 := hLayout.2.2.2.2.2.2.2.2.2.1; have hpM := hLayout.2.2.2.2.2.2.2.2.2.2.1
    have hngP := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
    have hcfgNe : workPtr + BitVec.ofNat 64 (hdrAndOut + 104) ≠ 0#64 :=
      (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneed hwNoWrap).2.1
    refine ⟨sb'.betaWs, by rw [hwf.1, hVal'.2.1], by rw [← hVal'.2.1, hbeta], ?_⟩
    rw [← htolEq, ← hmaxEq]; exact hConv hcfgNe P' hVal'
  · intro _ _ _ _ _ _ _ pws' P' hpB' hdecP' _
    have hpEq : pws' = pws := bytes64_inj (hpB'.trans hpwsB.symm)
    subst hpEq
    have hdims := decodeProbWords_some_dims hdecP'
    have hnEq : ps.n = BitVec.ofNat 64 P'.n := by
      apply BitVec.eq_of_toNat_eq
      rw [hLayout.2.2.2.2.1, hdims.2.1, toNat_ofNat_lt64]
      have := hdims.2.2.2.2.2.1; unfold bwenMaxDim at this; omega
    exact ⟨hdrWs', htake.symm, by dsimp only [hdrWs']; exact hnEq⟩

/-! ## 3. View Helpers, Join Invariants, & `bwen_vsolv_solve_and_check_bytes_wp` -/

private def CfgAfterAux (aws : List (BitVec 64)) (cfg : BwenVsolvCfgStruct) : Prop :=
  cfg.tol = vsolvEffTolBits aws ∧ bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws

private theorem vsolvPtrsAt_of_eq {workPtr : BitVec 64} {n p ng : Nat}
    {st st' : BwenVsolvStateStruct} (h : VsolvPtrsAt workPtr n p ng st)
    (h1 : st'.pBeta = st.pBeta) (h2 : st'.pTheta = st.pTheta) (h3 : st'.pScreen = st.pScreen)
    (h4 : st'.pColNorm2 = st.pColNorm2) (h5 : st'.pColNormHi = st.pColNormHi)
    (h6 : st'.pGrpFrob = st.pGrpFrob) (h7 : st'.pR = st.pR) (h8 : st'.pWork2n = st.pWork2n)
    (h9 : st'.pBetaPrev = st.pBetaPrev) (h10 : st'.pBetaTmp = st.pBetaTmp)
    (h11 : st'.pRTmp = st.pRTmp) :
    VsolvPtrsAt workPtr n p ng st' := by
  rcases h with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
  exact ⟨h1.trans p1, h2.trans p2, h3.trans p3, h4.trans p4, h5.trans p5, h6.trans p6,
    h7.trans p7, h8.trans p8, h9.trans p9, h10.trans p10, h11.trans p11⟩

private abbrev stWords (st : BwenVsolvStateStruct) : List (BitVec 64) :=
  [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo, st.cert.tmp_hi,
   st.cert.certified, st.cert.screenedCount, st.cert.errCode, st.pBeta, st.pTheta, st.pScreen,
   st.pColNorm2, st.pColNormHi, st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp,
   st.pRTmp, st.iters]

private abbrev stTailArr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 (stPtr + 72#64)
    [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]

private theorem vsolv_st_words_eq (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st = array64 stPtr (stWords st) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords stWords
  simp only [List.cons_append, List.nil_append]

private theorem aux_theta_base_eq (auxPtr pW : BitVec 64) (hpM : pW.toNat ≤ bwenMaxDim) :
    auxPtr + 24#64 + pW * 8#64 = auxPtr + BitVec.ofNat 64 (8 * (3 + pW.toNat)) := by
  have hMax : bwenMaxDim = 1048576 := rfl
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vsolv_split_screen (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct),
      VsolvStateMem stPtr { st with cert := out' } { sb with scrBs := scrBs' } =
        (array64 st.pTheta sb.thetaWs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
          array (t := i8) st.pScreen scrBs' ⋆ BwenCertOutMem stPtr out' ⋆ Rf) := by
  refine ⟨stTailArr stPtr st ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun scrBs' out' => ?_⟩
  unfold VsolvStateMem; rw [bwenVsolvStateMem_split_cert]; ac_rfl

private theorem vsolv_split_checkVal (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct),
      VsolvStateMem stPtr { st with cert := out' } { sb with w2nWs := w2nWs' } =
        (array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
          array64 st.pWork2n w2nWs' ⋆ BwenCertOutMem stPtr out' ⋆ Rf) := by
  refine ⟨stTailArr stPtr st ⋆ array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun w2nWs' out' => ?_⟩
  unfold VsolvStateMem; rw [bwenVsolvStateMem_split_cert]; ac_rfl

private theorem vsolv_split_refr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (rWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with rWs := rWs' } =
        (array64 st.pBeta sb.betaWs ⋆ array64 st.pR rWs' ⋆ Rf) := by
  refine ⟨BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, fun rWs' => ?_⟩
  unfold VsolvStateMem; ac_rfl

private theorem vsolv_split_rescale (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (thWs' : List (BitVec 64)) (out' : BwenCertOutStruct),
      VsolvStateMem stPtr { st with cert := out' } { sb with thetaWs := thWs' } =
        ((if st.pBeta = 0#64 then emp else array64 st.pBeta sb.betaWs) ⋆
          array64 st.pR sb.rWs ⋆ array64 st.pTheta thWs' ⋆ BwenCertOutMem stPtr out' ⋆ Rf) := by
  refine ⟨(if st.pBeta = 0#64 then array64 st.pBeta sb.betaWs else emp) ⋆ stTailArr stPtr st ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, fun thWs' out' => ?_⟩
  unfold VsolvStateMem; dsimp only; rw [bwenVsolvStateMem_split_cert]
  conv => lhs; rw [array64_split_null st.pBeta sb.betaWs]
  ac_rfl

private theorem vsolv_split_bprev_scr (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
      VsolvStateMem stPtr st { sb with betaPrevWs := bpWs, scrBs := scrBs } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pBetaPrev bpWs ⋆
          array (t := i8) st.pScreen scrBs ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun bpWs scrBs => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; ac_rfl

private theorem vsolv_split_rollback (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (betaWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with betaWs := betaWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta betaWs' ⋆
          array64 st.pBetaPrev sb.betaPrevWs ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, fun betaWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; ac_rfl

private theorem vsolv_split_beta (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (betaWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with betaWs := betaWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta betaWs' ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun betaWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; ac_rfl

private theorem vsolv_split_theta (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (thWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with thetaWs := thWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pTheta thWs' ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pBeta sb.betaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun thWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; ac_rfl

private def PostSolveInv (workPtr auxPtr probPtrW cfgPtrW stPtrW : BitVec 64)
    (ab : List UInt8) (ps : BwenProbStruct) (pbP : ProbBufs) (cfg : BwenVsolvCfgStruct)
    (R RprobTail Rtail : Mem 64 → Prop) (finalCert : Bool) (m : Mem 64) : Prop :=
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  ∃ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs),
    VsolvPtrsAt workPtr n p ng st' ∧
    VsolvBufsWf n p ng st' sb' ∧
    (ProbMem probPtrW ps pbP ⋆ RprobTail ⋆ array64 workPtr zeroOutHdr ⋆
      BwenVsolvCfgMem cfgPtrW cfg ⋆ VsolvStateMem stPtrW st' sb' ⋆
      Rtail ⋆ bytes auxPtr ab ⋆ R) m ∧
    (finalCert = true →
      ∃ P : UnifiedProb, ValidatedProb ps pbP P ∧
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) ∧
    (cfgPtrW ≠ 0#64 →
      ∀ P : UnifiedProb, ValidatedProb ps pbP P →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs)

private theorem vsolv_eff_tol_ge8 {aws : List (BitVec 64)} (h1 : 1 ≤ aws.length) :
    aws.getD 0 0#64 = vsolvEffTolBits aws := by
  unfold vsolvEffTolBits; simp only [h1, ↓reduceIte]

private theorem vsolv_eff_tol_lt8 {aws : List (BitVec 64)} (h0 : aws.length = 0) :
    vsolvDefaultTolBits = vsolvEffTolBits aws := by
  unfold vsolvEffTolBits; rw [h0]; rfl

private theorem vsolv_eff_max_lt16 {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (hlt : aws.length < 2) (hmi : cfg.maxIters = 5000#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  have hge : ¬(2 ≤ aws.length) := by omega
  simp only [hmi, hge, ↓reduceIte]; rfl

private theorem vsolv_eff_max_ge16_pos {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (h2 : 2 ≤ aws.length) (hpos : (0#64 : BitVec 64) < aws.getD 1 0#64)
    (hmi : cfg.maxIters = aws.getD 1 0#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  have hne : aws.getD 1 0#64 ≠ 0#64 := by
    intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
  simp only [hmi, h2, hne, ↓reduceIte]

private theorem vsolv_eff_max_ge16_zero {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (h2 : 2 ≤ aws.length) (h0 : aws.getD 1 0#64 = 0#64)
    (hmi : cfg.maxIters = 5000#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  simp only [hmi, h2, h0, ↓reduceIte]; rfl

private c0_subexpr! postParseSub from bwen_vsolv_solve_and_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
   to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! postInitSub from postParseSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_call "bwen_vsolv_init_state", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! postSolveSub from postInitSub at
  [to_group 1, body 0, to_call "bwen_vsolv_solve_core", callSkip 1]

private c0_subexpr! epilogueSub from postSolveSub at
  [to_group 1, body 0]

private c0_subexpr! pinFallbackSub from postSolveSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_call "bwen_cert_screen", callSkip 1, to_group 1, entry,
   to_call "bwen_vsolv_apply_screen_pins", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_call "bwen_check_cert_validated", callSkip 1, to_jnz 1, jnzF]

private theorem vsolv_open_hdr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop,
      VsolvStateMem stPtr st sb = (array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, ?_⟩
  unfold VsolvStateMem OpaqueFrame stWords; rw [vsolv_st_words_eq]; ac_rfl

local macro "TailMem" w:term:max a:term:max ab:term:max r:term:max rp:term:max rt:term:max :
    term =>
  `($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)

local macro "CfgSt" w:term:max a:term:max pw:term:max cw:term:max sw:term:max ab:term:max
    ps:term:max pb:term:max cfg:term:max st:term:max sb:term:max r:term:max rp:term:max
    rt:term:max m:term:max : term =>
  `((ProbMem $pw $ps $pb ⋆ BwenVsolvCfgMem $cw $cfg ⋆ VsolvStateMem $sw $st $sb ⋆
    ($rp ⋆ array64 $w zeroOutHdr ⋆ $rt ⋆ bytes $a $ab ⋆ $r)) $m)

private theorem vsolv_open_st_rd {stPtr : BitVec 64} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R1 R2 R3 : Mem 64 → Prop} {m : Mem 64}
    (hm : (R1 ⋆ R2 ⋆ VsolvStateMem stPtr st sb ⋆ R3) m) :
    ∃ Rf : Mem 64 → Prop, (array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) m := by
  obtain ⟨Rs, hO⟩ := vsolv_open_hdr stPtr st sb
  exact ⟨R1 ⋆ R2 ⋆ OpaqueFrame Rs ⋆ R3,
    by rw [hO] at hm; unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)⟩

private theorem vsolv_open_cfg_st_rd {cfgPtr stPtr : BitVec 64} {cfg : BwenVsolvCfgStruct}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (R1 ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R2) m) :
    ∃ Rf : Mem 64 → Prop,
      (cell64 cfgPtr cfg.tol ⋆ array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) m := by
  obtain ⟨Rs, hO⟩ := vsolv_open_hdr stPtr st sb
  refine ⟨R1 ⋆ cell64 (cfgPtr + 8#64) cfg.maxIters ⋆
    cell (t := i32) (cfgPtr + 16#64) cfg.enableScreen ⋆
    cell (t := i32) (cfgPtr + 20#64) cfg.checkFreq ⋆
    cell (t := i32) (cfgPtr + 24#64) cfg.warmStart ⋆
    cell (t := i32) (cfgPtr + 28#64) cfg.reserved ⋆ OpaqueFrame Rs ⋆ R2, ?_⟩
  rw [bwenVsolvCfgMem_eq_cells, hO] at hm; unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)

private theorem vsolv_open_st_cfg_rd {cfgPtr stPtr : BitVec 64} {cfg : BwenVsolvCfgStruct}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (R1 ⋆ VsolvStateMem stPtr st sb ⋆ (BwenVsolvCfgMem cfgPtr cfg ⋆ R2)) m) :
    ∃ Rf : Mem 64 → Prop,
      (cell64 cfgPtr cfg.tol ⋆ array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) m :=
  vsolv_open_cfg_st_rd (R1 := R1) (R2 := R2) (sep_cast hm (by ac_rfl))

private theorem epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {R RprobTail Rtail : Mem 64 → Prop} {fcF : Bool} {mEp : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length) (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hEp : PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
      R RprobTail Rtail fcF mEp) :
    wp Γ Q X (epilogueSub workPtr psP.n psP.p stPtrWork fcF) mEp := by
  unfold epilogueSub
  rcases hPtrs with ⟨hPDef, hCDef, hSDef⟩
  rcases hEp with ⟨stF, sbF, hptrsF, hwfF, hmEp, hCertF, hConvF⟩
  obtain ⟨RstF, hStF⟩ := vsolv_open_hdr stPtrWork stF sbF
  have hmEpOpen : (array64 workPtr zeroOutHdr ⋆ array64 stPtrWork (stWords stF) ⋆
      OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
        OpaqueFrame RstF ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mEp := by
    rw [hStF] at hmEp; unfold OpaqueFrame; exact sep_cast hmEp (by ac_rfl)
  dsimp only [zeroOutHdr, stWords] at hmEpOpen
  clear hmEp
  cases fcF <;> (
    sym =>
      fsteps
      tactic =>
        refine finish_solve_and_check hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW.1 hCfgW.2
          hFromProbP hRevStateP hwfF hptrsF ?_ hCertF (fun hne => hConvF (hCDef ▸ hne))
        dsimp only; rw [← hPDef, ← hCDef, ← hSDef, hStF]
        unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc)

private theorem pin_fallback_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    {workPtr auxPtr probPtrWork cfgPtrWork stPtrWork jExit : BitVec 64}
    {ab : List UInt8} {psP : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb}
    {cfgW : BwenVsolvCfgStruct} {st4 : BwenVsolvStateStruct} {sb2 sb6 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {Js2 : Tup Cont [[Ty.bool, i64]]} {m6 : Mem 64}
    (hVal : ValidatedProb psP pbP P)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st4)
    (hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6)
    (hbp6 : sb6.betaPrevWs = sb2.betaWs) (hsb2L : sb2.betaWs.length = psP.p.toNat)
    (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4 sb6
      R RprobTail Rtail m6)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P', ValidatedProb psP pbP P' →
      Tier1SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs)
    (hConvCert : ∀ (bWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
      UnifiedCertWitness P bWs cfgW.tol Dlo Phi ghi →
      ∀ P', ValidatedProb psP pbP P' →
        Tier1SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs)
    (hJs2 : ∀ (fc : Bool) (j' : BitVec 64) (m : Mem 64),
      PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
        R RprobTail Rtail fc m → Js2.1 (fc, j', ()) m) :
    wp Γ Q X (pinFallbackSub psP.p probPtrWork cfgPtrWork stPtrWork jExit Js2) m6 := by
  unfold pinFallbackSub
  have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
  have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
  obtain ⟨_, hm6Rd⟩ := vsolv_open_st_rd hm6P; dsimp only [stWords] at hm6Rd
  sym =>
    fsteps
    ftactic =>
      clear hm6Rd
      obtain ⟨Rrf, hRf⟩ := vsolv_split_refr stPtrWork st4 sb6
      have hm6Rf : (ProbMem probPtrWork psP pbP ⋆ array64 st4.pBeta sb6.betaWs ⋆
          array64 st4.pR sb6.rWs ⋆ (Rrf ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
            TailMem workPtr auxPtr ab R RprobTail Rtail)) m6 := by
        rw [hRf sb6.rWs] at hm6P; exact sep_cast hm6P (by ac_rfl)
      refine head_wp_call (vs := (probPtrWork, st4.pBeta, st4.pR, ())) rfl
        (hRefr (probPtrWork, st4.pBeta, st4.pR, ()) m6 _ X
          ⟨psP, pbP, P, sb6.betaWs, sb6.rWs, _, hm6Rf, hVal, hwf6.1, hwf6.2.2.2.2.2.2.1,
            fun rWs1 m7 hr1L hm7 _ => ?_⟩)
      let sb7 : VsolvBufs := { sb6 with rWs := rWs1 }
      have hwf7 : VsolvBufsWf P.n P.p P.ng st4 sb7 :=
        ⟨hwf6.1, hwf6.2.1, hwf6.2.2.1, hwf6.2.2.2.1, hwf6.2.2.2.2.1, hwf6.2.2.2.2.2.1, hr1L,
         hwf6.2.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.2.1, hwf6.2.2.2.2.2.2.2.2.2.1,
         hwf6.2.2.2.2.2.2.2.2.2.2⟩
      have hm7P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st4 sb7
          R RprobTail Rtail m7 := by rw [hRf rWs1]; exact sep_cast hm7 (by ac_rfl)
      clear hm7
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group
            (fun (xs : Tup Val [.bool]) m =>
              ∃ (stR : BwenVsolvStateStruct) (sbR : VsolvBufs),
                VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stR ∧
                VsolvBufsWf P.n P.p P.ng stR sbR ∧ sbR.betaPrevWs = sb2.betaWs ∧
                CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stR sbR
                  R RprobTail Rtail m ∧
                (xs.1 = true → UnifiedCertWitness P sbR.betaWs cfgW.tol
                  stR.cert.D_lo stR.cert.P_hi stR.cert.gap_hi))
            (fun _ ⟨fc2, ⟨⟩⟩ mR hR => ?_) (fun _Jr hJr => ?_)
          · rcases hR with ⟨stR, sbR, hptrsR, hwfR, hbpR, hmR, hCertR⟩
            have hwfRP : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stR sbR := by
              rwa [hPn, hPp, hPng]
            cases fc2
            rotate_left 1
            · sym =>
                fsteps
                tactic =>
                  refine hJs2 true jExit _ ⟨stR, sbR, hptrsR, hwfRP, sep_cast hmR (by ac_rfl),
                    fun _ => ⟨P, hVal, hCertR rfl⟩,
                    fun _ => hConvCert sbR.betaWs _ _ _ (hCertR rfl)⟩
            obtain ⟨Rrb, hRb⟩ := vsolv_split_rollback stPtrWork stR sbR
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun (_ : Tup Val [i64]) m =>
                    PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
                      R RprobTail Rtail false m)
                  (fun _ ⟨jFin, ⟨⟩⟩ mFin hFin => hJs2 false jFin mFin hFin) (fun _Jrb hJrb => ?_)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                        ∃ bL : List (BitVec 64), bL.length = psP.p.toNat ∧
                          (∀ k, k < j.toNat → bL.getD k 0#64 = sb2.betaWs.getD k 0#64) ∧
                          CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stR
                            { sbR with betaWs := bL } R RprobTail Rtail ml)
                      (fun (j, ()) _ => psP.p.toNat - j.toNat)
                      (fun J4 hJ4 => ?_) (fun J4 (j, ()) ml hinv4 ih4 => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨Nat.zero_le _, sbR.betaWs, hwfRP.1,
                            fun _ hk => absurd hk (Nat.not_lt_zero _), hmR⟩
                    · rcases hinv4 with ⟨hjLe, bL, hbL, hbEq, hml⟩
                      have hmlO : (array64 stPtrWork (stWords stR) ⋆ array64 stR.pBeta bL ⋆
                          array64 stR.pBetaPrev sb2.betaWs ⋆
                          OpaqueFrame (ProbMem probPtrWork psP pbP ⋆
                            BwenVsolvCfgMem cfgPtrWork cfgW ⋆ OpaqueFrame Rrb ⋆
                            TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                        rw [hRb bL, hbpR] at hml; unfold OpaqueFrame stWords
                        exact sep_cast hml (by ac_rfl)
                      dsimp only [stWords] at hmlO; clear hml
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            rw [bv64_add1_toNat j (by omega)]; omega
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            have hj1 := bv64_add1_toNat j (by omega)
                            refine ⟨by rw [hj1]; omega,
                              bL.set j.toNat (sb2.betaWs[j.toNat]'(by omega)), by simp [hbL],
                              ?_, ?_⟩
                            · intro k hk; rw [hj1] at hk
                              by_cases hkj : k = j.toNat
                              · subst hkj
                                rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                    (by simp [hbL]; omega),
                                  List.getElem_set_self,
                                  GrindCheckers.Common.getD_eq_getElem sb2.betaWs _ _
                                    (by rw [hsb2L]; omega)]
                              · rw [GrindCheckers.Common.getD_eq_getElem _ _ _
                                    (by simp [hbL]; omega),
                                  List.getElem_set_ne (by omega),
                                  ← GrindCheckers.Common.getD_eq_getElem _ _ _ (by omega)]
                                exact hbEq k (by omega)
                            · rw [hRb _, hbpR]; unfold OpaqueFrame at *
                              dsimp only [stWords] at *; framecalc
                        · tactic =>
                            have hbFull : bL = sb2.betaWs :=
                              list_eq_of_getD (by rw [hbL, hsb2L]) fun k hk => hbEq k (by omega)
                            subst hbFull
                            let sbFin : VsolvBufs := { sbR with betaWs := sb2.betaWs }
                            have hwfFin : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                                stR sbFin :=
                              ⟨hsb2L, hwfRP.2.1, hwfRP.2.2.1, hwfRP.2.2.2.1, hwfRP.2.2.2.2.1,
                               hwfRP.2.2.2.2.2.1, hwfRP.2.2.2.2.2.2.1, hwfRP.2.2.2.2.2.2.2.1,
                               hwfRP.2.2.2.2.2.2.2.2.1, hwfRP.2.2.2.2.2.2.2.2.2.1,
                               hwfRP.2.2.2.2.2.2.2.2.2.2⟩
                            refine ⟨stR, sbFin, hptrsR, hwfFin, ?_, (fun h => nomatch h), hconv2⟩
                            rw [hRb sb2.betaWs, hbpR]; unfold OpaqueFrame at hmlO
                            dsimp only [sbFin] at *; exact sep_cast hmlO (by ac_rfl)
          · obtain ⟨_, hm7Rd'⟩ := vsolv_open_st_rd hm7P
            dsimp only [stWords] at hm7Rd'
            sym =>
              fsteps
              ftactic =>
                clear hm7Rd'
                obtain ⟨Rrs, hRs⟩ := vsolv_split_rescale stPtrWork st4 sb7
                have hm7Rs : (ProbMem probPtrWork psP pbP ⋆
                    (if st4.pBeta = 0#64 then emp else array64 st4.pBeta sb7.betaWs) ⋆
                    array64 st4.pR sb7.rWs ⋆ array64 st4.pTheta sb7.thetaWs ⋆
                    BwenCertOutMem stPtrWork st4.cert ⋆
                    (Rrs ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                      TailMem workPtr auxPtr ab R RprobTail Rtail)) m7 := by
                  rw [hRs sb7.thetaWs st4.cert] at hm7P; exact sep_cast hm7P (by ac_rfl)
                refine head_wp_call
                  (vs := (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ())) rfl
                  (hRescale (probPtrWork, st4.pBeta, st4.pR, st4.pTheta, stPtrWork, ()) m7 _ X
                    ⟨psP, pbP, P, sb7.betaWs, sb7.rWs, sb7.thetaWs, st4.cert, _, hm7Rs, hVal,
                      fun _ => hwf7.1, hwf7.2.2.2.2.2.2.1, hwf7.2.1,
                      fun okR th1 out5 m8 hth1L hm8 _ => ?_⟩)
                let st5 : BwenVsolvStateStruct := { st4 with cert := out5 }
                let sb8 : VsolvBufs := { sb7 with thetaWs := th1 }
                have hwf8 : VsolvBufsWf P.n P.p P.ng st5 sb8 :=
                  ⟨hwf7.1, hth1L, hwf7.2.2.1, hwf7.2.2.2.1, hwf7.2.2.2.2.1, hwf7.2.2.2.2.2.1,
                   hwf7.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.2.1,
                   hwf7.2.2.2.2.2.2.2.2.2.1, hwf7.2.2.2.2.2.2.2.2.2.2⟩
                have hm8P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
                    st5 sb8 R RprobTail Rtail m8 := by
                  rw [hRs th1 out5]; exact sep_cast hm8 (by ac_rfl)
                clear hm8
                cases okR
                · sym =>
                    fsteps
                    tactic => exact ⟨st5, sb8, hptrs2, hwf8, hbp6, hm8P, fun h => nomatch h⟩
                obtain ⟨_, hm8Rd⟩ := vsolv_open_cfg_st_rd hm8P
                dsimp only [stWords] at hm8Rd
                sym =>
                  fsteps
                  ftactic =>
                    clear hm8Rd
                    obtain ⟨Rcc2, hCc2⟩ := vsolv_split_checkVal stPtrWork st5 sb8
                    have hm8CC : (ProbMem probPtrWork psP pbP ⋆ array64 st5.pBeta sb8.betaWs ⋆
                        array64 st5.pTheta sb8.thetaWs ⋆ array64 st5.pWork2n sb8.w2nWs ⋆
                        BwenCertOutMem stPtrWork st5.cert ⋆ (Rcc2 ⋆
                          BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                          TailMem workPtr auxPtr ab R RprobTail Rtail)) m8 := by
                      rw [hCc2 sb8.w2nWs st5.cert] at hm8P; exact sep_cast hm8P (by ac_rfl)
                    refine head_wp_call
                      (vs := (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n,
                        stPtrWork, ())) rfl
                      (hCheckVal (probPtrWork, st5.pBeta, st5.pTheta, cfgW.tol, st5.pWork2n,
                        stPtrWork, ()) m8 _ X
                        ⟨psP, pbP, P, sb8.betaWs, sb8.thetaWs, sb8.w2nWs, st5.cert, _, hm8CC, hVal,
                          hwf8.1, hwf8.2.1, hwf8.2.2.2.2.2.2.2.1,
                          fun okC2 w2n2 out6 m9 hw2n2L hm9 hokC2 => ?_⟩)
                    let st6 : BwenVsolvStateStruct := { st5 with cert := out6 }
                    let sb9 : VsolvBufs := { sb8 with w2nWs := w2n2 }
                    have hwf9 : VsolvBufsWf P.n P.p P.ng st6 sb9 :=
                      ⟨hwf8.1, hwf8.2.1, hwf8.2.2.1, hwf8.2.2.2.1, hwf8.2.2.2.2.1,
                       hwf8.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.1, hw2n2L, hwf8.2.2.2.2.2.2.2.2.1,
                       hwf8.2.2.2.2.2.2.2.2.2.1, hwf8.2.2.2.2.2.2.2.2.2.2⟩
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨st6, sb9, hptrs2, hwf9, hbp6, ?_, fun h1 => (hokC2 h1).2.2.2.2.2⟩
                        rw [hCc2 w2n2 out6]; exact sep_cast hm9 (by ac_rfl)

private theorem post_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfgW : BwenVsolvCfgStruct}
    {st2 : BwenVsolvStateStruct} {sb2 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {fc : Bool} {m3 : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hpM : psP.p.toNat ≤ bwenMaxDim) (hCfgW : CfgAfterAux aws cfgW)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2)
    (hwf2 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 sb2)
    (hm3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st2 sb2
      R RprobTail Rtail m3)
    (hok2 : fc = true →
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P sb2.betaWs cfgW.tol st2.cert.D_lo st2.cert.P_hi st2.cert.gap_hi)
    (hconv2 : cfgPtrWork ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb psP pbP P →
      Tier1SolveConverges P cfgW.tol (bwenVsolvMaxItersEff cfgW) sb2.betaWs) :
    wp Γ Q X (postSolveSub workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork fc) m3 := by
  unfold postSolveSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (xs : Tup Val [.bool]) m =>
          PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
            R RprobTail Rtail xs.1 m)
        (fun _ ⟨fcF, ⟨⟩⟩ mEp hEp => ?_) (fun Jep hJep => ?_)
      · fsplit_wp (epilogue_wp hQ hwwsZ8 hpwsB hawsB hLayout hneedP hCfgW hPtrs
          hFromProbP hRevStateP hEp)
      · have hPostInit : PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
            cfgW R RprobTail Rtail fc m3 :=
          ⟨st2, sb2, hptrs2, hwf2, sep_cast hm3 (by ac_rfl), hok2, hconv2⟩
        cases fc
        · sym => fsteps; tactic => exact hPostInit
        obtain ⟨P, hVal, hwCore⟩ := hok2 rfl
        have hPn : psP.n.toNat = P.n := hVal.1; have hPp : psP.p.toNat = P.p := hVal.2.1
        have hPng : psP.nGroups.toNat = P.ng := hVal.2.2.1
        have hConvCert : ∀ (bWs : List (BitVec 64)) (Dlo Phi ghi : BitVec 64),
            UnifiedCertWitness P bWs cfgW.tol Dlo Phi ghi →
            ∀ P', ValidatedProb psP pbP P' →
              Tier1SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) bWs := by
          intro bWs Dlo Phi ghi hw' P' hVal'
          have h1 := decodeProbWords_of_parsed_validated_eq hLayout hVal
          have h2 := decodeProbWords_of_parsed_validated_eq hLayout hVal'
          rw [h1, Option.some.injEq] at h2; subst h2
          exact tier1SolveConverges_of_cert_validated hVal hw'
        obtain ⟨Rst3, hSt3⟩ := vsolv_split_bprev_scr stPtrWork st2 sb2
        have hm3Open : (cell64 cfgPtrWork cfgW.tol ⋆ cell64 (cfgPtrWork + 8#64) cfgW.maxIters ⋆
            cell (t := i32) (cfgPtrWork + 16#64) cfgW.enableScreen ⋆
            cell (t := i32) (cfgPtrWork + 20#64) cfgW.checkFreq ⋆
            cell (t := i32) (cfgPtrWork + 24#64) cfgW.warmStart ⋆
            cell (t := i32) (cfgPtrWork + 28#64) cfgW.reserved ⋆
            array64 stPtrWork (stWords st2) ⋆
            OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ RprobTail ⋆ array64 workPtr zeroOutHdr ⋆
              array64 st2.pBeta sb2.betaWs ⋆ array64 st2.pBetaPrev sb2.betaPrevWs ⋆
              array (t := i8) st2.pScreen sb2.scrBs ⋆ OpaqueFrame Rst3 ⋆ Rtail ⋆
              bytes auxPtr ab ⋆ R)) m3 := by
          rw [bwenVsolvCfgMem_eq_cells, hSt3] at hm3
          unfold OpaqueFrame stWords; exact sep_cast hm3 (by ac_rfl)
        dsimp only [stWords] at hm3Open
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- `bool norms_ok = true; if (cfg->warm_start == 2u && st->iters == 0ULL) { norms_ok = precompute_norms(prob, st); }`
              refine wp_join_group
                (fun (xs : Tup Val [.bool]) mN =>
                  ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
                    VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stN ∧
                    VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stN sbN ∧
                    stN.cert.D_lo = st2.cert.D_lo ∧ stN.cert.P_hi = st2.cert.P_hi ∧
                    stN.cert.gap_hi = st2.cert.gap_hi ∧ stN.cert.rad_hi = st2.cert.rad_hi ∧
                    stN.iters = st2.iters ∧ sbN.betaWs = sb2.betaWs ∧ sbN.thetaWs = sb2.thetaWs ∧
                    CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stN sbN
                      R RprobTail Rtail mN)
                (fun _ ⟨normsOk, ⟨⟩⟩ mN
                  ⟨stN, sbN, hptrsN, hwfN, hDloN, hPhiN, hGapN, hRadN, hItN, hBetaN, hThetaN,
                    hmN⟩ => ?_)
                (fun Jnm hJnm => ?_)
              rotate_left 1
              · -- Entry of `if (cfg->warm_start == 2u && st->iters == 0ULL)`
                sym =>
                  fsteps_nogrp
                  · -- `warm_start == 2u && iters == 0ULL` -> call `bwen_vsolv_precompute_norms`
                    ftactic =>
                      clear hm3Open
                      have hmPre : (ProbMem probPtrWork psP pbP ⋆
                          VsolvStateMem stPtrWork st2 sb2 ⋆
                          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                            TailMem workPtr auxPtr ab R RprobTail Rtail)) m3 :=
                        sep_cast hm3 (by ac_rfl)
                      have hwf2P : VsolvBufsWf P.n P.p P.ng st2 sb2 := by
                        rw [← hPn, ← hPp, ← hPng]; exact hwf2
                      refine head_wp_call (vs := (probPtrWork, stPtrWork, ())) rfl
                        (hPreNorm (probPtrWork, stPtrWork, ()) m3 _ X
                          ⟨psP, pbP, P, st2, sb2, _, hmPre, hVal, hwf2P,
                            fun okP stP sbP mP hB hTh hSc hC2 hCH hGF hR hW2 hBP hBT hRT hIt
                                hDlo hPhi hGap hRad hBws hThws _ _ _ _ _ _ hWfP hmP _ _ => ?_⟩)
                      have hmPN : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
                          cfgW stP sbP R RprobTail Rtail mP :=
                        sep_cast hmP (by ac_rfl)
                      have hptrsP :
                          VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat stP := by
                        rcases hptrs2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
                        exact ⟨hB.trans h1, hTh.trans h2, hSc.trans h3, hC2.trans h4,
                          hCH.trans h5, hGF.trans h6, hR.trans h7, hW2.trans h8, hBP.trans h9,
                          hBT.trans h10, hRT.trans h11⟩
                      have hwfPN :
                          VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat stP sbP := by
                        rw [hPn, hPp, hPng]; exact hWfP
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨stP, sbP, hptrsP, hwfPN, hDlo, hPhi, hGap, hRad, hIt, hBws,
                            hThws, hmPN⟩
                  · tactic =>
                      exact ⟨st2, sb2, hptrs2, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩
                  · tactic =>
                      exact ⟨st2, sb2, hptrs2, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩
              -- Join body after `norms_ok`: `if (norms_ok) { ... }`
              clear hm3Open
              refine wp_join_group
                (fun (xs : Tup Val [.bool]) m =>
                  PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW
                    R RprobTail Rtail xs.1 m)
                (fun _ ⟨fcN, ⟨⟩⟩ mN' hN' => hJep (fcN, ()) mN' hN')
                (fun JepN hJepN => ?_)
              cases normsOk
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨stN, sbN, hptrsN, hwfN, sep_cast hmN (by ac_rfl),
                      fun _ => ⟨P, hVal, hBetaN ▸ hDloN ▸ hPhiN ▸ hGapN ▸ hwCore⟩,
                      fun hne P' hVal' => hBetaN ▸ hconv2 hne P' hVal'⟩
              · sym =>
                  fsteps_nogrp
                  ftactic => {
                    have hwCoreN : UnifiedCertWitness P sbN.betaWs cfgW.tol stN.cert.D_lo
                        stN.cert.P_hi stN.cert.gap_hi :=
                      hBetaN ▸ hDloN ▸ hPhiN ▸ hGapN ▸ hwCore
                    have hconv2N : cfgPtrWork ≠ 0#64 → ∀ P' : UnifiedProb, ValidatedProb psP pbP P' →
                        Tier1SolveConverges P' cfgW.tol (bwenVsolvMaxItersEff cfgW) sbN.betaWs :=
                      fun hne P' hVal' => hBetaN ▸ hconv2 hne P' hVal'
                    obtain ⟨RstN, hStN⟩ := vsolv_split_bprev_scr stPtrWork stN sbN
                    refine wp_loop_inv (ts := [i64])
                      (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                        ∃ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
                          bpWs.length = psP.p.toNat ∧ scrBs.length = psP.p.toNat ∧
                          (∀ k, k < j.toNat → bpWs.getD k 0#64 = sbN.betaWs.getD k 0#64) ∧
                          CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW stN
                            { sbN with betaPrevWs := bpWs, scrBs := scrBs } R RprobTail Rtail ml)
                      (fun (j, ()) _ => psP.p.toNat - j.toNat)
                      (fun J3 hJ3 => ?_) (fun J3 (j, ()) ml hinv3 ih3 => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨Nat.zero_le _, sbN.betaPrevWs, sbN.scrBs,
                            hwfN.2.2.2.2.2.2.2.2.1, hwfN.2.2.1,
                            fun _ hk => absurd hk (Nat.not_lt_zero _), hmN⟩
                    · rcases hinv3 with ⟨hjLe, bpWs, scrBs, hbpL, hscL, hbpEq, hml⟩
                      have hmlO : (array64 stPtrWork (stWords stN) ⋆ array64 stN.pBeta sbN.betaWs ⋆
                          array64 stN.pBetaPrev bpWs ⋆ array (t := i8) stN.pScreen scrBs ⋆
                          OpaqueFrame (ProbMem probPtrWork psP pbP ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                            OpaqueFrame RstN ⋆ TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                        rw [hStN] at hml; unfold OpaqueFrame stWords; exact sep_cast hml (by ac_rfl)
                      dsimp only [stWords] at hmlO; clear hml
                      have hsbNL : sbN.betaWs.length = psP.p.toNat := hwfN.1
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            rw [bv64_add1_toNat j (by omega)]; omega
                        · tactic =>
                            have hjLt : j.toNat < psP.p.toNat := by omega
                            have hpMax : bwenMaxDim = 1048576 := rfl
                            have hj1 := bv64_add1_toNat j (by omega)
                            refine ⟨by rw [hj1]; omega,
                              bpWs.set j.toNat (sbN.betaWs[j.toNat]'(by rw [hwfN.1]; omega)),
                              scrBs.set j.toNat 0#8, by simp [hbpL], by simp [hscL], ?_, ?_⟩
                            · intro k hk; rw [hj1] at hk
                              by_cases hkj : k = j.toNat
                              · subst hkj
                                rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hbpL]; omega),
                                  List.getElem_set_self,
                                  GrindCheckers.Common.getD_eq_getElem sbN.betaWs _ _
                                    (by rw [hwfN.1]; omega)]
                              · rw [GrindCheckers.Common.getD_eq_getElem _ _ _ (by simp [hbpL]; omega),
                                  List.getElem_set_ne (by omega),
                                  ← GrindCheckers.Common.getD_eq_getElem _ _ _ (by omega)]
                                exact hbpEq k (by omega)
                            · rw [hStN]; unfold OpaqueFrame at *; dsimp only [stWords] at *; framecalc
                        · ftactic =>
                            have hbpFull : bpWs = sbN.betaWs :=
                              list_eq_of_getD (by rw [hbpL, hwfN.1]) fun k hk => hbpEq k (by omega)
                            subst hbpFull
                            let sb3 : VsolvBufs := { sbN with betaPrevWs := sbN.betaWs, scrBs := scrBs }
                            have hml3 : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP
                                cfgW stN sb3 R RprobTail Rtail ml := by
                              rw [hStN]; unfold OpaqueFrame at hmlO; exact sep_cast hmlO (by ac_rfl)
                            clear hmlO; obtain ⟨_, hm3Rd⟩ := vsolv_open_st_rd hml3
                            dsimp only [stWords] at hm3Rd
                            sym =>
                              fsteps
                              ftactic =>
                                clear hm3Rd
                                obtain ⟨Rscr, hScr⟩ := vsolv_split_screen stPtrWork stN sb3
                                have hmScr : (ProbMem probPtrWork psP pbP ⋆
                                    array64 stN.pTheta sb3.thetaWs ⋆ array64 stN.pColNormHi sb3.cnhWs ⋆
                                    array (t := i8) stN.pScreen sb3.scrBs ⋆
                                    BwenCertOutMem stPtrWork stN.cert ⋆ (Rscr ⋆
                                      BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                      TailMem workPtr auxPtr ab R RprobTail Rtail)) ml := by
                                  rw [hScr sb3.scrBs stN.cert] at hml3; exact sep_cast hml3 (by ac_rfl)
                                refine head_wp_call
                                  (vs := (probPtrWork, stN.pTheta, stN.pColNormHi, stN.pScreen,
                                    stPtrWork, ())) rfl
                                  (hScreen (probPtrWork, stN.pTheta, stN.pColNormHi, stN.pScreen,
                                    stPtrWork, ()) ml _ X
                                    ⟨psP, pbP, P, sb3.thetaWs, sb3.cnhWs, sb3.scrBs, stN.cert, _, hmScr,
                                      hVal, by rw [hwfN.2.1, hPn], by rw [hwfN.2.2.2.2.1, hPp],
                                      by rw [hscL, hPp],
                                      fun cnt scrBs4 out3 m4 hsc4L hDlo3 hPhi3 hGap3 _ _ _ _ hm4 _ =>
                                        ?_⟩)
                                let st3 : BwenVsolvStateStruct := { stN with cert := out3 }
                                let sb4 : VsolvBufs := { sb3 with scrBs := scrBs4 }
                                have hwf4 : VsolvBufsWf P.n P.p P.ng st3 sb4 := by
                                  rcases hwfN with ⟨h1, h2, _, h4, h5, h6, h7, h8, _, h10, h11⟩
                                  rw [hPn, hPp, hPng] at *
                                  exact ⟨h1, h2, hsc4L, h4, h5, h6, h7, h8, h1, h10, h11⟩
                                have hm4P : (ProbMem probPtrWork psP pbP ⋆
                                    VsolvStateMem stPtrWork st3 sb4 ⋆
                                    (BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                      TailMem workPtr auxPtr ab R RprobTail Rtail)) m4 := by
                                  rw [hScr scrBs4 out3]; exact sep_cast hm4 (by ac_rfl)
                                clear hm4
                                sym =>
                                  fsteps_nogrp
                                  ftactic => {
                              refine wp_join_group
                                (fun (xs : Tup Val [.bool, i64]) m =>
                                  PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab
                                    psP pbP cfgW R RprobTail Rtail xs.1 m)
                                (fun _ ⟨fc1, _, ⟨⟩⟩ m1 h1 => hJepN (fc1, ()) m1 h1)
                                (fun Js1 hJs1 => ?_)
                              sym =>
                                fsteps
                                ftactic =>
                                  refine head_wp_call (vs := (probPtrWork, stPtrWork, ())) rfl
                                    (hPins (probPtrWork, stPtrWork, ()) m4 _ X
                                      ⟨psP, pbP, P, st3, sb4, _, hm4P, hVal, hwf4,
                                        fun ch sb5 m5 _ _ _ _ _ _ hbp5 _ _ hChEq hwf5 hm5 => ?_⟩)
                                  have hwf5P : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                                      st3 sb5 := by rwa [hPn, hPp, hPng]
                                  cases ch
                                  · have hb5E : sb5.betaWs = sbN.betaWs := hChEq rfl
                                    sym =>
                                      fsteps
                                      tactic =>
                                        refine ⟨st3, sb5, hptrsN, hwf5P, sep_cast hm5 (by ac_rfl),
                                          ?_, ?_⟩
                                        · intro _; refine ⟨P, hVal, ?_⟩
                                          dsimp only [st3]; rw [hb5E, hDlo3, hPhi3, hGap3]
                                          exact hwCoreN
                                        · intro hcfgNe P' hVal'; rw [hb5E]
                                          exact hconv2N hcfgNe P' hVal'
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group
                                        (fun (xs : Tup Val [.bool, i64]) m =>
                                          PostSolveInv workPtr auxPtr probPtrWork cfgPtrWork
                                            stPtrWork ab psP pbP cfgW R RprobTail Rtail xs.1 m)
                                        (fun _ ⟨fc2, j2, ⟨⟩⟩ m2 h2 => hJs1 (fc2, j2, ()) m2 h2)
                                        (fun Js2 hJs2 => ?_)
                                      obtain ⟨_, hm5Rd⟩ := vsolv_open_st_cfg_rd hm5
                                      dsimp only [stWords] at hm5Rd
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          clear hm5Rd
                                          obtain ⟨Rcc1, hCc1⟩ :=
                                            vsolv_split_checkVal stPtrWork st3 sb5
                                          have hm5CC : (ProbMem probPtrWork psP pbP ⋆
                                              array64 st3.pBeta sb5.betaWs ⋆
                                              array64 st3.pTheta sb5.thetaWs ⋆
                                              array64 st3.pWork2n sb5.w2nWs ⋆
                                              BwenCertOutMem stPtrWork st3.cert ⋆
                                              (Rcc1 ⋆ BwenVsolvCfgMem cfgPtrWork cfgW ⋆
                                                TailMem workPtr auxPtr ab R RprobTail Rtail))
                                              m5 := by
                                            rw [hCc1 sb5.w2nWs st3.cert] at hm5
                                            exact sep_cast hm5 (by ac_rfl)
                                          refine head_wp_call
                                            (vs := (probPtrWork, st3.pBeta, st3.pTheta, cfgW.tol,
                                              st3.pWork2n, stPtrWork, ())) rfl
                                            (hCheckVal (probPtrWork, st3.pBeta, st3.pTheta,
                                              cfgW.tol, st3.pWork2n, stPtrWork, ()) m5 _ X
                                              ⟨psP, pbP, P, sb5.betaWs, sb5.thetaWs, sb5.w2nWs,
                                                st3.cert, _, hm5CC, hVal, hwf5.1, hwf5.2.1,
                                                hwf5.2.2.2.2.2.2.2.1,
                                                fun okC1 w2n1 out4 m6 hw2n1L hm6 hokC1 => ?_⟩)
                                          let st4 : BwenVsolvStateStruct :=
                                            { st3 with cert := out4 }
                                          let sb6 : VsolvBufs := { sb5 with w2nWs := w2n1 }
                                          have hwf6 : VsolvBufsWf P.n P.p P.ng st4 sb6 :=
                                            ⟨hwf5.1, hwf5.2.1, hwf5.2.2.1, hwf5.2.2.2.1,
                                             hwf5.2.2.2.2.1, hwf5.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.1,
                                             hw2n1L, hwf5.2.2.2.2.2.2.2.2.1,
                                             hwf5.2.2.2.2.2.2.2.2.2.1, hwf5.2.2.2.2.2.2.2.2.2.2⟩
                                          have hm6P : CfgSt workPtr auxPtr probPtrWork cfgPtrWork
                                              stPtrWork ab psP pbP cfgW st4 sb6 R RprobTail Rtail
                                              m6 := by
                                            rw [hCc1 w2n1 out4]; exact sep_cast hm6 (by ac_rfl)
                                          clear hm6
                                          cases okC1
                                          · sym =>
                                              fstep
                                              ftactic =>
                                                exact pin_fallback_wp hRefr hRescale hCheckVal
                                                  hVal (st4 := st4) hptrsN hwf6 hbp5 hwfN.1 hpM hm6P
                                                  hconv2N hConvCert (Js2 := (Js2, ()))
                                                  fun fc' j' m' h' => hJs2 (fc', j', ()) m' h'
                                          · sym =>
                                              fsteps
                                              tactic =>
                                                have hwC1 := (hokC1 rfl).2.2.2.2.2
                                                have hwf6P : VsolvBufsWf psP.n.toNat psP.p.toNat
                                                    psP.nGroups.toNat st4 sb6 := by
                                                  rwa [hPn, hPp, hPng]
                                                refine ⟨st4, sb6, hptrsN, hwf6P,
                                                  sep_cast hm6P (by ac_rfl),
                                                  fun _ => ⟨P, hVal, hwC1⟩,
                                                  fun _ => hConvCert sb6.betaWs _ _ _ hwC1⟩
                                  }
                  }
          · tactic => exact hPostInit
          · tactic => exact hPostInit

private theorem post_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg3 : BwenVsolvCfgStruct}
    {st1 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hnM : psP.n.toNat ≤ bwenMaxDim) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hCfg3 : CfgAfterAux aws cfg3)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64) (hst0 : stPtrWork ≠ 0#64)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1)
    (hwf0 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sb0)
    (hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
      array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2) :
    wp Γ Q X (postInitSub auxPtr alen workPtr psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m2 := by
  unfold postInitSub
  let Rws : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ (cfgW : BwenVsolvCfgStruct) (sbW : VsolvBufs),
          CfgAfterAux aws cfgW ∧ VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 sbW ∧
          (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
            array64 auxPtr aws ⋆ OpaqueFrame Rws) m)
        (fun _ mWS hWS => ?_) (fun _Jws hJws => ?_)
      rotate_left 1
      · have hpMax : bwenMaxDim = 1048576 := rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgeP : 24 + psP.p.toNat * 8 ≤ alen.toNat := by
                change (24 + psP.p.toNat * 8) % 2 ^ 64 ≤ alen.toNat at hc; omega
              have hSpAux1 : array64 auxPtr aws =
                  (array64 auxPtr (aws.take 3) ⋆
                    array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                    array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                      (aws.drop (3 + psP.p.toNat))) := by
                rw [array64_split_at auxPtr aws 3 (by omega),
                  array64_split_at (auxPtr + BitVec.ofNat 64 (8 * 3))
                    (aws.drop 3) psP.p.toNat (by simp; omega),
                  List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 8 * 3 + 8 * psP.p.toNat = 8 * (3 + psP.p.toNat) by omega,
                  show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]
                ac_rfl
              let cfgW1 : BwenVsolvCfgStruct := { cfg3 with warmStart := 1#32 }
              rw [bwenVsolvCfgMem_eq_cells] at hm2S
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (j, ()) ml => j.toNat ≤ psP.p.toNat ∧
                      ∃ betaWsL : List (BitVec 64), betaWsL.length = psP.p.toNat ∧
                        (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                          VsolvStateMem stPtrWork st1 { sb0 with betaWs := betaWsL } ⋆
                          array64 auxPtr aws ⋆ OpaqueFrame Rws) ml)
                    (fun (j, ()) _ => psP.p.toNat - j.toNat)
                    (fun J1 hJ1 => ?_) (fun J1 (j, ()) ml hinv1 ih1 => ?_)
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        refine ⟨Nat.zero_le _, sb0.betaWs, hwf0.1, ?_⟩
                        rw [bwenVsolvCfgMem_eq_cells]; framecalc
                  · rcases hinv1 with ⟨hjLe, betaWsL, hbL, hml⟩
                    obtain ⟨RstB, hStB⟩ := vsolv_split_beta stPtrWork st1 sb0
                    have hmlO : (array64 stPtrWork (stWords st1) ⋆ array64 st1.pBeta betaWsL ⋆
                        array64 (auxPtr + 24#64) ((aws.drop 3).take psP.p.toNat) ⋆
                        OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆ OpaqueFrame RstB ⋆
                          array64 auxPtr (aws.take 3) ⋆
                          array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                            (aws.drop (3 + psP.p.toNat)) ⋆ OpaqueFrame Rws)) ml := by
                      rw [hStB, hSpAux1] at hml; unfold OpaqueFrame stWords
                      exact sep_cast hml (by ac_rfl)
                    dsimp only [stWords] at hmlO
                    clear hml
                    have hAuxL : ((aws.drop 3).take psP.p.toNat).length = psP.p.toNat := by
                      simp; omega
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjLt : j.toNat < psP.p.toNat := by omega
                          rw [bv64_add1_toNat j (by omega)]; omega
                      · tactic =>
                          have hjLt : j.toNat < psP.p.toNat := by omega
                          have hj1 := bv64_add1_toNat j (by omega)
                          refine ⟨by rw [hj1]; omega,
                            betaWsL.set j.toNat
                              (((aws.drop 3).take psP.p.toNat)[j.toNat]'(by omega)),
                            by simp [hbL], ?_⟩
                          rw [hStB, hSpAux1]; unfold OpaqueFrame at *
                          dsimp only [stWords] at *; framecalc
                      · ftactic =>
                          let sbW1 : VsolvBufs := { sb0 with betaWs := betaWsL }
                          have hwfW1 : VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat
                              st1 sbW1 :=
                            ⟨hbL, hwf0.2.1, hwf0.2.2.1, hwf0.2.2.2.1, hwf0.2.2.2.2.1,
                             hwf0.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.1,
                             hwf0.2.2.2.2.2.2.2.2.1, hwf0.2.2.2.2.2.2.2.2.2.1,
                             hwf0.2.2.2.2.2.2.2.2.2.2⟩
                          have hmlB : (BwenVsolvCfgMem cfgPtrWork cfgW1 ⋆
                              VsolvStateMem stPtrWork st1 sbW1 ⋆ array64 auxPtr aws ⋆
                              OpaqueFrame Rws) ml := by
                            rw [hStB, hSpAux1]; unfold OpaqueFrame at hmlO
                            exact sep_cast hmlO (by ac_rfl)
                          clear hmlO
                          sym =>
                            fstep; fsteps_nogrp
                            · ftactic =>
                                have hgeN : 24 + psP.p.toNat * 8 + psP.n.toNat * 8 ≤
                                    alen.toNat := by
                                  change (24 + psP.p.toNat * 8 + psP.n.toNat * 8) % 2 ^ 64 ≤
                                    alen.toNat at hc; omega
                                have hSpAux2 : array64 auxPtr aws =
                                    (array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                      array64 (auxPtr + BitVec.ofNat 64 (8 * (3 + psP.p.toNat)))
                                        ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                      array64 (auxPtr + BitVec.ofNat 64
                                          (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                        (aws.drop (3 + psP.p.toNat + psP.n.toNat))) := by
                                  rw [array64_split_at auxPtr aws (3 + psP.p.toNat) (by omega),
                                    array64_split_at _ (aws.drop (3 + psP.p.toNat)) psP.n.toNat
                                      (by simp; omega), List.drop_drop, BitVec.add_assoc,
                                    ← BitVec.ofNat_add, show 8 * (3 + psP.p.toNat) +
                                      8 * psP.n.toNat = 8 * (3 + psP.p.toNat + psP.n.toNat) by
                                      omega]
                                  ac_rfl
                                let cfgW2 : BwenVsolvCfgStruct := { cfgW1 with warmStart := 2#32 }
                                rw [bwenVsolvCfgMem_eq_cells] at hmlB
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_loop_inv (ts := [i64])
                                      (fun (i, ()) ml2 => i.toNat ≤ psP.n.toNat ∧
                                        ∃ thWsL : List (BitVec 64), thWsL.length = psP.n.toNat ∧
                                          (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                            VsolvStateMem stPtrWork st1
                                              { sbW1 with thetaWs := thWsL } ⋆
                                            array64 auxPtr aws ⋆ OpaqueFrame Rws) ml2)
                                      (fun (i, ()) _ => psP.n.toNat - i.toNat)
                                      (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml2 hinv2 ih2 => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          refine ⟨Nat.zero_le _, sbW1.thetaWs, hwfW1.2.1, ?_⟩
                                          rw [bwenVsolvCfgMem_eq_cells]; framecalc
                                    · rcases hinv2 with ⟨hiLe, thWsL, hthL, hml2⟩
                                      obtain ⟨RstT, hStT⟩ := vsolv_split_theta stPtrWork st1 sbW1
                                      have hml2O : (array64 stPtrWork (stWords st1) ⋆
                                          array64 st1.pTheta thWsL ⋆
                                          array64 (auxPtr + 24#64 + psP.p * 8#64)
                                            ((aws.drop (3 + psP.p.toNat)).take psP.n.toNat) ⋆
                                          OpaqueFrame (BwenVsolvCfgMem cfgPtrWork cfgW2 ⋆
                                            OpaqueFrame RstT ⋆
                                            array64 auxPtr (aws.take (3 + psP.p.toNat)) ⋆
                                            array64 (auxPtr + BitVec.ofNat 64
                                                (8 * (3 + psP.p.toNat + psP.n.toNat)))
                                              (aws.drop (3 + psP.p.toNat + psP.n.toNat)) ⋆
                                            OpaqueFrame Rws)) ml2 := by
                                        rw [hStT, hSpAux2] at hml2
                                        rw [aux_theta_base_eq auxPtr psP.p hpM]
                                        unfold OpaqueFrame stWords; exact sep_cast hml2 (by ac_rfl)
                                      dsimp only [stWords] at hml2O; clear hml2
                                      have hAuxL2 : ((aws.drop (3 + psP.p.toNat)).take
                                          psP.n.toNat).length = psP.n.toNat := by simp; omega
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hiLt : i.toNat < psP.n.toNat := by omega
                                            rw [bv64_add1_toNat i (by omega)]; omega
                                        · tactic =>
                                            have hiLt : i.toNat < psP.n.toNat := by omega
                                            have hi1 := bv64_add1_toNat i (by omega)
                                            refine ⟨by rw [hi1]; omega, thWsL.set i.toNat
                                              (((aws.drop (3 + psP.p.toNat)).take
                                                psP.n.toNat)[i.toNat]'(by omega)),
                                              by simp [hthL], ?_⟩
                                            rw [hStT, hSpAux2,
                                              ← aux_theta_base_eq auxPtr psP.p hpM]
                                            unfold OpaqueFrame at *
                                            dsimp only [stWords] at *; framecalc
                                        · tactic =>
                                            let sbW2 : VsolvBufs := { sbW1 with thetaWs := thWsL }
                                            have hwfW2 : VsolvBufsWf psP.n.toNat psP.p.toNat
                                                psP.nGroups.toNat st1 sbW2 :=
                                              ⟨hwfW1.1, hthL, hwfW1.2.2.1, hwfW1.2.2.2.1,
                                               hwfW1.2.2.2.2.1, hwfW1.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.2.2.1, hwfW1.2.2.2.2.2.2.2.2.2.1,
                                               hwfW1.2.2.2.2.2.2.2.2.2.2⟩
                                            refine ⟨cfgW2, sbW2, hCfg3, hwfW2, ?_⟩
                                            rw [hStT, hSpAux2, ← aux_theta_base_eq auxPtr psP.p hpM]
                                            unfold OpaqueFrame at hml2O
                                            exact sep_cast hml2O (by ac_rfl)
                            · tactic => exact ⟨cfgW1, sbW1, hCfg3, hwfW1, hmlB⟩
          · tactic => exact ⟨cfg3, sb0, hCfg3, hwf0, hm2S⟩
      rcases hWS with ⟨cfgW, sbW, hCfgW, hwfW, hmWS⟩
      unfold OpaqueFrame Rws at hmWS
      have hmCore : CfgSt workPtr auxPtr probPtrWork cfgPtrWork stPtrWork ab psP pbP cfgW st1 sbW
          R RprobTail Rtail mWS := by
        rw [← hAuxArrEq] at hmWS
        have hm1 : ((bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ emp) ⋆
            (BwenVsolvCfgMem cfgPtrWork cfgW ⋆ VsolvStateMem stPtrWork st1 sbW ⋆
              array64 workPtr zeroOutHdr ⋆ Rtail ⋆ bytes auxPtr ab ⋆ R)) mWS := by
          rw [sep_emp]; exact sep_cast hmWS (by ac_rfl)
        exact sep_cast (sep_mono (fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0)) hm1) (by ac_rfl)
      clear hmWS; have hBufLens := parsedProbLayout_buf_lens hLayout
      sym =>
        fsteps
        ftactic =>
          refine head_wp_call (vs := (probPtrWork, cfgPtrWork, stPtrWork, ())) rfl
            (hCore (probPtrWork, cfgPtrWork, stPtrWork, ()) mWS _ X
              ⟨psP, pbP, cfgW, st1, sbW, _, hmCore, hprobWorkNe, hst0, fun _ _ => hBufLens, hwfW,
                fun fc st2 sb2 m3 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
                  hwf2 hm3 hok2 hconv2 => ?_⟩)
          have hptrs2 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st2 :=
            vsolvPtrsAt_of_eq hptrs1 hp1' hp2' hp3' hp4' hp5' hp6' hp7' hp8' hp9' hp10' hp11'
          fsplit_wp (post_solve_wp hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ hwwsZ8 hpwsB hawsB
            hLayout hneedP hpM hCfgW hPtrs hFromProbP hRevStateP hptrs2 hwf2 hm3
            (fun hfc => let ⟨P, hVal, _, _, _, _, _, _, hw⟩ := hok2 hfc; ⟨P, hVal, hw⟩) hconv2)

private theorem post_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInit : Γ.Has "bwen_vsolv_init_state" bwenVsolvInitStateSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    {probPtr plen auxPtr alen workPtr wlen probPtrWork cfgPtrWork stPtrWork : BitVec 64}
    {pb ab wb : List UInt8} {pws aws wwsZ : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {cfg0 : BwenVsolvCfgStruct}
    {st0 : BwenVsolvStateStruct} {sb0 : VsolvBufs}
    {R RprobTail Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwl : wlen.toNat = wb.length) (hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64)
    (hwwsZ8 : wwsZ.length * 8 = wb.length)
    (hpwsB : bytes64 pws = pb) (hawsB : bytes64 aws = ab)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hn1 : 1 ≤ psP.n.toNat) (hnM : psP.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ psP.p.toNat) (hpM : psP.p.toNat ≤ bwenMaxDim)
    (hngP : psP.nGroups.toNat ≤ psP.p.toNat)
    (hneedP : bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length)
    (hAlenAws : alen.toNat = 8 * aws.length) (hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws)
    (hPtrs : EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat)
    (hprobWorkNe : probPtrWork ≠ 0#64) (hw0 : workPtr ≠ 0#64)
    (hwf0 : ∀ st : BwenVsolvStateStruct,
      VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0)
    (hToProb : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
      (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0)
    (hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail)
    (hSlabRevRaw : SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hRevStateP : SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail)
    (hm1 : (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
        BwenVsolvStateMem stPtrWork st0 ⋆
        VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
        bytes auxPtr ab ⋆ R)) m1) :
    wp Γ Q X (postParseSub auxPtr alen workPtr wlen psP.n psP.p probPtrWork cfgPtrWork stPtrWork)
      m1 := by
  unfold postParseSub
  let Rblk6 : Mem 64 → Prop :=
    bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆ array64 workPtr zeroOutHdr ⋆
    BwenVsolvStateMem stPtrWork st0 ⋆
    VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆ R
  have hmB6 : (cell64 cfgPtrWork cfg0.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg0.maxIters ⋆
      cell (t := i32) (cfgPtrWork + 16#64) cfg0.enableScreen ⋆
      cell (t := i32) (cfgPtrWork + 20#64) cfg0.checkFreq ⋆
      cell (t := i32) (cfgPtrWork + 24#64) cfg0.warmStart ⋆
      cell (t := i32) (cfgPtrWork + 28#64) cfg0.reserved ⋆
      array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m1 := by
    rw [bwenVsolvCfgMem_eq_cells, hAuxArrEq] at hm1
    unfold OpaqueFrame Rblk6; exact sep_cast hm1 (by ac_rfl)
  clear hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (fun m => ∃ cfg1 : BwenVsolvCfgStruct, cfg1.tol = vsolvEffTolBits aws ∧
          cfg1.maxIters = 5000#64 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg1 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ8 hJ8 => ?_) (fun _J8 hJ8 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge8 : (8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h1 : 1 ≤ aws.length := by change 8 ≤ alen.toNat at hge8; omega
              refine ⟨⟨aws.getD 0 0#64, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_ge8 h1, rfl, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells,
                GrindCheckers.Common.getD_eq_getElem aws 0 0#64 (by omega)]
              framecalc
          · tactic =>
              have hlt8 : ¬(8 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h0 : aws.length = 0 := by change ¬(8 ≤ alen.toNat) at hlt8; omega
              refine ⟨⟨vsolvDefaultTolBits, 5000#64, 1#32, 10#32, 0#32, 0#32⟩,
                vsolv_eff_tol_lt8 h0, rfl, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; dsimp only [vsolvDefaultTolBits]; framecalc
      rcases hJ8 with ⟨cfg1, htol1, hmax1, hmJ8⟩
      rw [bwenVsolvCfgMem_eq_cells] at hmJ8
      refine wp_join0
        (fun m => ∃ cfg2 : BwenVsolvCfgStruct, CfgAfterAux aws cfg2 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg2 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ16 hJ16 => ?_) (fun _J16 hJ16 => ?_)
      rotate_left 1
      · sym =>
          fsteps
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have hposN : (0 : BitVec 64).toNat < (aws[1]'(by omega)).toNat := by assumption
              have hpos : (0#64 : BitVec 64) < aws.getD 1 0#64 := by
                rw [← h1E, BitVec.lt_def]; exact hposN
              refine ⟨{ cfg1 with maxIters := aws.getD 1 0#64 },
                ⟨htol1, vsolv_eff_max_ge16_pos _ h2 hpos rfl⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells, ← h1E]; framecalc
          · tactic =>
              have hge16 : (16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h2 : 2 ≤ aws.length := by change 16 ≤ alen.toNat at hge16; omega
              have h1E : aws[1]'(by omega) = aws.getD 1 0#64 :=
                (GrindCheckers.Common.getD_eq_getElem aws 1 0#64 (by omega)).symm
              have h0 : aws.getD 1 0#64 = 0#64 := by
                have hn : ¬((0 : BitVec 64).toNat < (aws[1]'(by omega)).toNat) := by assumption
                change ¬(0 < (aws[1]'(by omega)).toNat) at hn
                rw [← h1E]; apply BitVec.eq_of_toNat_eq
                change (aws[1]'(by omega)).toNat = 0; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_ge16_zero cfg1 h2 h0 hmax1⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; exact hmJ8
          · tactic =>
              have hlt16 : ¬(16 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have hlt2 : aws.length < 2 := by change ¬(16 ≤ alen.toNat) at hlt16; omega
              refine ⟨cfg1, ⟨htol1, vsolv_eff_max_lt16 cfg1 hlt2 hmax1⟩, ?_⟩
              rw [bwenVsolvCfgMem_eq_cells]; exact hmJ8
      rcases hJ16 with ⟨cfg2, hCfg2, hmJ16⟩
      rw [bwenVsolvCfgMem_eq_cells] at hmJ16
      refine wp_join0
        (fun m => ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
          (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m)
        (fun _ mJ24 hJ24 => ?_) (fun _J24 hJ24 => ?_)
      rotate_left 1
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hge24 : (24 : BitVec 64).toNat ≤ alen.toNat := by assumption
              have h3 : 3 ≤ aws.length := by change 24 ≤ alen.toNat at hge24; omega
              have hMk : ∀ (e c : BitVec 32) m',
                  (cell64 cfgPtrWork cfg2.tol ⋆ cell64 (cfgPtrWork + 8#64) cfg2.maxIters ⋆
                    cell (t := i32) (cfgPtrWork + 16#64) e ⋆
                    cell (t := i32) (cfgPtrWork + 20#64) c ⋆
                    cell (t := i32) (cfgPtrWork + 24#64) cfg2.warmStart ⋆
                    cell (t := i32) (cfgPtrWork + 28#64) cfg2.reserved ⋆
                    array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' →
                  ∃ cfg3 : BwenVsolvCfgStruct, CfgAfterAux aws cfg3 ∧
                    (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ array64 auxPtr aws ⋆ OpaqueFrame Rblk6) m' :=
                fun e c _ hm' => ⟨⟨cfg2.tol, cfg2.maxIters, e, c, cfg2.warmStart, cfg2.reserved⟩,
                  ⟨hCfg2.1, hCfg2.2⟩,
                  by rw [bwenVsolvCfgMem_eq_cells]; exact sep_cast hm' (by ac_rfl)⟩
              sym =>
                fsteps
                · tactic =>
                    exact hMk 1#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 1#32 cfg2.checkFreq _ (by framecalc)
                · tactic =>
                    exact hMk 0#32 (BitVec.setWidth 32 (aws[2] >>> 16 &&& 65535#64)) _
                      (by framecalc)
                · tactic => exact hMk 0#32 cfg2.checkFreq _ (by framecalc)
          · tactic => exact ⟨cfg2, hCfg2, by rw [bwenVsolvCfgMem_eq_cells]; exact hmJ16⟩
      rcases hJ24 with ⟨cfg3, hCfg3, hmJ24⟩
      unfold OpaqueFrame Rblk6 at hmJ24
      have hmInit : (BwenProbMem probPtrWork psP ⋆ BwenVsolvStateMem stPtrWork st0 ⋆
          (bytes probPtr pb ⋆ array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg3 ⋆
            VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
            array64 auxPtr aws ⋆ R)) mJ24 := sep_cast hmJ24 (by ac_rfl)
      clear hmJ24
      sym =>
        fsteps
        ftactic =>
          by_cases hst0 : stPtrWork = 0#64
          · refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
              (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
                ⟨fun _ => ?_, fun _ _ h => absurd hst0 h⟩)
            sym =>
              fsteps
              tactic =>
                refine rejoin_slab_ret0 hQ hwwsZ8 (hwf0 st0) hSlabRevRaw
                  (by rw [← hAuxArrEq, hPtrs.1, hPtrs.2.1, hPtrs.2.2] at hmInit
                      exact sep_cast hmInit (by ac_rfl))
                  fun _ _ hwNW _ _ _ _ _ _ _ _ _ =>
                    (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hneedP hwNW).2.2
                      (hPtrs.2.2 ▸ hst0)
          refine head_wp_call (vs := (probPtrWork, workPtr, wlen, stPtrWork, ())) rfl
            (hInit (probPtrWork, workPtr, wlen, stPtrWork, ()) mJ24 _ X
              ⟨fun h => by rcases h with h | h | h <;> contradiction,
               fun _ _ _ => ⟨psP, st0, _, hmInit, fun okI st1 m2 hm2 hCompI hokI => ?_⟩⟩)
          cases okI
          · exact absurd (hCompI hwAl hn1 hnM hp1 hpM hngP (by omega)) Bool.false_ne_true
          have hptrs1 : VsolvPtrsAt workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat st1 :=
            vsolvPtrsAt_of_initLayout (hokI rfl).2.2.2.2.2.2.2
          have hm2S : (BwenVsolvCfgMem cfgPtrWork cfg3 ⋆ VsolvStateMem stPtrWork st1 sb0 ⋆
              array64 auxPtr aws ⋆ OpaqueFrame (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
                array64 workPtr zeroOutHdr ⋆ Rtail ⋆ R)) m2 := by
            rw [vsolvStateMem_eq_of_ptrs hptrs1]; unfold OpaqueFrame
            exact sep_cast hm2 (by ac_rfl)
          clear hm2
          sym =>
            fstep
            ftactic =>
              fsplit_wp (post_init_wp hCore hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ hwwsZ8 hpwsB
                hawsB hLayout hneedP hnM hpM hAlenAws hAuxArrEq hCfg3 hPtrs hprobWorkNe
                hst0 hToProb hFromProbP hRevStateP hptrs1 (hwf0 st1) hm2S)

private c0_subexpr_slice! entrySlice from bwen_vsolv_solve_and_check_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 1, jnzF, to_group 1, body 0,
         to_jnz 2, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 1, jnzF,
         to_call "bwen_vsolv_work_bytes", callSkip 1, to_jnz 2, jnzF,
         to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT]]

set_option maxHeartbeats 600000 in
private theorem entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) mem)
    (hpl : plen.toNat = pb.length) (hal : alen.toNat = ab.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hab60 : ab.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hK : ∀ (pws aws wwsZ : List (BitVec 64)) (psP : BwenProbStruct) (pbP : ProbBufs)
      (cfg0 : BwenVsolvCfgStruct) (st0 : BwenVsolvStateStruct) (sb0 : VsolvBufs)
      (RprobTail Rtail : Mem 64 → Prop) (probPtrWork cfgPtrWork stPtrWork : BitVec 64)
      (m1 : Mem 64),
      ((workPtr ||| wlen) &&& 7#64) = 0#64 → wwsZ.length * 8 = wb.length →
      bytes64 pws = pb → bytes64 aws = ab → ParsedProbLayout probPtr pws psP pbP →
      1 ≤ psP.n.toNat → psP.n.toNat ≤ bwenMaxDim →
      1 ≤ psP.p.toNat → psP.p.toNat ≤ bwenMaxDim → psP.nGroups.toNat ≤ psP.p.toNat →
      bwenVsolvWorkBytes psP.n.toNat psP.p.toNat psP.nGroups.toNat ≤ wb.length →
      alen.toNat = 8 * aws.length → bytes auxPtr ab = array64 auxPtr aws →
      EntryPtrs workPtr probPtrWork cfgPtrWork stPtrWork psP.n.toNat psP.p.toNat →
      probPtrWork ≠ 0#64 → workPtr ≠ 0#64 →
      (∀ st : BwenVsolvStateStruct,
        VsolvBufsWf psP.n.toNat psP.p.toNat psP.nGroups.toNat st sb0) →
      (∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem probPtrWork psP ⋆ emp) m0 →
        (ProbMem probPtrWork psP pbP ⋆ RprobTail) m0) →
      FromProbHyp probPtr workPtr pb psP pbP RprobTail →
      SlabRevRawHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      SlabRevStateHyp workPtr wwsZ psP.n.toNat psP.p.toNat psP.nGroups.toNat Rtail →
      (bytes probPtr pb ⋆ BwenProbMem probPtrWork psP ⋆
        (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
          BwenVsolvStateMem stPtrWork st0 ⋆
          VsolvWorkArraysMem workPtr psP.n.toNat psP.p.toNat psP.nGroups.toNat sb0 ⋆ Rtail ⋆
          bytes auxPtr ab ⋆ R)) m1 →
      wp Γ Q X (k psP.n psP.p probPtrWork cfgPtrWork stPtrWork) m1) :
    wp Γ Q X (entrySlice probPtr plen auxPtr alen workPtr wlen k) mem := by
  unfold entrySlice
  by_cases hw0 : workPtr = 0#64
  · subst hw0
    sym =>
      fsteps
      tactic => exact rejoin_unzeroed_ret0 hQ hm fun h _ _ _ _ _ _ _ _ _ _ _ => h rfl
  by_cases hwLt64 : wlen.toNat < 64
  · sym =>
      fsteps
      tactic =>
        refine rejoin_unzeroed_ret0 hQ hm fun _ _ _ _ _ _ _ pws P _ hdec hwb => ?_
        have hd := decodeProbWords_some_dims hdec
        have hwbEq := bwenVsolvWorkBytes_eq_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1
        dsimp only [bwenOutHdrBytes] at hwbEq; omega
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym =>
      fsteps
      tactic =>
        refine rejoin_unzeroed_ret0 hQ hm fun _ _ _ _ hAl _ _ _ _ _ _ _ => hwAl hAl
  replace hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hw8 : wb.length % 8 = 0 := by have := mod8_of_or_and7 workPtr wlen hwAl; omega
  obtain ⟨wws, hwwsL, hwwsB⟩ :=
    GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  have hmW8O : (array64 workPtr [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64,
        wws.getD 3 0#64, wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] ⋆
      OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
      array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
    unfold OpaqueFrame; exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
    · tactic =>
        refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 ?_
          fun _ hpNe _ _ _ _ _ _ _ _ _ _ => hpNe (by assumption)
        unfold OpaqueFrame at *; dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
    · ftactic =>
        clear_dead_joins
        have hRet0W8 : ∀ m',
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64] ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m' →
            NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m' := by
          intro m' hm' hno
          refine rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 ?_ hno
          unfold OpaqueFrame at hm'; dsimp only [zeroOutHdr]; exact sep_cast hm' (by ac_rfl)
        by_cases hAuxBad : alen ≠ 0#64 ∧ (auxPtr = 0#64 ∨ ((auxPtr ||| alen) &&& 7#64) ≠ 0#64)
        · rcases hAuxBad with ⟨haNe, hAux⟩
          have haPos : (0#64 : BitVec 64) < alen := by
            rw [BitVec.lt_def]; change 0 < alen.toNat
            have : alen.toNat ≠ 0 := fun h => haNe (BitVec.eq_of_toNat_eq h); omega
          rcases hAux with hAuxN | hAuxAl
          · subst hAuxN
            sym =>
              fsteps
              tactic =>
                refine hRet0W8 _ ?_ fun _ _ _ _ _ _ haux _ _ _ _ _ => (haux haNe).1 rfl
                dsimp only [ivNInfBits, ivPInfBits]; framecalc
          · sym =>
              fsteps
              · tactic =>
                  refine hRet0W8 _ ?_ fun _ _ _ _ _ _ haux _ _ _ _ _ => hAuxAl (haux haNe).2
                  dsimp only [ivNInfBits, ivPInfBits]; framecalc
              · tactic =>
                  refine hRet0W8 _ ?_ fun _ _ _ _ _ _ haux _ _ _ _ _ => hAuxAl (haux haNe).2
                  dsimp only [ivNInfBits, ivPInfBits]; framecalc
        have hAuxOk : alen ≠ 0#64 → auxPtr ≠ 0#64 ∧ ((auxPtr ||| alen) &&& 7#64) = 0#64 :=
          fun haNe => ⟨fun h1 => hAuxBad ⟨haNe, Or.inl h1⟩,
            Classical.not_not.mp fun h2 => hAuxBad ⟨haNe, Or.inr h2⟩⟩
        clear hAuxBad
        focus
          refine wp_join0
            (fun m0 => (array64 workPtr zeroOutHdr ⋆
              OpaqueFrame (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
                array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0)
            (fun _ m0 hm0 => ?_) (fun _Ja hJa => ?_)
          rotate_left 1
          · sym =>
              fsteps
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
              · tactic => dsimp only [zeroOutHdr, ivNInfBits, ivPInfBits]; framecalc
          clear_dead_joins
          revert hm0; clear_dead_heaps; intro hm0
          by_cases hpLt64 : plen.toNat < 64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8 _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ _ _ _ _ pws P hbp hdec _ => ?_
                have h8 := (decodeProbWords_some_dims hdec).1
                have hlen : pb.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
                omega
          by_cases hpAl : ((probPtr ||| plen) &&& 7#64) ≠ 0#64
          · sym =>
              fsteps
              tactic =>
                refine hRet0W8 _ (by dsimp only [zeroOutHdr] at hm0; exact hm0)
                  fun _ _ _ _ _ hpAl' _ _ _ _ _ _ => hpAl hpAl'
          replace hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
          have hpb8 : pb.length % 8 = 0 := by have := mod8_of_or_and7 probPtr plen hpAl; omega
          obtain ⟨pws0, hpws0L, hpws0B⟩ :=
            GrindCheckers.Common.exists_words64 (pb.length / 8) pb (by omega)
          have h8pws0 : 8 * pws0.length ≤ 2 ^ 64 := by omega
          have hpws0Ge8 : 8 ≤ pws0.length := by omega
          have hab8 : ab.length % 8 = 0 := by
            by_cases ha0 : alen = 0#64
            · have : ab.length = 0 := by rw [← hal, ha0]; rfl
              omega
            · have := mod8_of_or_and7 auxPtr alen (hAuxOk ha0).2; omega
          obtain ⟨aws, hawsL, hawsB⟩ :=
            GrindCheckers.Common.exists_words64 (ab.length / 8) ab (by omega)
          have h8aws : 8 * aws.length ≤ 2 ^ 64 := by omega
          have hAlenAws : alen.toNat = 8 * aws.length := by omega
          have hAuxArrEq : bytes auxPtr ab = array64 auxPtr aws := by
            rw [← hawsB, array64_eq_bytes auxPtr aws h8aws]
          have hSpP0 : bytes probPtr pb =
              (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, pws0.getD 2 0#64,
                pws0.getD 3 0#64, pws0.getD 4 0#64, pws0.getD 5 0#64, pws0.getD 6 0#64,
                pws0.getD 7 0#64] ⋆ array64 (probPtr + 64#64) (pws0.drop 8)) := by
            rw [← hpws0B, ← array64_eq_bytes probPtr pws0 h8pws0,
              array64_split_at probPtr pws0 8 hpws0Ge8, list_take8_eq pws0 hpws0Ge8]
          let nW := pws0.getD 2 0#64; let pW := pws0.getD 3 0#64; let ngW := pws0.getD 4 0#64
          have hmP8O : (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
              pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
            OpaqueFrame (array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
              array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0 := by
            unfold OpaqueFrame at hm0 ⊢; rw [hSpP0] at hm0
            dsimp only [nW, pW, ngW]; exact sep_cast hm0 (by ac_rfl)
          clear hm0
          sym =>
            fsteps
            ftactic =>
              clear_dead_joins
              have hmP8 : (array64 probPtr [pws0.getD 0 0#64, pws0.getD 1 0#64, nW, pW, ngW,
                  pws0.getD 5 0#64, pws0.getD 6 0#64, pws0.getD 7 0#64] ⋆
                array64 (probPtr + 64#64) (pws0.drop 8) ⋆ bytes auxPtr ab ⋆
                array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m0 := by
                unfold OpaqueFrame at hmP8O; exact sep_cast hmP8O (by ac_rfl)
              clear hmP8O
              have hRet0P8 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb → Q (0#64, ()) m0 :=
                rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8
                  (by rw [hSpP0]; exact sep_cast hmP8 (by ac_rfl))
              refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
                (hProbSz (nW, pW, ngW, ()) _ _ X ?_)
              dsimp only [bwenProbBytesSizeSpec]
              let expPNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
              let expPBv := BitVec.ofNat 64 expPNat
              have hexpPLt := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
              have hexpPToNat : expPBv.toNat = expPNat := toNat_ofNat_lt64 (by omega)
              by_cases hSzNe : expPBv ≠ plen
              · sym =>
                  fsteps
                  tactic =>
                    refine hRet0P8 fun _ _ _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                    have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                    subst hpEq; have hd := decodeProbWords_some_dims hdec'
                    apply hSzNe; apply BitVec.eq_of_toNat_eq
                    rw [hexpPToNat, hpl]; dsimp only [expPNat, nW, pW, ngW]
                    rw [hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2]; omega
              replace hSzNe : expPBv = plen := Classical.not_not.mp hSzNe
              dsimp only [expPBv, expPNat] at hSzNe
              sym =>
                fsteps
                ftactic =>
                  refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
                    (hWorkBytes (nW, pW, ngW, ()) _ _ X ?_)
                  dsimp only [bwenVsolvWorkBytesSpec]
                  let needNat := bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat
                  let needBv := BitVec.ofNat 64 needNat
                  have hneedLt := bwenVsolvWorkBytes_lt_2_60 nW.toNat pW.toNat ngW.toNat
                  have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
                  by_cases hNeed0 : needBv = 0#64
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ _ _ pws' P hbp' hdec' _ => ?_
                        have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        have h0n : needNat = 0 := by rw [← hneedToNat, hNeed0]; rfl
                        dsimp only [needNat, nW, pW, ngW] at h0n
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at h0n
                        exact bwenVsolvWorkBytes_ne_zero_of_valid hd.2.2.2.2.1 hd.2.2.2.2.2.1
                          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 h0n
                  by_cases hWlt : wlen.toNat < needBv.toNat
                  · sym =>
                      fsteps
                      tactic =>
                        refine hRet0P8 fun _ _ _ _ _ _ _ pws' P hbp' hdec' hwbLe => ?_
                        have hpEq : pws' = pws0 := bytes64_inj (hbp'.trans hpws0B.symm)
                        subst hpEq; have hd := decodeProbWords_some_dims hdec'
                        rw [hneedToNat] at hWlt; dsimp only [needNat, nW, pW, ngW] at hWlt
                        rw [hd.2.1, hd.2.2.1, hd.2.2.2.1] at hWlt; omega
                  dsimp only [needBv, needNat] at hNeed0 hWlt
                  have hneedNeN : needNat ≠ 0 := fun h0 =>
                    hNeed0 (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
                  obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ :=
                    valid_dims_of_bwenVsolvWorkBytes_ne_zero hneedNeN
                  have hwGeNeed : needNat ≤ wb.length := by rw [hneedToNat] at hWlt; omega
                  let wwsZ := zeroOutHdr ++ wws.drop 8
                  have hwwsZL : wwsZ.length = wws.length := by
                    dsimp only [wwsZ, zeroOutHdr]; simp; omega
                  have hwwsZ8 : wwsZ.length * 8 = wb.length := by omega
                  have hneedWwsZ : bwenVsolvWorkBytes nW.toNat pW.toNat ngW.toNat ≤
                      wwsZ.length * 8 := by dsimp only [needNat] at hwGeNeed; omega
                  obtain ⟨hdrWs0, ps0, cfg0, st0, sb0, Rtail, hhdr0L, hwf0,
                      hSlabFwd, hSlabRevRaw, hSlabRevState⟩ :=
                    vsolv_work_slab_split (workPtr := workPtr) (wws := wwsZ)
                      hn1 hnM hp1 hpM hngP hneedWwsZ (by omega)
                  have hhdr0Eq : hdrWs0 = zeroOutHdr := by
                    obtain ⟨wb2, hwb2L, hmWb2, htake2, _⟩ :=
                      hSlabRevRaw hdrWs0 ps0 cfg0 st0 sb0 ((bytes64 wwsZ).At workPtr)
                        hhdr0L (hwf0 st0) (hSlabFwd _ rfl)
                    have hwbEq : wb2 = bytes64 wwsZ :=
                      bytes_eq_of_at_eq (by rw [hwb2L, bytes64_length_eq]; omega) (by omega) hmWb2
                    rw [hwbEq, bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl] at htake2
                    exact bytes64_inj htake2.symm
                  subst hhdr0Eq
                  obtain ⟨probPtrWork, cfgPtrWork, stPtrWork, hPDef, hCDef, hSDef⟩ :
                      ∃ pP cP sP : BitVec 64, EntryPtrs workPtr pP cP sP nW.toNat pW.toNat :=
                    ⟨_, _, _, rfl, rfl, rfl⟩
                  have hPtrsBv := vsolv_entry_ptrs_eq workPtr nW pW hpM
                  have hProbAddrEq := hPtrsBv.1.trans hPDef.symm
                  have hCfgAddrEq := hPtrsBv.2.1.trans hCDef.symm
                  have hStAddrEq := hPtrsBv.2.2.1.trans hSDef.symm
                  have hmSlab : (bytes probPtr pb ⋆ BwenProbMem probPtrWork ps0 ⋆
                      (array64 workPtr zeroOutHdr ⋆ BwenVsolvCfgMem cfgPtrWork cfg0 ⋆
                        BwenVsolvStateMem stPtrWork st0 ⋆
                        VsolvWorkArraysMem workPtr nW.toNat pW.toNat ngW.toNat sb0 ⋆ Rtail ⋆
                        bytes auxPtr ab ⋆ R)) m0 := by
                    have hcomb : (array64 workPtr zeroOutHdr ⋆
                        array64 (workPtr + 64#64) (wws.drop 8)) =
                        bytes workPtr (bytes64 wwsZ) := by
                      rw [← array64_eq_bytes workPtr wwsZ (by omega), array64_append]; rfl
                    have hmZ : (bytes workPtr (bytes64 wwsZ) ⋆
                        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m0 := by
                      rw [← hcomb, hSpP0]; exact sep_cast hmP8 (by ac_rfl)
                    rw [hPDef, hCDef, hSDef]
                    exact sep_cast (sep_mono hSlabFwd hmZ) (by ac_rfl)
                  clear hmP8 hPtrsBv hSlabFwd
                  sym =>
                    fsteps
                    ftactic =>
                      refine head_wp_call (vs := (probPtr, plen, probPtrWork, ()))
                        (by simp only [vals, Arg.val, hProbAddrEq])
                        (hParse (probPtr, plen, probPtrWork, ()) _ _ X
                          ⟨pb, ps0, _, hmSlab, hpl, hpb60, fun okP psP m1 hm1 hCompP hokP => ?_⟩)
                      clear_dead_joins
                      cases okP
                      · sym =>
                          fsteps
                          tactic =>
                            refine rejoin_slab_ret0 hQ hwwsZ8 (hwf0 st0) hSlabRevRaw
                              (by rw [hPDef, hCDef, hSDef] at hm1; exact sep_cast hm1 (by ac_rfl))
                              fun _ hpNe hwNW _ _ hpAl' _ pws' P hbp' hdec' _ => ?_
                            have hPneW : probPtrWork ≠ 0#64 :=
                              hPDef ▸ (vsolv_slab_ptrs_ne_zero hn1 hnM hp1 hpM hngP hwGeNeed hwNW).1
                            exact Bool.false_ne_true
                              (hCompP hpNe hPneW hpAl' ⟨pws', P, hbp', hdec'⟩)
                      obtain ⟨_, hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
                      have hpwsEq : pws = pws0 := bytes64_inj (hpwsB.trans hpws0B.symm)
                      subst hpwsEq
                      have hpsN : psP.n = nW := hLayout.2.2.2.2.1
                      have hpsP : psP.p = pW := hLayout.2.2.2.2.2.1
                      have hpsNg : psP.nGroups = ngW := hLayout.2.2.2.2.2.2.1
                      obtain ⟨RprobTail, hToProb, hFromProb⟩ :=
                        bwn1_probBuf_split (probOutPtr := probPtrWork) (R := emp) hLayout
                      have hFromProbP : FromProbHyp probPtr workPtr pb psP pbP RprobTail := by
                        intro m' hm'; rw [hpsN, hpsP] at hm' ⊢; rw [← hPDef] at hm' ⊢
                        have h1 := hFromProb m' hm'; rwa [hpwsB] at h1
                      dsimp only [wp, Arg.val]; refine ⟨fun _ => ?_, fun h => nomatch h⟩
                      rw [hStAddrEq, hCfgAddrEq, hProbAddrEq, ← hpsN, ← hpsP]
                      exact hK pws aws wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail
                        probPtrWork cfgPtrWork stPtrWork m1 hwAl hwwsZ8 hpwsB hawsB hLayout
                        (hpsN ▸ hn1) (hpsN ▸ hnM) (hpsP ▸ hp1) (hpsP ▸ hpM)
                        (hpsNg ▸ hpsP ▸ hngP) (hpsN ▸ hpsP ▸ hpsNg ▸ hwGeNeed) hAlenAws hAuxArrEq
                        ⟨hpsN ▸ hpsP ▸ hPDef, hpsN ▸ hpsP ▸ hCDef, hpsN ▸ hpsP ▸ hSDef⟩
                        hprobWorkNe hw0 (fun st => hpsN ▸ hpsP ▸ hpsNg ▸ hwf0 st)
                        hToProb hFromProbP
                        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevRaw)
                        (by dsimp only; rw [hpsN, hpsP, hpsNg]; exact hSlabRevState)
                        (by rw [hpsN, hpsP, hpsNg]; exact hm1)

/-- Master `bwen_vsolv_solve_and_check_bytes` WP theorem (`<= std3`): verifies full memory safety,
termination, certified Fenchel duality (`BwenVsolvBytesWitness` on `rc = 1#64`), unconditional
Tier-1 code-level convergence (`BwenVsolvConvergeWitness` across direct/pin-snap/rollback/max-iter
exits), and full completeness (`ows.getD 6 0#64 = BitVec.ofNat 64 P.n`). -/
public theorem bwen_vsolv_solve_and_check_bytes_wp (Γ : Env)
    (hProbSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hScreen : Γ.Has "bwen_cert_screen" bwenCertScreenSpec)
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsSpec)
    (hPins : Γ.Has "bwen_vsolv_apply_screen_pins" bwenVsolvApplyScreenPinsSpec)
    (hInit : Γ.Has "bwen_vsolv_init_state" bwenVsolvInitStateSpec)
    (hCore : Γ.Has "bwen_vsolv_solve_core" bwenVsolvSolveCoreSpec) :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, auxPtr, alen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb60, hab60, hwb60, hQ⟩
  refine func_wp_eq (entrySlice_eq probPtr plen auxPtr alen workPtr wlen) ?_
  refine entry_slice_wp hProbSz hWorkBytes hParse hm hpl hal hwl hpb60 hab60 hwb60 hQ ?_
  intro pws aws wwsZ psP pbP cfg0 st0 sb0 RprobTail Rtail probPtrWork cfgPtrWork stPtrWork m1
    hwAl hwwsZ8 hpwsB hawsB hLayout hn1 hnM hp1 hpM hngP hneedP hAlenAws hAuxArrEq
    hPtrs hprobWorkNe hw0 hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1
  exact post_parse_wp hInit hCore hScreen hPreNorm hPins hCheckVal hRefr hRescale hQ hwl hwAl hwwsZ8
    hpwsB hawsB hLayout hn1 hnM hp1 hpM hngP hneedP hAlenAws hAuxArrEq hPtrs
    hprobWorkNe hw0 hwf0 hToProb hFromProbP hSlabRevRawP hRevStateP hm1

#assert_std3 bwen_vsolv_solve_and_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
