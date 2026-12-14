/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `NumOpt.Proofs.Solver.SolveEntryHelpers`: Wire & Framing Helpers for `SolveEntry` (`<= std3`)

Shared wire/alignment/decoding helpers, struct framing, rejoin lemmas, and `VsolvStateMem`
view-split lemmas used by `SolveEntryPost` and `SolveEntry`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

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

@[expose] public def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P


public theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

public theorem bytes_eq_of_at_eq {a : BitVec 64} {bs1 bs2 : List UInt8}
    (hlen : bs1.length = bs2.length) (h64 : bs1.length ≤ 2 ^ 64)
    (heq : bs1.At a = bs2.At a) : bs1 = bs2 := by
  have h1 : Mem.loadBytes (bs1.At a) a bs1.length = some bs1 :=
    loadBytes_sep_At (a := a) (bs := bs1) (R := emp) h64 (by rw [sep_emp])
  have h2 : Mem.loadBytes (bs2.At a) a bs2.length = some bs2 :=
    loadBytes_sep_At (a := a) (bs := bs2) (R := emp) (by omega) (by rw [sep_emp])
  rw [heq, hlen] at h1
  exact Option.some.inj (h1.symm.trans h2)

public theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

public theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

public theorem bytes64_replicate_zero (k : Nat) :
    bytes64 (List.replicate k 0#64) = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bytes64 (List.replicate k 0#64) = _
    have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0, ih, show 8 * (k + 1) = 8 * k + 8 by omega]
    simp only [List.replicate_succ, List.cons_append, List.nil_append]

public theorem zero_hdr_word6_of_replicate {wb : List UInt8} {ows : List (BitVec 64)}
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

public theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

public theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

public theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

public theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

public theorem array64_split_null (p : BitVec 64) (ws : List (BitVec 64)) :
    array64 p ws =
      ((if p = 0#64 then emp else array64 p ws) ⋆
       (if p = 0#64 then array64 p ws else emp)) := by
  by_cases h : p = 0#64 <;> simp [h, emp_sep, sep_emp]

public theorem list_eq_of_getD {xs ys : List (BitVec 64)}
    (hlen : xs.length = ys.length)
    (hget : ∀ k, k < xs.length → xs.getD k 0#64 = ys.getD k 0#64) :
    xs = ys := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h1 := hget i hi1
  rwa [GrindCheckers.Common.getD_eq_getElem xs i 0#64 hi1,
    GrindCheckers.Common.getD_eq_getElem ys i 0#64 hi2] at h1

public theorem ptr_add_ne_zero {base : BitVec 64} {off len : Nat}
    (hoffPos : 0 < off) (hoffLt : off < len) (hnoWrap : base.toNat + len < 2 ^ 64) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [bv64_add_toNat base (BitVec.ofNat 64 off) (by rw [toNat_ofNat_lt64 (by omega)]; omega),
    toNat_ofNat_lt64 (by omega)] at h1
  change base.toNat + off = 0 at h1; omega

public theorem dite_none_eq_some {c : Prop} [Decidable c] {α : Type _} {f : c → α} {a : α}
    (h : (if hc : c then some (f hc) else none) = some a) :
    ∃ hc : c, f hc = a := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceDIte] at h; cases h

public theorem decodeProbWords_some_dims {pws : List (BitVec 64)} {P : UnifiedProb}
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

public theorem parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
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

public theorem validatedProb_of_parsed_decode {bufPtr : BitVec 64} {pws : List (BitVec 64)}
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

public theorem decodeProbWords_of_parsed_validated_eq {bufPtr : BitVec 64}
    {pws : List (BitVec 64)} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hpars : ParsedProbLayout bufPtr pws ps pb) (hval : ValidatedProb ps pb P) :
    decodeProbWords pws = some P := by
  obtain ⟨P', hn, hp, hng, hdec, hX, hY, hC, hGp, hGk⟩ :=
    decodeProbWords_of_parsed_validated hpars hval
  have hEq : P' = P := unifiedProb_eq_of_fields hn hp hng hX hY hC hGp hGk
  rwa [hEq] at hdec

public theorem tier1SolveConverges_of_cert_validated {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {betaWs : List (BitVec 64)} {tol Dlo Phi ghi : BitVec 64} {maxIters : Nat}
    (hVal : ValidatedProb ps pb P)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi) :
    Tier1SolveConverges P tol maxIters betaWs := by
  intro hng0 _ _ _ loVal hiVal hlo hhi hcurv _ βstar _ _ _ hstar _ _ _
  exact tier1_obj_sub_le_of_cert_validated hVal hng0 hw loVal hiVal hlo hhi hcurv hstar

public theorem sep_map_exists {α : Type} {P : Mem 64 → Prop} {P' : α → Mem 64 → Prop}
    {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m1, P m1 → ∃ a, P' a m1) (hm : (P ⋆ Q) m) :
    ∃ a, (P' a ⋆ Q) m :=
  sep_ex_l.mp (sep_mono h hm)

/-! ## 2. Struct Framing, Offset Arithmetic, & Rejoin Helpers -/

public theorem bwenVsolvCfgMem_eq_cells (cfgPtr : BitVec 64) (cfg : BwenVsolvCfgStruct) :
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
  rw [show cfgPtr + 8#64 + 8#64 = cfgPtr + 16#64 by wnf_omega,
      show cfgPtr + 16#64 + 8#64 = cfgPtr + 24#64 by wnf_omega,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 16#64) cfg.enableScreen cfg.checkFreq,
      ← cell_i32_pair_eq_cell64 (cfgPtr + 24#64) cfg.warmStart cfg.reserved,
      show cfgPtr + 16#64 + 4 = cfgPtr + 20#64 by wnf_omega,
      show cfgPtr + 24#64 + 4 = cfgPtr + 28#64 by wnf_omega, sep_emp]
  fperm

public theorem bwenVsolvStateMem_split_cert (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
       array64 (stPtr + 72#64)
         [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutMem
  rw [array64_append, bwenCertOutStruct_toWords_length]

public theorem vsolv_entry_ptrs_eq (workPtr nW pW : BitVec 64)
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

public theorem vsolv_slab_ptrs_ne_zero {workPtr : BitVec 64} {n p ng wlen : Nat}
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

public abbrev NoC3 (probPtr plen _auxPtr alen workPtr wlen : BitVec 64)
    (pb wb : List UInt8) : Prop :=
  workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
  (wlen &&& 7#64) = 0#64 →
  (plen &&& 7#64) = 0#64 →
  (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
  ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = pb → decodeProbWords pws = some P →
    bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length → False

public abbrev SolvePostQ (probPtr plen auxPtr alen workPtr wlen : BitVec 64)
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
    (workPtr.toNat + wb.length < 2 ^ 64 → probPtr.toNat + pb.length < 2 ^ 64 →
      (wlen &&& 7#64) = 0#64 → (plen &&& 7#64) = 0#64 →
      (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
      ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws = pb → decodeProbWords pws = some P →
        bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
        ∃ ows : List (BitVec 64),
          bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
    Q (rc, ()) m'

@[expose] public def zeroOutHdr : List (BitVec 64) :=
  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64]

public abbrev Ret0PostQ (probPtr plen auxPtr alen workPtr wlen : BitVec 64)
    (pb ab wb : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (wb' : List UInt8) (m' : Mem 64),
    wb'.length = wb.length →
    (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
    (wb' = wb ∨ wb'.take bwenOutHdrBytes = bytes64 zeroOutHdr) →
    NoC3 probPtr plen auxPtr alen workPtr wlen pb wb →
    Q (0#64, ()) m'

public theorem ret0PostQ_of_solvePostQ {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q) :
    Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q := by
  intro wb' m' hwbL hm' hEq hNoC3
  refine hQ 0#64 wb' m' hwbL (Or.inl rfl) hm' (fun h => nomatch h)
    (fun ⟨ows, hows, hne⟩ hrep _ _ => ?_)
    (fun h1 h2 h3 h4 h5 pws P hbp hdec hwb =>
      False.elim (hNoC3 h1 h2 h3 h4 h5 pws P hbp hdec hwb))
  rcases hEq with rfl | htake
  · exact absurd (zero_hdr_word6_of_replicate hrep hows) hne
  · rw [htake] at hows; have heq : ows = zeroOutHdr := bytes64_inj hows
    rw [heq] at hne; exact absurd rfl hne

public theorem rejoin_unzeroed_ret0_gen {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m :=
  hQ wb m rfl hm (Or.inl rfl) hNoC3

public theorem rejoin_w8_ret0_gen {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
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
  refine hQ (bytes64 (zeroOutHdr ++ wws.drop 8)) m' (by rw [bytes64_length_eq, hlen]; omega) ?_
    (Or.inr (bytes64_take_hdr zeroOutHdr (wws.drop 8) rfl)) hNoC3
  have hm1 : ((array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8)) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := sep_cast hm' (by sep_perm)
  rw [hcomb] at hm1; exact sep_cast hm1 (by sep_perm)

public theorem rejoin_unzeroed_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m :=
  rejoin_unzeroed_ret0_gen (ret0PostQ_of_solvePostQ hQ) hm hNoC3

public theorem rejoin_w8_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wws : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : SolvePostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length)
    (hm' : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆
      array64 workPtr zeroOutHdr ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m')
    (hNoC3 : NoC3 probPtr plen auxPtr alen workPtr wlen pb wb) :
    Q (0#64, ()) m' :=
  rejoin_w8_ret0_gen (ret0PostQ_of_solvePostQ hQ) hwwsL hw8 hwb60 h8 hm' hNoC3

public abbrev EntryPtrs (workPtr probPtrW cfgPtrW stPtrW : BitVec 64) (n p : Nat) : Prop :=
  let off := bwenOutHdrBytes + p * 8 + n * 8 + bwenAlign8 p
  probPtrW = workPtr + BitVec.ofNat 64 off ∧
  cfgPtrW = workPtr + BitVec.ofNat 64 (off + 104) ∧
  stPtrW = workPtr + BitVec.ofNat 64 (off + 104 + 32)

public abbrev FromProbHyp (probPtr workPtr : BitVec 64) (pb : List UInt8)
    (psP : BwenProbStruct) (pbP : ProbBufs) (RprobTail : Mem 64 → Prop) : Prop :=
  let off := bwenOutHdrBytes + psP.p.toNat * 8 + psP.n.toNat * 8 + bwenAlign8 psP.p.toNat
  ∀ m0, (ProbMem (workPtr + BitVec.ofNat 64 off) psP pbP ⋆ RprobTail) m0 →
    (bytes probPtr pb ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 off) psP ⋆ emp) m0

public abbrev SlabRevRawHyp (workPtr : BitVec 64) (wwsZ : List (BitVec 64))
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

public abbrev SlabRevStateHyp (workPtr : BitVec 64) (wwsZ : List (BitVec 64))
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

public theorem rejoin_slab_ret0_gen {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
    {pb ab wb : List UInt8} {wwsZ : List (BitVec 64)} {n p ng : Nat}
    {ps' : BwenProbStruct} {cfg' : BwenVsolvCfgStruct}
    {st' : BwenVsolvStateStruct} {sb' : VsolvBufs}
    {R Rtail : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : Ret0PostQ probPtr plen auxPtr alen workPtr wlen pb ab wb R Q)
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
    dsimp only [off] at hm' ⊢; exact sep_cast hm' (by sep_perm)
  obtain ⟨⟨wb', hwbL, htake⟩, hmWb⟩ := sep_map_exists
    (P' := fun (s : { wb' : List UInt8 // wb'.length = wwsZ.length * 8 ∧
        wb'.take bwenOutHdrBytes = bytes64 zeroOutHdr }) => bytes workPtr s.val)
    (fun mW hmW =>
      let ⟨wb', hwbL, hmWb', htake, _⟩ := hRevRaw zeroOutHdr ps' cfg' st' sb' mW rfl hwf hmW
      ⟨⟨wb', hwbL, htake⟩, hmWb'⟩)
    hm1
  exact hQ wb' m' (by omega) (sep_cast hmWb (by sep_perm)) (Or.inr htake) hNoC3

public theorem rejoin_slab_ret0 {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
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
    Q (0#64, ()) m' :=
  rejoin_slab_ret0_gen (ret0PostQ_of_solvePostQ hQ) hwwsZL hwf hRevRaw hm' hNoC3

public theorem finish_solve_and_check {probPtr plen auxPtr alen workPtr wlen : BitVec 64}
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
    dsimp only [hdrAndOut, hdrWs'] at hm' ⊢; exact sep_cast hm' (by fperm)
  have hm2 := sep_mono hFromProb hm1
  rw [sep_emp] at hm2
  have hm3 : ((array64 workPtr hdrWs' ⋆ BwenProbMem (workPtr + BitVec.ofNat 64 hdrAndOut) ps ⋆
      BwenVsolvCfgMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104)) cfg ⋆
      VsolvStateMem (workPtr + BitVec.ofNat 64 (hdrAndOut + 104 + 32)) st' sb' ⋆ Rtail) ⋆
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m' := by
    dsimp only [hdrAndOut, hdrWs'] at hm2 ⊢; exact sep_cast hm2 (by fperm)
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
    (sep_cast hmWb (by fperm)) ?_ ?_ ?_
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
  · intro _ _ _ _ _ pws' P' hpB' hdecP' _
    have hpEq : pws' = pws := bytes64_inj (hpB'.trans hpwsB.symm)
    subst hpEq
    have hdims := decodeProbWords_some_dims hdecP'
    have hnEq : ps.n = BitVec.ofNat 64 P'.n := by
      apply BitVec.eq_of_toNat_eq
      rw [hLayout.2.2.2.2.1, hdims.2.1, toNat_ofNat_lt64]
      have := hdims.2.2.2.2.2.1; unfold bwenMaxDim at this; omega
    exact ⟨hdrWs', htake.symm, by dsimp only [hdrWs']; exact hnEq⟩

/-! ## 3. View Helpers, Join Invariants, & `bwen_vsolv_solve_and_check_bytes_wp` -/

@[expose] public def CfgAfterAux (aws : List (BitVec 64)) (cfg : BwenVsolvCfgStruct) : Prop :=
  cfg.tol = vsolvEffTolBits aws ∧ bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws

@[expose] public def CfgAfterAuxFull (aws : List (BitVec 64)) (p : Nat)
    (cfg : BwenVsolvCfgStruct) : Prop :=
  cfg.tol = vsolvEffTolBits aws ∧ bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws ∧
  (3 ≤ aws.length → (aws.getD 2 0#64 &&& 256#64) ≠ 0#64 → cfg.enableScreen = 0#32) ∧
  (aws.length < 3 + p → cfg.warmStart = 0#32)

public theorem vsolvPtrsAt_of_eq {workPtr : BitVec 64} {n p ng : Nat}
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

public abbrev stWords (st : BwenVsolvStateStruct) : List (BitVec 64) :=
  [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo, st.cert.tmp_hi,
   st.cert.certified, st.cert.screenedCount, st.cert.errCode, st.pBeta, st.pTheta, st.pScreen,
   st.pColNorm2, st.pColNormHi, st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp,
   st.pRTmp, st.iters]

public abbrev stTailArr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 (stPtr + 72#64)
    [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
     st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters]

public theorem vsolv_st_words_eq (stPtr : BitVec 64) (st : BwenVsolvStateStruct) :
    BwenVsolvStateMem stPtr st = array64 stPtr (stWords st) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords stWords
  simp only [List.cons_append, List.nil_append]

public theorem aux_theta_base_eq (auxPtr pW : BitVec 64) (hpM : pW.toNat ≤ bwenMaxDim) :
    auxPtr + 24#64 + pW * 8#64 = auxPtr + BitVec.ofNat 64 (8 * (3 + pW.toNat)) := by
  have hMax : bwenMaxDim = 1048576 := rfl
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem vsolv_split_screen (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct),
      VsolvStateMem stPtr { st with cert := out' } { sb with scrBs := scrBs' } =
        (array64 st.pTheta sb.thetaWs ⋆ array64 st.pColNormHi sb.cnhWs ⋆
          array (t := i8) st.pScreen scrBs' ⋆ BwenCertOutMem stPtr out' ⋆ Rf) := by
  refine ⟨stTailArr stPtr st ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun scrBs' out' => ?_⟩
  unfold VsolvStateMem; rw [bwenVsolvStateMem_split_cert]; dsimp only [stTailArr]; fperm

public theorem vsolv_split_checkVal (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct),
      VsolvStateMem stPtr { st with cert := out' } { sb with w2nWs := w2nWs' } =
        (array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
          array64 st.pWork2n w2nWs' ⋆ BwenCertOutMem stPtr out' ⋆ Rf) := by
  refine ⟨stTailArr stPtr st ⋆ array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun w2nWs' out' => ?_⟩
  unfold VsolvStateMem; rw [bwenVsolvStateMem_split_cert]; dsimp only [stTailArr]; fperm

public theorem vsolv_split_refr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (rWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with rWs := rWs' } =
        (array64 st.pBeta sb.betaWs ⋆ array64 st.pR rWs' ⋆ Rf) := by
  refine ⟨BwenVsolvStateMem stPtr st ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, fun rWs' => ?_⟩
  unfold VsolvStateMem; fperm

public theorem vsolv_split_rescale (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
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
  dsimp only [stTailArr]; fperm

public theorem vsolv_split_bprev_scr (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (bpWs : List (BitVec 64)) (scrBs : List (BitVec 8)),
      VsolvStateMem stPtr st { sb with betaPrevWs := bpWs, scrBs := scrBs } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pBetaPrev bpWs ⋆
          array (t := i8) st.pScreen scrBs ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun bpWs scrBs => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; fperm

public theorem vsolv_split_rollback (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (betaWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with betaWs := betaWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta betaWs' ⋆
          array64 st.pBetaPrev sb.betaPrevWs ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, fun betaWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; fperm

public theorem vsolv_split_beta (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (betaWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with betaWs := betaWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pBeta betaWs' ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pTheta sb.thetaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun betaWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; fperm

public theorem vsolv_split_theta (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (thWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with thetaWs := thWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pTheta thWs' ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pBeta sb.betaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs, fun thWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; fperm

public theorem vsolv_split_theta_rtmp (stPtr : BitVec 64) (st : BwenVsolvStateStruct)
    (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop, ∀ (thWs' rTmpWs' : List (BitVec 64)),
      VsolvStateMem stPtr st { sb with thetaWs := thWs', rTmpWs := rTmpWs' } =
        (array64 stPtr (stWords st) ⋆ array64 st.pTheta thWs' ⋆
          array64 st.pRTmp rTmpWs' ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pBeta sb.betaWs ⋆ array (t := i8) st.pScreen sb.scrBs ⋆
    array64 st.pColNorm2 sb.cn2Ws ⋆ array64 st.pColNormHi sb.cnhWs ⋆
    array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs,
    fun thWs' rTmpWs' => ?_⟩
  unfold VsolvStateMem OpaqueFrame; rw [vsolv_st_words_eq]; fperm

@[expose] public def PostSolveInv (workPtr auxPtr probPtrW cfgPtrW stPtrW : BitVec 64)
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

public theorem vsolv_eff_tol_ge8 {aws : List (BitVec 64)} (h1 : 1 ≤ aws.length) :
    aws.getD 0 0#64 = vsolvEffTolBits aws := by
  unfold vsolvEffTolBits; simp only [h1, ↓reduceIte]

public theorem vsolv_eff_tol_lt8 {aws : List (BitVec 64)} (h0 : aws.length = 0) :
    vsolvDefaultTolBits = vsolvEffTolBits aws := by
  unfold vsolvEffTolBits; rw [h0]; rfl

public theorem vsolv_eff_max_lt16 {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (hlt : aws.length < 2) (hmi : cfg.maxIters = 5000#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  have hge : ¬(2 ≤ aws.length) := by omega
  simp only [hmi, hge, ↓reduceIte]; rfl

public theorem vsolv_eff_max_ge16_pos {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (h2 : 2 ≤ aws.length) (hpos : (0#64 : BitVec 64) < aws.getD 1 0#64)
    (hmi : cfg.maxIters = aws.getD 1 0#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  have hne : aws.getD 1 0#64 ≠ 0#64 := by
    intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
  simp only [hmi, h2, hne, ↓reduceIte]

public theorem vsolv_eff_max_ge16_zero {aws : List (BitVec 64)} (cfg : BwenVsolvCfgStruct)
    (h2 : 2 ≤ aws.length) (h0 : aws.getD 1 0#64 = 0#64)
    (hmi : cfg.maxIters = 5000#64) :
    bwenVsolvMaxItersEff cfg = vsolvEffMaxIters aws := by
  unfold bwenVsolvMaxItersEff vsolvEffMaxIters
  simp only [hmi, h2, h0, ↓reduceIte]; rfl


public theorem vsolv_open_hdr (stPtr : BitVec 64) (st : BwenVsolvStateStruct) (sb : VsolvBufs) :
    ∃ Rf : Mem 64 → Prop,
      VsolvStateMem stPtr st sb = (array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) := by
  refine ⟨array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆ array64 st.pR sb.rWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs, ?_⟩
  unfold VsolvStateMem OpaqueFrame stWords; rw [vsolv_st_words_eq]; fperm

public theorem vsolv_open_st_rd {stPtr : BitVec 64} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R1 R2 R3 : Mem 64 → Prop} {m : Mem 64}
    (hm : (R1 ⋆ R2 ⋆ VsolvStateMem stPtr st sb ⋆ R3) m) :
    ∃ Rf : Mem 64 → Prop, (array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) m := by
  obtain ⟨Rs, hO⟩ := vsolv_open_hdr stPtr st sb
  exact ⟨R1 ⋆ R2 ⋆ OpaqueFrame Rs ⋆ R3,
    by rw [hO] at hm; unfold OpaqueFrame at hm ⊢; exact sep_cast hm (by fperm)⟩

public theorem vsolv_open_cfg_st_rd {cfgPtr stPtr : BitVec 64} {cfg : BwenVsolvCfgStruct}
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
  rw [bwenVsolvCfgMem_eq_cells, hO] at hm; unfold OpaqueFrame at hm ⊢; exact sep_cast hm (by fperm)

public theorem vsolv_open_st_cfg_rd {cfgPtr stPtr : BitVec 64} {cfg : BwenVsolvCfgStruct}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (R1 ⋆ VsolvStateMem stPtr st sb ⋆ (BwenVsolvCfgMem cfgPtr cfg ⋆ R2)) m) :
    ∃ Rf : Mem 64 → Prop,
      (cell64 cfgPtr cfg.tol ⋆ array64 stPtr (stWords st) ⋆ OpaqueFrame Rf) m :=
  vsolv_open_cfg_st_rd (R1 := R1) (R2 := R2) (sep_cast hm (by fperm))


end LeanQbe.T.Examples.NumOpt.Proofs.Solver.SolveEntry
