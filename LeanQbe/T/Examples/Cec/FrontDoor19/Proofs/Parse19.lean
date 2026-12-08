/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER 1.9 Parsing (`Cec/FrontDoor19/Proofs/Parse19.lean`)

Proves `fd19_hdr_tail_wp`, `fd19_hdr_field_wp`, `fd19_parse_hdr_wp`, `fd19_skip_lits_wp`,
`fd19_sum_sizes_wp`, and `fd19_skip_props_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. Pure Helpers for Header Tail & Literal/Justice Skipping -/

private theorem parseHdr19Tail_step_nl {bs : List UInt8} {pos rem pEnd : Nat} {acc : List Nat}
    (h : parseCh bs pos 10 = some pEnd) :
    parseHdr19Tail bs pos (rem + 1) acc = some (acc.reverse, pEnd) := by
  unfold parseHdr19Tail
  simp [h]

private theorem parseHdr19Tail_step_field {bs : List UInt8} {pos rem pSp pNext : Nat}
    {acc : List Nat} {v : UInt32}
    (hNl : parseCh bs pos 10 = none) (hSp : parseCh bs pos 32 = some pSp)
    (hDec : parseDec bs pSp = some (v, pNext)) :
    parseHdr19Tail bs pos (rem + 1) acc =
      parseHdr19Tail bs pNext rem (v.toNat :: acc) := by
  conv => lhs; unfold parseHdr19Tail
  simp [hNl, hSp, hDec]

private theorem parseHdr19Tail_nl_none {bs : List UInt8} {pos rem : Nat} {acc : List Nat}
    (hNl : parseCh bs pos 10 = none) (hFail : parseCh bs pos 32 = none) :
    parseHdr19Tail bs pos (rem + 1) acc = none := by
  unfold parseHdr19Tail
  simp [hNl, hFail]

private theorem parseHdr19Tail_dec_none {bs : List UInt8} {pos rem pSp : Nat} {acc : List Nat}
    (hNl : parseCh bs pos 10 = none) (hSp : parseCh bs pos 32 = some pSp)
    (hDec : parseDec bs pSp = none) :
    parseHdr19Tail bs pos (rem + 1) acc = none := by
  unfold parseHdr19Tail
  simp [hNl, hSp, hDec]

private theorem list_reverse_cons_getD {acc : List Nat} {v idx tgt : Nat}
    (hLen : acc.length = idx) :
    (v :: acc).reverse.getD tgt 0 =
      if idx == tgt then v else acc.reverse.getD tgt 0 := by
  simp only [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append]
  have hRevLen : acc.reverse.length = idx := by simp [hLen]
  rw [hRevLen]
  by_cases hLt : tgt < idx
  · have hNe : (idx == tgt) = false := beq_false_of_ne (by omega)
    simp [hLt, hNe]
  · by_cases hEq : tgt = idx
    · subst hEq; simp
    · have hNe : (idx == tgt) = false := beq_false_of_ne (by omega)
      have hGt : ¬ tgt - idx < 1 := by omega
      have hNone : acc.reverse[tgt]? = none := List.getElem?_eq_none (by omega)
      simp [hLt, hNe, hGt, hNone]

private theorem parseLitSecAux_step_nat {bs : List UInt8} {M rem pos pos1 pos2 : Nat}
    {acc : Array UInt32} {lit : UInt32}
    (hDec : parseDec bs pos = some (lit, pos1)) (hMax : lit.toNat ≤ 2 * M + 1)
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseLitSecAux bs M (rem + 1) pos acc =
      parseLitSecAux bs M rem pos2 (acc.push lit) := by
  unfold parseLitSecAux
  conv => lhs; unfold parseAigOutsAux
  have hN : ¬ 2 * M + 1 < lit.toNat := by omega
  simp [hDec, hN, hCh]

private theorem parseJusticeSizesAux_step {bs : List UInt8} {rem pos pos1 pos2 : Nat}
    {acc : Array Nat} {sz : UInt32}
    (hDec : parseDec bs pos = some (sz, pos1))
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseJusticeSizesAux bs (rem + 1) pos acc =
      parseJusticeSizesAux bs rem pos2 (acc.push sz.toNat) := by
  conv => lhs; unfold parseJusticeSizesAux
  simp [hDec, hCh]

/-! ## 2. `fd19_hdr_tail_wp`, `fd19_skip_lits_wp`, `fd19_sum_sizes_wp` -/

/-- FrameCalc V2 WP soundness for `fd19_hdr_tail`. -/
public theorem fd19_hdr_tail_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19HdrTailSpec xs m Q X → Func.wp Γ fd19_hdr_tail_body xs m Q X := by
  rintro ⟨b, n, pos, target, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hNw, hm, hQ⟩
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (_pNl : BitVec 64) (rem : BitVec 32)
        (idx : BitVec 32) (ans : BitVec 32) (_v : BitVec 32) (_ok : Bool)
      ghost (acc : List Nat)
      inv
        (hRem : rem.toNat ≤ 4)
        (hIdx : idx.toNat = 4 - rem.toNat)
        (hAccLen : acc.length = idx.toNat)
        (hAns : ans.toNat = acc.reverse.getD target.toNat 0)
        (hParse : parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] =
          parseHdr19Tail (bs.take n.toNat) pCur.toNat rem.toNat acc)
      mem (bytesMem b bs ⋆ R)
      decreasing rem.toNat
    · fsteps_nogrp
      ftactic =>
        exact ⟨[], by decide, rfl, rfl, by simp, rfl, hm⟩
    · fsteps_nogrp
      · fcall hPch
        rename_i okNl pNl hNlT hNlF
        fsteps_nogrp
        · ftactic =>
            intro _
            have hRemPos : 0 < rem.toNat := ‹0 < rem.toNat›
            have hRemEq : rem.toNat = (rem.toNat - 1) + 1 := by omega
            have hCh : parseCh (bs.take n.toNat) pCur.toNat 10 =
                some pNl.toNat := hNlT ‹okNl = true›
            have hDone : parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] =
                some (acc.reverse, pNl.toNat) := by
              rw [hParse, hRemEq, parseHdr19Tail_step_nl hCh]
            exact ⟨acc.reverse, hDone, hAns⟩
        · ftactic => intro h; cases h
        · ftactic => exact hm
        · fcall hPch
          rename_i okSp pSp hSpT hSpF
          fsteps_nogrp
          · fcall hPnum
            rename_i okV pNext v hVT hVF
            fsteps_nogrp
            · tactic =>
                have hRemPos : 0 < rem.toNat := ‹0 < rem.toNat›
                have hRemEq : rem.toNat = (rem.toNat - 1) + 1 := by omega
                have hNlNone : parseCh (bs.take n.toNat) pCur.toNat 10 = none := hNlF ‹okNl = false›
                have hSpSome : parseCh (bs.take n.toNat) pCur.toNat 32 =
                    some pSp.toNat := hSpT ‹okSp = true›
                have hDecSome : parseDec (bs.take n.toNat) pSp.toNat =
                    some (UInt32.ofBitVec v, pNext.toNat) := hVT ‹okV = true›
                have hPNext : parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] =
                    parseHdr19Tail (bs.take n.toNat) pNext.toNat (rem.toNat - 1)
                      (v.toNat :: acc) := by
                  rw [hParse, hRemEq, parseHdr19Tail_step_field hNlNone hSpSome hDecSome]
                  rfl
                have hRemSub : (rem - 1).toNat = rem.toNat - 1 := by bv_omega
                have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 := by
                  bv_omega
                refine wp_join_group (ts := [i32])
                  (fun (ans', ()) m' =>
                    ans'.toNat = (v.toNat :: acc).reverse.getD target.toNat 0 ∧
                    (bytesMem b bs ⋆ R) m')
                  ?_ (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨?_, hm⟩
                          rw [list_reverse_cons_getD hAccLen, show idx = target from hc]
                          simp
                      · ftactic =>
                          refine ⟨?_, hm⟩
                          have hNe : (idx.toNat == target.toNat) = false :=
                            beq_false_of_ne (fun heq => hc (BitVec.eq_of_toNat_eq heq))
                          rw [list_reverse_cons_getD hAccLen, hNe]
                          exact hAns)
                rintro _ ⟨ans', ⟨⟩⟩ mNext ⟨hAns', hmNext⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨v.toNat :: acc,
                      ⟨by rw [hRemSub]; omega,
                       by rw [hIdxAdd, hRemSub]; omega,
                       by simp [hAccLen]; omega,
                       hAns',
                       by rw [hRemSub]; exact hPNext,
                       hmNext⟩,
                      by rw [hRemSub]; omega⟩
            · ftactic => intro h; cases h
            · ftactic =>
                intro _
                have hRemPos : 0 < rem.toNat := ‹0 < rem.toNat›
                have hRemEq : rem.toNat = (rem.toNat - 1) + 1 := by omega
                rw [hParse, hRemEq]
                exact parseHdr19Tail_dec_none (hNlF ‹okNl = false›) (hSpT ‹okSp = true›)
                  (hVF ‹okV = false›)
            · ftactic => exact hm
          · ftactic => intro h; cases h
          · ftactic =>
              intro _
              have hRemPos : 0 < rem.toNat := ‹0 < rem.toNat›
              have hRemEq : rem.toNat = (rem.toNat - 1) + 1 := by omega
              rw [hParse, hRemEq]
              exact parseHdr19Tail_nl_none (hNlF ‹okNl = false›) (hSpF ‹okSp = false›)
          · ftactic => exact hm
      · fcall hPch
        rename_i okNl pNl hNlT hNlF
        fsteps_nogrp
        · ftactic =>
            intro _
            have hRem0 : rem.toNat = 0 := by
              have h : ¬ 0#32 < rem := ‹_›
              rw [BitVec.lt_def] at h
              change ¬ 0 < rem.toNat at h; omega
            have hCh : parseCh (bs.take n.toNat) pCur.toNat 10 =
                some pNl.toNat := hNlT ‹okNl = true›
            have hDone : parseHdr19Tail (bs.take n.toNat) pos.toNat 4 [] =
                some (acc.reverse, pNl.toNat) := by
              rw [hParse, hRem0]
              unfold parseHdr19Tail
              simp [hCh]
            exact ⟨acc.reverse, hDone, hAns⟩
        · ftactic => intro h; cases h
        · ftactic => exact hm
        · ftactic => intro h; cases h
        · ftactic =>
            intro _
            have hRem0 : rem.toNat = 0 := by
              have h : ¬ 0#32 < rem := ‹_›
              rw [BitVec.lt_def] at h
              change ¬ 0 < rem.toNat at h; omega
            rw [hParse, hRem0]
            unfold parseHdr19Tail
            have hFail : parseCh (bs.take n.toNat) pCur.toNat 10 = none := by
              simpa using hNlF ‹okNl = false›
            rw [hFail]
        · ftactic => exact hm

/-- FrameCalc V2 WP soundness for `fd19_skip_lits`. -/
public theorem fd19_skip_lits_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19SkipLitsSpec xs m Q X → Func.wp Γ fd19_skip_lits_body xs m Q X := by
  rintro ⟨b, n, pos, cnt, maxlit, ⟨⟩⟩ m Q X ⟨bs, M, R, hLen, hNw, hMaxM, hML, hm, hQ⟩
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (k : BitVec 64) (_ok : Bool) (_lit : BitVec 32)
      ghost (acc : Array UInt32)
      inv
        (hK : k.toNat ≤ cnt.toNat)
        (hAcc : acc.size = k.toNat)
        (hParse : parseLitSecAux (bs.take n.toNat) M cnt.toNat pos.toNat #[] =
          parseLitSecAux (bs.take n.toNat) M (cnt.toNat - k.toNat) pCur.toNat acc)
      mem (bytesMem b bs ⋆ R)
      decreasing (cnt.toNat - k.toNat)
    · fsteps_nogrp
      ftactic => exact ⟨#[], Nat.zero_le _, rfl, by simp, hm⟩
    · fsteps_nogrp
      · fcall hPnum
        rename_i ok1 p1 lit1 hNumT hNumF
        fsteps_nogrp
        · ftactic => intro h; cases h
        · ftactic => exact hm
        · fcall hPch
          rename_i ok2 p2 hChT hChF
          fsteps_nogrp
          · ftactic =>
              have hKLtN : k.toNat < cnt.toNat := ‹k.toNat < cnt.toNat›
              have hKAdd : (k + 1).toNat = k.toNat + 1 := by
                have := cnt.isLt; bv_omega
              have hRem : cnt.toNat - k.toNat = (cnt.toNat - (k.toNat + 1)) + 1 := by omega
              have hDec : parseDec (bs.take n.toNat) pCur.toNat =
                  some (UInt32.ofBitVec lit1, p1.toNat) := hNumT ‹ok1 = true›
              have hLitMax : (UInt32.ofBitVec lit1).toNat ≤ 2 * M + 1 := by
                have : ¬ maxlit.toNat < lit1.toNat := ‹¬ maxlit.toNat < lit1.toNat›
                rw [hML] at this
                exact Nat.le_of_not_lt this
              have hCh10 : parseCh (bs.take n.toNat) p1.toNat 10 =
                  some p2.toNat := hChT ‹ok2 = true›
              have hPNext : parseLitSecAux (bs.take n.toNat) M cnt.toNat pos.toNat #[] =
                  parseLitSecAux (bs.take n.toNat) M (cnt.toNat - (k.toNat + 1)) p2.toNat
                    (acc.push (UInt32.ofBitVec lit1)) := by
                rw [hParse, hRem]
                exact parseLitSecAux_step_nat hDec hLitMax hCh10
              refine ⟨acc.push (UInt32.ofBitVec lit1),
                ⟨by rw [hKAdd]; omega,
                 by simp [hAcc]; omega,
                 by rw [hKAdd]; exact hPNext,
                 hm⟩,
                by rw [hKAdd]; omega⟩
          · ftactic => intro h; cases h
          · ftactic => exact hm
        · ftactic => intro h; cases h
        · ftactic => exact hm
      · ftactic =>
          intro _
          have hKEq : k.toNat = cnt.toNat := by omega
          have hDone : parseLitSecAux (bs.take n.toNat) M cnt.toNat pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse, hKEq, Nat.sub_self]
            rfl
          exact ⟨acc, hDone⟩
      · ftactic => exact hm

/-- FrameCalc V2 WP soundness for `fd19_sum_sizes`. -/
public theorem fd19_sum_sizes_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19SumSizesSpec xs m Q X → Func.wp Γ fd19_sum_sizes_body xs m Q X := by
  rintro ⟨b, n, pos, cnt, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hNw, hm, hQ⟩
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (k : BitVec 32) (_sz : BitVec 32) (sum : BitVec 64) (_ok : Bool)
      ghost (acc : Array Nat)
      inv
        (hK : k.toNat ≤ cnt.toNat)
        (hAcc : acc.size = k.toNat)
        (hBd : ∀ x ∈ acc.toList, x < 2 ^ 32)
        (hSumLe : acc.foldl (· + ·) 0 ≤ (2 ^ 32 - 1) * k.toNat)
        (hSum : sum.toNat = acc.foldl (· + ·) 0)
        (hParse : parseJusticeSizesAux (bs.take n.toNat) cnt.toNat pos.toNat #[] =
          parseJusticeSizesAux (bs.take n.toNat) (cnt.toNat - k.toNat) pCur.toNat acc)
      mem (bytesMem b bs ⋆ R)
      decreasing (cnt.toNat - k.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨#[], Nat.zero_le _, rfl, fun _ hx => by simp at hx, by simp, by simp, by simp, hm⟩
    · fsteps_nogrp
      · fcall hPnum
        rename_i ok1 p1 sz1 hNumT hNumF
        fsteps_nogrp
        · fcall hPch
          rename_i ok2 p2 hChT hChF
          fsteps_nogrp
          · ftactic =>
              have hKLtN : k.toNat < cnt.toNat := ‹k.toNat < cnt.toNat›
              have hKAdd : (k + 1).toNat = k.toNat + 1 := by
                have := cnt.isLt; bv_omega
              have hRem : cnt.toNat - k.toNat = (cnt.toNat - (k.toNat + 1)) + 1 := by omega
              have hDec : parseDec (bs.take n.toNat) pCur.toNat =
                  some (UInt32.ofBitVec sz1, p1.toNat) := hNumT ‹ok1 = true›
              have hCh10 : parseCh (bs.take n.toNat) p1.toNat 10 =
                  some p2.toNat := hChT ‹ok2 = true›
              have hSzLt : sz1.toNat < 2 ^ 32 := sz1.isLt
              have hCntLt : cnt.toNat < 2 ^ 32 := cnt.isLt
              have hNoOv : sum.toNat + sz1.toNat < 2 ^ 64 := by
                have h1 : sum.toNat ≤ (2 ^ 32 - 1) * k.toNat := by rw [hSum]; exact hSumLe
                have h2 : (2 ^ 32 - 1) * k.toNat + (2 ^ 32 - 1) = (2 ^ 32 - 1) * (k.toNat + 1) := by
                  omega
                have h3 : (2 ^ 32 - 1) * (k.toNat + 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
              have hSumAdd : (sum + BitVec.setWidth 64 sz1).toNat =
                  (acc.push sz1.toNat).foldl (· + ·) 0 := by
                have hF : (acc.push sz1.toNat).foldl (· + ·) 0 =
                    acc.foldl (· + ·) 0 + sz1.toNat := by
                  simp
                rw [hF, ← hSum]
                bv_omega
              have hPNext : parseJusticeSizesAux (bs.take n.toNat) cnt.toNat pos.toNat #[] =
                  parseJusticeSizesAux (bs.take n.toNat) (cnt.toNat - (k.toNat + 1)) p2.toNat
                    (acc.push sz1.toNat) := by
                rw [hParse, hRem]
                exact parseJusticeSizesAux_step hDec hCh10
              refine ⟨acc.push sz1.toNat,
                ⟨by rw [hKAdd]; omega,
                 by simp [hAcc]; omega,
                 fun x hx => by
                   simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                   rcases hx with h | rfl
                   · exact hBd x h
                   · exact hSzLt,
                 by
                   simp only [Array.foldl_push, hKAdd]
                   have : (2 ^ 32 - 1) * (k.toNat + 1) = (2 ^ 32 - 1) * k.toNat + (2 ^ 32 - 1) := by
                     omega
                   omega,
                 hSumAdd,
                 by rw [hKAdd]; exact hPNext,
                 hm⟩,
                by rw [hKAdd]; omega⟩
          · ftactic => intro h; cases h
          · ftactic => exact hm
        · ftactic => intro h; cases h
        · ftactic => exact hm
      · ftactic =>
          intro _
          have hKEq : k.toNat = cnt.toNat := by omega
          have hDone : parseJusticeSizesAux (bs.take n.toNat) cnt.toNat pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse, hKEq, Nat.sub_self]
            rfl
          exact ⟨acc, hDone, hSum⟩
      · ftactic => exact hm

/-! ## 3. `fd19_hdr_field_wp`, `fd19_parse_hdr_wp`, `fd19_skip_props_wp` -/

private theorem parseAigerHdr19_of_prefix_tail {bs : List UInt8}
    {M I L O A : BitVec 32} {p13 pEnd : Nat} {fields : List Nat}
    (hPfx : parseAigerHdrPrefix bs =
      some (M.toNat, I.toNat, L.toNat, O.toNat, A.toNat, p13))
    (hTail : parseHdr19Tail bs p13 4 [] = some (fields, pEnd))
    (hMax : M.toNat ≤ aigerMaxM) (hSum : M.toNat = I.toNat + L.toNat + A.toNat) :
    parseAigerHdr19 bs = some ({
      M := M.toNat, I := I.toNat, L := L.toNat, O := O.toNat, A := A.toNat,
      B := fields.getD 0 0, C := fields.getD 1 0,
      J := fields.getD 2 0, F := fields.getD 3 0,
      nFields := 5 + fields.length
    }, pEnd) := by
  unfold parseAigerHdr19
  simp only [bind, Option.bind]
  rw [hPfx]; dsimp only
  rw [hTail]; dsimp only
  have hCond : (decide (M.toNat ≤ aigerMaxM) && M.toNat == I.toNat + L.toNat + A.toNat) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hMax, hSum⟩
  simp [hCond]

private theorem parseCh_bv_some {bs : List UInt8} (c : UInt8) {p : BitVec 64} {ok : Bool}
    {p' : BitVec 64} {cb : BitVec 8} (hc : cb = c.toBitVec := by decide)
    (h : ok = true → parseCh bs p.toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) : parseCh bs p.toNat c = some p'.toNat := by
  simpa [hc] using h hok

private theorem parseCh_bv_none {bs : List UInt8} (c : UInt8) {p : BitVec 64} {ok : Bool}
    {cb : BitVec 8} (hc : cb = c.toBitVec := by decide)
    (h : ok = false → parseCh bs p.toNat ⟨cb⟩ = none)
    (hok : ok = false) : parseCh bs p.toNat c = none := by
  simpa [hc] using h hok

private theorem parseCh0_bv_some {bs : List UInt8} (c : UInt8) {ok : Bool} {p' : BitVec 64}
    {cb : BitVec 8} (hc : cb = c.toBitVec := by decide)
    (h : ok = true → parseCh bs (0#64).toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) : parseCh bs 0 c = some p'.toNat := by
  simpa [hc] using h hok

private theorem parseCh0_bv_none {bs : List UInt8} (c : UInt8) {ok : Bool}
    {cb : BitVec 8} (hc : cb = c.toBitVec := by decide)
    (h : ok = false → parseCh bs (0#64).toNat ⟨cb⟩ = none)
    (hok : ok = false) : parseCh bs 0 c = none := by
  simpa [hc] using h hok

/-- FrameCalc V2 WP soundness for `fd19_hdr_field`. -/
public theorem fd19_hdr_field_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, fd19HdrFieldSpec xs m Q X → Func.wp Γ fd19_hdr_field_body xs m Q X := by
  rintro ⟨b, n, target, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hNw, hm, hQ⟩
  sym =>
    fsteps_nogrp
    fcall hPch; rename_i ok0 p1 h0T h0F; fsteps_nogrp
    · fcall hPch; rename_i ok1 p2 h1T h1F; fsteps_nogrp
      · fcall hPch; rename_i ok2 p3 h2T h2F; fsteps_nogrp
        · fcall hPch; rename_i ok3 p4 h3T h3F; fsteps_nogrp
          · fcall hPnum; rename_i ok4 p5 mV h4T h4F; fsteps_nogrp
            · fcall hPch; rename_i ok5 p6 h5T h5F; fsteps_nogrp
              · fcall hPnum; rename_i ok6 p7 iV h6T h6F; fsteps_nogrp
                · fcall hPch; rename_i ok7 p8 h7T h7F; fsteps_nogrp
                  · fcall hPnum; rename_i ok8 p9 lV h8T h8F; fsteps_nogrp
                    · fcall hPch; rename_i ok9 p10 h9T h9F; fsteps_nogrp
                      · fcall hPnum; rename_i ok10 p11 oV h10T h10F; fsteps_nogrp
                        · fcall hPch; rename_i ok11 p12 h11T h11F; fsteps_nogrp
                          · fcall hPnum; rename_i ok12 p13 aV h12T h12F; fsteps_nogrp
                            · fcall hTail
                              rename_i okT pEnd val mT hTT hTF
                              fsteps_nogrp
                              · ftactic =>
                                  intro h
                                  obtain ⟨fields, hTailEq, hValEq⟩ := hTT h
                                  have hPfx : parseAigerHdrPrefix (bs.take n.toNat) =
                                      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat,
                                        p13.toNat) := by
                                    unfold parseAigerHdrPrefix
                                    simp only [bind, Option.bind,
                                      parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                                      parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                                      parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                                      parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                                      h4T ‹ok4 = true›,
                                      parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                                      h6T ‹ok6 = true›,
                                      parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                                      h8T ‹ok8 = true›,
                                      parseCh_bv_some 32 (h := h9T) (hok := ‹ok9 = true›),
                                      h10T ‹ok10 = true›,
                                      parseCh_bv_some 32 (h := h11T) (hok := ‹ok11 = true›),
                                      h12T ‹ok12 = true›]
                                    rfl
                                  exact ⟨mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat,
                                    p13.toNat, fields, hPfx, hTailEq, hValEq⟩
                              · ftactic =>
                                  intro h M I L O A p13' hp
                                  have hPfx : parseAigerHdrPrefix (bs.take n.toNat) =
                                      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat,
                                        p13.toNat) := by
                                    unfold parseAigerHdrPrefix
                                    simp only [bind, Option.bind,
                                      parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                                      parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                                      parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                                      parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                                      h4T ‹ok4 = true›,
                                      parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                                      h6T ‹ok6 = true›,
                                      parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                                      h8T ‹ok8 = true›,
                                      parseCh_bv_some 32 (h := h9T) (hok := ‹ok9 = true›),
                                      h10T ‹ok10 = true›,
                                      parseCh_bv_some 32 (h := h11T) (hok := ‹ok11 = true›),
                                      h12T ‹ok12 = true›]
                                    rfl
                                  rw [hPfx, Option.some.injEq, Prod.mk.injEq] at hp
                                  rcases hp with ⟨_, _, _, _, _, rfl⟩
                                  exact hTF h
                              · ftactic => exact hm
                            · ftactic => intro h; cases h
                            · ftactic =>
                                intro _ M I L O A p13 hp
                                unfold parseAigerHdrPrefix at hp
                                simp only [bind, Option.bind,
                                  parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                                  parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                                  parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                                  parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                                  h4T ‹ok4 = true›,
                                  parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                                  h6T ‹ok6 = true›,
                                  parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                                  h8T ‹ok8 = true›,
                                  parseCh_bv_some 32 (h := h9T) (hok := ‹ok9 = true›),
                                  h10T ‹ok10 = true›,
                                  parseCh_bv_some 32 (h := h11T) (hok := ‹ok11 = true›),
                                  h12F ‹ok12 = false›] at hp
                                cases hp
                            · ftactic => exact hm
                          · ftactic => intro h; cases h
                          · ftactic =>
                              intro _ M I L O A p13 hp
                              unfold parseAigerHdrPrefix at hp
                              simp only [bind, Option.bind,
                                parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                                parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                                parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                                parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                                h4T ‹ok4 = true›,
                                parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                                h6T ‹ok6 = true›,
                                parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                                h8T ‹ok8 = true›,
                                parseCh_bv_some 32 (h := h9T) (hok := ‹ok9 = true›),
                                h10T ‹ok10 = true›,
                                parseCh_bv_none 32 (h := h11F) (hok := ‹ok11 = false›)] at hp
                              cases hp
                          · ftactic => exact hm
                        · ftactic => intro h; cases h
                        · ftactic =>
                            intro _ M I L O A p13 hp
                            unfold parseAigerHdrPrefix at hp
                            simp only [bind, Option.bind,
                              parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                              parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                              parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                              parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                              h4T ‹ok4 = true›,
                              parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                              h6T ‹ok6 = true›,
                              parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                              h8T ‹ok8 = true›,
                              parseCh_bv_some 32 (h := h9T) (hok := ‹ok9 = true›),
                              h10F ‹ok10 = false›] at hp
                            cases hp
                        · ftactic => exact hm
                      · ftactic => intro h; cases h
                      · ftactic =>
                          intro _ M I L O A p13 hp
                          unfold parseAigerHdrPrefix at hp
                          simp only [bind, Option.bind,
                            parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                            parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                            parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                            parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                            h4T ‹ok4 = true›,
                            parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                            h6T ‹ok6 = true›,
                            parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                            h8T ‹ok8 = true›,
                            parseCh_bv_none 32 (h := h9F) (hok := ‹ok9 = false›)] at hp
                          cases hp
                      · ftactic => exact hm
                    · ftactic => intro h; cases h
                    · ftactic =>
                        intro _ M I L O A p13 hp
                        unfold parseAigerHdrPrefix at hp
                        simp only [bind, Option.bind,
                          parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                          parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                          parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                          parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                          h4T ‹ok4 = true›,
                          parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                          h6T ‹ok6 = true›,
                          parseCh_bv_some 32 (h := h7T) (hok := ‹ok7 = true›),
                          h8F ‹ok8 = false›] at hp
                        cases hp
                    · ftactic => exact hm
                  · ftactic => intro h; cases h
                  · ftactic =>
                      intro _ M I L O A p13 hp
                      unfold parseAigerHdrPrefix at hp
                      simp only [bind, Option.bind,
                        parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                        parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                        parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                        parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                        h4T ‹ok4 = true›,
                        parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                        h6T ‹ok6 = true›,
                        parseCh_bv_none 32 (h := h7F) (hok := ‹ok7 = false›)] at hp
                      cases hp
                  · ftactic => exact hm
                · ftactic => intro h; cases h
                · ftactic =>
                    intro _ M I L O A p13 hp
                    unfold parseAigerHdrPrefix at hp
                    simp only [bind, Option.bind,
                      parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                      parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                      parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                      parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                      h4T ‹ok4 = true›,
                      parseCh_bv_some 32 (h := h5T) (hok := ‹ok5 = true›),
                      h6F ‹ok6 = false›] at hp
                    cases hp
                · ftactic => exact hm
              · ftactic => intro h; cases h
              · ftactic =>
                  intro _ M I L O A p13 hp
                  unfold parseAigerHdrPrefix at hp
                  simp only [bind, Option.bind,
                    parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                    parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                    parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                    parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                    h4T ‹ok4 = true›,
                    parseCh_bv_none 32 (h := h5F) (hok := ‹ok5 = false›)] at hp
                  cases hp
              · ftactic => exact hm
            · ftactic => intro h; cases h
            · ftactic =>
                intro _ M I L O A p13 hp
                unfold parseAigerHdrPrefix at hp
                simp only [bind, Option.bind,
                  parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                  parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                  parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                  parseCh_bv_some 32 (h := h3T) (hok := ‹ok3 = true›),
                  h4F ‹ok4 = false›] at hp
                cases hp
            · ftactic => exact hm
          · ftactic => intro h; cases h
          · ftactic =>
              intro _ M I L O A p13 hp
              unfold parseAigerHdrPrefix at hp
              simp only [bind, Option.bind,
                parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
                parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
                parseCh_bv_some 103 (h := h2T) (hok := ‹ok2 = true›),
                parseCh_bv_none 32 (h := h3F) (hok := ‹ok3 = false›)] at hp
              cases hp
          · ftactic => exact hm
        · ftactic => intro h; cases h
        · ftactic =>
            intro _ M I L O A p13 hp
            unfold parseAigerHdrPrefix at hp
            simp only [bind, Option.bind,
              parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
              parseCh_bv_some 105 (h := h1T) (hok := ‹ok1 = true›),
              parseCh_bv_none 103 (h := h2F) (hok := ‹ok2 = false›)] at hp
            cases hp
        · ftactic => exact hm
      · ftactic => intro h; cases h
      · ftactic =>
          intro _ M I L O A p13 hp
          unfold parseAigerHdrPrefix at hp
          simp only [bind, Option.bind,
            parseCh0_bv_some 97 (h := h0T) (hok := ‹ok0 = true›),
            parseCh_bv_none 105 (h := h1F) (hok := ‹ok1 = false›)] at hp
          cases hp
      · ftactic => exact hm
    · ftactic => intro h; cases h
    · ftactic =>
        intro _ M I L O A p13 hp
        unfold parseAigerHdrPrefix at hp
        simp only [bind, Option.bind,
          parseCh0_bv_none 97 (h := h0F) (hok := ‹ok0 = false›)] at hp
        cases hp
    · ftactic => exact hm

/-- FrameCalc V2 WP soundness for `fd19_parse_hdr`. -/
public theorem fd19_parse_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, fd19ParseHdrSpec xs m Q X → Func.wp Γ fd19_parse_hdr_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X ⟨s, bs, R, hLen, hNw, hm, hQ⟩
  let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
  let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
  have hTake : bs.take bufLen.toNat = bs := by rw [hLen, List.take_length]
  rw [fdCtxMem_eq_At] at hm
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' =>
          b = bufPtr ∧ (Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨?_, hm⟩
                dsimp [bufPtr]; rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
            · ftactic =>
                refine ⟨?_, hm⟩
                dsimp [bufPtr]; rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
      rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
      sym =>
        tactic =>
          refine wp_join_group (ts := [i64])
            (fun (n, ()) m' =>
              n = bufLen ∧ (Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
            ?_ (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨?_, hm1⟩
                    dsimp [bufLen]; rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
                · ftactic =>
                    refine ⟨?_, hm1⟩
                    dsimp [bufLen]; rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
          rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
          sym =>
            fsteps_nogrp
            fcall hPch; rename_i ok0 p1 h0T h0F; fsteps_nogrp
            · fcall hPch; rename_i ok1 p2 h1T h1F; fsteps_nogrp
              · fcall hPch; rename_i ok2 p3 h2T h2F; fsteps_nogrp
                · fcall hPch; rename_i ok3 p4 h3T h3F; fsteps_nogrp
                  · fcall hPnum; rename_i ok4 p5 mV h4T h4F; fsteps_nogrp
                    · fcall hPch; rename_i ok5 p6 h5T h5F; fsteps_nogrp
                      · fcall hPnum; rename_i ok6 p7 iV h6T h6F; fsteps_nogrp
                        · fcall hPch; rename_i ok7 p8 h7T h7F; fsteps_nogrp
                          · fcall hPnum; rename_i ok8 p9 lV h8T h8F; fsteps_nogrp
                            · fcall hPch; rename_i ok9 p10 h9T h9F; fsteps_nogrp
                              · fcall hPnum; rename_i ok10 p11 oV h10T h10F; fsteps_nogrp
                                · fcall hPch; rename_i ok11 p12 h11T h11F; fsteps_nogrp
                                  · fcall hPnum; rename_i ok12 p13 aV h12T h12F; fsteps_nogrp
                                    · fcall hTail; rename_i okT pEnd cVal mT hTT hTF
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine hQ false s mT (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                      · ftactic =>
                                          refine hQ false s mT (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                      · ftactic =>
                                          refine hQ false s mT (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                      · fsteps
                                        · ftactic =>
                                            obtain ⟨fields, hTailEq, hValEq⟩ := hTT ‹okT = true›
                                            have hC0 : cVal = 0 := ‹cVal = 0›
                                            have hCEq : fields.getD 1 0 = 0 := by
                                              have hv := hValEq
                                              rw [hC0] at hv
                                              exact hv.symm
                                            have hMax : mV.toNat ≤ aigerMaxM := by
                                              have : ¬ BitVec.toNat 67108862 < mV.toNat :=
                                                ‹¬ BitVec.toNat 67108862 < mV.toNat›
                                              exact Nat.le_of_not_lt this
                                            have hSum : mV.toNat =
                                                iV.toNat + lV.toNat + aV.toNat := by
                                              have hW := congrArg BitVec.toNat
                                                ‹BitVec.setWidth 64 mV =
                                                  BitVec.setWidth 64 iV + BitVec.setWidth 64 lV +
                                                  BitVec.setWidth 64 aV›
                                              have hm := mV.isLt; have hi := iV.isLt
                                              have hl := lV.isLt; have ha := aV.isLt
                                              simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
                                                Nat.mod_eq_of_lt
                                                  (by omega : mV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : iV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : lV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : aV.toNat < 2 ^ 64)] at hW
                                              rw [Nat.mod_eq_of_lt (by omega),
                                                Nat.mod_eq_of_lt (by omega)] at hW
                                              exact hW
                                            have hPfx : parseAigerHdrPrefix
                                                (bs.take bufLen.toNat) =
                                                some (mV.toNat, iV.toNat, lV.toNat, oV.toNat,
                                                  aV.toNat, p13.toNat) := by
                                              unfold parseAigerHdrPrefix
                                              simp only [bind, Option.bind,
                                                parseCh0_bv_some 97
                                                  (h := h0T) (hok := ‹ok0 = true›),
                                                parseCh_bv_some 105
                                                  (h := h1T) (hok := ‹ok1 = true›),
                                                parseCh_bv_some 103
                                                  (h := h2T) (hok := ‹ok2 = true›),
                                                parseCh_bv_some 32
                                                  (h := h3T) (hok := ‹ok3 = true›),
                                                h4T ‹ok4 = true›,
                                                parseCh_bv_some 32
                                                  (h := h5T) (hok := ‹ok5 = true›),
                                                h6T ‹ok6 = true›,
                                                parseCh_bv_some 32
                                                  (h := h7T) (hok := ‹ok7 = true›),
                                                h8T ‹ok8 = true›,
                                                parseCh_bv_some 32
                                                  (h := h9T) (hok := ‹ok9 = true›),
                                                h10T ‹ok10 = true›,
                                                parseCh_bv_some 32
                                                  (h := h11T) (hok := ‹ok11 = true›),
                                                h12T ‹ok12 = true›]
                                              rfl
                                            have hHdr := parseAigerHdr19_of_prefix_tail
                                              hPfx hTailEq hMax hSum
                                            rw [hTake] at hHdr
                                            let s' : FdCtxState := { s with
                                              M0 := mV, I0 := iV, L0 := lV, O0 := oV,
                                              A0 := aV, pos0 := pEnd }
                                            refine hQ true s' _ ?_ ?_
                                            · intro _
                                              refine ⟨_, pEnd.toNat, hHdr, hCEq, ?_⟩
                                              rw [show (isImpl == 0#32) = true from
                                                beq_iff_eq.mpr hc]
                                              simp [s', BitVec.ofNat_toNat]
                                            · rw [fdCtxMem_eq_At]
                                              simp only [s', toFdCtx_set_M0, toFdCtx_set_I0,
                                                toFdCtx_set_L0, toFdCtx_set_O0, toFdCtx_set_A0,
                                                toFdCtx_set_pos0] at *
                                              framecalc
                                        · ftactic =>
                                            obtain ⟨fields, hTailEq, hValEq⟩ := hTT ‹okT = true›
                                            have hC0 : cVal = 0 := ‹cVal = 0›
                                            have hCEq : fields.getD 1 0 = 0 := by
                                              have hv := hValEq
                                              rw [hC0] at hv
                                              exact hv.symm
                                            have hMax : mV.toNat ≤ aigerMaxM := by
                                              have : ¬ BitVec.toNat 67108862 < mV.toNat :=
                                                ‹¬ BitVec.toNat 67108862 < mV.toNat›
                                              exact Nat.le_of_not_lt this
                                            have hSum : mV.toNat =
                                                iV.toNat + lV.toNat + aV.toNat := by
                                              have hW := congrArg BitVec.toNat
                                                ‹BitVec.setWidth 64 mV =
                                                  BitVec.setWidth 64 iV + BitVec.setWidth 64 lV +
                                                  BitVec.setWidth 64 aV›
                                              have hm := mV.isLt; have hi := iV.isLt
                                              have hl := lV.isLt; have ha := aV.isLt
                                              simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
                                                Nat.mod_eq_of_lt
                                                  (by omega : mV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : iV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : lV.toNat < 2 ^ 64),
                                                Nat.mod_eq_of_lt
                                                  (by omega : aV.toNat < 2 ^ 64)] at hW
                                              rw [Nat.mod_eq_of_lt (by omega),
                                                Nat.mod_eq_of_lt (by omega)] at hW
                                              exact hW
                                            have hPfx : parseAigerHdrPrefix
                                                (bs.take bufLen.toNat) =
                                                some (mV.toNat, iV.toNat, lV.toNat, oV.toNat,
                                                  aV.toNat, p13.toNat) := by
                                              unfold parseAigerHdrPrefix
                                              simp only [bind, Option.bind,
                                                parseCh0_bv_some 97
                                                  (h := h0T) (hok := ‹ok0 = true›),
                                                parseCh_bv_some 105
                                                  (h := h1T) (hok := ‹ok1 = true›),
                                                parseCh_bv_some 103
                                                  (h := h2T) (hok := ‹ok2 = true›),
                                                parseCh_bv_some 32
                                                  (h := h3T) (hok := ‹ok3 = true›),
                                                h4T ‹ok4 = true›,
                                                parseCh_bv_some 32
                                                  (h := h5T) (hok := ‹ok5 = true›),
                                                h6T ‹ok6 = true›,
                                                parseCh_bv_some 32
                                                  (h := h7T) (hok := ‹ok7 = true›),
                                                h8T ‹ok8 = true›,
                                                parseCh_bv_some 32
                                                  (h := h9T) (hok := ‹ok9 = true›),
                                                h10T ‹ok10 = true›,
                                                parseCh_bv_some 32
                                                  (h := h11T) (hok := ‹ok11 = true›),
                                                h12T ‹ok12 = true›]
                                              rfl
                                            have hHdr := parseAigerHdr19_of_prefix_tail
                                              hPfx hTailEq hMax hSum
                                            rw [hTake] at hHdr
                                            let s' : FdCtxState := { s with
                                              M1 := mV, I1 := iV, L1 := lV, O1 := oV,
                                              A1 := aV, pos1 := pEnd }
                                            refine hQ true s' _ ?_ ?_
                                            · intro _
                                              refine ⟨_, pEnd.toNat, hHdr, hCEq, ?_⟩
                                              rw [show (isImpl == 0#32) = false from
                                                beq_false_of_ne hc]
                                              simp [s', BitVec.ofNat_toNat]
                                            · rw [fdCtxMem_eq_At]
                                              simp only [s', toFdCtx_set_M1, toFdCtx_set_I1,
                                                toFdCtx_set_L1, toFdCtx_set_O1, toFdCtx_set_A1,
                                                toFdCtx_set_pos1] at *
                                              framecalc
                                      · ftactic =>
                                          refine hQ false s mT (fun h => by cases h) ?_
                                          rw [fdCtxMem_eq_At]; framecalc
                                    · ftactic =>
                                        refine hQ false s _ (fun h => by cases h) ?_
                                        rw [fdCtxMem_eq_At]; exact hm2
                                  · ftactic =>
                                      refine hQ false s _ (fun h => by cases h) ?_
                                      rw [fdCtxMem_eq_At]; exact hm2
                                · ftactic =>
                                    refine hQ false s _ (fun h => by cases h) ?_
                                    rw [fdCtxMem_eq_At]; exact hm2
                              · ftactic =>
                                  refine hQ false s _ (fun h => by cases h) ?_
                                  rw [fdCtxMem_eq_At]; exact hm2
                            · ftactic =>
                                refine hQ false s _ (fun h => by cases h) ?_
                                rw [fdCtxMem_eq_At]; exact hm2
                          · ftactic =>
                              refine hQ false s _ (fun h => by cases h) ?_
                              rw [fdCtxMem_eq_At]; exact hm2
                        · ftactic =>
                            refine hQ false s _ (fun h => by cases h) ?_
                            rw [fdCtxMem_eq_At]; exact hm2
                      · ftactic =>
                          refine hQ false s _ (fun h => by cases h) ?_
                          rw [fdCtxMem_eq_At]; exact hm2
                    · ftactic =>
                        refine hQ false s _ (fun h => by cases h) ?_
                        rw [fdCtxMem_eq_At]; exact hm2
                  · ftactic =>
                      refine hQ false s _ (fun h => by cases h) ?_
                      rw [fdCtxMem_eq_At]; exact hm2
                · ftactic =>
                    refine hQ false s _ (fun h => by cases h) ?_
                    rw [fdCtxMem_eq_At]; exact hm2
              · ftactic =>
                  refine hQ false s _ (fun h => by cases h) ?_
                  rw [fdCtxMem_eq_At]; exact hm2
            · ftactic =>
                refine hQ false s _ (fun h => by cases h) ?_
                rw [fdCtxMem_eq_At]; exact hm2

private theorem parseAigerHdr19_field_eq {bs : List UInt8} {n pos' : BitVec 64}
    {hdr : AigerHdr19} {pos : Nat} {val : BitVec 32} {target : BitVec 32}
    (hTake : bs.take n.toNat = bs)
    (hHdr : parseAigerHdr19 bs = some (hdr, pos))
    (hField : ∃ M I L O A p13 fields,
      parseAigerHdrPrefix (bs.take n.toNat) = some (M, I, L, O, A, p13) ∧
      parseHdr19Tail (bs.take n.toNat) p13 4 [] = some (fields, pos'.toNat) ∧
      val.toNat = fields.getD target.toNat 0) :
    (target = 0#32 → val.toNat = hdr.B) ∧
    (target = 2#32 → val.toNat = hdr.J) ∧
    (target = 3#32 → val.toNat = hdr.F) := by
  obtain ⟨_, _, _, _, _, _, _, _, p13, hdrFields, _, hPfx, hTail, hB, _, hJ, hF⟩ :=
    parseAigerHdr19_props hHdr
  obtain ⟨M, I, L, O, A, p13', fields', hPfx', hTail', hVal⟩ := hField
  rw [hTake] at hPfx' hTail'
  rw [hPfx, Option.some.injEq, Prod.mk.injEq] at hPfx'
  rcases hPfx' with ⟨_, _, _, _, _, rfl⟩
  rw [hTail, Option.some.injEq, Prod.mk.injEq] at hTail'
  rcases hTail' with ⟨rfl, _⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; simp only [BitVec.toNat_ofNat] at hVal; rw [hVal, ← hB]
  · subst h; simp only [BitVec.toNat_ofNat] at hVal; rw [hVal, ← hJ]
  · subst h; simp only [BitVec.toNat_ofNat] at hVal; rw [hVal, ← hF]

private theorem fdArenaMem_split_pos (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) :
    ∃ R_arena : Mem 64 → Prop,
      (∀ m, fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
        (fdCtxMem cx s ⋆ R_arena) m) ∧
      (∀ p0 m, fdArenaMem { s with pos0 := p0 } cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
        (fdCtxMem cx { s with pos0 := p0 } ⋆ R_arena) m) ∧
      (∀ p1 m, fdArenaMem { s with pos1 := p1 } cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
        (fdCtxMem cx { s with pos1 := p1 } ⋆ R_arena) m) := by
  unfold fdArenaMem
  dsimp only
  let base := s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
    align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
    align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
    align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)
  let arr32 : BitVec 64 → List (Val i32) → Mem 64 → Prop := array
  let P_pre := bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
    arr32 s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
      (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
    arr32 s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    arr32 s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
      (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
    arr32 s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
    arr32 s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    arr32 s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 base) (cx.toNat - base)
  let P_post := region (cx + BitVec.ofNat 64 fdCtxBytesNat)
    (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat))
  refine ⟨P_pre ⋆ P_post, ?_, ?_, ?_⟩
  · intro m; constructor <;>
      · intro hm; dsimp only [P_pre, P_post, arr32, base] at *; framecalc using hm
  · intro p0 m; constructor <;>
      · intro hm; dsimp only [P_pre, P_post, arr32, base] at *; framecalc using hm
  · intro p1 m; constructor <;>
      · intro hm; dsimp only [P_pre, P_post, arr32, base] at *; framecalc using hm

private theorem fdArenaMem_repack {P0 P1 P_ctx R_arena R : Mem 64 → Prop}
    {P_ar : Mem 64 → Prop} {m : Mem 64}
    (hEquiv : ∀ m', P_ar m' ↔ (P_ctx ⋆ R_arena) m')
    (hm : (P0 ⋆ P1 ⋆ P_ctx ⋆ R_arena ⋆ R) m) :
    (P0 ⋆ P1 ⋆ P_ar ⋆ R) m := by
  have h1 : (P0 ⋆ (P1 ⋆ ((P_ctx ⋆ R_arena) ⋆ R))) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m1', hun1, hd1, hm1, hm1'⟩
  rcases sep_iff.mp hm1' with ⟨m2, m2', hun2, hd2, hm2, hm2'⟩
  rcases sep_iff.mp hm2' with ⟨m3, m3', hun3, hd3, hm3, hm3'⟩
  have h2 : (P0 ⋆ (P1 ⋆ (P_ar ⋆ R))) m :=
    sep_iff.mpr ⟨m1, m1', hun1, hd1, hm1,
      sep_iff.mpr ⟨m2, m2', hun2, hd2, hm2,
        sep_iff.mpr ⟨m3, m3', hun3, hd3, (hEquiv m3).mpr hm3, hm3'⟩⟩⟩
  framecalc using h2

private theorem fd19_repack_at {P0 P1 R_arena R : Mem 64 → Prop}
    {cx : BitVec 64} {s : FdCtxState}
    {cec2Bs : List UInt8} {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {m : Mem 64}
    (hAr : ∀ m', fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m' ↔
      (fdCtxMem cx s ⋆ R_arena) m')
    (hm : (P0 ⋆ P1 ⋆ Eq ((toFdCtx s).At cx) ⋆ R_arena ⋆ R) m) :
    (P0 ⋆ P1 ⋆ fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m :=
  fdArenaMem_repack (fun m' => by have h := hAr m'; rwa [fdCtxMem_eq_At] at h) hm

/-- FrameCalc V2 WP soundness for `fd19_skip_props`. -/
public theorem fd19_skip_props_wp (Γ : Env)
    (hHdrField : Γ.Has "fd19_hdr_field" fd19HdrFieldSpec)
    (hSkipLits : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec)
    (hSumSizes : Γ.Has "fd19_sum_sizes" fd19SumSizesSpec) :
    ∀ xs m Q X, fd19SkipPropsSpec xs m Q X → Func.wp Γ fd19_skip_props_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  rcases hInit with
    ⟨⟨p0Init, hHdr0⟩, ⟨p1Init, hHdr1⟩, _, _, _, _, _, _, hM0, _, _, _, _, hM1, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLay⟩
  rcases hLay with ⟨hA0L, hA1L, _, _, _, hA0Nw, hA1Nw, _⟩
  obtain ⟨R_arena, hAr, hAr0, hAr1⟩ :=
    fdArenaMem_split_pos s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
  have hmAr : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      Eq ((toFdCtx s).At cx) ⋆ R_arena ⋆ R) m := by
    have h0 : (bytesMem s.aig0_ptr aig0Bs ⋆
        (bytesMem s.aig1_ptr aig1Bs ⋆ (fdArenaMem s cx cec2Bs piVal r1Latch
          lnxt0 out0 lnxt1 out1 ⋆ R))) m := by
      framecalc using hm
    rcases sep_iff.mp h0 with ⟨m1, m1', h1, hd1, hm1, hm1'⟩
    rcases sep_iff.mp hm1' with ⟨m2, m2', h2, hd2, hm2, hm2'⟩
    rcases sep_iff.mp hm2' with ⟨m3, m3', h3, hd3, hm3, hm3'⟩
    have h1' : (bytesMem s.aig0_ptr aig0Bs ⋆ (bytesMem s.aig1_ptr aig1Bs ⋆
        ((fdCtxMem cx s ⋆ R_arena) ⋆ R))) m :=
      sep_iff.mpr ⟨m1, m1', h1, hd1, hm1,
        sep_iff.mpr ⟨m2, m2', h2, hd2, hm2,
          sep_iff.mpr ⟨m3, m3', h3, hd3, (hAr m3).mp hm3, hm3'⟩⟩⟩
    rw [fdCtxMem_eq_At] at h1'
    framecalc using h1'
  let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
  let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
  let bufPos := if isImpl == 0#32 then s.pos0 else s.pos1
  let bufM := if isImpl == 0#32 then s.M0 else s.M1
  let bufBs := if isImpl == 0#32 then aig0Bs else aig1Bs
  let bufHdr := if isImpl == 0#32 then hdr0 else hdr1
  let bufInitPos := if isImpl == 0#32 then p0Init else p1Init
  let otherMem :=
    if isImpl == 0#32 then bytesMem s.aig1_ptr aig1Bs else bytesMem s.aig0_ptr aig0Bs
  have hBufLen : bufLen.toNat ≤ bufBs.length := by
    dsimp [bufLen, bufBs]
    split
    · exact Nat.le_of_eq hA0L
    · exact Nat.le_of_eq hA1L
  have hBufTake : bufBs.take bufLen.toNat = bufBs := by
    have hEq : bufLen.toNat = bufBs.length := by
      dsimp [bufLen, bufBs]
      split
      · exact hA0L
      · exact hA1L
    rw [hEq, List.take_length]
  have hBufNw : bufPtr.toNat + bufLen.toNat < 2 ^ 64 := by
    dsimp [bufPtr, bufLen]
    split
    · exact hA0Nw
    · exact hA1Nw
  have hHdrSide : parseAigerHdr19 bufBs = some (bufHdr, bufInitPos) := by
    dsimp [bufBs, bufHdr, bufInitPos]
    split
    · exact hHdr0
    · exact hHdr1
  have hSideM : bufM.toNat = bufHdr.M := by
    dsimp [bufM, bufHdr]
    split
    · exact hM0
    · exact hM1
  obtain ⟨hMaxM, _, _, _, _, _, _, _, p13, hdrFields, _, hPfx, hTail,
      hBF, _, hJF, hFF⟩ := parseAigerHdr19_props hHdrSide
  have hBufM : bufHdr.M ≤ fdAigerMaxMNat := hMaxM
  have hML : (2 * bufM + 1).toNat = 2 * bufHdr.M + 1 := by
    have hMax : bufHdr.M ≤ fdAigerMaxMNat := hBufM
    unfold fdAigerMaxMNat at hMax
    bv_omega
  have hMemSwap : ∀ (ctxP : Mem 64 → Prop) m',
      (ctxP ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆ R_arena ⋆ R) m' ↔
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆ ctxP ⋆ R_arena ⋆ R) m' := by
    intro ctxP m'
    dsimp [bufPtr, bufBs, otherMem]
    by_cases h0 : (isImpl == 0#32) = true
    · simp only [h0, ↓reduceIte]
      constructor
      · intro hm'; framecalc using hm'
      · intro hm'; framecalc using hm'
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hm'; framecalc using hm'
      · intro hm'; framecalc using hm'
  have hm0 : (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆ R_arena ⋆ R) m :=
    (hMemSwap _ m).mpr (by framecalc using hmAr)
  clear hm hmAr
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' =>
          b = bufPtr ∧
          (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆ R_arena ⋆ R) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨?_, hm0⟩
                dsimp [bufPtr]; rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
            · ftactic =>
                refine ⟨?_, hm0⟩
                dsimp [bufPtr]; rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
      rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
      sym =>
        tactic =>
          refine wp_join_group (ts := [i64])
            (fun (n, ()) m' =>
              n = bufLen ∧
              (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆ R_arena ⋆ R) m')
            ?_ (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨?_, hm1⟩
                    dsimp [bufLen]; rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
                · ftactic =>
                    refine ⟨?_, hm1⟩
                    dsimp [bufLen]
                    rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
          rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
          sym =>
            tactic =>
              refine wp_join_group (ts := [i64])
                (fun (p, ()) m' =>
                  p = bufPos ∧
                  (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆ R_arena ⋆ R) m')
                ?_ (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨?_, hm2⟩
                        dsimp [bufPos]
                        rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
                    · ftactic =>
                        refine ⟨?_, hm2⟩
                        dsimp [bufPos]
                        rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
              rintro _ ⟨p, ⟨⟩⟩ m3 ⟨hp, hm3⟩; subst p
              sym =>
                tactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (mv, ()) m' =>
                      mv = bufM ∧
                      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ otherMem ⋆
                        R_arena ⋆ R) m')
                    ?_ (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨?_, hm3⟩
                            dsimp [bufM]
                            rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc]; rfl
                        · ftactic =>
                            refine ⟨?_, hm3⟩
                            dsimp [bufM]
                            rw [show (isImpl == 0#32) = false from beq_false_of_ne hc]; rfl)
                  rintro _ ⟨mv, ⟨⟩⟩ m4 ⟨hmv, hm4⟩; subst mv
                  sym =>
                    fsteps_nogrp
                    fcall hHdrField; rename_i okB hpB valB m5 hBT hBF; fsteps_nogrp
                    · fcall hSkipLits; rename_i okS1 p4 m6 hS1T; fsteps_nogrp
                      · fcall hHdrField; rename_i okJ hpJ valJ m7 hJT hJF; fsteps_nogrp
                        · fcall hSumSizes; rename_i okSum p6 jtot m8 hSumT; fsteps_nogrp
                          · fcall hSkipLits; rename_i okS2 p7 m9 hS2T; fsteps_nogrp
                            · fcall hHdrField; rename_i okF hpF valF m10 hFT hFF; fsteps_nogrp
                              · fcall hSkipLits; rename_i okS3 p8 m11 hS3T; fsteps_nogrp
                                · fsteps
                                  · ftactic =>
                                      have hB_eq : valB.toNat = bufHdr.B :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hBT ‹okB = true›)).1 rfl
                                      have hJ_eq : valJ.toNat = bufHdr.J :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hJT ‹okJ = true›)).2.1 rfl
                                      have hF_eq : valF.toNat = bufHdr.F :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hFT ‹okF = true›)).2.2 rfl
                                      have hBCnt : (BitVec.setWidth 64 valB).toNat = bufHdr.B := by
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (Nat.lt_trans valB.isLt (by decide)),
                                          hB_eq]
                                      have hFCnt : (BitVec.setWidth 64 valF).toNat = bufHdr.F := by
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (Nat.lt_trans valF.isLt (by decide)),
                                          hF_eq]
                                      obtain ⟨bad, hBad⟩ := hS1T ‹okS1 = true›
                                      rw [hBufTake, hBCnt] at hBad
                                      obtain ⟨jSizes, hJSz, hJSum⟩ := hSumT ‹okSum = true›
                                      rw [hBufTake, hJ_eq] at hJSz
                                      obtain ⟨allLits, hJLits⟩ := hS2T ‹okS2 = true›
                                      rw [hBufTake, hJSum] at hJLits
                                      obtain ⟨justice, hJust⟩ :=
                                        parseJusticeLitsAux_of_sum hJLits
                                      obtain ⟨fair, hFair⟩ := hS3T ‹okS3 = true›
                                      rw [hBufTake, hFCnt] at hFair
                                      let s' : FdCtxState := { s with pos0 := p8 }
                                      refine hQ true s' _ ?_ (fun h => by cases h) ?_
                                      · intro _
                                        have hc0 : (isImpl == 0#32) = true := beq_iff_eq.mpr hc
                                        simp only [hc0, ↓reduceIte]
                                        refine ⟨bad, jSizes, justice, fair, p4.toNat, p6.toNat,
                                          p7.toNat, p8.toNat, ?_, ?_, ?_, ?_, ?_⟩
                                        · simpa [bufBs, bufHdr, bufPos, hc0] using hBad
                                        · simpa [bufBs, bufHdr, hc0] using hJSz
                                        · simpa [bufBs, bufHdr, hc0] using hJust
                                        · simpa [bufBs, bufHdr, hc0] using hFair
                                        · simp [s', BitVec.ofNat_toNat]
                                      · refine fd19_repack_at (hAr0 p8) ((hMemSwap _ _).mp ?_)
                                        simp only [s', toFdCtx_set_pos0] at *
                                        framecalc
                                  · ftactic =>
                                      have hB_eq : valB.toNat = bufHdr.B :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hBT ‹okB = true›)).1 rfl
                                      have hJ_eq : valJ.toNat = bufHdr.J :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hJT ‹okJ = true›)).2.1 rfl
                                      have hF_eq : valF.toNat = bufHdr.F :=
                                        (parseAigerHdr19_field_eq hBufTake hHdrSide
                                          (hFT ‹okF = true›)).2.2 rfl
                                      have hBCnt : (BitVec.setWidth 64 valB).toNat = bufHdr.B := by
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (Nat.lt_trans valB.isLt (by decide)),
                                          hB_eq]
                                      have hFCnt : (BitVec.setWidth 64 valF).toNat = bufHdr.F := by
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (Nat.lt_trans valF.isLt (by decide)),
                                          hF_eq]
                                      obtain ⟨bad, hBad⟩ := hS1T ‹okS1 = true›
                                      rw [hBufTake, hBCnt] at hBad
                                      obtain ⟨jSizes, hJSz, hJSum⟩ := hSumT ‹okSum = true›
                                      rw [hBufTake, hJ_eq] at hJSz
                                      obtain ⟨allLits, hJLits⟩ := hS2T ‹okS2 = true›
                                      rw [hBufTake, hJSum] at hJLits
                                      obtain ⟨justice, hJust⟩ :=
                                        parseJusticeLitsAux_of_sum hJLits
                                      obtain ⟨fair, hFair⟩ := hS3T ‹okS3 = true›
                                      rw [hBufTake, hFCnt] at hFair
                                      let s' : FdCtxState := { s with pos1 := p8 }
                                      refine hQ true s' _ ?_ (fun h => by cases h) ?_
                                      · intro _
                                        have hnc0 : (isImpl == 0#32) = false := beq_false_of_ne hc
                                        simp only [hnc0, Bool.false_eq_true, ↓reduceIte]
                                        refine ⟨bad, jSizes, justice, fair, p4.toNat, p6.toNat,
                                          p7.toNat, p8.toNat, ?_, ?_, ?_, ?_, ?_⟩
                                        · simpa [bufBs, bufHdr, bufPos, hnc0] using hBad
                                        · simpa [bufBs, bufHdr, hnc0] using hJSz
                                        · simpa [bufBs, bufHdr, hnc0] using hJust
                                        · simpa [bufBs, bufHdr, hnc0] using hFair
                                        · simp [s', BitVec.ofNat_toNat]
                                      · refine fd19_repack_at (hAr1 p8) ((hMemSwap _ _).mp ?_)
                                        simp only [s', toFdCtx_set_pos1] at *
                                        framecalc
                                · ftactic =>
                                    refine hQ false s m11 (fun h => by cases h) (fun _ => rfl)
                                      (fd19_repack_at hAr ((hMemSwap _ m11).mp (by framecalc)))
                              · ftactic =>
                                  refine hQ false s m10 (fun h => by cases h) (fun _ => rfl)
                                    (fd19_repack_at hAr ((hMemSwap _ m10).mp (by framecalc)))
                            · ftactic =>
                                refine hQ false s m9 (fun h => by cases h) (fun _ => rfl)
                                  (fd19_repack_at hAr ((hMemSwap _ m9).mp (by framecalc)))
                          · ftactic =>
                              refine hQ false s m8 (fun h => by cases h) (fun _ => rfl)
                                (fd19_repack_at hAr ((hMemSwap _ m8).mp (by framecalc)))
                        · ftactic =>
                            refine hQ false s m7 (fun h => by cases h) (fun _ => rfl)
                              (fd19_repack_at hAr ((hMemSwap _ m7).mp (by framecalc)))
                      · ftactic =>
                          refine hQ false s m6 (fun h => by cases h) (fun _ => rfl)
                            (fd19_repack_at hAr ((hMemSwap _ m6).mp (by framecalc)))
                    · ftactic =>
                        refine hQ false s m5 (fun h => by cases h) (fun _ => rfl)
                          (fd19_repack_at hAr ((hMemSwap _ m5).mp (by framecalc)))

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
