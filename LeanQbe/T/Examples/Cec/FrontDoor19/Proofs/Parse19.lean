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
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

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

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv32_sub1_toNat {x : BitVec 32} (h : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  change (x - 1#32).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by show 1 ≤ x.toNat; omega))]
  rfl

private theorem bv32_two_mul_plus1_toNat {v : BitVec 32} (h : 2 * v.toNat + 1 < 2 ^ 32) :
    (2 * v + 1).toNat = 2 * v.toNat + 1 := by
  have hv : (2 : BitVec 32) * v + 1 = BitVec.ofNat 32 (2 * v.toNat + 1) := by
    change 2#32 * v + 1#32 = _
    simp [BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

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
                have hRemSub : (rem - 1).toNat = rem.toNat - 1 := bv32_sub1_toNat hRemPos
                have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 := bv32_add1_toNat (by omega)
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
              have hKAdd : (k + 1).toNat = k.toNat + 1 :=
                bv64_add1_toNat (Nat.lt_of_le_of_lt hKLtN cnt.isLt)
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
              have hKAdd : (k + 1).toNat = k.toNat + 1 :=
                bv32_add1_toNat (Nat.lt_of_le_of_lt hKLtN cnt.isLt)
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
                rw [hF, ← hSum, BitVec.toNat_add, BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans hSzLt (by decide)), Nat.mod_eq_of_lt hNoOv]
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

private theorem bind_some {α β : Type} {x : α} {o : Option α}
    (h : o = some x) (f : α → Option β) : (o >>= f) = f x := by
  rw [h]; rfl

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem option_bind_prod_eq_some {α₁ α₂ β : Type}
    {o : Option (α₁ × α₂)} {f : α₁ × α₂ → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x1 x2, o = some (x1, x2) ∧ f (x1, x2) = some y := by
  cases o with
  | none => cases h
  | some p => exact ⟨p.1, p.2, rfl, h⟩

private theorem parseAigerHdrPrefix_intro {bs : List UInt8}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Nat}
    {m32 i32 l32 o32 a32 : UInt32}
    (hc0 : parseCh bs 0 97 = some p1) (hc1 : parseCh bs p1 105 = some p2)
    (hc2 : parseCh bs p2 103 = some p3) (hc3 : parseCh bs p3 32 = some p4)
    (hdM : parseDec bs p4 = some (m32, p5)) (hc4 : parseCh bs p5 32 = some p6)
    (hdI : parseDec bs p6 = some (i32, p7)) (hc5 : parseCh bs p7 32 = some p8)
    (hdL : parseDec bs p8 = some (l32, p9)) (hc6 : parseCh bs p9 32 = some p10)
    (hdO : parseDec bs p10 = some (o32, p11)) (hc7 : parseCh bs p11 32 = some p12)
    (hdA : parseDec bs p12 = some (a32, p13)) :
    parseAigerHdrPrefix bs =
      some (m32.toNat, i32.toNat, l32.toNat, o32.toNat, a32.toNat, p13) := by
  unfold parseAigerHdrPrefix
  rw [bind_some hc0, bind_some hc1, bind_some hc2, bind_some hc3, bind_some hdM]; dsimp only
  rw [bind_some hc4, bind_some hdI]; dsimp only
  rw [bind_some hc5, bind_some hdL]; dsimp only
  rw [bind_some hc6, bind_some hdO]; dsimp only
  rw [bind_some hc7, bind_some hdA]

private theorem bind_none {α β : Type} {o : Option α}
    (h : o = none) (f : α → Option β) : (o >>= f) = none := by
  rw [h]; rfl

private theorem le_aigerMaxM_of_not_lt {mV : BitVec 32}
    (h : ¬ (67108862 : BitVec 32).toNat < mV.toNat) : mV.toNat ≤ aigerMaxM :=
  Nat.le_of_not_lt h

private theorem bv64_sum3_u32_toNat (I L A : BitVec 32) :
    (BitVec.setWidth 64 I + BitVec.setWidth 64 L + BitVec.setWidth 64 A).toNat =
      I.toNat + L.toNat + A.toNat := by
  have hI := I.isLt; have hL := L.isLt; have hA := A.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hI (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans hL (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans hA (by decide : 2 ^ 32 < 2 ^ 64))]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem toFdCtx_set_hdr0 (s : FdCtxState) (vM vI vL vO vA : BitVec 32) (p : BitVec 64) :
    ((((((toFdCtx s).set_M0 vM).set_I0 vI).set_L0 vL).set_O0 vO).set_A0 vA).set_pos0 p =
      toFdCtx { s with M0 := vM, I0 := vI, L0 := vL, O0 := vO, A0 := vA, pos0 := p } := rfl

private theorem toFdCtx_set_hdr1 (s : FdCtxState) (vM vI vL vO vA : BitVec 32) (p : BitVec 64) :
    ((((((toFdCtx s).set_M1 vM).set_I1 vI).set_L1 vL).set_O1 vO).set_A1 vA).set_pos1 p =
      toFdCtx { s with M1 := vM, I1 := vI, L1 := vL, O1 := vO, A1 := vA, pos1 := p } := rfl

private theorem wp_field_pch (Γ : Env) (hPch : Γ.Has "fd_pch" fdPchSpec)
    {Q : Post [.bool, i64, i32]} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {c32 : BitVec 32} {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hm : (bytesMem b bs ⋆ R') m)
    {rest : Nat → Option (Nat × Nat × Nat × Nat × Nat × Nat)}
    (hRem : parseAigerHdrPrefix (bs.take n.toNat) =
      (parseCh (bs.take n.toNat) pArg.val.toNat (UInt8.ofBitVec (BitVec.truncate 8 c32)) >>= rest))
    (hFail : ∀ (p' : BitVec 64), parseAigerHdrPrefix (bs.take n.toNat) = none →
      Q (false, p', 0#32, ()) m)
    {kTrue : Tup Val [.bool, i64] → Expr Val Cont [.bool, i64, i32]}
    (hOk : ∀ (p' : BitVec 64),
      parseAigerHdrPrefix (bs.take n.toNat) = rest p'.toNat →
      wp Γ Q X (kTrue (true, p', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm c32, ()) }
        fun p_c =>
        Expr.call "fd_pch" (as := [i64, i64, i64, .bits 8]) (bs := [.bool, i64])
          (Arg.var b, Arg.var n, pArg, Arg.var p_c.1, ()) fun r =>
          Expr.jnz (Arg.var r.1) (kTrue r)
            (Expr.ret (Arg.imm false, Arg.var r.2.1, Arg.imm 0, ()))) m := by
  refine ⟨by decide, ?_⟩
  apply wp_call_of_spec; apply hPch
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' hT hF; dsimp only
  rw [wp_jnz]; constructor
  · intro h
    dsimp only [Arg.val] at h; subst h
    exact hOk p' (hRem.trans (bind_some (hT rfl) rest))
  · intro h
    dsimp only [Arg.val] at h; subst h
    rw [wp_ret]
    exact hFail p' (hRem.trans (bind_none (hF rfl) rest))

private theorem wp_field_pnum (Γ : Env) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    {Q : Post [.bool, i64, i32]} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hm : (bytesMem b bs ⋆ R') m)
    {rest : UInt32 × Nat → Option (Nat × Nat × Nat × Nat × Nat × Nat)}
    (hRem : parseAigerHdrPrefix (bs.take n.toNat) =
      (parseDec (bs.take n.toNat) pArg.val.toNat >>= rest))
    (hFail : ∀ (p' : BitVec 64), parseAigerHdrPrefix (bs.take n.toNat) = none →
      Q (false, p', 0#32, ()) m)
    {kTrue : Tup Val [.bool, i64, i32] → Expr Val Cont [.bool, i64, i32]}
    (hOk : ∀ (p' : BitVec 64) (v : BitVec 32),
      parseAigerHdrPrefix (bs.take n.toNat) = rest (UInt32.ofBitVec v, p'.toNat) →
      wp Γ Q X (kTrue (true, p', v, ())) m) :
    wp Γ Q X
      (Expr.call "fd_pnum" (as := [i64, i64, i64]) (bs := [.bool, i64, i32])
        (Arg.var b, Arg.var n, pArg, ()) fun r =>
        Expr.jnz (Arg.var r.1) (kTrue r)
          (Expr.ret (Arg.imm false, Arg.var r.2.1, Arg.imm 0, ()))) m := by
  apply wp_call_of_spec; apply hPnum
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' v hT hF; dsimp only
  rw [wp_jnz]; constructor
  · intro h
    dsimp only [Arg.val] at h; subst h
    exact hOk p' v (hRem.trans (bind_some (hT rfl) rest))
  · intro h
    dsimp only [Arg.val] at h; subst h
    rw [wp_ret]
    exact hFail p' (hRem.trans (bind_none (hF rfl) rest))

private theorem wp_hdr19_pch (Γ : Env) (hPch : Γ.Has "fd_pch" fdPchSpec)
    {Q : Post [.bool]} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {c32 : BitVec 32} {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hm : (bytesMem b bs ⋆ R') m)
    {kFalse : Expr Val Cont [.bool]} (hFail : wp Γ Q X kFalse m)
    {kTrue : Tup Val [.bool, i64] → Expr Val Cont [.bool]}
    (hOk : ∀ (p' : BitVec 64),
      parseCh (bs.take n.toNat) pArg.val.toNat (UInt8.ofBitVec (BitVec.truncate 8 c32)) =
        some p'.toNat →
      wp Γ Q X (kTrue (true, p', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm c32, ()) }
        fun p_c =>
        Expr.call "fd_pch" (as := [i64, i64, i64, .bits 8]) (bs := [.bool, i64])
          (Arg.var b, Arg.var n, pArg, Arg.var p_c.1, ()) fun r =>
          Expr.jnz (Arg.var r.1) (kTrue r) kFalse) m := by
  refine ⟨by decide, ?_⟩
  apply wp_call_of_spec; apply hPch
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' hT _; dsimp only
  rw [wp_jnz]; refine ⟨fun h => ?_, fun _ => hFail⟩
  dsimp only [Arg.val] at h; subst h
  exact hOk p' (hT rfl)

private theorem wp_hdr19_pnum (Γ : Env) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    {Q : Post [.bool]} {X : XPost} {b n : BitVec 64} {pArg : Arg Val i64}
    {bs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hLen : n.toNat ≤ bs.length) (hNw : b.toNat + n.toNat < 2 ^ 64)
    (hm : (bytesMem b bs ⋆ R') m)
    {kFalse : Expr Val Cont [.bool]} (hFail : wp Γ Q X kFalse m)
    {kTrue : Tup Val [.bool, i64, i32] → Expr Val Cont [.bool]}
    (hOk : ∀ (p' : BitVec 64) (v : BitVec 32),
      parseDec (bs.take n.toNat) pArg.val.toNat = some (UInt32.ofBitVec v, p'.toNat) →
      wp Γ Q X (kTrue (true, p', v, ())) m) :
    wp Γ Q X
      (Expr.call "fd_pnum" (as := [i64, i64, i64]) (bs := [.bool, i64, i32])
        (Arg.var b, Arg.var n, pArg, ()) fun r =>
        Expr.jnz (Arg.var r.1) (kTrue r) kFalse) m := by
  apply wp_call_of_spec; apply hPnum
  dsimp only [vals]
  refine ⟨bs, R', hLen, hNw, hm, ?_⟩
  intro ok p' v hT _; dsimp only
  rw [wp_jnz]; refine ⟨fun h => ?_, fun _ => hFail⟩
  dsimp only [Arg.val] at h; subst h
  exact hOk p' v (hT rfl)

/-- FrameCalc V2 WP soundness for `fd19_hdr_field`. -/
public theorem fd19_hdr_field_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, fd19HdrFieldSpec xs m Q X → Func.wp Γ fd19_hdr_field_body xs m Q X := by
  rintro ⟨b, n, target, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hNw, hm, hQ⟩
  have hFail : ∀ (p' : BitVec 64), parseAigerHdrPrefix (bs.take n.toNat) = none →
      Q (false, p', 0#32, ()) m :=
    fun p' hNone =>
      hQ false p' 0#32 m (fun h => by cases h)
        (fun _ _ _ _ _ _ _ hp => by rw [hNone] at hp; cases hp) hm
  have hRem : parseAigerHdrPrefix (bs.take n.toNat) =
      parseAigerHdrPrefix (bs.take n.toNat) := rfl
  conv at hRem => rhs; unfold parseAigerHdrPrefix
  unfold Func.wp fd19_hdr_field_body
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p1 hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p2 hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p3 hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p4 hRem => ?_
  refine wp_field_pnum Γ hPnum hLen hNw hm hRem hFail fun p5 mV hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p6 hRem => ?_
  refine wp_field_pnum Γ hPnum hLen hNw hm hRem hFail fun p7 iV hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p8 hRem => ?_
  refine wp_field_pnum Γ hPnum hLen hNw hm hRem hFail fun p9 lV hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p10 hRem => ?_
  refine wp_field_pnum Γ hPnum hLen hNw hm hRem hFail fun p11 oV hRem => ?_
  refine wp_field_pch Γ hPch hLen hNw hm hRem hFail fun p12 hRem => ?_
  refine wp_field_pnum Γ hPnum hLen hNw hm hRem hFail fun p13 aV hPfx => ?_
  dsimp only [pure, UInt32.toNat_ofBitVec] at hPfx
  apply wp_call_of_spec; apply hTail
  dsimp only [vals, Arg.val]
  refine ⟨bs, R, hLen, hNw, hm, ?_⟩
  intro okT pEnd val mT hTT hTF hmT; dsimp only
  rw [wp_ret]
  refine hQ okT pEnd val mT (fun h => ?_) (fun h _ _ _ _ _ p13' hp => ?_) hmT
  · obtain ⟨fields, hTailEq, hValEq⟩ := hTT h
    exact ⟨mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat, fields,
      hPfx, hTailEq, hValEq⟩
  · rw [hPfx] at hp
    injection hp with hp
    injection hp with _ hp; injection hp with _ hp
    injection hp with _ hp; injection hp with _ hp
    injection hp with _ hp13; subst hp13
    exact hTF h

/-- FrameCalc V2 WP soundness for `fd19_parse_hdr`. -/
public theorem fd19_parse_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, fd19ParseHdrSpec xs m Q X → Func.wp Γ fd19_parse_hdr_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X ⟨s, bs, R, hLen, hNw, hm, hQ⟩
  let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
  let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
  have hLenLe : bufLen.toNat ≤ bs.length := Nat.le_of_eq hLen
  have hTake : bs.take bufLen.toNat = bs := by rw [hLen, List.take_length]
  rw [fdCtxMem_eq_At] at hm
  unfold Func.wp fd19_parse_hdr_body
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
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b; dsimp only [Blocks.get]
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
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n; dsimp only [Blocks.get]
  have hm2' : (bytesMem bufPtr bs ⋆ (Eq ((toFdCtx s).toBytes.At cx) ⋆ R)) m2 := by
    framecalc using hm2
  have hFailQ : ∀ m', (bytesMem bufPtr bs ⋆ (Eq ((toFdCtx s).toBytes.At cx) ⋆ R)) m' →
      Q (false, ()) m' := by
    intro m' hm'
    refine hQ false s m' (fun h => by cases h) ?_
    rw [fdCtxMem_eq_At]; framecalc using hm'
  have hFail : wp Γ Q X (Expr.ret (Arg.imm false, ())) m2 := by
    rw [wp_ret]; exact hFailQ m2 hm2'
  clear hm hm1 hm2
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p1 hc0 => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p2 hc1 => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p3 hc2 => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p4 hc3 => ?_
  refine wp_hdr19_pnum Γ hPnum hLenLe hNw hm2' hFail fun p5 mV hdM => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p6 hc4 => ?_
  refine wp_hdr19_pnum Γ hPnum hLenLe hNw hm2' hFail fun p7 iV hdI => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p8 hc5 => ?_
  refine wp_hdr19_pnum Γ hPnum hLenLe hNw hm2' hFail fun p9 lV hdL => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p10 hc6 => ?_
  refine wp_hdr19_pnum Γ hPnum hLenLe hNw hm2' hFail fun p11 oV hdO => ?_
  refine wp_hdr19_pch Γ hPch hLenLe hNw hm2' hFail fun p12 hc7 => ?_
  refine wp_hdr19_pnum Γ hPnum hLenLe hNw hm2' hFail fun p13 aV hdA => ?_
  have hPfx := parseAigerHdrPrefix_intro hc0 hc1 hc2 hc3 hdM hc4 hdI hc5 hdL hc6 hdO hc7 hdA
  sym =>
    fcall hTail; rename_i okT pEnd cVal mT hTT hTF
    fsteps_nogrp
    · ftactic => exact hFailQ mT (by framecalc)
    · ftactic => exact hFailQ mT (by framecalc)
    · ftactic => exact hFailQ mT (by framecalc)
    · fsteps
      · ftactic =>
          obtain ⟨fields, hTailEq, hValEq⟩ := hTT ‹okT = true›
          have hCEq : fields.getD 1 0 = 0 := by
            have hv := hValEq; rw [‹cVal = 0›] at hv; exact hv.symm
          have hMax : mV.toNat ≤ aigerMaxM := le_aigerMaxM_of_not_lt ‹_›
          have hSum : mV.toNat = iV.toNat + lV.toNat + aV.toNat := by
            have hW := congrArg BitVec.toNat
              ‹BitVec.setWidth 64 mV =
                BitVec.setWidth 64 iV + BitVec.setWidth 64 lV + BitVec.setWidth 64 aV›
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans mV.isLt (by decide)),
              bv64_sum3_u32_toNat] at hW
            exact hW
          have hHdr := parseAigerHdr19_of_prefix_tail hPfx hTailEq hMax hSum
          rw [hTake] at hHdr
          obtain ⟨s', hs'⟩ : ∃ s' : FdCtxState, s' =
              { s with M0 := mV, I0 := iV, L0 := lV, O0 := oV, A0 := aV, pos0 := pEnd } :=
            ⟨_, rfl⟩
          refine hQ true s' _ ?_ ?_
          · intro _
            refine ⟨_, pEnd.toNat, hHdr, hCEq, ?_⟩
            rw [show (isImpl == 0#32) = true from beq_iff_eq.mpr hc, hs']
            simp [BitVec.ofNat_toNat]
          · rw [fdCtxMem_eq_At, hs', ← toFdCtx_set_hdr0]; framecalc
      · ftactic =>
          obtain ⟨fields, hTailEq, hValEq⟩ := hTT ‹okT = true›
          have hCEq : fields.getD 1 0 = 0 := by
            have hv := hValEq; rw [‹cVal = 0›] at hv; exact hv.symm
          have hMax : mV.toNat ≤ aigerMaxM := le_aigerMaxM_of_not_lt ‹_›
          have hSum : mV.toNat = iV.toNat + lV.toNat + aV.toNat := by
            have hW := congrArg BitVec.toNat
              ‹BitVec.setWidth 64 mV =
                BitVec.setWidth 64 iV + BitVec.setWidth 64 lV + BitVec.setWidth 64 aV›
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans mV.isLt (by decide)),
              bv64_sum3_u32_toNat] at hW
            exact hW
          have hHdr := parseAigerHdr19_of_prefix_tail hPfx hTailEq hMax hSum
          rw [hTake] at hHdr
          obtain ⟨s', hs'⟩ : ∃ s' : FdCtxState, s' =
              { s with M1 := mV, I1 := iV, L1 := lV, O1 := oV, A1 := aV, pos1 := pEnd } :=
            ⟨_, rfl⟩
          refine hQ true s' _ ?_ ?_
          · intro _
            refine ⟨_, pEnd.toNat, hHdr, hCEq, ?_⟩
            rw [show (isImpl == 0#32) = false from beq_false_of_ne hc, hs']
            simp [BitVec.ofNat_toNat]
          · rw [fdCtxMem_eq_At, hs', ← toFdCtx_set_hdr1]; framecalc
    · ftactic => exact hFailQ mT (by framecalc)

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

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fd_maxlit_lt32 {x : Nat} (h : x ≤ 0x03FFFFFE) : 2 * x + 1 < 2 ^ 32 := by omega

private theorem fdArenaMem_frame_skip0 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      ∀ (s' : FdCtxState),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig0_ptr aig0Bs ⋆ Rloop) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (bytesMem s.aig0_ptr aig0Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

private theorem fdArenaMem_frame_skip1 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      ∀ (s' : FdCtxState),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig1_ptr aig1Bs ⋆ Rloop) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (bytesMem s.aig1_ptr aig1Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

private theorem fd19_skip_props_core (Γ : Env)
    (hHdrField : Γ.Has "fd19_hdr_field" fd19HdrFieldSpec)
    (hSkipLits : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec)
    (hSumSizes : Γ.Has "fd19_sum_sizes" fd19SumSizesSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (bufPtr bufLen bufPos : BitVec 64) (bufM : BitVec 32)
    (bufHdr : AigerHdr19) (bufInitPos : Nat) (bufBs : List UInt8) (Rloop : Mem 64 → Prop)
    (hPtr0 : isImpl = 0#32 → bufPtr = s.aig0_ptr) (hPtr1 : isImpl ≠ 0#32 → bufPtr = s.aig1_ptr)
    (hLen0 : isImpl = 0#32 → bufLen = s.aig0_len) (hLen1 : isImpl ≠ 0#32 → bufLen = s.aig1_len)
    (hPos0 : isImpl = 0#32 → bufPos = s.pos0) (hPos1 : isImpl ≠ 0#32 → bufPos = s.pos1)
    (hM0 : isImpl = 0#32 → bufM = s.M0) (hM1 : isImpl ≠ 0#32 → bufM = s.M1)
    (hBufEq : bufLen.toNat = bufBs.length)
    (hBufNw : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hHdrSide : parseAigerHdr19 bufBs = some (bufHdr, bufInitPos))
    (hSideM : bufM.toNat = bufHdr.M)
    (hm0 : (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m)
    (hRetFalse : ∀ m', (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m' →
      Q (false, ()) m')
    (hRetTrue0 : isImpl = 0#32 →
      ∀ (p8 : BitVec 64) (bad : Array UInt32) (jSizes : Array Nat)
        (justice : Array (Array UInt32)) (fair : Array UInt32) (p4 p6 p7 : Nat) m',
        parseAigOutsAux bufBs bufHdr.M bufHdr.B bufPos.toNat #[] = some (bad, p4) →
        parseJusticeSizesAux bufBs bufHdr.J p4 #[] = some (jSizes, p6) →
        parseJusticeLitsAux bufBs bufHdr.M jSizes 0 p6 #[] = some (justice, p7) →
        parseAigOutsAux bufBs bufHdr.M bufHdr.F p7 #[] = some (fair, p8.toNat) →
        (Eq ((toFdCtx { s with pos0 := p8 }).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m' →
        Q (true, ()) m')
    (hRetTrue1 : isImpl ≠ 0#32 →
      ∀ (p8 : BitVec 64) (bad : Array UInt32) (jSizes : Array Nat)
        (justice : Array (Array UInt32)) (fair : Array UInt32) (p4 p6 p7 : Nat) m',
        parseAigOutsAux bufBs bufHdr.M bufHdr.B bufPos.toNat #[] = some (bad, p4) →
        parseJusticeSizesAux bufBs bufHdr.J p4 #[] = some (jSizes, p6) →
        parseJusticeLitsAux bufBs bufHdr.M jSizes 0 p6 #[] = some (justice, p7) →
        parseAigOutsAux bufBs bufHdr.M bufHdr.F p7 #[] = some (fair, p8.toNat) →
        (Eq ((toFdCtx { s with pos1 := p8 }).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd19_skip_props_body (cx, isImpl, ()) m Q X := by
  have hBufLen : bufLen.toNat ≤ bufBs.length := Nat.le_of_eq hBufEq
  have hBufTake : bufBs.take bufLen.toNat = bufBs := by rw [hBufEq, List.take_length]
  have hMaxM : bufHdr.M ≤ fdAigerMaxMNat := (parseAigerHdr19_props hHdrSide).1
  have hML : (2 * bufM + 1).toNat = 2 * bufHdr.M + 1 := by
    rw [← hSideM]; exact bv32_two_mul_plus1_toNat (fd_maxlit_lt32 (hSideM.symm ▸ hMaxM))
  unfold Func.wp fd19_skip_props_body
  refine wp_join_group (ts := [i64])
    (fun (b, ()) m' =>
      b = bufPtr ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hPtr0 hc).symm, hm0⟩
        · ftactic => exact ⟨(hPtr1 hc).symm, hm0⟩)
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
  refine wp_join_group (ts := [i64])
    (fun (n, ()) m' =>
      n = bufLen ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hLen0 hc).symm, hm1⟩
        · ftactic => exact ⟨(hLen1 hc).symm, hm1⟩)
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
  refine wp_join_group (ts := [i64])
    (fun (p, ()) m' =>
      p = bufPos ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hPos0 hc).symm, hm2⟩
        · ftactic => exact ⟨(hPos1 hc).symm, hm2⟩)
  rintro _ ⟨p, ⟨⟩⟩ m3 ⟨hp, hm3⟩; subst p
  refine wp_join_group (ts := [i32])
    (fun (mv, ()) m' =>
      mv = bufM ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBs ⋆ Rloop) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨(hM0 hc).symm, hm3⟩
        · ftactic => exact ⟨(hM1 hc).symm, hm3⟩)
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
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hBT ‹okB = true›)).1 rfl
                      have hJ_eq : valJ.toNat = bufHdr.J :=
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hJT ‹okJ = true›)).2.1 rfl
                      have hF_eq : valF.toNat = bufHdr.F :=
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hFT ‹okF = true›)).2.2 rfl
                      have hBCnt : (BitVec.setWidth 64 valB).toNat = bufHdr.B := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (Nat.lt_trans valB.isLt (by decide)), hB_eq]
                      have hFCnt : (BitVec.setWidth 64 valF).toNat = bufHdr.F := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (Nat.lt_trans valF.isLt (by decide)), hF_eq]
                      obtain ⟨bad, hBad⟩ := hS1T ‹okS1 = true›
                      rw [hBufTake, hBCnt] at hBad
                      obtain ⟨jSizes, hJSz, hJSum⟩ := hSumT ‹okSum = true›
                      rw [hBufTake, hJ_eq] at hJSz
                      obtain ⟨allLits, hJLits⟩ := hS2T ‹okS2 = true›
                      rw [hBufTake, hJSum] at hJLits
                      obtain ⟨justice, hJust⟩ := parseJusticeLitsAux_of_sum hJLits
                      obtain ⟨fair, hFair⟩ := hS3T ‹okS3 = true›
                      rw [hBufTake, hFCnt] at hFair
                      refine hRetTrue0 hc p8 bad jSizes justice fair p4.toNat p6.toNat p7.toNat _
                        hBad hJSz hJust hFair ?_
                      rw [← toFdCtx_set_pos0]; framecalc
                  · ftactic =>
                      have hB_eq : valB.toNat = bufHdr.B :=
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hBT ‹okB = true›)).1 rfl
                      have hJ_eq : valJ.toNat = bufHdr.J :=
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hJT ‹okJ = true›)).2.1 rfl
                      have hF_eq : valF.toNat = bufHdr.F :=
                        (parseAigerHdr19_field_eq hBufTake hHdrSide (hFT ‹okF = true›)).2.2 rfl
                      have hBCnt : (BitVec.setWidth 64 valB).toNat = bufHdr.B := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (Nat.lt_trans valB.isLt (by decide)), hB_eq]
                      have hFCnt : (BitVec.setWidth 64 valF).toNat = bufHdr.F := by
                        rw [BitVec.toNat_setWidth,
                          Nat.mod_eq_of_lt (Nat.lt_trans valF.isLt (by decide)), hF_eq]
                      obtain ⟨bad, hBad⟩ := hS1T ‹okS1 = true›
                      rw [hBufTake, hBCnt] at hBad
                      obtain ⟨jSizes, hJSz, hJSum⟩ := hSumT ‹okSum = true›
                      rw [hBufTake, hJ_eq] at hJSz
                      obtain ⟨allLits, hJLits⟩ := hS2T ‹okS2 = true›
                      rw [hBufTake, hJSum] at hJLits
                      obtain ⟨justice, hJust⟩ := parseJusticeLitsAux_of_sum hJLits
                      obtain ⟨fair, hFair⟩ := hS3T ‹okS3 = true›
                      rw [hBufTake, hFCnt] at hFair
                      refine hRetTrue1 hc p8 bad jSizes justice fair p4.toNat p6.toNat p7.toNat _
                        hBad hJSz hJust hFair ?_
                      rw [← toFdCtx_set_pos1]; framecalc
                · ftactic => apply hRetFalse m11; framecalc
              · ftactic => apply hRetFalse m10; framecalc
            · ftactic => apply hRetFalse m9; framecalc
          · ftactic => apply hRetFalse m8; framecalc
        · ftactic => apply hRetFalse m7; framecalc
      · ftactic => apply hRetFalse m6; framecalc
    · ftactic => apply hRetFalse m5; framecalc

/-- FrameCalc V2 WP soundness for `fd19_skip_props`. -/
public theorem fd19_skip_props_wp (Γ : Env)
    (hHdrField : Γ.Has "fd19_hdr_field" fd19HdrFieldSpec)
    (hSkipLits : Γ.Has "fd19_skip_lits" fd19SkipLitsSpec)
    (hSumSizes : Γ.Has "fd19_sum_sizes" fd19SumSizesSpec) :
    ∀ xs m Q X, fd19SkipPropsSpec xs m Q X → Func.wp Γ fd19_skip_props_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  rcases hInit.1 with ⟨p0Init, hHdr0⟩
  rcases hInit.2.1 with ⟨p1Init, hHdr1⟩
  have t8 := hInit.2.2.2.2.2.2.2.2
  have hM0 := t8.1
  have hM1 := t8.2.2.2.2.2.1
  have hLay := t8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA0L := hLay.1
  have hA1L := hLay.2.1
  have hA0Nw := hLay.2.2.2.2.2.1
  have hA1Nw := hLay.2.2.2.2.2.2.1
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := beq_iff_eq.mpr hIs
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_skip0 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd19_skip_props_core Γ hHdrField hSkipLits hSumSizes cx isImpl m Q X s
      s.aig0_ptr s.aig0_len s.pos0 s.M0 hdr0 p0Init aig0Bs Rloop
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      hA0L hA0Nw hHdr0 hM0 (hFr0 ▸ hm)
      (fun m' hm' => hQ false s m' (fun h => by cases h) (fun _ => rfl) (hFr0.symm ▸ hm'))
      (fun _ p8 bad jSizes justice fair p4 p6 p7 m' hBad hJSz hJust hFair hm' => by
        obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos0 := p8 } := ⟨_, rfl⟩
        rw [← hs1] at hm'
        refine hQ true s1 m' ?_ (fun h => by cases h) ?_
        · intro _
          simp only [hIsB, ↓reduceIte]
          exact ⟨bad, jSizes, justice, fair, p4, p6, p7, p8.toNat,
            hBad, hJSz, hJust, hFair, hs1 ▸ by simp [BitVec.ofNat_toNat]⟩
        · exact (hFr s1 (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
            (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
            (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm')
      (fun h => absurd hIs h)
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_skip1 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd19_skip_props_core Γ hHdrField hSkipLits hSumSizes cx isImpl m Q X s
      s.aig1_ptr s.aig1_len s.pos1 s.M1 hdr1 p1Init aig1Bs Rloop
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      hA1L hA1Nw hHdr1 hM1 (hFr0 ▸ hm)
      (fun m' hm' => hQ false s m' (fun h => by cases h) (fun _ => rfl) (hFr0.symm ▸ hm'))
      (fun h => absurd h hIs)
      (fun _ p8 bad jSizes justice fair p4 p6 p7 m' hBad hJSz hJust hFair hm' => by
        obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos1 := p8 } := ⟨_, rfl⟩
        rw [← hs1] at hm'
        refine hQ true s1 m' ?_ (fun h => by cases h) ?_
        · intro _
          simp only [hIsB, Bool.false_eq_true, ↓reduceIte]
          exact ⟨bad, jSizes, justice, fair, p4, p6, p7, p8.toNat,
            hBad, hJSz, hJust, hFair, hs1 ▸ by simp [BitVec.ofNat_toNat]⟩
        · exact (hFr s1 (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
            (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
            (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm')

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
