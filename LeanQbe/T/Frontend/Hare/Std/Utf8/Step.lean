/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Utf8.Base

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::utf8` Package (`Hare.Std.Utf8`)

Implements Hare's `encoding::utf8` standard-library package in verified Hare Core PHOAS:
* `utf8_sz (r : rune) : (size | invalid)` — canonical byte width (`1..4`) or `invalid`
* `utf8_runesz (b : u8) : (size | invalid)` — expected sequence width from lead byte
* `utf8_encoderune (dst : []u8, r : rune) : (size | invalid | truncated)`
* `utf8_decode_one (src : []u8) : ((rune, size) | more | invalid)`
* `utf8_validate (src : []u8) : bool` — exact parity with `Bare.utf8ValidList` & `IsValidUTF8`
* `utf8_next (src : []u8, pos : size) : ((rune, size) | more | invalid)`
* `utf8_encode_all (dst : []u8, src : []rune) : (size | invalid | truncated)`
* `utf8_decode_all (dst : []rune, src : []u8) : (size | invalid | truncated)`

Guarantees strict RFC 3629 canonicality (rejects overlongs, UTF-16 surrogates
`U+D800..U+DFFF`, code points `> U+10FFFF`, stray continuation bytes, and truncated tails),
exact encode/decode round-trip, `≤ 6` GPR arguments and `≤ 4` GPR returns on every internal and
exported function, zero `.rodata` LUTs, and total abort-freedom (`A := fun _ _ => False`) via
`ClosedModule.toT_ok <= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel Ty loadVal storeOk storeMem array bytes i8 ModuleOk)
open LeanQbe.T.Frontend.Bare
  (isUnicodeScalar utf8EncodeScalar Utf8ValidList isUtf8Cont utf8ValidList
    isUtf8Cont_iff utf8ValidList_iff_Utf8ValidList utf8ValidBytes utf8ValidBytes_iff_isValidUTF8)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

/-! ## 1. Pure RFC 3629 Spec & Ret/Helper Type Abbreviations -/


/-! ## 5. Well-Formedness, Total Abort-Free WP Proofs & `utf8Mod_toT_ok <= std3` -/

section WfAndHelpers

private theorem utf8ScalarLenBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {r₁ : V₁ .rune} {r₂ : V₂ .rune} (hr : ⟨.rune, r₁, r₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8ScalarLenBody r₁) (utf8ScalarLenBody r₂) := by
  unfold utf8ScalarLenBody
  refine .let_ (.cast _ (.var hr)) fun _ _ => ?_
  repeat (first
    | exact .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _)
    | refine .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) ?_
    | exact .const _)

private theorem utf8SzBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.rune] .size} {f₂ : F₂ [.rune] .size} (hf : ⟨([.rune], .size), f₁, f₂⟩ ∈ Gf)
    {r₁ : V₁ .rune} {r₂ : V₂ .rune} (hr : ⟨.rune, r₁, r₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8SzBody f₁ r₁) (utf8SzBody f₂ r₂) := by
  unfold utf8SzBody Builders.call1
  refine .let_ (.call hf (.cons (.var hr) .nil)) fun _ _ => ?_
  exact .if_ (.binop _ (.var (.head _)) (.const _))
    (.cast _ (.const _)) (.cast _ (.var (.head _)))

private theorem utf8RuneSzBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8RuneSzBody b₁) (utf8RuneSzBody b₂) := by
  unfold utf8RuneSzBody Expr.and_ Expr.mkTagged
  repeat (first
    | exact .var hb
    | exact .const _
    | refine .if_ ?_ ?_ ?_
    | refine .binop _ ?_ ?_
    | refine .cast _ ?_)

private theorem utf8WriteRuneBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {p₁ : V₁ .size} {p₂ : V₂ .size} {r₁ : V₁ .rune} {r₂ : V₂ .rune}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hp : ⟨.size, p₁, p₂⟩ ∈ Gv)
    (hr : ⟨.rune, r₁, r₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (utf8WriteRuneBody d₁ p₁ r₁) (utf8WriteRuneBody d₂ p₂ r₂) := by
  unfold utf8WriteRuneBody Expr.seq
  refine .let_ (.cast _ (.var hr)) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.const _)) ?_ ?_
  · refine .let_ (.sliceStore (.var (.tail _ hd)) (.var (.tail _ hp))
      (.cast _ (.var (.head _)))) fun _ _ => .const _
  · refine .if_ (.binop _ (.var (.head _)) (.const _)) ?_ ?_
    · refine .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _ (.var (.head _)) (.const _))
        (.const _)))) fun _ _ =>
      .let_ (.binop _ (.const _) (.cast _ (.binop _ (.var (.tail _ (.head _))) (.const _))))
        fun _ _ =>
      .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ hd))))
        (.var (.tail _ (.tail _ (.tail _ hp)))) (.var (.tail _ (.head _)))) fun _ _ =>
      .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ hd)))))
        (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ hp))))) (.const _))
        (.var (.tail _ (.head _)))) fun _ _ => .const _
    · refine .if_ (.binop _ (.var (.head _)) (.const _)) ?_ ?_
      · refine .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _ (.var (.head _))
          (.const _)) (.const _)))) fun _ _ =>
        .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _ (.var (.tail _ (.head _)))
          (.const _)) (.const _)))) fun _ _ =>
        .let_ (.binop _ (.const _) (.cast _ (.binop _ (.var (.tail _ (.tail _ (.head _))))
          (.const _)))) fun _ _ =>
        .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ hd)))))
          (.var (.tail _ (.tail _ (.tail _ (.tail _ hp)))))
          (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
        .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd))))))
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))) (.const _))
          (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
        .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd)))))))
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
            (.const _))
          (.var (.tail _ (.tail _ (.head _))))) fun _ _ => .const _
      · refine .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _ (.var (.head _))
          (.const _)) (.const _)))) fun _ _ =>
        .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _ (.var (.tail _ (.head _)))
          (.const _)) (.const _)))) fun _ _ =>
        .let_ (.binop _ (.const _) (.cast _ (.binop _ (.binop _
          (.var (.tail _ (.tail _ (.head _)))) (.const _)) (.const _)))) fun _ _ =>
        .let_ (.binop _ (.const _) (.cast _ (.binop _ (.var (.tail _ (.tail _ (.tail _
          (.head _))))) (.const _)))) fun _ _ =>
        .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd))))))
          (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp))))))
          (.var (.tail _ (.tail _ (.tail _ (.head _)))))) fun _ _ =>
        .let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd)))))))
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
            (.const _))
          (.var (.tail _ (.tail _ (.tail _ (.head _)))))) fun _ _ =>
        .let_ (.sliceStore
          (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd))))))))
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp))))))))
            (.const _))
          (.var (.tail _ (.tail _ (.tail _ (.head _)))))) fun _ _ =>
        .let_ (.sliceStore
          (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd)))))))))
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ hp))))))))) (.const _))
          (.var (.tail _ (.tail _ (.tail _ (.head _)))))) fun _ _ => .const _

private theorem utf8EncoderuneBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fS₁ : F₁ [.rune] .size} {fS₂ : F₂ [.rune] .size}
    (hfS : ⟨([.rune], .size), fS₁, fS₂⟩ ∈ Gf)
    {fW₁ : F₁ [.slice .u8, .size, .rune] .size}
    {fW₂ : F₂ [.slice .u8, .size, .rune] .size}
    (hfW : ⟨([.slice .u8, .size, .rune], .size), fW₁, fW₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)} {r₁ : V₁ .rune} {r₂ : V₂ .rune}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hr : ⟨.rune, r₁, r₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (utf8EncoderuneBody fS₁ fW₁ d₁ r₁) (utf8EncoderuneBody fS₂ fW₂ d₂ r₂) := by
  unfold utf8EncoderuneBody Builders.call1 Builders.call3 Expr.mkTagged
  refine .let_ (.call hfS (.cons (.var hr) .nil)) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.const _)) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.sliceLen (.var (.tail _ hd))) (.var (.head _)))
    (.cast _ (.const _)) ?_
  exact .let_ (.call hfW (.cons (.var (.tail _ hd)) (.cons (.const _)
    (.cons (.var (.tail _ hr)) .nil)))) fun _ _ => .cast _ (.var (.head _))

private theorem utf8StepBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} {p₁ : V₁ .size} {p₂ : V₂ .size}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) (hp : ⟨.size, p₁, p₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8StepBody s₁ p₁) (utf8StepBody s₂ p₂) := by
  unfold utf8StepBody utf8IsContExpr utf8ContValExpr utf8RawTuple Expr.and_ Builders.lnot
  refine .let_ (.sliceLen (.var hs)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.var (.tail _ hp))) (.mkTuple ?_) ?_
  · repeat (first | exact .const _ | exact ExprList.Wf.nil | refine ExprList.Wf.cons ?_ ?_)
  · refine .let_ (.binop _ (.var (.head _)) (.var (.tail _ hp))) fun _ _ =>
      .let_ (.sliceIndex (.var (.tail _ (.tail _ hs))) (.var (.tail _ (.tail _ hp))))
        fun _ _ => ?_
    repeat (first
      | exact .const _
      | exact ExprList.Wf.nil
      | refine ExprList.Wf.cons ?_ ?_
      | refine .mkTuple ?_
      | refine .let_ ?_ fun _ _ => ?_
      | refine .if_ ?_ ?_ ?_
      | refine .binop _ ?_ ?_
      | refine .unop _ ?_
      | refine .cast _ ?_
      | refine .sliceIndex ?_ ?_
      | (apply Expr.Wf.var; repeat (first | exact hs | exact hp | exact .head _ |
          apply List.Mem.tail)))

private theorem utf8StepToTaggedExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy Utf8StepRawTy} {e₂ : Expr V₂ L₂ F₂ retTy Utf8StepRawTy}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8StepToTaggedExpr e₁) (utf8StepToTaggedExpr e₂) := by
  unfold utf8StepToTaggedExpr Expr.mkTagged
  refine .let_ he fun _ _ => .let_ (.projTuple .here (.var (.head _))) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.const _)) ?_ ?_
  · refine .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
      .let_ (.projTuple (.there (.there .here)) (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
      .cast _ (.mkTuple (.cons (.var (.tail _ (.head _))) (.cons (.var (.head _)) .nil)))
  · exact .if_ (.binop _ (.var (.head _)) (.const _)) (.cast _ (.const _)) (.cast _ (.const _))

private theorem utf8CountRunesBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fS₁ : F₁ [.slice .u8, .size] Utf8StepRawTy}
    {fS₂ : F₂ [.slice .u8, .size] Utf8StepRawTy}
    (hfS : ⟨([.slice .u8, .size], Utf8StepRawTy), fS₁, fS₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (utf8CountRunesBody fS₁ s₁) (utf8CountRunesBody fS₂ s₂) := by
  unfold utf8CountRunesBody Expr.forWhile Builders.call2
  refine .let_ (.sliceLen (.var hs)) fun _ _ => ?_
  refine .loop (.mkTuple (.cons (.const _) (.cons (.const _) .nil))) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple .here (.var (.head _))) (.var (.tail _ (.head _)))) ?_
    (.jump (by simp) (.mkTuple (.cons (.const _) (.cons (.projTuple (.there .here)
      (.var (.head _))) .nil))))
  refine .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.call hfS (.cons (.var (.tail _ (.tail _ (.tail _ (.tail _ hs)))))
      (.cons (.var (.tail _ (.head _))) .nil))) fun _ _ =>
    .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there (.there .here)) (.var (.tail _ (.head _)))) fun _ _ =>
    .if_ (.binop _ (.var (.tail _ (.head _))) (.const _))
      (.mkTuple (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.var (.head _)))
        (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.const _)) .nil)))
      (.jump (by simp) (.mkTuple (.cons (.const _) (.cons (.const _) .nil))))

private theorem utf8ValidateBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fC₁ : F₁ [.slice .u8] Utf8CountRetTy} {fC₂ : F₂ [.slice .u8] Utf8CountRetTy}
    (hfC : ⟨([.slice .u8], Utf8CountRetTy), fC₁, fC₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8ValidateBody fC₁ s₁) (utf8ValidateBody fC₂ s₂) := by
  unfold utf8ValidateBody Builders.call1
  exact .let_ (.call hfC (.cons (.var hs) .nil)) fun _ _ => .projTuple .here (.var (.head _))

private theorem utf8EncodeLenBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fS₁ : F₁ [.rune] .size} {fS₂ : F₂ [.rune] .size}
    (hfS : ⟨([.rune], .size), fS₁, fS₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .rune)} {s₂ : V₂ (.slice .rune)} (hs : ⟨.slice .rune, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (utf8EncodeLenBody fS₁ s₁) (utf8EncodeLenBody fS₂ s₂) := by
  unfold utf8EncodeLenBody Expr.forWhile Builders.call1
  refine .let_ (.sliceLen (.var hs)) fun _ _ => ?_
  refine .loop (.mkTuple (.cons (.const _) (.cons (.const _) .nil))) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple .here (.var (.head _))) (.var (.tail _ (.head _)))) ?_
    (.jump (by simp) (.mkTuple (.cons (.const _) (.cons (.projTuple (.there .here)
      (.var (.head _))) .nil))))
  refine .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.sliceIndex (.var (.tail _ (.tail _ (.tail _ (.tail _ hs)))))
      (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.call hfS (.cons (.var (.head _)) .nil)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _))
      (.jump (by simp) (.mkTuple (.cons (.const _) (.cons (.const _) .nil))))
      (.mkTuple (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.const _))
        (.cons (.binop _ (.var (.tail _ (.tail _ (.head _)))) (.var (.head _))) .nil)))

private theorem utf8EncodeAllBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fE₁ : F₁ [.slice .rune] Utf8CountRetTy} {fE₂ : F₂ [.slice .rune] Utf8CountRetTy}
    (hfE : ⟨([.slice .rune], Utf8CountRetTy), fE₁, fE₂⟩ ∈ Gf)
    {fW₁ : F₁ [.slice .u8, .size, .rune] .size}
    {fW₂ : F₂ [.slice .u8, .size, .rune] .size}
    (hfW : ⟨([.slice .u8, .size, .rune], .size), fW₁, fW₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .rune)} {s₂ : V₂ (.slice .rune)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .rune, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (utf8EncodeAllBody fE₁ fW₁ d₁ s₁) (utf8EncodeAllBody fE₂ fW₂ d₂ s₂) := by
  unfold utf8EncodeAllBody Expr.forWhile Builders.call1 Builders.call3 Builders.lnot Expr.mkTagged
  refine .let_ (.call hfE (.cons (.var hs) .nil)) fun _ _ =>
    .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .if_ (.unop _ (.var (.tail _ (.head _)))) (.cast _ (.const _))
      (.if_ (.binop _ (.sliceLen (.var (.tail _ (.tail _ (.tail _ hd))))) (.var (.head _)))
        (.cast _ (.const _)) ?_)
  refine .let_ (.sliceLen (.var (.tail _ (.tail _ (.tail _ hs))))) fun _ _ =>
    .loop (.mkTuple (.cons (.const _) (.cons (.const _) .nil))) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple .here (.var (.head _))) (.var (.tail _ (.head _)))) ?_
    (.jump (by simp) (.cast _ (.projTuple (.there .here) (.var (.head _)))))
  exact .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.sliceIndex (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      hs)))))))) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.call hfW (.cons (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ hd))))))))) (.cons (.var (.tail _ (.head _)))
      (.cons (.var (.head _)) .nil)))) fun _ _ =>
    .mkTuple (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.const _))
      (.cons (.binop _ (.var (.tail _ (.tail _ (.head _)))) (.var (.head _))) .nil))

private theorem utf8DecodeAllBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fC₁ : F₁ [.slice .u8] Utf8CountRetTy} {fC₂ : F₂ [.slice .u8] Utf8CountRetTy}
    (hfC : ⟨([.slice .u8], Utf8CountRetTy), fC₁, fC₂⟩ ∈ Gf)
    {fS₁ : F₁ [.slice .u8, .size] Utf8StepRawTy}
    {fS₂ : F₂ [.slice .u8, .size] Utf8StepRawTy}
    (hfS : ⟨([.slice .u8, .size], Utf8StepRawTy), fS₁, fS₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .rune)} {d₂ : V₂ (.slice .rune)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .rune, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (utf8DecodeAllBody fC₁ fS₁ d₁ s₁) (utf8DecodeAllBody fC₂ fS₂ d₂ s₂) := by
  unfold utf8DecodeAllBody Expr.forWhile Builders.call1 Builders.call2 Builders.lnot
    Expr.and_ Expr.seq Expr.mkTagged
  refine .let_ (.call hfC (.cons (.var hs) .nil)) fun _ _ =>
    .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .if_ (.unop _ (.var (.tail _ (.head _)))) (.cast _ (.const _))
      (.if_ (.binop _ (.sliceLen (.var (.tail _ (.tail _ (.tail _ hd))))) (.var (.head _)))
        (.cast _ (.const _)) ?_)
  refine .let_ (.sliceLen (.var (.tail _ (.tail _ (.tail _ hs))))) fun _ _ =>
    .let_ (.sliceLen (.var (.tail _ (.tail _ (.tail _ (.tail _ hd)))))) fun _ _ =>
    .loop (.mkTuple (.cons (.const _) (.cons (.const _) .nil))) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple .here (.var (.head _))) (.var (.tail _ (.tail _ (.head _))))) ?_
    (.jump (by simp) (.cast _ (.projTuple (.there .here) (.var (.head _)))))
  exact .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.call hfS (.cons (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ hs))))))))) (.cons (.var (.tail _ (.head _))) .nil))) fun _ _ =>
    .let_ (.projTuple .here (.var (.head _))) fun _ _ =>
    .let_ (.projTuple (.there .here) (.var (.tail _ (.head _)))) fun _ _ =>
    .let_ (.projTuple (.there (.there .here)) (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
    .if_ (.if_ (.binop _ (.var (.tail _ (.tail _ (.head _)))) (.const _))
        (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (.const _))
      (.let_ (.sliceStore (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hd)))))))))))))
        (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.var (.tail _ (.head _)))) fun _ _ =>
       .mkTuple (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
         (.head _)))))))) (.var (.tail _ (.head _))))
         (.cons (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
           (.const _)) .nil)))
      (.jump (by simp) (.cast _ (.const _)))

/-- Well-formedness of `utf8Mod`. -/
public theorem utf8Mod_wf : utf8Mod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold utf8Mod
  refine .letFn _ (fun _ _ => utf8ScalarLenBody_wf (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8WriteRuneBody_wf (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _)))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8StepBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8CountRunesBody_wf (.head _) (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8EncodeLenBody_wf (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8SzBody_wf (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8RuneSzBody_wf (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8EncoderuneBody_wf
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8StepToTaggedExpr_wf
    (.call (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (.cons (.var (.head _)) (.cons (.const _) .nil)))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8ValidateBody_wf
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8StepToTaggedExpr_wf
    (.call (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (.cons (.var (.head _)) (.cons (.var (.tail _ (.head _))) .nil)))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8EncodeAllBody_wf
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _))))))))))
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => utf8DecodeAllBody_wf
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _))))))))))
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

@[expose] public def utf8ScalarLenSpec : FnSpec [.rune] .size :=
  fun (r, ()) m Q _ =>
    Q (match utf8ScalarLenNat r.toNat with
      | none => 0#64
      | some n => BitVec.ofNat 64 n) m

@[expose] public def utf8WriteRuneSpec : FnSpec [.slice .u8, .size, .rune] .size :=
  fun (dst, pos, r, ()) m Q _ =>
    ∃ dbs R,
      (sliceBytes dst dbs ⋆ R) m ∧
      isUnicodeScalar r.toNat = true ∧
      let enc := utf8EncodeScalar r.toNat
      pos.toNat + enc.length ≤ dbs.length ∧
      ∀ m', (sliceBytes dst (dbs.take pos.toNat ++ enc ++ dbs.drop (pos.toNat + enc.length)) ⋆ R)
        m' → Q (BitVec.ofNat 64 enc.length) m'

@[expose] public def utf8StepRawSpec : FnSpec [.slice .u8, .size] Utf8StepRawTy :=
  fun (src, pos, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      let raw : Val Utf8StepRawTy := match utf8StepPure sbs pos.toNat with
        | .more => (0#8, (0#32, (0#64, ())))
        | .ok cp sz => (1#8, (cp, (BitVec.ofNat 64 sz, ())))
        | .invalid => (2#8, (0#32, (0#64, ())))
      Q raw m

@[expose] public def utf8CountRunesSpec : FnSpec [.slice .u8] Utf8CountRetTy :=
  fun (src, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      match utf8DecodeList sbs with
      | none => Q (false, (0#64, ())) m
      | some rs => Q (true, (BitVec.ofNat 64 rs.length, ())) m

@[expose] public def utf8EncodeLenSpec : FnSpec [.slice .rune] Utf8CountRetTy :=
  fun (src, ()) m Q _ =>
    ∃ srs R, (sliceRunes src srs ⋆ R) m ∧
      match utf8EncodeList srs with
      | none => Q (false, (0#64, ())) m
      | some out => Q (true, (BitVec.ofNat 64 out.length, ())) m

private theorem bv8_ofNat_toNat (b : BitVec 8) : BitVec.ofNat 8 b.toNat = b :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem bv8_and_C0_eq (b : BitVec 8) :
    ((b &&& 0xC0#8) == 0x80#8) = isUtf8Cont (UInt8.ofBitVec b) := by
  have hx := forall_fin256
    (fun x : Fin 256 => ((BitVec.ofNat 8 x.1 &&& 0xC0#8) == 0x80#8) = isUtf8Cont (UInt8.ofNat x.1))
    (by decide) ⟨b.toNat, b.isLt⟩
  have hu : UInt8.ofNat b.toNat = UInt8.ofBitVec b := ui8_eq_of_toNat_eq (by simp)
  rwa [bv8_ofNat_toNat, hu] at hx

private theorem bv8_and_3F_toNat (b : BitVec 8) : (b &&& 0x3F#8).toNat = b.toNat % 64 := by
  have hx := forall_fin256
    (fun x : Fin 256 => (BitVec.ofNat 8 x.1 &&& 0x3F#8).toNat = x.1 % 64)
    (by decide) ⟨b.toNat, b.isLt⟩
  simpa only [bv8_ofNat_toNat] using hx

private theorem bv8_and_1F_toNat (b : BitVec 8) : (b &&& 0x1F#8).toNat = b.toNat % 32 := by
  have hx := forall_fin256
    (fun x : Fin 256 => (BitVec.ofNat 8 x.1 &&& 0x1F#8).toNat = x.1 % 32)
    (by decide) ⟨b.toNat, b.isLt⟩
  simpa only [bv8_ofNat_toNat] using hx

private theorem bv8_and_0F_toNat (b : BitVec 8) : (b &&& 0x0F#8).toNat = b.toNat % 16 := by
  have hx := forall_fin256
    (fun x : Fin 256 => (BitVec.ofNat 8 x.1 &&& 0x0F#8).toNat = x.1 % 16)
    (by decide) ⟨b.toNat, b.isLt⟩
  simpa only [bv8_ofNat_toNat] using hx

private theorem bv8_and_07_toNat (b : BitVec 8) : (b &&& 0x07#8).toNat = b.toNat % 8 := by
  have hx := forall_fin256
    (fun x : Fin 256 => (BitVec.ofNat 8 x.1 &&& 0x07#8).toNat = x.1 % 8)
    (by decide) ⟨b.toNat, b.isLt⟩
  simpa only [bv8_ofNat_toNat] using hx

private theorem bv8_or80_toNat {n : Nat} (hn : n < 64) :
    (0x80#8 ||| BitVec.ofNat 8 n) = BitVec.ofNat 8 (0x80 + n) := by
  have h : ∀ x : Fin 64, (0x80#8 ||| BitVec.ofNat 8 x.1) = BitVec.ofNat 8 (0x80 + x.1) := by decide
  exact h ⟨n, hn⟩

private theorem bv8_orC0_toNat {n : Nat} (hn : n < 32) :
    (0xC0#8 ||| BitVec.ofNat 8 n) = BitVec.ofNat 8 (0xC0 + n) := by
  have h : ∀ x : Fin 32, (0xC0#8 ||| BitVec.ofNat 8 x.1) = BitVec.ofNat 8 (0xC0 + x.1) := by decide
  exact h ⟨n, hn⟩

private theorem bv8_orE0_toNat {n : Nat} (hn : n < 16) :
    (0xE0#8 ||| BitVec.ofNat 8 n) = BitVec.ofNat 8 (0xE0 + n) := by
  have h : ∀ x : Fin 16, (0xE0#8 ||| BitVec.ofNat 8 x.1) = BitVec.ofNat 8 (0xE0 + x.1) := by decide
  exact h ⟨n, hn⟩

private theorem bv8_orF0_toNat {n : Nat} (hn : n < 8) :
    (0xF0#8 ||| BitVec.ofNat 8 n) = BitVec.ofNat 8 (0xF0 + n) := by
  have h : ∀ x : Fin 8, (0xF0#8 ||| BitVec.ofNat 8 x.1) = BitVec.ofNat 8 (0xF0 + x.1) := by decide
  exact h ⟨n, hn⟩

private theorem bv32_shr_mask_u8 (u : BitVec 32) {k m : Nat} (hm : m ≤ 6) :
    ((evalIntCast .u32 .u8 ((evalShrExact .u32 u k) &&& BitVec.ofNat 32 (2 ^ m - 1)))) =
      BitVec.ofNat 8 ((u.toNat / 2 ^ k) % 2 ^ m) := by
  apply BitVec.eq_of_toNat_eq
  have h2m : 2 ^ m ≤ 64 := Nat.pow_le_pow_right (by decide) hm
  have hmpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hlt2m : (u.toNat / 2 ^ k) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hmpos
  have hlt256 : (u.toNat / 2 ^ k) % 2 ^ m < 2 ^ 8 := by omega
  have hlt32 : (u.toNat / 2 ^ k) % 2 ^ m < 2 ^ 32 := by omega
  have hm32 : 2 ^ m - 1 < 2 ^ 32 := by omega
  simp only [evalIntCast, evalShrExact, IntTy.isSigned, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show IntTy.u8.width = 8 by rfl]
  rw [Nat.mod_eq_of_lt hm32, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt256]

private theorem nat_lor_shiftLeft_add (x k y : Nat) (hy : y < 2 ^ k) :
    (x * 2 ^ k) ||| y = x * 2 ^ k + y := by
  induction k generalizing x y with
  | zero =>
      have hy0 : y = 0 := by omega
      subst hy0
      simp
  | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hx2 : x * 2 ^ (k + 1) = 2 * (x * 2 ^ k) := by rw [hpow, Nat.mul_left_comm]
      have hq : y / 2 < 2 ^ k := by omega
      have ihq := ih x (y / 2) hq
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
          simp only [Nat.testBit_zero]
          have heven : (x * 2 ^ (k + 1)) % 2 = 0 := by rw [hx2]; omega
          have hsum : (x * 2 ^ (k + 1) + y) % 2 = y % 2 := by rw [hx2]; omega
          simp [heven, hsum]
      | succ i =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hl : (x * 2 ^ (k + 1)) / 2 = x * 2 ^ k := by rw [hx2]; omega
          have hr : (x * 2 ^ (k + 1) + y) / 2 = x * 2 ^ k + y / 2 := by rw [hx2]; omega
          rw [hl, hr, ← Nat.testBit_or, ihq]

private theorem bv32_shl_or_toNat (a b : BitVec 32) {k : Nat}
    (hb : b.toNat < 2 ^ k) (ha : a.toNat * 2 ^ k < 2 ^ 32) :
    ((evalShlExact .u32 a k) ||| b).toNat = a.toNat * 2 ^ k + b.toNat := by
  simp only [evalShlExact, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt ha, nat_lor_shiftLeft_add _ _ _ hb]

private theorem wp_sliceStoreByte_append {retTy : HareTy} {ρ : _} {s : SliceVal}
    {pre suf : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (idxBV : BitVec 64) (v : BitVec 8)
    (hIdx : idxBV.toNat = pre.length) (hSuf : 0 < suf.length)
    (hm : (sliceBytes s (pre ++ suf) ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceBytes s ((pre ++ [UInt8.ofBitVec v]) ++ suf.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (Expr.sliceStore (t := .u8) (.var (V := Val) s) (.var idxBV) (.var v)) m := by
  have hi : idxBV.toNat < (pre ++ suf).length := by rw [hIdx, List.length_append]; omega
  refine wp_sliceStoreByte idxBV v hi hm fun m' hm' => h m' ?_
  have hSet : (pre ++ suf).set idxBV.toNat (UInt8.ofBitVec v) =
      (pre ++ [UInt8.ofBitVec v]) ++ suf.drop 1 := by
    rcases suf with _ | ⟨x, xs⟩
    · simp at hSuf
    · simp [hIdx]
  rwa [hSet] at hm'

public theorem wp_sliceStoreRune_append {retTy : HareTy} {ρ : _} {s : SliceVal}
    {pre suf : List (BitVec 32)} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (idxBV : BitVec 64) (v : BitVec 32)
    (hIdx : idxBV.toNat = pre.length) (hSuf : 0 < suf.length)
    (hm : (sliceRunes s (pre ++ suf) ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceRunes s ((pre ++ [v]) ++ suf.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (Expr.sliceStore (t := .rune) (.var (V := Val) s) (.var idxBV) (.var v)) m := by
  have hi : idxBV.toNat < (pre ++ suf).length := by rw [hIdx, List.length_append]; omega
  refine wp_sliceStoreRune idxBV v hi hm fun m' hm' => h m' ?_
  have hSet : (pre ++ suf).set idxBV.toNat v = (pre ++ [v]) ++ suf.drop 1 := by
    rcases suf with _ | ⟨x, xs⟩
    · simp at hSuf
    · simp [hIdx]
  rwa [hSet] at hm'

public theorem bv64_add_const_toNat (a : BitVec 64) {k : Nat} (ha : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt ha]

public theorem u8_setWidth32_eq (b : BitVec 8) :
    ((evalIntCast .u8 .u32 b) : BitVec 32) = (UInt8.ofBitVec b).toBitVec.setWidth 32 := rfl

private theorem scalar_range_of_isUnicodeScalar {cp : Nat} (h : isUnicodeScalar cp = true) :
    cp ≤ 0x10FFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp) :=
  ⟨cp_lt_110000_of_isUnicodeScalar h, scalar_not_surrogate h⟩

public theorem utf8ScalarLenBody_wp {retTy : HareTy} {ρ : _} (r : BitVec 32)
    (m : _root_.Mem 64) {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (h : Q (match utf8ScalarLenNat r.toNat with
      | none => 0#64
      | some n => BitVec.ofNat 64 n) m) :
    Expr.Wp ρ Q Qret A (utf8ScalarLenBody (V := Val) r) m := by
  unfold utf8ScalarLenBody
  dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, HareCmp.evalBits]
  by_cases h1 : r.toNat ≤ 0x7f
  · have hsc : isUnicodeScalar r.toNat = true := by
      simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have heq : utf8ScalarLenNat r.toNat = some 1 := by simp [utf8ScalarLenNat, hsc, h1]
    have hb : r.ule 0x7f#32 = true := by simp [BitVec.ule, h1]
    rw [heq] at h
    simpa only [hb, true_implies, Bool.true_eq_false, false_implies, and_true] using h
  · have hb1 : r.ule 0x7f#32 = false := by simp [BitVec.ule, h1]
    simp only [hb1, Bool.false_eq_true, false_implies, true_implies, true_and]
    by_cases h2 : r.toNat ≤ 0x7ff
    · have hsc : isUnicodeScalar r.toNat = true := by
        simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      have heq : utf8ScalarLenNat r.toNat = some 2 := by simp [utf8ScalarLenNat, hsc, h1, h2]
      have hb2 : r.ule 0x7ff#32 = true := by simp [BitVec.ule, h2]
      rw [heq] at h
      simpa only [hb2, true_implies, Bool.true_eq_false, false_implies, and_true] using h
    · have hb2 : r.ule 0x7ff#32 = false := by simp [BitVec.ule, h2]
      simp only [hb2, Bool.false_eq_true, false_implies, true_implies, true_and]
      by_cases h3 : r.toNat < 0xd800
      · have hsc : isUnicodeScalar r.toNat = true := by
          simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have heq : utf8ScalarLenNat r.toNat = some 3 := by
          simp [utf8ScalarLenNat, hsc, h1, h2, show r.toNat ≤ 0xffff by omega]
        have hb3 : r.ult 0xd800#32 = true := by simp [BitVec.ult, h3]
        rw [heq] at h
        simpa only [hb3, true_implies, Bool.true_eq_false, false_implies, and_true] using h
      · have hb3 : r.ult 0xd800#32 = false := by simp [BitVec.ult, h3]
        simp only [hb3, Bool.false_eq_true, false_implies, true_implies, true_and]
        by_cases h4 : r.toNat ≤ 0xdfff
        · have hsc : isUnicodeScalar r.toNat = false := by
            simp only [isUnicodeScalar, Bool.and_eq_false_iff, decide_eq_false_iff_not,
              Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega
          have heq : utf8ScalarLenNat r.toNat = none := by simp [utf8ScalarLenNat, hsc]
          have hb4 : r.ule 0xdfff#32 = true := by simp [BitVec.ule, h4]
          rw [heq] at h
          simpa only [hb4, true_implies, Bool.true_eq_false, false_implies, and_true] using h
        · have hb4 : r.ule 0xdfff#32 = false := by simp [BitVec.ule, h4]
          simp only [hb4, Bool.false_eq_true, false_implies, true_implies, true_and]
          by_cases h5 : r.toNat ≤ 0xffff
          · have hsc : isUnicodeScalar r.toNat = true := by
              simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            have heq : utf8ScalarLenNat r.toNat = some 3 := by
              simp [utf8ScalarLenNat, hsc, h1, h2, h5]
            have hb5 : r.ule 0xffff#32 = true := by simp [BitVec.ule, h5]
            rw [heq] at h
            simpa only [hb5, true_implies, Bool.true_eq_false, false_implies, and_true] using h
          · have hb5 : r.ule 0xffff#32 = false := by simp [BitVec.ule, h5]
            simp only [hb5, Bool.false_eq_true, false_implies, true_implies, true_and]
            by_cases h6 : r.toNat ≤ 0x10ffff
            · have hsc : isUnicodeScalar r.toNat = true := by
                simp only [isUnicodeScalar, Bool.and_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              have heq : utf8ScalarLenNat r.toNat = some 4 := by
                simp [utf8ScalarLenNat, hsc, h1, h2, h5]
              have hb6 : r.ule 0x10ffff#32 = true := by simp [BitVec.ule, h6]
              rw [heq] at h
              simpa only [hb6, true_implies, Bool.true_eq_false, false_implies, and_true] using h
            · have hsc : isUnicodeScalar r.toNat = false := by
                simp only [isUnicodeScalar, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                  Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]; omega
              have heq : utf8ScalarLenNat r.toNat = none := by simp [utf8ScalarLenNat, hsc]
              have hb6 : r.ule 0x10ffff#32 = false := by simp [BitVec.ule, h6]
              rw [heq] at h
              simpa only [hb6, Bool.false_eq_true, false_implies, true_implies, true_and] using h

public theorem utf8SzBody_wp {r : BitVec 32} {m : _root_.Mem 64}
    {Q : Post Utf8SizeRetTy} {A : AbortPost} (h : utf8SzSpec (r, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8SzBody (V := Val) utf8ScalarLenSpec r) m := by
  unfold utf8SzBody
  dsimp only [utf8SzSpec] at h
  refine u_wp_let (wp_call1 utf8ScalarLenSpec r m
    (fun v m' => m' = m ∧ v = match utf8ScalarLenNat r.toNat with
      | none => 0#64 | some n => BitVec.ofNat 64 n)
    ⟨rfl, rfl⟩ fun n m' ⟨hmEq, hnEq⟩ => ?_)
  rcases hmEq.symm with rfl
  rcases hnEq with rfl
  refine u_wp_if (u_wp_cmpSize .eq _ 0#64 m ?_)
  cases hs : utf8ScalarLenNat r.toNat with
  | none =>
      rw [hs] at h
      exact ⟨fun _ => h, fun hf => by cases hf⟩
  | some n =>
      rw [hs] at h
      dsimp only [utf8ScalarLenNat] at hs
      split at hs
      · have hEqN : (if r.toNat ≤ 0x7f then 1 else if r.toNat ≤ 0x7ff then 2
            else if r.toNat ≤ 0xffff then 3 else 4) = n := Option.some.inj hs
        have hnRange : 1 ≤ n ∧ n ≤ 4 := by
          by_cases h1 : r.toNat ≤ 0x7f
          · simp only [h1, ↓reduceIte] at hEqN; omega
          · by_cases h2 : r.toNat ≤ 0x7ff
            · simp only [h1, h2, ↓reduceIte] at hEqN; omega
            · by_cases h3 : r.toNat ≤ 0xffff <;>
                (simp only [h1, h2, h3, ↓reduceIte] at hEqN; omega)
        have hnz : (BitVec.ofNat 64 n == 0#64) = false := by
          rw [beq_false_of_ne]
          intro h0; have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (0#64 : BitVec 64).toNat = 0 by decide] at this; omega
        exact ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hnz] at ht; cases ht), fun _ => h⟩
      · cases hs

public theorem wp_u8_in_range {retTy : HareTy} {ρ : _} (lo b hi : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (decide (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat)) m) :
    Expr.Wp ρ Q Qret A
      (Expr.and_ (Builders.cmp .le (.const (t := .u8) lo) (.var (V := Val) b))
        (Builders.cmp .le (.var (V := Val) b) (.const (t := .u8) hi))) m := by
  dsimp only [Expr.Wp, Expr.and_, BinOp.wp, HareCmp.evalBits]
  by_cases hlo : lo.toNat ≤ b.toNat
  · have h1 : lo.ule b = true := by simp [BitVec.ule, hlo]
    by_cases hhi : b.toNat ≤ hi.toNat
    · have h2 : b.ule hi = true := by simp [BitVec.ule, hhi]
      exact ⟨fun _ => by simpa [h2, hlo, hhi] using h, fun hf => by rw [h1] at hf; cases hf⟩
    · have h2 : b.ule hi = false := by simp [BitVec.ule, hhi]
      exact ⟨fun _ => by simpa [h2, hlo, hhi] using h, fun hf => by rw [h1] at hf; cases hf⟩
  · have h1 : lo.ule b = false := by simp [BitVec.ule, hlo]
    exact ⟨(fun ht => by rw [h1] at ht; cases ht), fun _ => by simpa [hlo] using h⟩

private theorem wp_castRuneToU32 {retTy : HareTy} {ρ : _} (r : BitVec 32) (m : _root_.Mem 64)
    {Q : Post .u32} {Qret : Post retTy} {A : AbortPost} (h : Q r m) :
    Expr.Wp ρ Q Qret A (.cast .runeToU32 (.var (V := Val) r)) m := h

public theorem utf8RuneSzBody_wp {b : BitVec 8} {m : _root_.Mem 64}
    {Q : Post Utf8SizeRetTy} {A : AbortPost} (h : utf8RuneSzSpec (b, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8RuneSzBody (V := Val) b) m := by
  unfold utf8RuneSzBody
  dsimp only [utf8RuneSzSpec, utf8RuneSzNat] at h
  have hbToNat : (UInt8.ofBitVec b).toNat = b.toNat := rfl
  rw [hbToNat] at h
  refine u_wp_if (wp_cmpU8 .lt b 0x80#8 m ?_)
  by_cases h1 : b.toNat < 0x80
  · have hb1 : b.ult 0x80#8 = true := by simp [BitVec.ult, h1]
    simp only [h1, ↓reduceIte] at h
    exact ⟨fun _ => h, fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hb1] at hf; cases hf⟩
  · have hb1 : b.ult 0x80#8 = false := by simp [BitVec.ult, h1]
    simp only [h1, ↓reduceIte] at h
    refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hb1] at ht; cases ht),
      fun _ => ?_⟩
    refine u_wp_if (wp_u8_in_range 0xC2#8 b 0xDF#8 m ?_)
    by_cases h2 : 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF
    · have hc2 : (decide (0xC2 ≤ b.toNat) && decide (b.toNat ≤ 0xDF)) = true := by
        simp [h2.1, h2.2]
      simp only [hc2, ↓reduceIte] at h
      simp only [h2.1, h2.2, and_self, decide_true,
        show (0xC2#8 : BitVec 8).toNat = 0xC2 by decide,
        show (0xDF#8 : BitVec 8).toNat = 0xDF by decide]
      exact ⟨fun _ => h, fun hf => by cases hf⟩
    · have hc2 : (decide (0xC2 ≤ b.toNat) && decide (b.toNat ≤ 0xDF)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [show (0xC2#8 : BitVec 8).toNat = 0xC2 by decide,
        show (0xDF#8 : BitVec 8).toNat = 0xDF by decide,
        decide_eq_false (show ¬(0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF) from h2)]
      refine ⟨(fun ht => by cases ht), fun _ => ?_⟩
      refine u_wp_if (wp_u8_in_range 0xE0#8 b 0xEF#8 m ?_)
      by_cases h3 : 0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF
      · have hc3 : (decide (0xE0 ≤ b.toNat) && decide (b.toNat ≤ 0xEF)) = true := by
          simp [h3.1, h3.2]
        simp only [hc3, ↓reduceIte] at h
        simp only [h3.1, h3.2, and_self, decide_true,
          show (0xE0#8 : BitVec 8).toNat = 0xE0 by decide,
          show (0xEF#8 : BitVec 8).toNat = 0xEF by decide]
        exact ⟨fun _ => h, fun hf => by cases hf⟩
      · have hc3 : (decide (0xE0 ≤ b.toNat) && decide (b.toNat ≤ 0xEF)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h
        simp only [show (0xE0#8 : BitVec 8).toNat = 0xE0 by decide,
          show (0xEF#8 : BitVec 8).toNat = 0xEF by decide,
          decide_eq_false (show ¬(0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF) from h3)]
        refine ⟨(fun ht => by cases ht), fun _ => ?_⟩
        refine u_wp_if (wp_u8_in_range 0xF0#8 b 0xF4#8 m ?_)
        by_cases h4 : 0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4
        · have hc4 : (decide (0xF0 ≤ b.toNat) && decide (b.toNat ≤ 0xF4)) = true := by
            simp [h4.1, h4.2]
          simp only [hc4, ↓reduceIte] at h
          simp only [h4.1, h4.2, and_self, decide_true,
            show (0xF0#8 : BitVec 8).toNat = 0xF0 by decide,
            show (0xF4#8 : BitVec 8).toNat = 0xF4 by decide]
          exact ⟨fun _ => h, fun hf => by cases hf⟩
        · have hc4 : (decide (0xF0 ≤ b.toNat) && decide (b.toNat ≤ 0xF4)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h
          simp only [show (0xF0#8 : BitVec 8).toNat = 0xF0 by decide,
            show (0xF4#8 : BitVec 8).toNat = 0xF4 by decide,
            decide_eq_false (show ¬(0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4) from h4)]
          exact ⟨(fun ht => by cases ht), fun _ => h⟩

private theorem wp_utf8HiByte {retTy : HareTy} {ρ : _} (pfx : BitVec 8) (u sh mask : BitVec 32)
    (hsh : sh.toNat < 32) (m : _root_.Mem 64) {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (pfx ||| evalIntCast .u32 .u8 ((evalShrExact .u32 u sh.toNat) &&& mask)) m) :
    Expr.Wp ρ Q Qret A (Builders.bitOr (u8 pfx) (.cast (.intCast .u32 .u8)
      (Builders.bitAnd (.var (V := Val) u >>ₕ u32 sh) (u32 mask)))) m := by
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp]
  simp only [IntTy.isSigned, Bool.false_eq_true, ↓reduceIte]
  intro v hv
  rw [hv hsh]
  exact h

private theorem wp_utf8LoByte {retTy : HareTy} {ρ : _} (u : BitVec 32) (m : _root_.Mem 64)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (0x80#8 ||| evalIntCast .u32 .u8 (u &&& 0x3F#32)) m) :
    Expr.Wp ρ Q Qret A (Builders.bitOr (u8 0x80#8)
      (.cast (.intCast .u32 .u8) (Builders.bitAnd (.var (V := Val) u) (u32 0x3F#32)))) m := h

private theorem ui8_encode_byte_or {pfx lim : Nat} (u : BitVec 32) {k m : Nat}
    (hpfx : (pfx = 0x80 ∧ lim = 64) ∨ (pfx = 0xC0 ∧ lim = 32) ∨
      (pfx = 0xE0 ∧ lim = 16) ∨ (pfx = 0xF0 ∧ lim = 8))
    (hm : m ≤ 6) (hle : 2 ^ m ≤ lim) :
    (BitVec.ofNat 8 pfx ||| evalIntCast .u32 .u8
      ((evalShrExact .u32 u k) &&& BitVec.ofNat 32 (2 ^ m - 1))) =
      BitVec.ofNat 8 (pfx + (u.toNat / 2 ^ k) % 2 ^ m) := by
  rw [bv32_shr_mask_u8 u hm]
  have hmpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hlt : (u.toNat / 2 ^ k) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hmpos
  rcases hpfx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact bv8_or80_toNat (by omega)
  · exact bv8_orC0_toNat (by omega)
  · exact bv8_orE0_toNat (by omega)
  · exact bv8_orF0_toNat (by omega)

private theorem ui8_encode_lo_or (u : BitVec 32) :
    (0x80#8 ||| evalIntCast .u32 .u8 (u &&& 0x3F#32)) = BitVec.ofNat 8 (0x80 + u.toNat % 64) := by
  have h := ui8_encode_byte_or (pfx := 0x80) (lim := 64) u (k := 0) (m := 6)
    (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  simpa [evalShrExact] using h

private theorem ui8_ofBitVec_ofNat {n : Nat} :
    UInt8.ofBitVec (BitVec.ofNat 8 n) = UInt8.ofNat n := by
  apply ui8_eq_of_toNat_eq
  simp only [UInt8.toNat_ofBitVec, BitVec.toNat_ofNat, UInt8.toNat_ofNat']

private theorem wp_sliceStoreByte_cast_append {retTy : HareTy} {ρ : _} {s : SliceVal}
    {pre suf : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (idxBV : BitVec 64) (u : BitVec 32)
    (hIdx : idxBV.toNat = pre.length) (hSuf : 0 < suf.length)
    (hm : (sliceBytes s (pre ++ suf) ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceBytes s ((pre ++ [UInt8.ofBitVec (evalIntCast .u32 .u8 u)]) ++
      suf.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A (Expr.sliceStore (t := .u8) (.var (V := Val) s) (.var idxBV)
      (.cast (.intCast .u32 .u8) (.var (V := Val) u))) m := by
  have hi : idxBV.toNat < (pre ++ suf).length := by rw [hIdx, List.length_append]; omega
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : idxBV.toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hok, hm'⟩ := store_sliceBytes (evalIntCast .u32 .u8 u) hi hm
  dsimp only [Expr.Wp, CastOp.wp]
  simp only [hsLen, ↓reduceIte]
  refine ⟨p, hp, hok, h _ ?_⟩
  have hSet : (pre ++ suf).set idxBV.toNat (UInt8.ofBitVec (evalIntCast .u32 .u8 u)) =
      (pre ++ [UInt8.ofBitVec (evalIntCast .u32 .u8 u)]) ++ suf.drop 1 := by
    rcases suf with _ | ⟨x, xs⟩
    · simp at hSuf
    · simp [hIdx]
  rwa [hSet] at hm'

private theorem wp_sliceStoreByte_off_append {retTy : HareTy} {ρ : _} {s : SliceVal}
    {pre suf : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (v : BitVec 8)
    (hIdx : (base + off).toNat = pre.length) (hSuf : 0 < suf.length)
    (hm : (sliceBytes s (pre ++ suf) ⋆ R) m)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (h : ∀ m', (sliceBytes s ((pre ++ [UInt8.ofBitVec v]) ++ suf.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A (Expr.sliceStore (t := .u8) (.var (V := Val) s)
      (.var (V := Val) base +ₕ size off) (.var v)) m := by
  have hi : (base + off).toNat < (pre ++ suf).length := by rw [hIdx, List.length_append]; omega
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : (base + off).toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hok, hm'⟩ := store_sliceBytes v hi hm
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [hsLen, ↓reduceIte]
  refine ⟨p, hp, hok, h _ ?_⟩
  have hSet : (pre ++ suf).set (base + off).toNat (UInt8.ofBitVec v) =
      (pre ++ [UInt8.ofBitVec v]) ++ suf.drop 1 := by
    rcases suf with _ | ⟨x, xs⟩
    · simp at hSuf
    · simp [hIdx]
  rwa [hSet] at hm'

public theorem wp_sliceLen_ltSize {retTy : HareTy} (elem : HareTy) {ρ : _} (s : SliceVal)
    (b : BitVec 64) (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (s.len.ult b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp .lt (Expr.sliceLen (.var (V := Val) (t := .slice elem) s))
        (.var (V := Val) (t := .size) b)) m := h

public theorem wp_utf8WriteRuneBody_aux {dst : SliceVal} {pos : BitVec 64} {r : BitVec 32}
    {m : _root_.Mem 64} {Q : Post .size} {A : AbortPost}
    (h : utf8WriteRuneSpec (dst, (pos, (r, ()))) m Q A) :
    Expr.Wp [] Q Q A (utf8WriteRuneBody (V := Val) dst pos r) m := by
  rcases h with ⟨dbs, R, hm, hScal, hFit, hPost⟩
  have hProps := sliceBytes_props_of_sep hm
  have hdbsLt : dbs.length < 2 ^ 64 := hProps.2.2
  have hMax := cp_lt_110000_of_isUnicodeScalar hScal
  have hPreLen : (dbs.take pos.toNat).length = pos.toNat := by
    rw [List.length_take, Nat.min_eq_left]; omega
  have hmSplit : (sliceBytes dst (dbs.take pos.toNat ++ dbs.drop pos.toNat) ⋆ R) m := by
    rwa [List.take_append_drop]
  unfold utf8WriteRuneBody Expr.seq
  refine u_wp_let (wp_castRuneToU32 r m ?_)
  by_cases h1 : r.toNat ≤ 0x7f
  · have hb1 : r.ule 0x7f#32 = true := by simp [BitVec.ule, h1]
    refine u_wp_if (wp_cmpU32 .le r 0x7f#32 m
      ⟨fun _ => ?_, fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hb1] at hf; cases hf⟩)
    have hEnc : utf8EncodeScalar r.toNat = [UInt8.ofNat r.toNat] := by simp [utf8EncodeScalar, h1]
    have hSuf : 0 < (dbs.drop pos.toNat).length := by
      rw [List.length_drop]; rw [hEnc] at hFit; simp at hFit; omega
    refine u_wp_let (wp_sliceStoreByte_cast_append pos r hPreLen.symm hSuf hmSplit fun m' hm' => ?_)
    exact u_wp_const (t := .size) 1#64 m' (by
      have hByte : UInt8.ofBitVec (evalIntCast .u32 .u8 r) = UInt8.ofNat r.toNat := by
        apply ui8_eq_of_toNat_eq
        simp only [evalIntCast, IntTy.isSigned, Bool.false_eq_true, ↓reduceIte,
          UInt8.toNat_ofBitVec, BitVec.toNat_setWidth,
          UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : r.toNat < 256)]
      rw [hByte, List.drop_drop] at hm'
      have hm'' : (sliceBytes dst (dbs.take pos.toNat ++ utf8EncodeScalar r.toNat ++
          dbs.drop (pos.toNat + (utf8EncodeScalar r.toNat).length)) ⋆ R) m' := by
        simpa [hEnc, List.append_assoc] using hm'
      simpa [hEnc] using hPost m' hm'')
  · have hb1 : r.ule 0x7f#32 = false := by simp [BitVec.ule, h1]
    refine u_wp_if (wp_cmpU32 .le r 0x7f#32 m
      ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hb1] at ht; cases ht), fun _ => ?_⟩)
    by_cases h2 : r.toNat ≤ 0x7ff
    · have hb2 : r.ule 0x7ff#32 = true := by simp [BitVec.ule, h2]
      refine u_wp_if (wp_cmpU32 .le r 0x7ff#32 m
        ⟨fun _ => ?_, fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hb2] at hf; cases hf⟩)
      have hEnc : utf8EncodeScalar r.toNat =
          [UInt8.ofNat (0xC0 + r.toNat / 64), UInt8.ofNat (0x80 + r.toNat % 64)] := by
        simp [utf8EncodeScalar, h1, h2]
      rw [hEnc, List.length_cons, List.length_cons, List.length_nil] at hFit
      refine u_wp_let (wp_utf8HiByte 0xC0#8 r 6#32 0x1F#32 (by decide) m ?_)
      refine u_wp_let (wp_utf8LoByte r m ?_)
      have hb0E := ui8_encode_byte_or (pfx := 0xC0) (lim := 32) r (k := 6) (m := 5)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide) (by decide)
      have hb1E := ui8_encode_lo_or r
      simp only [show (2 ^ 5 - 1 : Nat) = 0x1F by decide, show (2 ^ 6 : Nat) = 64 by decide,
        show (2 ^ 5 : Nat) = 32 by decide] at hb0E
      rw [Nat.mod_eq_of_lt (by omega : r.toNat / 64 < 32)] at hb0E
      simp only [show (6#32 : BitVec 32).toNat = 6 by decide]
      rw [hb0E, hb1E]
      have hS0 : 0 < (dbs.drop pos.toNat).length := by rw [List.length_drop]; omega
      refine u_wp_let (wp_sliceStoreByte_append pos _ hPreLen.symm hS0 hmSplit fun m1 hm1 => ?_)
      have hL1 : (pos + 1#64).toNat = (dbs.take pos.toNat ++
          [UInt8.ofBitVec (BitVec.ofNat 8 (0xC0 + r.toNat / 64))]).length := by
        rw [List.length_append, hPreLen, List.length_singleton, bv64_add_const_toNat pos (by omega)]
      have hS1 : 0 < ((dbs.drop pos.toNat).drop 1).length := by
        rw [List.length_drop, List.length_drop]; omega
      refine u_wp_let (wp_sliceStoreByte_off_append pos 1#64 _ hL1 hS1 hm1 fun m2 hm2 => ?_)
      exact u_wp_const (t := .size) 2#64 m2 (by
        simp only [ui8_ofBitVec_ofNat, List.drop_drop] at hm2
        have hm'' : (sliceBytes dst (dbs.take pos.toNat ++ utf8EncodeScalar r.toNat ++
            dbs.drop (pos.toNat + (utf8EncodeScalar r.toNat).length)) ⋆ R) m2 := by
          simpa [hEnc, List.append_assoc] using hm2
        simpa [hEnc] using hPost m2 hm'')
    · have hb2 : r.ule 0x7ff#32 = false := by simp [BitVec.ule, h2]
      refine u_wp_if (wp_cmpU32 .le r 0x7ff#32 m
        ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hb2] at ht; cases ht), fun _ => ?_⟩)
      by_cases h3 : r.toNat ≤ 0xffff
      · have hb3 : r.ule 0xffff#32 = true := by simp [BitVec.ule, h3]
        refine u_wp_if (wp_cmpU32 .le r 0xffff#32 m
          ⟨fun _ => ?_, fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hb3] at hf; cases hf⟩)
        have hEnc : utf8EncodeScalar r.toNat =
            [UInt8.ofNat (0xE0 + r.toNat / 4096),
              UInt8.ofNat (0x80 + (r.toNat / 64) % 64), UInt8.ofNat (0x80 + r.toNat % 64)] := by
          simp [utf8EncodeScalar, h1, h2, h3]
        rw [hEnc, List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hFit
        refine u_wp_let (wp_utf8HiByte 0xE0#8 r 12#32 0x0F#32 (by decide) m ?_)
        refine u_wp_let (wp_utf8HiByte 0x80#8 r 6#32 0x3F#32 (by decide) m ?_)
        refine u_wp_let (wp_utf8LoByte r m ?_)
        have hb0E := ui8_encode_byte_or (pfx := 0xE0) (lim := 16) r (k := 12) (m := 4)
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide) (by decide)
        have hb1E := ui8_encode_byte_or (pfx := 0x80) (lim := 64) r (k := 6) (m := 6)
          (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
        have hb2E := ui8_encode_lo_or r
        simp only [show (2 ^ 4 - 1 : Nat) = 0x0F by decide, show (2 ^ 6 - 1 : Nat) = 0x3F by decide,
          show (2 ^ 12 : Nat) = 4096 by decide, show (2 ^ 6 : Nat) = 64 by decide,
          show (2 ^ 4 : Nat) = 16 by decide] at hb0E hb1E
        rw [Nat.mod_eq_of_lt (by omega : r.toNat / 4096 < 16)] at hb0E
        simp only [show (12#32 : BitVec 32).toNat = 12 by decide,
          show (6#32 : BitVec 32).toNat = 6 by decide]
        rw [hb0E, hb1E, hb2E]
        have hS0 : 0 < (dbs.drop pos.toNat).length := by rw [List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_append pos _ hPreLen.symm hS0 hmSplit fun m1 hm1 => ?_)
        have hL1 : (pos + 1#64).toNat = (dbs.take pos.toNat ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0xE0 + r.toNat / 4096))]).length := by
          rw [List.length_append, hPreLen, List.length_singleton,
            bv64_add_const_toNat pos (by omega)]
        have hS1 : 0 < ((dbs.drop pos.toNat).drop 1).length := by
          rw [List.length_drop, List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_off_append pos 1#64 _ hL1 hS1 hm1 fun m2 hm2 => ?_)
        have hL2 : (pos + 2#64).toNat = ((dbs.take pos.toNat ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0xE0 + r.toNat / 4096))]) ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0x80 + (r.toNat / 64) % 64))]).length := by
          rw [List.length_append, List.length_append, hPreLen, List.length_singleton,
            List.length_singleton, bv64_add_const_toNat pos (by omega)]
        have hS2 : 0 < (((dbs.drop pos.toNat).drop 1).drop 1).length := by
          rw [List.length_drop, List.length_drop, List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_off_append pos 2#64 _ hL2 hS2 hm2 fun m3 hm3 => ?_)
        exact u_wp_const (t := .size) 3#64 m3 (by
          simp only [ui8_ofBitVec_ofNat, List.drop_drop] at hm3
          have hm'' : (sliceBytes dst (dbs.take pos.toNat ++ utf8EncodeScalar r.toNat ++
              dbs.drop (pos.toNat + (utf8EncodeScalar r.toNat).length)) ⋆ R) m3 := by
            simpa [hEnc, List.append_assoc] using hm3
          simpa [hEnc] using hPost m3 hm'')
      · have hb3 : r.ule 0xffff#32 = false := by simp [BitVec.ule, h3]
        refine u_wp_if (wp_cmpU32 .le r 0xffff#32 m
          ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hb3] at ht; cases ht), fun _ => ?_⟩)
        have hEnc : utf8EncodeScalar r.toNat =
            [UInt8.ofNat (0xF0 + r.toNat / 262144), UInt8.ofNat (0x80 + (r.toNat / 4096) % 64),
              UInt8.ofNat (0x80 + (r.toNat / 64) % 64), UInt8.ofNat (0x80 + r.toNat % 64)] := by
          simp [utf8EncodeScalar, h1, h2, h3]
        rw [hEnc, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
          List.length_nil] at hFit
        refine u_wp_let (wp_utf8HiByte 0xF0#8 r 18#32 0x07#32 (by decide) m ?_)
        refine u_wp_let (wp_utf8HiByte 0x80#8 r 12#32 0x3F#32 (by decide) m ?_)
        refine u_wp_let (wp_utf8HiByte 0x80#8 r 6#32 0x3F#32 (by decide) m ?_)
        refine u_wp_let (wp_utf8LoByte r m ?_)
        have hb0E := ui8_encode_byte_or (pfx := 0xF0) (lim := 8) r (k := 18) (m := 3)
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by decide) (by decide)
        have hb1E := ui8_encode_byte_or (pfx := 0x80) (lim := 64) r (k := 12) (m := 6)
          (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
        have hb2E := ui8_encode_byte_or (pfx := 0x80) (lim := 64) r (k := 6) (m := 6)
          (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
        have hb3E := ui8_encode_lo_or r
        simp only [show (2 ^ 3 - 1 : Nat) = 0x07 by decide, show (2 ^ 6 - 1 : Nat) = 0x3F by decide,
          show (2 ^ 18 : Nat) = 262144 by decide, show (2 ^ 12 : Nat) = 4096 by decide,
          show (2 ^ 6 : Nat) = 64 by decide, show (2 ^ 3 : Nat) = 8 by decide] at hb0E hb1E hb2E
        rw [Nat.mod_eq_of_lt (by omega : r.toNat / 262144 < 8)] at hb0E
        simp only [show (18#32 : BitVec 32).toNat = 18 by decide,
          show (12#32 : BitVec 32).toNat = 12 by decide,
          show (6#32 : BitVec 32).toNat = 6 by decide]
        rw [hb0E, hb1E, hb2E, hb3E]
        have hS0 : 0 < (dbs.drop pos.toNat).length := by rw [List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_append pos _ hPreLen.symm hS0 hmSplit fun m1 hm1 => ?_)
        have hL1 : (pos + 1#64).toNat = (dbs.take pos.toNat ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0xF0 + r.toNat / 262144))]).length := by
          rw [List.length_append, hPreLen, List.length_singleton,
            bv64_add_const_toNat pos (by omega)]
        have hS1 : 0 < ((dbs.drop pos.toNat).drop 1).length := by
          rw [List.length_drop, List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_off_append pos 1#64 _ hL1 hS1 hm1 fun m2 hm2 => ?_)
        have hL2 : (pos + 2#64).toNat = ((dbs.take pos.toNat ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0xF0 + r.toNat / 262144))]) ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0x80 + (r.toNat / 4096) % 64))]).length := by
          rw [List.length_append, List.length_append, hPreLen, List.length_singleton,
            List.length_singleton, bv64_add_const_toNat pos (by omega)]
        have hS2 : 0 < (((dbs.drop pos.toNat).drop 1).drop 1).length := by
          rw [List.length_drop, List.length_drop, List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_off_append pos 2#64 _ hL2 hS2 hm2 fun m3 hm3 => ?_)
        have hL3 : (pos + 3#64).toNat = (((dbs.take pos.toNat ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0xF0 + r.toNat / 262144))]) ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0x80 + (r.toNat / 4096) % 64))]) ++
            [UInt8.ofBitVec (BitVec.ofNat 8 (0x80 + (r.toNat / 64) % 64))]).length := by
          rw [List.length_append, List.length_append, List.length_append, hPreLen,
            List.length_singleton, List.length_singleton, List.length_singleton,
            bv64_add_const_toNat pos (by omega)]
        have hS3 : 0 < ((((dbs.drop pos.toNat).drop 1).drop 1).drop 1).length := by
          rw [List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
        refine u_wp_let (wp_sliceStoreByte_off_append pos 3#64 _ hL3 hS3 hm3 fun m4 hm4 => ?_)
        exact u_wp_const (t := .size) 4#64 m4 (by
          simp only [ui8_ofBitVec_ofNat, List.drop_drop] at hm4
          have hm'' : (sliceBytes dst (dbs.take pos.toNat ++ utf8EncodeScalar r.toNat ++
              dbs.drop (pos.toNat + (utf8EncodeScalar r.toNat).length)) ⋆ R) m4 := by
            simpa [hEnc, List.append_assoc] using hm4
          simpa [hEnc] using hPost m4 hm'')

public theorem utf8EncoderuneBody_wp {dst : SliceVal} {r : BitVec 32} {m : _root_.Mem 64}
    {Q : Post HexDecodeRetTy} {A : AbortPost} (h : utf8EncoderuneSpec (dst, (r, ())) m Q A) :
    Expr.Wp [] Q Q A
      (utf8EncoderuneBody (V := Val) utf8ScalarLenSpec utf8WriteRuneSpec dst r) m := by
  rcases h with ⟨dbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hdLen : dst.len.toNat = dbs.length := hProps.2.1
  unfold utf8EncoderuneBody
  dsimp only [utf8EncodeRunePureSpec] at hQ
  refine u_wp_let (wp_call1 utf8ScalarLenSpec r m
    (fun v m' => m' = m ∧ v = match utf8ScalarLenNat r.toNat with
      | none => 0#64 | some n => BitVec.ofNat 64 n)
    ⟨rfl, rfl⟩ fun n m' ⟨hmEq, hnEq⟩ => ?_)
  rcases hmEq.symm with rfl
  rcases hnEq with rfl
  cases hScal : isUnicodeScalar r.toNat with
  | false =>
      have hNone : utf8ScalarLenNat r.toNat = none := (utf8ScalarLenNat_eq_none_iff _).mpr hScal
      simp only [hScal, Bool.false_eq_true, ↓reduceIte] at hQ
      refine u_wp_if (u_wp_cmpSize .eq _ 0#64 m ?_)
      simp only [hNone]
      exact ⟨fun _ => hQ, fun hf => by cases hf⟩
  | true =>
      have hSome := utf8ScalarLenNat_of_valid hScal
      have hLenPos : 1 ≤ (utf8EncodeScalar r.toNat).length ∧
          (utf8EncodeScalar r.toNat).length ≤ 4 := by
        simp only [utf8EncodeScalar]
        split
        · simp
        · split
          · simp
          · split <;> simp
      have hNz : (BitVec.ofNat 64 (utf8EncodeScalar r.toNat).length == 0#64) = false := by
        rw [beq_false_of_ne]
        intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0#64 : BitVec 64).toNat = 0 by decide] at this; omega
      refine u_wp_if (u_wp_cmpSize .eq _ 0#64 m ?_)
      rw [hSome]
      constructor
      · intro ht; dsimp [HareCmp.evalBits] at ht; rw [hNz] at ht; cases ht
      · intro _
        refine u_wp_if (wp_sliceLen_ltSize .u8 dst _ m ?_)
        have hNnat : (BitVec.ofNat 64 (utf8EncodeScalar r.toNat).length).toNat =
            (utf8EncodeScalar r.toNat).length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hShort : dbs.length < (utf8EncodeScalar r.toNat).length
        · have hUlt : dst.len.ult (BitVec.ofNat 64 (utf8EncodeScalar r.toNat).length) = true := by
            simp [BitVec.ult, hdLen, hNnat, hShort]
          simp only [hScal, ↓reduceIte, hShort] at hQ
          exact ⟨fun _ => hQ,
            (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hUlt] at hf; cases hf)⟩
        · have hUlt : dst.len.ult (BitVec.ofNat 64 (utf8EncodeScalar r.toNat).length) = false := by
            simp [BitVec.ult, hdLen, hNnat, hShort]
          simp only [hScal, ↓reduceIte, hShort] at hQ
          refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hUlt] at ht; cases ht),
            fun _ => ?_⟩
          refine u_wp_let (wp_call3_const2 utf8WriteRuneSpec dst 0#64 r m
            (fun w m' =>
              (sliceBytes dst (utf8EncodeScalar r.toNat ++
                dbs.drop (utf8EncodeScalar r.toNat).length) ⋆ R) m' ∧
              w = BitVec.ofNat 64 (utf8EncodeScalar r.toNat).length)
            ⟨dbs, R, hm, hScal, by
                rw [show (0#64 : BitVec 64).toNat = 0 by decide, Nat.zero_add]
                exact Nat.le_of_not_lt hShort,
              fun m' hm' => ⟨by simpa using hm', rfl⟩⟩
            fun w m' ⟨hm', hw⟩ => ?_)
          rw [hw]
          exact hQ m' hm'

public theorem wp_call2_const2 {retTy a b r : HareTy} {ρ : _} (f : FnSpec [a, b] r)
    (x : Val a) (y : Val b) (m : _root_.Mem 64) {Q : Post r} {Qret : Post retTy}
    {A : AbortPost} (P : Post r)
    (hf : f (x, (y, ())) m P (fun _ _ => False)) (hQ : ∀ v m', P v m' → Q v m')
    (hr : r ≠ .never := by decide) :
    Expr.Wp ρ Q Qret A (Builders.call2 f (.var x) (.const y)) m := by
  dsimp only [Builders.call2, Expr.Wp, ExprList.Wp]
  cases r with
  | never => exact absurd rfl hr
  | _ => exact ⟨P, (fun _ _ => False), hf, hQ, fun _ _ hF => False.elim hF⟩

public theorem wp_sliceIndexByte_off {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (hi : (base + off).toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q (bs[(base + off).toNat]'hi).toBitVec m) :
    Expr.Wp ρ Q Qret A
      (Expr.sliceIndex (t := .u8) (.var (V := Val) s) (.var (V := Val) base +ₕ size off)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : (base + off).toNat < s.len.toNat := by rw [hProps.2.1]; exact hi
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [hsLen, ↓reduceIte]
  exact ⟨p, (bs[(base + off).toNat]'hi).toBitVec, hp, hld, h⟩

public theorem wp_and_pure {retTy : HareTy} {ρ : _}
    {ca cb : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {a b : Bool}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (ha : ∀ (Q' : Post .bool), Q' a m → Expr.Wp ρ Q' Qret A ca m)
    (hb : ∀ (Q' : Post .bool), Q' b m → Expr.Wp ρ Q' Qret A cb m)
    (h : Q (a && b) m) :
    Expr.Wp ρ Q Qret A (Expr.and_ ca cb) m := by
  unfold Expr.and_
  dsimp only [Expr.Wp]
  refine ha _ ?_
  cases a with
  | true => exact ⟨fun _ => hb _ (by simpa using h), fun hf => by cases hf⟩
  | false => exact ⟨(fun ht => by cases ht), fun _ => h⟩

private theorem wp_lnot_pure {retTy : HareTy} {ρ : _}
    {c : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {b : Bool}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (hc : ∀ (Q' : Post .bool), Q' b m → Expr.Wp ρ Q' Qret A c m)
    (h : Q (!b) m) :
    Expr.Wp ρ Q Qret A (Builders.lnot c) m :=
  hc (fun x m' => Q (!x) m') h

public theorem list_getElem_eq {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem valTuple_get2_1 (a b : BitVec 64) :
    ValTuple.get (ts := [.size, .size]) (a, (b, ())) .here = a := rfl

public theorem valTuple_get2_2 (a b : BitVec 64) :
    ValTuple.get (ts := [.size, .size]) (a, (b, ())) (.there .here) = b := rfl

public theorem valTuple_get_cnt_1 (ok : Bool) (n : BitVec 64) :
    ValTuple.get (ts := [.bool, .size]) (ok, (n, ())) .here = ok := rfl

public theorem valTuple_get_raw (t : BitVec 8) (c : BitVec 32) (s : BitVec 64) :
    ValTuple.get (ts := [.u8, .rune, .size]) (t, (c, (s, ()))) .here = t ∧
    ValTuple.get (ts := [.u8, .rune, .size]) (t, (c, (s, ()))) (.there .here) = c ∧
    ValTuple.get (ts := [.u8, .rune, .size]) (t, (c, (s, ()))) (.there (.there .here)) = s :=
  ⟨rfl, rfl, rfl⟩

private theorem wp_cmpU8_iff {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 8)
    (m : _root_.Mem 64) (Qret : Post retTy) (A : AbortPost) :
    ∀ Q', Expr.Wp ρ Q' Qret A (Builders.cmp op (.var (V := Val) a) (.const (t := .u8) b)) m ↔
      Q' (HareCmp.evalBits false op a b) m := fun _ => Iff.rfl

private theorem wp_cmpU8_constL_iff {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 8)
    (m : _root_.Mem 64) (Qret : Post retTy) (A : AbortPost) :
    ∀ Q', Expr.Wp ρ Q' Qret A (Builders.cmp op (.const (t := .u8) a) (.var (V := Val) b)) m ↔
      Q' (HareCmp.evalBits false op a b) m := fun _ => Iff.rfl

private theorem wp_and_iff {retTy : HareTy} {ρ : _}
    {e₁ e₂ : Expr Val Label FnSpec retTy .bool} {b₁ b₂ : Bool}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h₁ : ∀ Q', Expr.Wp ρ Q' Qret A e₁ m ↔ Q' b₁ m)
    (h₂ : ∀ Q', Expr.Wp ρ Q' Qret A e₂ m ↔ Q' b₂ m) :
    Expr.Wp ρ Q Qret A (e₁ &&ₕ e₂) m ↔ Q (b₁ && b₂) m := by
  unfold Expr.and_; dsimp only [Expr.Wp]; rw [h₁]; cases b₁ <;> simp [h₂]

private theorem wp_lnot_iff {retTy : HareTy} {ρ : _}
    {e : Expr Val Label FnSpec retTy .bool} {b : Bool}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (he : ∀ Q', Expr.Wp ρ Q' Qret A e m ↔ Q' b m) :
    Expr.Wp ρ Q Qret A (!ₕ e) m ↔ Q (!b) m :=
  he (fun x m' => Q (!x) m')

private theorem wp_isCont_iff {retTy : HareTy} {ρ : _} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (Qret : Post retTy) (A : AbortPost) :
    Expr.Wp ρ Q Qret A (utf8IsContExpr (.var (V := Val) b)) m ↔
      Q (isUtf8Cont (UInt8.ofBitVec b)) m := by
  dsimp only [utf8IsContExpr, Expr.Wp, BinOp.wp, HareCmp.evalBits]
  rw [bv8_and_C0_eq]

public theorem wp_utf8Cond3 {retTy : HareTy} {ρ : _} (b0 b1 b2 : BitVec 8) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (isUtf8Cont (UInt8.ofBitVec b1) && isUtf8Cont (UInt8.ofBitVec b2) &&
      !(HareCmp.evalBits false .eq b0 0xE0#8 && HareCmp.evalBits false .lt b1 0xA0#8) &&
      !(HareCmp.evalBits false .eq b0 0xED#8 && HareCmp.evalBits false .le 0xA0#8 b1)) m) :
    Expr.Wp ρ Q Qret A
      (utf8IsContExpr (.var (V := Val) b1) &&ₕ utf8IsContExpr (.var (V := Val) b2) &&ₕ
        !ₕ (.var (V := Val) b0 ==ₕ u8 0xE0#8 &&ₕ .var b1 <ₕ u8 0xA0#8) &&ₕ
        !ₕ (.var (V := Val) b0 ==ₕ u8 0xED#8 &&ₕ u8 0xA0#8 <=ₕ .var b1)) m := by
  refine (wp_and_iff (fun Q' => wp_isCont_iff b1 m Q' Qret A)
    (fun _ => wp_and_iff (fun Q' => wp_isCont_iff b2 m Q' Qret A)
      (fun _ => wp_and_iff
        (fun _ => wp_lnot_iff (fun _ => wp_and_iff
          (wp_cmpU8_iff .eq b0 0xE0#8 m Qret A) (wp_cmpU8_iff .lt b1 0xA0#8 m Qret A)))
        (fun _ => wp_lnot_iff (fun _ => wp_and_iff
          (wp_cmpU8_iff .eq b0 0xED#8 m Qret A)
          (wp_cmpU8_constL_iff .le 0xA0#8 b1 m Qret A)))))).mpr ?_
  simpa only [Bool.and_assoc] using h

public theorem wp_utf8Cond4 {retTy : HareTy} {ρ : _} (b0 b1 b2 b3 : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (isUtf8Cont (UInt8.ofBitVec b1) && isUtf8Cont (UInt8.ofBitVec b2) &&
      isUtf8Cont (UInt8.ofBitVec b3) &&
      !(HareCmp.evalBits false .eq b0 0xF0#8 && HareCmp.evalBits false .lt b1 0x90#8) &&
      !(HareCmp.evalBits false .eq b0 0xF4#8 && HareCmp.evalBits false .le 0x90#8 b1)) m) :
    Expr.Wp ρ Q Qret A
      (utf8IsContExpr (.var (V := Val) b1) &&ₕ utf8IsContExpr (.var (V := Val) b2) &&ₕ
        utf8IsContExpr (.var (V := Val) b3) &&ₕ
        !ₕ (.var (V := Val) b0 ==ₕ u8 0xF0#8 &&ₕ .var b1 <ₕ u8 0x90#8) &&ₕ
        !ₕ (.var (V := Val) b0 ==ₕ u8 0xF4#8 &&ₕ u8 0x90#8 <=ₕ .var b1)) m := by
  refine (wp_and_iff (fun Q' => wp_isCont_iff b1 m Q' Qret A)
    (fun _ => wp_and_iff (fun Q' => wp_isCont_iff b2 m Q' Qret A)
      (fun _ => wp_and_iff (fun Q' => wp_isCont_iff b3 m Q' Qret A)
        (fun _ => wp_and_iff
          (fun _ => wp_lnot_iff (fun _ => wp_and_iff
            (wp_cmpU8_iff .eq b0 0xF0#8 m Qret A) (wp_cmpU8_iff .lt b1 0x90#8 m Qret A)))
          (fun _ => wp_lnot_iff (fun _ => wp_and_iff
            (wp_cmpU8_iff .eq b0 0xF4#8 m Qret A)
            (wp_cmpU8_constL_iff .le 0x90#8 b1 m Qret A))))))).mpr ?_
  simpa only [Bool.and_assoc] using h

public theorem wp_sliceIndexRune_unfolded {s : SliceVal} {rs : List (BitVec 32)}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (i : BitVec 64) (hi : i.toNat < rs.length)
    (hm : (sliceRunes s rs ⋆ R) m) {K : Post .rune} {A : AbortPost}
    (h : K rs[i.toNat] m) :
    if i.toNat < s.len.toNat then
      ∃ p v, s.data = some p ∧
        loadHare m .rune (p.addr + BitVec.ofNat 64 (i.toNat * HareTy.rune.stride)) = some v ∧
        K v m
    else A .indexOob m :=
  wp_sliceIndexRune i hi hm (retTy := .size) (ρ := []) (Q := K) (Qret := fun _ _ => False)
    (A := A) h

private theorem wp_cmpU8_constL {retTy : HareTy} {ρ : _} (op : HareCmp) (a b : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (op.evalBits false a b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.const (t := .u8) a) (.var (V := Val) b)) m := h

private theorem wp_fst_ltSize {retTy t₂ : HareTy} {ρ : _}
    (st : BitVec 64 × (Val t₂ × Unit)) (b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (st.1.ult b) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .lt (.projTuple .here (.var (V := Val)
      (t := .tuple [.size, t₂]) st)) (.var (V := Val) (t := .size) b)) m := h

public theorem wp_isCont {retTy : HareTy} {ρ : _} (b : BitVec 8) {m : _root_.Mem 64}
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (isUtf8Cont (UInt8.ofBitVec b)) m) :
    Expr.Wp ρ Q Qret A (utf8IsContExpr (.var (V := Val) b)) m := by
  dsimp only [utf8IsContExpr, Expr.Wp, BinOp.wp, HareCmp.evalBits]
  rwa [bv8_and_C0_eq]

public theorem wp_bitOr_pure {retTy : HareTy} {ρ : _} {it : IntTy}
    {e1 e2 : Expr Val Label FnSpec retTy (.int it)} {m : _root_.Mem 64} {v1 v2 : BitVec it.width}
    {Q : Post (.int it)} {Qret : Post retTy} {A : AbortPost}
    (h1 : ∀ (Q' : Post (.int it)), Q' v1 m → Expr.Wp ρ Q' Qret A e1 m)
    (h2 : ∀ (Q' : Post (.int it)), Q' v2 m → Expr.Wp ρ Q' Qret A e2 m)
    (h : Q (v1 ||| v2) m) :
    Expr.Wp ρ Q Qret A (Builders.bitOr e1 e2) m :=
  h1 _ (h2 _ h)

public theorem wp_u8MaskShlU32 {retTy : HareTy} {ρ : _} (b mask : BitVec 8) (k : BitVec 32)
    {m : _root_.Mem 64} {Q : Post .u32} {Qret : Post retTy} {A : AbortPost}
    (hk : k.toNat < 32)
    (h : Q (evalShlExact .u32 (evalIntCast .u8 .u32 (b &&& mask)) k.toNat) m) :
    Expr.Wp ρ Q Qret A
      (Builders.shl (.cast (.intCast .u8 .u32) (Builders.bitAnd (.var (V := Val) b)
        (.const (t := .u8) mask))) (.const (t := .u32) k)) m := by
  dsimp only [Builders.shl, Expr.Wp, BinOp.wp, CastOp.wp, shlWp, IntTy.isSigned]
  intro r hr
  rw [hr hk]
  exact h

public theorem wp_contVal {retTy : HareTy} {ρ : _} (b : BitVec 8) {m : _root_.Mem 64}
    {Q : Post .u32} {Qret : Post retTy} {A : AbortPost}
    (h : Q (evalIntCast .u8 .u32 (b &&& 0x3F#8)) m) :
    Expr.Wp ρ Q Qret A (utf8ContValExpr (V := Val) b) m := h

private theorem u8_cast_u32_toNat (x : BitVec 8) :
    (evalIntCast .u8 .u32 x).toNat = x.toNat := by
  simp only [evalIntCast, IntTy.isSigned, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth,
    show IntTy.u32.width = 32 by rfl]
  exact Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)

public theorem bv32_decode2 (b0 b1 : BitVec 8) :
    (evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x1F#8)) 6 |||
      evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) =
      BitVec.ofNat 32 ((b0.toNat % 32) * 64 + b1.toNat % 64) := by
  have hb0 : (evalIntCast .u8 .u32 (b0 &&& 0x1F#8)).toNat = b0.toNat % 32 := by
    rw [u8_cast_u32_toNat, bv8_and_1F_toNat]
  have hb1 : (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)).toNat = b1.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have h0m := Nat.mod_lt b0.toNat (by decide : 0 < 32)
  have h1m := Nat.mod_lt b1.toNat (by decide : 0 < 64)
  have hshl : (evalIntCast .u8 .u32 (b0 &&& 0x1F#8)).toNat * 2 ^ 6 < 2 ^ 32 := by
    rw [hb0, show (2 ^ 6 : Nat) = 64 by decide]; omega
  have hsum : (b0.toNat % 32) * 64 + b1.toNat % 64 < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [bv32_shl_or_toNat _ _ (by rw [hb1]; exact h1m) hshl, hb0, hb1,
    show (2 ^ 6 : Nat) = 64 by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]

public theorem bv32_decode3 (b0 b1 b2 : BitVec 8) :
    ((evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x0F#8)) 12 |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 6) |||
      evalIntCast .u8 .u32 (b2 &&& 0x3F#8)) =
      BitVec.ofNat 32 ((b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64) := by
  have hb0 : (evalIntCast .u8 .u32 (b0 &&& 0x0F#8)).toNat = b0.toNat % 16 := by
    rw [u8_cast_u32_toNat, bv8_and_0F_toNat]
  have hb1 : (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)).toNat = b1.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have hb2 : (evalIntCast .u8 .u32 (b2 &&& 0x3F#8)).toNat = b2.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have h0m := Nat.mod_lt b0.toNat (by decide : 0 < 16)
  have h1m := Nat.mod_lt b1.toNat (by decide : 0 < 64)
  have h2m := Nat.mod_lt b2.toNat (by decide : 0 < 64)
  generalize b0.toNat % 16 = x0 at *
  generalize b1.toNat % 64 = x1 at *
  generalize b2.toNat % 64 = x2 at *
  have hshl1 : x1 * 2 ^ 6 < 2 ^ 32 := by
    rw [show (2 ^ 6 : Nat) = 64 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1m (by decide)) (by decide)
  have he1 : (evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 6).toNat = x1 * 64 := by
    simp only [evalShlExact, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb1,
      show IntTy.u32.width = 32 by rfl]
    rw [Nat.mod_eq_of_lt hshl1, show (2 ^ 6 : Nat) = 64 by decide]
  have h01lt : (evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 6).toNat < 2 ^ 12 := by
    rw [he1, show (2 ^ 12 : Nat) = 4096 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1m (by decide)) (by decide)
  have hshl0 : (evalIntCast .u8 .u32 (b0 &&& 0x0F#8)).toNat * 2 ^ 12 < 2 ^ 32 := by
    rw [hb0, show (2 ^ 12 : Nat) = 4096 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0m (by decide)) (by decide)
  have h01 : (evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x0F#8)) 12 |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 6).toNat =
      (x0 * 64 + x1) * 2 ^ 6 := by
    rw [bv32_shl_or_toNat _ _ h01lt hshl0, he1, hb0,
      show (2 ^ 12 : Nat) = 4096 by decide, show (2 ^ 6 : Nat) = 64 by decide]
    simp only [Nat.add_mul, Nat.mul_assoc, show 64 * 64 = 4096 by decide]
  have hsum : x0 * 4096 + x1 * 64 + x2 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add
      (Nat.mul_lt_mul_of_pos_right h0m (by decide))
      (Nat.mul_lt_mul_of_pos_right h1m (by decide))) h2m) (by decide)
  have hpow6 : (2 ^ 6 : Nat) = 64 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, h01, hb2, nat_lor_shiftLeft_add _ 6 _ h2m, hpow6, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum]
  simp only [Nat.add_mul, Nat.mul_assoc, show 64 * 64 = 4096 by decide]

public theorem bv32_decode4 (b0 b1 b2 b3 : BitVec 8) :
    (((evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x07#8)) 18 |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 12) |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b2 &&& 0x3F#8)) 6) |||
      evalIntCast .u8 .u32 (b3 &&& 0x3F#8)) =
      BitVec.ofNat 32 ((b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 +
        (b2.toNat % 64) * 64 + b3.toNat % 64) := by
  have hb0 : (evalIntCast .u8 .u32 (b0 &&& 0x07#8)).toNat = b0.toNat % 8 := by
    rw [u8_cast_u32_toNat, bv8_and_07_toNat]
  have hb1 : (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)).toNat = b1.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have hb2 : (evalIntCast .u8 .u32 (b2 &&& 0x3F#8)).toNat = b2.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have hb3 : (evalIntCast .u8 .u32 (b3 &&& 0x3F#8)).toNat = b3.toNat % 64 := by
    rw [u8_cast_u32_toNat, bv8_and_3F_toNat]
  have h0m := Nat.mod_lt b0.toNat (by decide : 0 < 8)
  have h1m := Nat.mod_lt b1.toNat (by decide : 0 < 64)
  have h2m := Nat.mod_lt b2.toNat (by decide : 0 < 64)
  have h3m := Nat.mod_lt b3.toNat (by decide : 0 < 64)
  generalize b0.toNat % 8 = x0 at *
  generalize b1.toNat % 64 = x1 at *
  generalize b2.toNat % 64 = x2 at *
  generalize b3.toNat % 64 = x3 at *
  have hshl1 : x1 * 2 ^ 12 < 2 ^ 32 := by
    rw [show (2 ^ 12 : Nat) = 4096 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1m (by decide)) (by decide)
  have hshl2 : x2 * 2 ^ 6 < 2 ^ 32 := by
    rw [show (2 ^ 6 : Nat) = 64 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2m (by decide)) (by decide)
  have he1 : (evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 12).toNat = x1 * 4096 := by
    simp only [evalShlExact, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb1,
      show IntTy.u32.width = 32 by rfl]
    rw [Nat.mod_eq_of_lt hshl1, show (2 ^ 12 : Nat) = 4096 by decide]
  have he2 : (evalShlExact .u32 (evalIntCast .u8 .u32 (b2 &&& 0x3F#8)) 6).toNat = x2 * 64 := by
    simp only [evalShlExact, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb2,
      show IntTy.u32.width = 32 by rfl]
    rw [Nat.mod_eq_of_lt hshl2, show (2 ^ 6 : Nat) = 64 by decide]
  have h01lt : (evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 12).toNat < 2 ^ 18 := by
    rw [he1, show (2 ^ 18 : Nat) = 262144 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1m (by decide)) (by decide)
  have hshl0 : (evalIntCast .u8 .u32 (b0 &&& 0x07#8)).toNat * 2 ^ 18 < 2 ^ 32 := by
    rw [hb0, show (2 ^ 18 : Nat) = 262144 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0m (by decide)) (by decide)
  have h01 : (evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x07#8)) 18 |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 12).toNat =
      (x0 * 64 + x1) * 2 ^ 12 := by
    rw [bv32_shl_or_toNat _ _ h01lt hshl0, he1, hb0,
      show (2 ^ 18 : Nat) = 262144 by decide, show (2 ^ 12 : Nat) = 4096 by decide]
    simp only [Nat.add_mul, Nat.mul_assoc, show 64 * 4096 = 262144 by decide]
  have he2lt : x2 * 64 < 2 ^ 12 := by
    rw [show (2 ^ 12 : Nat) = 4096 by decide]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2m (by decide)) (by decide)
  have h012 : ((evalShlExact .u32 (evalIntCast .u8 .u32 (b0 &&& 0x07#8)) 18 |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b1 &&& 0x3F#8)) 12) |||
      evalShlExact .u32 (evalIntCast .u8 .u32 (b2 &&& 0x3F#8)) 6).toNat =
      ((x0 * 64 + x1) * 64 + x2) * 2 ^ 6 := by
    rw [BitVec.toNat_or, h01, he2, nat_lor_shiftLeft_add _ 12 _ he2lt,
      show (2 ^ 12 : Nat) = 4096 by decide, show (2 ^ 6 : Nat) = 64 by decide]
    simp only [Nat.add_mul, Nat.mul_assoc, show 64 * 64 = 4096 by decide]
  have hsum : x0 * 262144 + x1 * 4096 + x2 * 64 + x3 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
      (Nat.mul_lt_mul_of_pos_right h0m (by decide))
      (Nat.mul_lt_mul_of_pos_right h1m (by decide)))
      (Nat.mul_lt_mul_of_pos_right h2m (by decide))) h3m) (by decide)
  have hpow6 : (2 ^ 6 : Nat) = 64 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, h012, hb3, nat_lor_shiftLeft_add _ 6 _ h3m, hpow6, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum]
  simp only [Nat.add_mul, Nat.mul_assoc, show 64 * 64 = 4096 by decide,
    show 64 * 4096 = 262144 by decide]

public theorem wp_subSize_vars {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost} (h : Q (a - b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.sub (.var (V := Val) (t := .size) a) (.var (V := Val) (t := .size) b)) m := h

public theorem bv8_beq_const (a : UInt8) (b : BitVec 8) :
    (a.toBitVec == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a.toNat = b.toNat
  · have heq : a.toBitVec = b := BitVec.eq_of_toNat_eq h
    simp [heq, h]
  · have hne : a.toBitVec ≠ b := fun he => h (congrArg BitVec.toNat he)
    simp [beq_false_of_ne hne, h]


end WfAndHelpers

end LeanQbe.T.Frontend.Hare.Std
