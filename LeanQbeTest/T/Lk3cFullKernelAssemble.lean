/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.MainGen
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertMeta
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbeTest.T.Lk3cFullKernelMeta
import LeanQbe.T.MainLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
meta import Lean
meta import LeanQbe.T.MainCertGen
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.InlinePlanSeg
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Lk3cFullKernelMeta

/-!
# Isolated `DirectCertGen` Assembler Taking Pre-Proved `AllFlat_eq` (`Lk3cFullKernelAssemble`)

100% arch-free (`0` Amd64 / `0` Arm64 / `0` `Accel/` imports) companion to `Lk3cFullKernelMeta`:
identical to `emitDirectAssemble` except it accepts a pre-proved `flatEqName : Lean.Name` from an
isolated `*RtFlat` module so peak RSS per Lean module stays strictly `< 18 GB` (`-m 24G` clean!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelAssemble

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3cFullKernelAssemble leaked forbidden imports: {bad.toList}"

public section

open LeanQbe.T

/-- Pure public structural lexicographic comparison on `List Char` (100% kernel-reducible inside
`module` files without touching `String.decLt`). -/
@[expose] def listCharLt : List Char → List Char → Bool
  | [], _ :: _ => true
  | c1 :: t1, c2 :: t2 =>
    if Nat.blt c1.val.toNat c2.val.toNat then true
    else if Nat.blt c2.val.toNat c1.val.toNat then false
    else listCharLt t1 t2
  | _, _ => false

/-- Reversed-character string order (splits `"lk_*"` prefixes on the very first character!). -/
@[expose] def fastStrLt (a b : String) : Bool :=
  listCharLt a.toList.reverse b.toList.reverse

/-- Structurally-recursive balanced string BST for O(N log N) kernel `stringsNodup` proofs
(`<= 7.5 GB` peak RSS vs `> 24 GB` for quadratic `List` scans). -/
inductive FastStrBst where
  | leaf
  | branch (k : String) (v : Nat) (l r : FastStrBst)
  deriving Inhabited

/-- Structural lookup on `FastStrBst` (100% kernel-reducible inside `module` files). -/
@[expose] def FastStrBst.lookup (s : String) : FastStrBst → Nat
  | .leaf => 0
  | .branch k v l r =>
    if s == k then v
    else if fastStrLt s k then l.lookup s
    else r.lookup s

/-- Any left-inverse `f : α → Nat` mapping `xs[i] ↦ i` proves `xs.Nodup` in O(N) (`<= std3`). -/
theorem nodup_of_left_inv {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (k : Nat),
      (xs.zipIdx k).all (fun p => f p.1 == p.2) = true → xs.Nodup
  | [], _, _ => List.nodup_nil
  | _ :: xs, k, h => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_left_inv f xs (k + 1) h.2⟩
    intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hgi : (xs[i], k + 1 + i) ∈ xs.zipIdx (k + 1) := by
      have : (xs.zipIdx (k + 1))[i]'(by simp [hi]) = (xs[i], k + 1 + i) := by simp
      rw [← this]; exact List.getElem_mem _
    have hfi : f xs[i] = k + 1 + i := beq_iff_eq.mp (List.all_eq_true.mp h.2 _ hgi)
    have hfk : f xs[i] = k := h.1
    omega

/-- Lift an O(N log N) `FastStrBst` left-inverse check to `stringsNodup ss = true` (`<= std3`). -/
theorem stringsNodup_of_left_inv (f : String → Nat) (ss : List String)
    (h : (ss.zipIdx 0).all (fun p => f p.1 == p.2) = true) :
    stringsNodup ss = true := by
  have hnd : ss.Nodup := nodup_of_left_inv f ss 0 h
  have hinj : ∀ a b : String, a.toList.reverse = b.toList.reverse → a = b := fun a b hab => by
    have hrev : a.toList = b.toList := by
      have := congrArg List.reverse hab
      simpa using this
    exact String.ext_iff.mpr hrev
  exact listNodup_iff.mpr
    (List.Pairwise.map (fun s : String => s.toList.reverse)
      (fun _ _ hne heq => hne (hinj _ _ heq)) hnd)

/-- Generic O(1) proof that every name in `bs.map Prod.fst` is found by `lookupFnBound bs`
(`<= std3`, zero kernel string scans). -/
theorem all_lookupFnBound_map_fst (bs : List (Sym × Nat)) :
    (bs.map Prod.fst).all (fun nm => (lookupFnBound bs nm).isSome) = true := by
  refine List.all_eq_true.mpr fun nm hnm => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
  have hf : (bs.find? (fun q => q.1 == p.1)).isSome = true :=
    List.find?_isSome.mpr ⟨p, hp, beq_self_eq_true p.1⟩
  simpa [lookupFnBound] using hf

/-- Decomposed `checkCompileGenResult` proof eliminating quadratic kernel string scans (`<= std3`).
-/
theorem checkCompileGenResult_of_parts {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (code : List D) (bnds : List (Sym × Nat)) (maxB : Nat)
    (h1 : (bnds.map Prod.fst).all fnNameOk = true)
    (h2 : stringsNodup (bnds.map Prod.fst) = true)
    (h3 : progSmall code = true)
    (h4 : bnds.all (fun p => Nat.ble p.2 maxB) = true) :
    checkCompileGenResult label progSmall (.ok (code, bnds)) (bnds.map Prod.fst) [] [] maxB =
      true := by
  simp only [checkCompileGenResult, List.map_nil, List.append_nil, List.all_nil, Bool.and_true]
  rw [h1, h2, h3, h4, all_lookupFnBound_map_fst]
  rfl

/-! ## Verified `ModuleOkRoInd` Preservation for Acyclic Inlining (`Module.inlinePlan`) -/

private theorem blocks_roOk_of_get {roNames : List Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      (∀ {ts} (i : Member ts sig), (bs.get i (Tup.units ts)).roOk roNames) → bs.roOk roNames
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨h .here, blocks_roOk_of_get fun i => h (.there i)⟩

private theorem blocks_roOk_get {roNames : List Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      bs.roOk roNames → ∀ {ts} (i : Member ts sig), (bs.get i (Tup.units ts)).roOk roNames
  | _ :: _, .cons _ _, h, _, .here => h.1
  | _ :: _, .cons _ _, h, _, .there i => blocks_roOk_get h.2 i

private theorem spliceNoRet_roOk {roNames : List Sym} {calleeRs callerRs : List Ty}
    {G : Ctx (Arg (fun _ => Unit)) (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ : Expr (Arg (fun _ => Unit)) (fun _ => Unit) calleeRs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) calleeRs}
    (hwf : Wf G D e₁ e₂) (hro : e₂.roOk roNames) :
    (spliceNoRet (callerRs := callerRs) e₁).roOk roNames := by
  induction hwf using Wf.induct with
  | let_ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | roAddr _ _ ih => exact ⟨hro.1, ih (.var ()) () hro.2⟩
  | fnAddr _ _ ih => exact ih (.var ()) () hro
  | load _ _ _ ih => exact ih (.var ()) () hro
  | store _ _ _ ih => exact ih hro
  | call _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | callTable _ _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | callInd _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | stackalloc _ _ _ _ ihb ihk =>
      exact ⟨ihb (.var ()) () () () hro.1, ihk (toArgTup (Tup.units _)) (Tup.units _) hro.2⟩
  | jnz _ _ _ iht ihe => exact ⟨iht hro.1, ihe hro.2⟩
  | jump _ _ | ret _ | exit _ _ | hlt => trivial
  | group _ _ ihb ihk =>
      refine ⟨blocks_roOk_of_get fun i => ?_, ihk (Tup.units _) (Tup.units _) hro.2⟩
      rw [spliceNoRetB_get]
      exact ihb (Tup.units _) (Tup.units _) i (toArgTup (Tup.units _)) (Tup.units _)
        (blocks_roOk_get hro.1 i)

private theorem spliceRet_roOk {roNames : List Sym} {calleeRs callerRs : List Ty}
    {G : Ctx (Arg (fun _ => Unit)) (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ : Expr (Arg (fun _ => Unit)) (fun _ => Unit) calleeRs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) calleeRs}
    (hwf : Wf G D e₁ e₂) (hro : e₂.roOk roNames) :
    (spliceRet (callerRs := callerRs) () e₁).roOk roNames := by
  induction hwf using Wf.induct with
  | let_ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | roAddr _ _ ih => exact ⟨hro.1, ih (.var ()) () hro.2⟩
  | fnAddr _ _ ih => exact ih (.var ()) () hro
  | load _ _ _ ih => exact ih (.var ()) () hro
  | store _ _ _ ih => exact ih hro
  | call _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | callTable _ _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | callInd _ _ _ ih => exact ih (toArgTup (Tup.units _)) (Tup.units _) hro
  | stackalloc _ _ hb _ _ ihk =>
      exact ⟨spliceNoRet_roOk (hb (.var ()) () () ()) hro.1,
        ihk (toArgTup (Tup.units _)) (Tup.units _) hro.2⟩
  | jnz _ _ _ iht ihe => exact ⟨iht hro.1, ihe hro.2⟩
  | jump _ _ | ret _ | exit _ _ | hlt => trivial
  | group _ _ ihb ihk =>
      refine ⟨blocks_roOk_of_get fun i => ?_, ihk (Tup.units _) (Tup.units _) hro.2⟩
      rw [spliceRetB_get]
      exact ihb (Tup.units _) (Tup.units _) i (toArgTup (Tup.units _)) (Tup.units _)
        (blocks_roOk_get hro.1 i)

private theorem inline_roOk {roNames : List Sym} {cands : List Fn}
    (hcands : ∀ fn ∈ cands, fn.Wf ∧ fn.roOk roNames) {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) (hro : e.roOk roNames) :
    (inlineExpr cands e).roOk roNames := by
  induction e using Expr.induct with
  | let_ _ _ ih => exact ih (Tup.units _) hro
  | roAddr _ _ ih => exact ⟨hro.1, ih () hro.2⟩
  | fnAddr _ _ ih => exact ih () hro
  | load _ _ _ ih => exact ih () hro
  | store _ _ _ ih => exact ih hro
  | call f args k ih =>
      rw [inlineExpr_call]
      split
      · exact ih (Tup.units _) hro
      · cases hlook : lookupCallee cands f _ _ with
        | none => exact ih (Tup.units _) hro
        | some callee =>
            obtain ⟨fn, hfn, _, _, ha, hr, rfl⟩ := lookupCallee_mem_stackBodiesNoRet hlook
            subst ha; subst hr
            have ⟨hwf, hfnRo⟩ := hcands fn hfn
            refine ⟨⟨ih (Tup.units _) hro, trivial⟩, ?_⟩
            exact spliceRet_roOk
              (hwf (Arg (fun _ => Unit)) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
                args (Tup.units fn.as))
              hfnRo
  | callTable _ _ _ _ ih => exact ih (Tup.units _) hro
  | callInd _ _ _ ih => exact ih (Tup.units _) hro
  | stackalloc _ _ _ _ ihb ihk => exact ⟨ihb () () hro.1, ihk (Tup.units _) hro.2⟩
  | jnz _ _ _ iht ihe => exact ⟨iht hro.1, ihe hro.2⟩
  | jump _ _ | ret _ | exit _ _ | hlt => trivial
  | group _ _ ihb ihk =>
      refine ⟨blocks_roOk_of_get fun i => ?_, ihk (Tup.units _) hro.2⟩
      rw [inlineBlocks_get]
      exact ihb (Tup.units _) i (Tup.units _) (blocks_roOk_get hro.1 i)

private theorem denote_toTFlat_roOk {roNames : List Sym} {rs : List Ty}
    {G : Ctx K (fun _ => Unit)} {D : Ctx KL (fun _ => Unit)}
    {e₁ : Expr K KL rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ nv nl (vs : List ((_t : Ty) × Unit)) (ls : List ((_ts : List Ty) × Unit)),
      e₂.roOk roNames →
        (denote (fun _ => Unit) (fun _ => Unit) (toTFlat e₁ nv nl) vs ls).roOk roNames := by
  induction hwf using Wf.induct with
  | @let_ _ _ ts op₁ _ _ _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArgs vs (idxArgs nv op₁.args) with
      | none => trivial
      | some _ => exact ih (Tup.levels ts nv) (Tup.units ts) (nv + ts.length) nl _ ls hro
  | roAddr _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      exact ⟨hro.1, ih nv () (nv + 1) nl _ ls hro.2⟩
  | fnAddr _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      exact ih nv () (nv + 1) nl _ ls hro
  | load _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArg vs (idxArg nv _) with
      | none => trivial
      | some _ => exact ih nv () (nv + 1) nl _ ls hro
  | store _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArg vs _ <;> cases denoteArg vs _ <;> first | trivial | exact ih nv nl vs ls hro
  | call _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArgs vs _ with
      | none => trivial
      | some _ => exact ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hro
  | callTable _ _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArg vs _ <;> cases denoteArgs vs _ <;>
        first | trivial | exact ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hro
  | callInd _ _ _ ih =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArg vs _ <;> cases denoteArgs vs _ <;>
        first | trivial | exact ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hro
  | stackalloc _ _ _ _ ihb ihk =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      exact ⟨ihb nv () 0 () (nv + 1) 1 _ [⟨_, ()⟩] hro.1,
        ihk (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hro.2⟩
  | jnz _ _ _ iht ihe =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      cases denoteArg vs _ with
      | none => trivial
      | some _ => exact ⟨iht nv nl vs ls hro.1, ihe nv nl vs ls hro.2⟩
  | jump _ _ =>
      intro _ _ _ _ _
      dsimp only [toTFlat]
      split <;>
        (dsimp only [denote]; cases lookupL _ _ _ <;>
          first | trivial | (cases denoteArgs _ _ <;> trivial))
  | ret _ | exit _ _ | hlt =>
      intro _ _ _ _ _
      dsimp only [toTFlat, denote]
      first | trivial | (cases denoteArgs _ _ <;> trivial)
  | group _ _ ihb ihk =>
      intro nv nl vs ls hro
      dsimp only [toTFlat, denote]
      refine ⟨blocks_roOk_of_get fun i => ?_, ?_⟩
      · rw [denoteB_toTBlocks_get]
        exact ihb (Tup.levels _ nl) (Tup.units _) i (Tup.levels _ nv) (Tup.units _)
          (nv + _) (nl + _) _ _ (blocks_roOk_get hro.1 i)
      · exact ihk (Tup.levels _ nl) (Tup.units _) nv (nl + _) vs _ hro.2

private theorem fn_renorm_roOk {roNames : List Sym} {fn : Fn} (hwf : fn.Wf)
    (hro : fn.roOk roNames) : fn.renorm.roOk roNames := by
  simpa [Fn.renorm, Fn.roOk, Func.renorm, denoteFunc, reifyFunc] using
    denote_toTFlat_roOk
      (hwf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels fn.as 0) (Tup.units fn.as))
      fn.as.length 0 (pushTup (Tup.units fn.as) []) [] hro

private theorem spliceNoRet_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {calleeRs callerRs : List Ty}
    {G : Ctx (Arg Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (Arg Val) Cont calleeRs} {e₂ : Expr Val Cont calleeRs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q₁ : Post calleeRs} {Q₂ : Post callerRs} {X : XPost},
      ExprNoRet e₁ →
      (∀ p ∈ G, p.2.1.val = p.2.2) → (∀ p ∈ D, p.2.1 = p.2.2) →
      ∀ m, wpRoInd ro Γ Ψ Q₁ X e₂ m →
        wpRoInd ro Γ Ψ Q₂ X (spliceNoRet (callerRs := callerRs) e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro Q₁ Q₂ X hnr hG hD m h
      cases hnr with | let_ hnrk =>
      cases hop with
      | mk code hargs =>
          dsimp only [spliceNoRet, wpRoInd, flattenOp, Op.wp] at h ⊢
          rw [flattenArgs_vals hG hargs]
          exact OpCode.wp_mono code (vals _)
            (fun r hr =>
              ih (toArgTup r) r (hnrk _) (ctx_val_append (toArgTup_zip_val r) hG) hD m hr) h
  | roAddr sym _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨p, hp, hk⟩
      cases hnr with | roAddr hnrk =>
      exact ⟨p, hp, ih (.var p) p (hnrk _) (ctx_val_cons_var hG (t := i64) p) hD m hk⟩
  | fnAddr sym _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨p, hp, hk⟩
      cases hnr with | fnAddr hnrk =>
      exact ⟨p, hp, ih (.var p) p (hnrk _) (ctx_val_cons_var hG (t := i64) p) hD m hk⟩
  | load t ha _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨v, hv, hk⟩
      cases hnr with | load hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArg_val hG ha]
      exact ⟨v, hv, ih (.var v) v (hnrk _) (ctx_val_cons_var hG v) hD m hk⟩
  | store hv ha _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨hok, hk⟩
      cases hnr with | store hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hnrk hG hD _ hk⟩
  | call f hargs _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨P, E, hΓ, hP, hE⟩
      cases hnr with | call hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArgs_vals hG hargs]
      exact ⟨P, E, hΓ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) (ctx_val_append (toArgTup_zip_val r) hG) hD m' (hP r m' hr),
        hE⟩
  | callTable tbl hidx hargs _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨f, hf, P, E, hΓ, hP, hE⟩
      cases hnr with | callTable hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArg_val hG hidx, flattenArgs_vals hG hargs]
      exact ⟨f, hf, P, E, hΓ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) (ctx_val_append (toArgTup_zip_val r) hG) hD m' (hP r m' hr),
        hE⟩
  | callInd hfn hargs _ ih =>
      intro Q₁ Q₂ X hnr hG hD m ⟨P, E, hΨ, hP, hE⟩
      cases hnr with | callInd hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArg_val hG hfn, flattenArgs_vals hG hargs]
      exact ⟨P, E, hΨ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) (ctx_val_append (toArgTup_zip_val r) hG) hD m' (hP r m' hr),
        hE⟩
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
      intro Q₁ Q₂ X hnr hG hD m ⟨hok, h⟩
      cases hnr with | stackalloc hnrb hnrk =>
      dsimp only [spliceNoRet, wpRoInd]
      refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
      have hdone₀ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wpRoInd ro Γ Ψ Q₁ X (k₂ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hk⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (toArgTup res) res (hnrk _) (ctx_val_append (toArgTup_zip_val res) hG) hD m' hk⟩
      have hD_done : ∀ q ∈ ([⟨ts, done, done⟩] : Ctx Cont Cont), q.2.1 = q.2.2 := by
        intro q hq; rcases List.mem_singleton.1 hq with rfl; rfl
      exact ihb (.var p) p done done (hnrb _ _) (ctx_val_cons_var hG (t := i64) p) hD_done m_all
        (h p bs hal hlen hdisj m_all hm done hdone₀)
  | jnz hc _ _ iht ihe =>
      intro Q₁ Q₂ X hnr hG hD m ⟨ht, he⟩
      cases hnr with | jnz hnrt hnre =>
      dsimp only [spliceNoRet, wpRoInd]
      rw [flattenArg_val hG hc]
      exact ⟨fun h => iht hnrt hG hD m (ht h), fun h => ihe hnre hG hD m (he h)⟩
  | jump hj hargs =>
      intro Q₁ Q₂ X _ hG hD m h
      dsimp only [spliceNoRet, wpRoInd] at h ⊢
      have hj' := hD _ hj; dsimp only at hj'
      rw [hj', flattenArgs_vals hG hargs]
      exact h
  | ret _ => intro _ _ _ hnr _ _ _ _; cases hnr
  | exit f hargs =>
      intro _ _ _ _ hG _ m h
      dsimp only [spliceNoRet, wpRoInd] at h ⊢
      rw [flattenArgs_vals hG hargs]
      exact h
  | hlt => intro _ _ _ _ _ _ _ h; exact h
  | group _ _ ihb ihk =>
      intro Q₁ Q₂ X hnr hG hD m h Js hc
      cases hnr with | group hnrb hnrk =>
      refine ihk Js Js (hnrk _) hG (tup_zip_self_eq hD Js) m (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      intro _ i xs m' hb
      exact hc i xs m' (by
        rw [spliceNoRetB_get]
        exact ihb Js Js i (toArgTup xs) xs (hnrb _ _ _)
          (ctx_val_append (toArgTup_zip_val xs) hG) (tup_zip_self_eq hD Js) m' hb)

private theorem spliceRet_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {calleeRs callerRs : List Ty}
    {joinLbl : Cont calleeRs} {Q : Post callerRs} {X : XPost}
    {G : Ctx (Arg Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (Arg Val) Cont calleeRs} {e₂ : Expr Val Cont calleeRs}
    (hwf : Wf G D e₁ e₂) :
    StackBodiesNoRet e₁ →
    ∀ m, (∀ p ∈ G, p.2.1.val = p.2.2) → (∀ p ∈ D, p.2.1 = p.2.2) →
      wpRoInd ro Γ Ψ joinLbl X e₂ m → wpRoInd ro Γ Ψ Q X (spliceRet joinLbl e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro hnr m hG hD h
      cases hnr with | let_ hnrk =>
      cases hop with
      | mk code hargs =>
          dsimp only [spliceRet, wpRoInd, flattenOp, Op.wp] at h ⊢
          rw [flattenArgs_vals hG hargs]
          exact OpCode.wp_mono code (vals _)
            (fun r hr =>
              ih (toArgTup r) r (hnrk _) m (ctx_val_append (toArgTup_zip_val r) hG) hD hr) h
  | roAddr sym _ ih =>
      intro hnr m hG hD ⟨p, hp, hk⟩
      cases hnr with | roAddr hnrk =>
      exact ⟨p, hp, ih (.var p) p (hnrk _) m (ctx_val_cons_var hG (t := i64) p) hD hk⟩
  | fnAddr sym _ ih =>
      intro hnr m hG hD ⟨p, hp, hk⟩
      cases hnr with | fnAddr hnrk =>
      exact ⟨p, hp, ih (.var p) p (hnrk _) m (ctx_val_cons_var hG (t := i64) p) hD hk⟩
  | load t ha _ ih =>
      intro hnr m hG hD ⟨v, hv, hk⟩
      cases hnr with | load hnrk =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArg_val hG ha]
      exact ⟨v, hv, ih (.var v) v (hnrk _) m (ctx_val_cons_var hG v) hD hk⟩
  | store hv ha _ ih =>
      intro hnr m hG hD ⟨hok, hk⟩
      cases hnr with | store hnrk =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hnrk _ hG hD hk⟩
  | call f hargs _ ih =>
      intro hnr m hG hD ⟨P, E, hΓ, hP, hE⟩
      cases hnr with | call hnrk =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArgs_vals hG hargs]
      exact ⟨P, E, hΓ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) m' (ctx_val_append (toArgTup_zip_val r) hG) hD (hP r m' hr),
        hE⟩
  | callTable tbl hidx hargs _ ih =>
      intro hnr m hG hD ⟨f, hf, P, E, hΓ, hP, hE⟩
      cases hnr with | callTable hnrk =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArg_val hG hidx, flattenArgs_vals hG hargs]
      exact ⟨f, hf, P, E, hΓ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) m' (ctx_val_append (toArgTup_zip_val r) hG) hD (hP r m' hr),
        hE⟩
  | callInd hfn hargs _ ih =>
      intro hnr m hG hD ⟨P, E, hΨ, hP, hE⟩
      cases hnr with | callInd hnrk =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArg_val hG hfn, flattenArgs_vals hG hargs]
      exact ⟨P, E, hΨ,
        fun r m' hr =>
          ih (toArgTup r) r (hnrk _) m' (ctx_val_append (toArgTup_zip_val r) hG) hD (hP r m' hr),
        hE⟩
  | @stackalloc _ _ size align ts _ _ _ k₂ hb _ _ ihk =>
      intro hnr m hG hD ⟨hok, h⟩
      cases hnr with | stackalloc hnrb hnrk =>
      dsimp only [spliceRet, wpRoInd]
      refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
      have hdone₀ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wpRoInd ro Γ Ψ joinLbl X (k₂ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hk⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (toArgTup res) res (hnrk _) m' (ctx_val_append (toArgTup_zip_val res) hG) hD hk⟩
      have hD_done : ∀ q ∈ ([⟨ts, done, done⟩] : Ctx Cont Cont), q.2.1 = q.2.2 := by
        intro q hq; rcases List.mem_singleton.1 hq with rfl; rfl
      exact spliceNoRet_wpRoInd (hb (.var p) p done done) (hnrb _ _)
        (ctx_val_cons_var hG (t := i64) p) hD_done
        m_all (h p bs hal hlen hdisj m_all hm done hdone₀)
  | jnz hc _ _ iht ihe =>
      intro hnr m hG hD ⟨ht, he⟩
      cases hnr with | jnz hnrt hnre =>
      dsimp only [spliceRet, wpRoInd]
      rw [flattenArg_val hG hc]
      exact ⟨fun h => iht hnrt m hG hD (ht h), fun h => ihe hnre m hG hD (he h)⟩
  | jump hj hargs =>
      intro _ m hG hD h
      dsimp only [spliceRet, wpRoInd] at h ⊢
      have hj' := hD _ hj; dsimp only at hj'
      rw [hj', flattenArgs_vals hG hargs]
      exact h
  | ret hvs =>
      intro _ m hG _ h
      dsimp only [spliceRet, wpRoInd] at h ⊢
      rw [flattenArgs_vals hG hvs]
      exact h
  | exit f hargs =>
      intro _ m hG _ h
      dsimp only [spliceRet, wpRoInd] at h ⊢
      rw [flattenArgs_vals hG hargs]
      exact h
  | hlt => intro _ _ _ _ h; exact h
  | group _ _ ihb ihk =>
      intro hnr m hG hD h Js hc
      cases hnr with | group hnrb hnrk =>
      refine ihk Js Js (hnrk _) m hG (tup_zip_self_eq hD Js) (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      intro _ i xs m' hb
      exact hc i xs m' (by
        rw [spliceRetB_get]
        exact ihb Js Js i (toArgTup xs) xs (hnrb _ _ _) m'
          (ctx_val_append (toArgTup_zip_val xs) hG) (tup_zip_self_eq hD Js) hb)

private theorem inline_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {cands : List Fn}
    (hcands : ∀ fn ∈ cands, fn.Wf ∧
      ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wpRoInd ro Γ Ψ fn.body xs m Q X)
    {rs : List Ty} (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} m,
      wpRoInd ro Γ Ψ Q X e m → wpRoInd ro Γ Ψ Q X (inlineExpr cands e) m := by
  induction e using Expr.induct with
  | let_ _ _ ih => intro _ _ m h; exact Op.wp_mono (fun r => ih r m) h
  | roAddr _ _ ih => intro _ _ m ⟨p, hp, hk⟩; exact ⟨p, hp, ih p m hk⟩
  | fnAddr _ _ ih => intro _ _ m ⟨p, hp, hk⟩; exact ⟨p, hp, ih p m hk⟩
  | load _ _ _ ih => intro _ _ m ⟨v, hv, hk⟩; exact ⟨v, hv, ih v m hk⟩
  | store _ _ _ ih => intro _ _ m ⟨hok, hk⟩; exact ⟨hok, ih _ hk⟩
  | call f args k ih =>
      intro Q X m ⟨P, E, hΓ, hP, hE⟩
      rw [inlineExpr_call]
      split
      · exact ⟨P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
      · cases hlook : lookupCallee cands f _ _ with
        | none => exact ⟨P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
        | some callee =>
            obtain ⟨fn, hfn, rfl, hnr, ha, hr, rfl⟩ := lookupCallee_mem_stackBodiesNoRet hlook
            subst ha; subst hr
            intro Js hc
            rcases Js with ⟨joinLbl, ⟨⟩⟩
            have hc := hc.1
            have ⟨hwf, hspec⟩ := hcands fn hfn
            have hbody : wpRoInd ro Γ Ψ joinLbl X (fn.body Val Cont (vals args)) m :=
              wpRoInd_mono (fun r m' hr => hc r m' (ih r m' (hP r m' hr))) hE
                (fn.body Val Cont (vals args)) m (hspec (vals args) m P E hΓ)
            have hstack : StackBodiesNoRet (fn.body (Arg Val) Cont args) :=
              stackBodiesNoRet_of_wf
                (hwf (Arg Val) (fun _ => Unit) Cont (fun _ => Unit) args (Tup.units fn.as)) hnr
            exact spliceRet_wpRoInd (hwf (Arg Val) Val Cont Cont args (vals args)) hstack m
              (ctx_zip_vals args) (fun _ hm => nomatch hm) hbody
  | callTable _ _ _ _ ih =>
      intro _ _ m ⟨f, hf, P, E, hΓ, hP, hE⟩
      exact ⟨f, hf, P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callInd _ _ _ ih =>
      intro _ _ m ⟨P, E, hΨ, hP, hE⟩
      exact ⟨P, E, hΨ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | stackalloc size align _ k ihb ihk =>
      intro Q X m ⟨hok, hw⟩
      dsimp only [inlineExpr, wpRoInd]
      refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
      have hdone₀ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wpRoInd ro Γ Ψ Q X (k res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ => hdone res m_out ⟨m', hm', ihk res m' hkr⟩
      exact ihb p done m_all (hw p bs hal hlen hdisj m_all hm done hdone₀)
  | jnz _ _ _ iht ihe => intro _ _ m h; exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | group _ _ ihb ihk =>
      intro Q X m h Js hc
      refine ihk Js m (h Js ?_)
      rw [closedRoInd_iff] at hc ⊢
      intro _ i xs m' hb
      exact hc i xs m' (by rw [inlineBlocks_get]; exact ihb Js i xs m' hb)

private theorem inlineFnsPlan_okRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (plan : InlPlan) (extSigs : List SigEntry) (exits : List Sym) (roNames : List Sym) :
    ∀ (seenSigs : List SigEntry) (cands rest : List Fn),
      (∀ c ∈ cands, c.Wf ∧
        ∀ xs m Q X, Γ c.name c.as c.rs xs m Q X → Func.wpRoInd ro Γ Ψ c.body xs m Q X) →
      CandsCallsOk (seenSigs ++ extSigs) exits cands →
      (∀ c ∈ cands, c.Wf ∧ c.roOk roNames) →
      (∀ pre fn post, rest = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk ((seenSigs ++ pre.map Fn.sig) ++ extSigs) exits ∧ fn.roOk roNames ∧
        ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wpRoInd ro Γ Ψ fn.body xs m Q X) →
      ∀ pre' fn' post',
        inlineFnsPlan plan cands rest = pre' ++ fn' :: post' →
        fn'.Wf ∧ fn'.callsOk ((seenSigs ++ pre'.map Fn.sig) ++ extSigs) exits ∧ fn'.roOk roNames ∧
        ∀ xs m Q X, Γ fn'.name fn'.as fn'.rs xs m Q X → Func.wpRoInd ro Γ Ψ fn'.body xs m Q X
  | _, _, [], _, _, _, _, pre', _, _, hsplit => by
      cases pre' <;> (dsimp only [inlineFnsPlan] at hsplit; simp at hsplit)
  | seenSigs, cands, fn :: rest, hwp, hcalls, hroC, hrest, pre', fn', post', hsplit => by
      have ⟨hfn_wf, hfn_calls, hfn_ro, hfn_spec⟩ := hrest [] fn rest rfl
      simp only [List.map_nil, List.append_nil] at hfn_calls
      let cs := selectPlanCands plan cands fn.name
      have hsubFn : ∀ g ∈ cs, g ∈ cands := selectPlanCands_mem plan cands fn.name
      have hwpFn : ∀ g ∈ cs, g.Wf ∧
          ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → Func.wpRoInd ro Γ Ψ g.body xs m Q X :=
        fun g hg => hwp g (hsubFn g hg)
      have hcallsFn : CandsCallsOk (seenSigs ++ extSigs) exits cs :=
        fun g hg => hcalls g (hsubFn g hg)
      have hroFn : ∀ g ∈ cs, g.Wf ∧ g.roOk roNames := fun g hg => hroC g (hsubFn g hg)
      let fn0 := fn.inline cs
      have hfn0_wf : fn0.Wf := Func.inline_wf (fun g hg => (hwpFn g hg).1) hfn_wf
      have hfn0_calls : fn0.callsOk (seenSigs ++ extSigs) exits :=
        inline_callsOk hcallsFn _ hfn_calls
      have hfn0_ro : fn0.roOk roNames := inline_roOk hroFn _ hfn_ro
      have hfn0_spec : ∀ xs m Q X, Γ fn0.name fn0.as fn0.rs xs m Q X →
          Func.wpRoInd ro Γ Ψ fn0.body xs m Q X :=
        fun xs m Q X hg => inline_wpRoInd hwpFn _ m (hfn_spec xs m Q X hg)
      let fnR := fn0.renorm
      have hfnR_wf : fnR.Wf := Fn.renorm_wf fn0
      have hfnR_calls : fnR.callsOk (seenSigs ++ extSigs) exits :=
        Func.renorm_callsOk hfn0_wf hfn0_calls
      have hfnR_ro : fnR.roOk roNames := fn_renorm_roOk hfn0_wf hfn0_ro
      have hfnR_spec : ∀ xs m Q X, Γ fnR.name fnR.as fnR.rs xs m Q X →
          Func.wpRoInd ro Γ Ψ fnR.body xs m Q X :=
        fun xs m Q X hg => (Func.renorm_wpRoInd_iff hfn0_wf xs m Q X).mpr (hfn0_spec xs m Q X hg)
      have hwp' : ∀ g ∈ fnR :: cands, g.Wf ∧
          ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → Func.wpRoInd ro Γ Ψ g.body xs m Q X := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hfnR_wf, hfnR_spec⟩
        · exact hwp g hg
      have hsub : ∀ s ∈ seenSigs ++ extSigs, s ∈ (seenSigs ++ [fn.sig]) ++ extSigs := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hs)
        · exact List.mem_append_right _ hs
      have hcalls' : CandsCallsOk ((seenSigs ++ [fn.sig]) ++ extSigs) exits (fnR :: cands) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hfnR_wf, Fn.callsOk_mono hsub hfnR_calls⟩
        · exact ⟨(hcalls g hg).1, Fn.callsOk_mono hsub (hcalls g hg).2⟩
      have hroC' : ∀ g ∈ fnR :: cands, g.Wf ∧ g.roOk roNames := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hfnR_wf, hfnR_ro⟩
        · exact hroC g hg
      have hrest' : ∀ pre fn2 post, rest = pre ++ fn2 :: post →
          fn2.Wf ∧
          fn2.callsOk (((seenSigs ++ [fn.sig]) ++ pre.map Fn.sig) ++ extSigs) exits ∧
          fn2.roOk roNames ∧
          ∀ xs m Q X,
            Γ fn2.name fn2.as fn2.rs xs m Q X → Func.wpRoInd ro Γ Ψ fn2.body xs m Q X := by
        intro pre fn2 post hsp
        have h := hrest (fn :: pre) fn2 post (by simp [hsp])
        simpa [List.append_assoc] using h
      cases pre' with
      | nil =>
          dsimp only [inlineFnsPlan] at hsplit
          simp only [List.nil_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, _⟩
          simpa [List.append_nil] using
            And.intro hfnR_wf (And.intro hfnR_calls (And.intro hfnR_ro hfnR_spec))
      | cons hd tl =>
          dsimp only [inlineFnsPlan] at hsplit
          simp only [List.cons_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, htl⟩
          have hsig : (fn.inline (selectPlanCands plan cands fn.name)).renorm.sig = fn.sig := rfl
          have ih := inlineFnsPlan_okRoInd plan extSigs exits roNames
            (seenSigs ++ [fn.sig]) (fnR :: cands) rest hwp' hcalls' hroC' hrest' tl fn' post' htl
          simpa [hsig, List.append_assoc] using ih

/-- Plan-driven acyclic inlining (`Module.inlinePlan`) preserves `ModuleOkRoInd Γ Ψ` for ANY plan
(`<= std3`). -/
theorem moduleOkRoInd_inlinePlan {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {M : Module}
    (plan : InlPlan) (hM : ModuleOkRoInd Γ Ψ M) :
    ModuleOkRoInd Γ Ψ (M.inlinePlan plan) where
  allNodup := by
    dsimp only [Module.allNamesNodup, Module.allNames, Module.roNames]
    rw [Module.inlinePlan_names]
    exact hM.allNodup
  roWf := hM.roWf
  fnsOk := fun ro hconf hcode pre fn post hsplit =>
    inlineFnsPlan_okRoInd (ro := ro) (Γ := Γ ro) (Ψ := Ψ ro) plan
      (M.externs.map Extern.sig) M.exits M.roNames [] [] M.fns
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun pre0 fn0 post0 hsp0 => by simpa using hM.fnsOk ro hconf hcode pre0 fn0 post0 hsp0)
      pre fn post hsplit

/-- `Module.inlinePlan` preserves `RoState.ConformsAt` identically without unfolding `M.fns`. -/
theorem conformsAt_inlinePlan {M : Module} {ro : RoState} (plan : InlPlan)
    (h : RoState.ConformsAt M ro) : RoState.ConformsAt (M.inlinePlan plan) ro :=
  h

/-- For every source function `f ∈ M.fns`, there exists `f' ∈ (M.inlinePlan plan).fns` with the
exact same symbol name, argument types, and return types (`<= std3`). -/
theorem mem_inlinePlan_of_mem {M : Module} (plan : InlPlan) {f : Fn} (hf : f ∈ M.fns) :
    ∃ f' ∈ (M.inlinePlan plan).fns, f'.name = f.name ∧ f'.as = f.as ∧ f'.rs = f.rs := by
  have hsig : f.sig ∈ (M.inlinePlan plan).fns.map Fn.sig := by
    dsimp only [Module.inlinePlan]
    rw [inlineFnsPlan_map_sig]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨f', hf', hfeq⟩ := List.mem_map.mp hsig
  dsimp only [Fn.sig] at hfeq
  injection hfeq with hnm hpair
  injection hpair with has hrs
  exact ⟨f', hf', hnm, has, hrs⟩

end

public meta section

/-- Build a balanced literal `FastStrBst` expression for `ss` at elaboration time. -/
def mkFastStrBstExpr (ss : List String) : Lean.Expr :=
  let rec chLt : List Char → List Char → Bool
    | [], _ :: _ => true
    | c1 :: t1, c2 :: t2 =>
      if Nat.blt c1.val.toNat c2.val.toNat then true
      else if Nat.blt c2.val.toNat c1.val.toNat then false
      else chLt t1 t2
    | _, _ => false
  let arr := ss.zipIdx.toArray.qsort (fun a b => chLt a.1.toList.reverse b.1.toList.reverse)
  let rec go (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => Lean.mkConst ``FastStrBst.leaf
    | f + 1 =>
      if lo >= hi then Lean.mkConst ``FastStrBst.leaf
      else
        let mid := (lo + hi) / 2
        let (k, v) := arr[mid]!
        Lean.mkApp4 (Lean.mkConst ``FastStrBst.branch)
          (Lean.toExpr k) (Lean.mkNatLit v) (go f lo mid) (go f (mid + 1) hi)
  go (arr.size + 1) 0 arr.size

open Lean Elab Command
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-- Assemble a `DirectCertGen` certificate on `sourceModName` using a pre-proved `flatEqName :
AllFlat = sourceMod.fns.map reifyFn` theorem so `AllFlat_eq` and `checkCompileGenResult` never
share a single Lean kernel WHNF cache. -/
def emitDirectAssembleWithFlat (planNs : Lean.Name) (pfx : String) (shardOf : Nat → Lean.Name)
    (targName ctxName isaName ext0Name sourceModName wfThmName flatEqName : Lean.Name)
    (raBytes maxBound : Nat) (groups : List (Nat × Nat)) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let targE := Lean.mkConst targName
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let ext0E := Lean.mkConst ext0Name
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxBound
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  let matModE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}MatMod")
  let allFlatE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllFlat")
  let allHintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllHints")
  let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
  let allBndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllBnds")
  let srcModE := Lean.mkConst sourceModName
  liftCoreM do
    let mut gEqNames : Array Lean.Name := #[]
    let mut gExtNames : Array Lean.Name := #[]
    let mut gExtsLo : Array Lean.Expr := #[]
    let mut gFns : Array Lean.Expr := #[]
    let mut gHints : Array Lean.Expr := #[]
    let mut gCodes : Array Lean.Expr := #[]
    let mut gBnds : Array Lean.Expr := #[]
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
            listDirTy tys.listBoundsTy curC curB))
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{idx}")
        let cmE := Lean.mkConst (shardOf idx ++ Lean.Name.mkSimple s!"{pfx}_cm{idx}")
        curPrf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_cons)
          #[ctxE, isaE, raE, exitsNil, nXE, extE, fC, curFs, hE, curHs, cE, curC, bE, curB,
            cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extLo, exitsNil, nXE, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      let gEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_eq"
      addCertThm gEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let revd := Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy revd extLo
      let gExtNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_ext_next"
      addKernelEqThm gExtNm tys.listExtTy nextLhs extHi .zero
      gEqNames := gEqNames.push gEqNm
      gExtNames := gExtNames.push gExtNm
      gExtsLo := gExtsLo.push extLo
      gFns := gFns.push gfC
      gHints := gHints.push ghC
      gCodes := gCodes.push gcC
      gBnds := gBnds.push gbC
    let nG := gEqNames.size
    let mut accFs := gFns[nG - 1]!
    let mut accHs := gHints[nG - 1]!
    let mut accC := gCodes[nG - 1]!
    let mut accB := gBnds[nG - 1]!
    let mut accPrf := Lean.mkConst gEqNames[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let eqG := Lean.mkConst gEqNames[gIdx]!
      let extNextG := Lean.mkConst gExtNames[gIdx]!
      let extLo := gExtsLo[gIdx]!
      let extHi := gExtsLo[gIdx + 1]!
      let gf := gFns[gIdx]!
      let gh := gHints[gIdx]!
      let gc := gCodes[gIdx]!
      let gb := gBnds[gIdx]!
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let extExpr := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
        (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
          (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
            tys.fnTy bndPairTy extPairTy zipLam gf gb))
        extLo
      let pred := Lean.Expr.lam `e tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy
          (Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
            #[ctxE, isaE, raE, Lean.Expr.bvar 0, exitsNil, nXE, accFs, accHs])
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
              listDirTy tys.listBoundsTy accC accB)))
        .default
      let extSym := Lean.mkApp4 (Lean.mkConst ``Eq.symm [.one]) tys.listExtTy extExpr extHi extNextG
      let accPrfRew := Lean.mkApp6 (Lean.mkConst ``Eq.ndrec [.zero, .one])
        tys.listExtTy extHi pred accPrf extExpr extSym
      accPrf := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux_append)
        #[ctxE, isaE, raE, exitsNil, nXE, extLo, gf, accFs, gh, accHs, gc, accC, gb, accB,
          eqG, accPrfRew]
      accFs := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) tys.fnTy gf accFs
      accHs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) hintsTy gh accHs
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accC
      accB := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) bndPairTy gb accB
    let dirLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
      #[ctxE, isaE, raE, ext0E, exitsNil, nXE,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, allHintsE]
    let dirRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
      prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
        allCodeE allBndsE)
    let dirEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_direct_eq"
    addCertThm dirEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy dirLhs dirRhs) accPrf
    let bleLam := Lean.Expr.lam `q bndPairTy
      (Lean.mkApp2 (Lean.mkConst ``Nat.ble)
        (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
          (Lean.Expr.bvar 0))
        maxBE)
      .default
    let allCheckE := Lean.mkApp3 (Lean.mkConst ``List.all [.zero]) bndPairTy allBndsE bleLam
    let allCheckNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_bnds_all_true"
    addKernelEqThm allCheckNm (Lean.mkConst ``Bool) allCheckE (Lean.mkConst ``Bool.true) .zero
    let matCertTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE]
    let matCertVal := Lean.mkAppN (Lean.mkConst ``directCertGenOfAllBle)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE,
        allHintsE, allCodeE, allBndsE, Lean.mkConst dirEqNm, Lean.mkConst allCheckNm]
    let matCertNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatCert"
    addCertDef matCertNm matCertTy matCertVal false
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    let mapToFnE := Lean.mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) allFlatE
    let matFnsFlatNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_flat_eq"
    addKernelEqThm matFnsFlatNm tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE .one
    let fnsEqPrf := Lean.mkApp6 (Lean.mkConst ``Eq.trans [2])
      tys.listFnTy
      (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) mapToFnE srcFnsE
      (Lean.mkConst matFnsFlatNm)
      (Lean.mkApp4 (Lean.mkConst ``map_toFn_eq_of_reify_eq)
        srcFnsE allFlatE (Lean.mkConst wfThmName) (Lean.mkConst flatEqName))
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    let fnsEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_fns_eq"
    addCertThm fnsEqNm
      (Lean.mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE) srcFnsE)
      fnsEqPrf
    let mkLam := Lean.Expr.lam `fs tys.listFnTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.Expr.bvar 0)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      .default
    let modEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_eq"
    let modEqPrf := Lean.mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[tys.listFnTy, modTy,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, srcFnsE,
        mkLam, Lean.mkConst fnsEqNm]
    addCertThm modEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [2]) modTy matModE srcModE) modEqPrf
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{pfx}Cert"
    addCertDef certNm certTy certVal false
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}Cert_code_eq") certCodeTy certCodePrf

/-- Assemble a `DirectCertGen` certificate on `targetModName` (e.g. `srcMod.inlinePlan plan`)
using a pre-proved `fnsEqName : MatMod.fns = targetMod.fns` theorem (`<= std3`). -/
def emitDirectAssembleWithFnsEq (planNs : Lean.Name) (pfx : String) (shardOf : Nat → Lean.Name)
    (targName ctxName isaName ext0Name targetModName fnsEqName : Lean.Name)
    (raBytes maxBound : Nat) (groups : List (Nat × Nat)) : CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let tys := mkCertTypes
  let targE := Lean.mkConst targName
  let ctxE := Lean.mkConst ctxName
  let isaE := Lean.mkConst isaName
  let ext0E := Lean.mkConst ext0Name
  let raE := Lean.mkNatLit raBytes
  let maxBE := Lean.mkNatLit maxBound
  let nXE := Lean.mkNatLit 0
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let matNs := planNs ++ Lean.Name.mkSimple s!"{pfx}Mat"
  let matModE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}MatMod")
  let allHintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllHints")
  let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
  let allBndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllBnds")
  let srcModE := Lean.mkConst targetModName
  liftCoreM do
    let mut gEqNames : Array Lean.Name := #[]
    let mut gExtNames : Array Lean.Name := #[]
    let mut gExtsLo : Array Lean.Expr := #[]
    let mut gFns : Array Lean.Expr := #[]
    let mut gHints : Array Lean.Expr := #[]
    let mut gCodes : Array Lean.Expr := #[]
    let mut gBnds : Array Lean.Expr := #[]
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
            listDirTy tys.listBoundsTy curC curB))
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (matNs ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{idx}")
        let cmE := Lean.mkConst (shardOf idx ++ Lean.Name.mkSimple s!"{pfx}_cm{idx}")
        curPrf := Lean.mkAppN (Lean.mkConst ``compileModuleGenDirectAux_cons)
          #[ctxE, isaE, raE, exitsNil, nXE, extE, fC, curFs, hE, curHs, cE, curC, bE, curB,
            cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[ctxE, isaE, raE, extLo, exitsNil, nXE, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      let gEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_eq"
      addCertThm gEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let revd := Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy revd extLo
      let gExtNm := ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_ext_next"
      addKernelEqThm gExtNm tys.listExtTy nextLhs extHi .zero
      gEqNames := gEqNames.push gEqNm
      gExtNames := gExtNames.push gExtNm
      gExtsLo := gExtsLo.push extLo
      gFns := gFns.push gfC
      gHints := gHints.push ghC
      gCodes := gCodes.push gcC
      gBnds := gBnds.push gbC
    let nG := gEqNames.size
    let mut accFs := gFns[nG - 1]!
    let mut accHs := gHints[nG - 1]!
    let mut accC := gCodes[nG - 1]!
    let mut accB := gBnds[nG - 1]!
    let mut accPrf := Lean.mkConst gEqNames[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let eqG := Lean.mkConst gEqNames[gIdx]!
      let extNextG := Lean.mkConst gExtNames[gIdx]!
      let extLo := gExtsLo[gIdx]!
      let extHi := gExtsLo[gIdx + 1]!
      let gf := gFns[gIdx]!
      let gh := gHints[gIdx]!
      let gc := gCodes[gIdx]!
      let gb := gBnds[gIdx]!
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let extExpr := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy
        (Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy
          (Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
            tys.fnTy bndPairTy extPairTy zipLam gf gb))
        extLo
      let pred := Lean.Expr.lam `e tys.listExtTy
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy
          (Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
            #[ctxE, isaE, raE, Lean.Expr.bvar 0, exitsNil, nXE, accFs, accHs])
          (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
            (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
              listDirTy tys.listBoundsTy accC accB)))
        .default
      let extSym := Lean.mkApp4 (Lean.mkConst ``Eq.symm [.one]) tys.listExtTy extExpr extHi extNextG
      let accPrfRew := Lean.mkApp6 (Lean.mkConst ``Eq.ndrec [.zero, .one])
        tys.listExtTy extHi pred accPrf extExpr extSym
      accPrf := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux_append)
        #[ctxE, isaE, raE, exitsNil, nXE, extLo, gf, accFs, gh, accHs, gc, accC, gb, accB,
          eqG, accPrfRew]
      accFs := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) tys.fnTy gf accFs
      accHs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) hintsTy gh accHs
      accC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accC
      accB := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) bndPairTy gb accB
    let dirLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
      #[ctxE, isaE, raE, ext0E, exitsNil, nXE,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, allHintsE]
    let dirRhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
      prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
        allCodeE allBndsE)
    let dirEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_direct_eq"
    addCertThm dirEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy dirLhs dirRhs) accPrf
    let bleLam := Lean.Expr.lam `q bndPairTy
      (Lean.mkApp2 (Lean.mkConst ``Nat.ble)
        (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
          (Lean.Expr.bvar 0))
        maxBE)
      .default
    let allCheckE := Lean.mkApp3 (Lean.mkConst ``List.all [.zero]) bndPairTy allBndsE bleLam
    let allCheckNm := ns ++ Lean.Name.mkSimple s!"{pfx}All_bnds_all_true"
    addKernelEqThm allCheckNm (Lean.mkConst ``Bool) allCheckE (Lean.mkConst ``Bool.true) .zero
    let matCertTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE]
    let matCertVal := Lean.mkAppN (Lean.mkConst ``directCertGenOfAllBle)
      #[targE, ctxE, matModE, ext0E, exitsNil, nXE, maxBE,
        allHintsE, allCodeE, allBndsE, Lean.mkConst dirEqNm, Lean.mkConst allCheckNm]
    let matCertNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatCert"
    addCertDef matCertNm matCertTy matCertVal false
    let srcFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    let mkLam := Lean.Expr.lam `fs tys.listFnTy
      (Lean.mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.Expr.bvar 0)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.externs) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.exits) srcModE)
        (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.rodata) srcModE))
      .default
    let modEqNm := ns ++ Lean.Name.mkSimple s!"{pfx}MatMod_eq"
    let modEqPrf := Lean.mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[tys.listFnTy, modTy,
        Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) matModE, srcFnsE,
        mkLam, Lean.mkConst fnsEqName]
    addCertThm modEqNm (Lean.mkApp3 (Lean.mkConst ``Eq [2]) modTy matModE srcModE) modEqPrf
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE]
    let certVal := Lean.mkAppN (Lean.mkConst ``castDirectCertGenModule)
      #[targE, ctxE, matModE, srcModE, ext0E, exitsNil, nXE, maxBE,
        Lean.mkConst matCertNm, Lean.mkConst modEqNm]
    let certNm := ns ++ Lean.Name.mkSimple s!"{pfx}Cert"
    addCertDef certNm certTy certVal false
    let certCodeE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.DirectCertGen.code)
      #[targE, ctxE, srcModE, ext0E, exitsNil, nXE, maxBE, Lean.mkConst certNm]
    let certCodeTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) listDirTy certCodeE allCodeE
    let certCodePrf := Lean.mkApp2 (Lean.mkConst ``List.append_nil [.zero]) dirTy allCodeE
    addCertThm (ns ++ Lean.Name.mkSimple s!"{pfx}Cert_code_eq") certCodeTy certCodePrf

end

end LeanQbeTest.T.Lk3cFullKernelAssemble
