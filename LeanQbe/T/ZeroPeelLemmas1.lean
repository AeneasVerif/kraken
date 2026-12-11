module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.ZeroPeelLemmasBase
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Helper Lemmas for `LeanQbe.T.ZeroPeel` (Part 1)

Syntactic/semantic infrastructure for Section 1 (`shiftTFlat` & contexts), Section 2 (`letBindTup`
& `inlineJump0`), Section 3 (`peelSingle`), byte/memory store-chain lemmas, and WF/WP of
`mkStoreChain` / `mkWideBody` / `mkWideWrapper`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap

namespace ZeroPeel

/-! ## Stack, `pushTup`, `wfCheck`, and `shiftTFlat` helpers -/

export TFlatShiftKit (denoteArgs_nil_eq denoteArgs_cons_eq
  wfCheck_let_eq wfCheck_roAddr_eq wfCheck_load_eq wfCheck_store_eq wfCheck_call_eq
  wfCheck_callTable_eq wfCheck_stackalloc_eq wfCheck_jnz_eq
  wfCheck_group_eq wfCheckB_cons_eq wfCheck_jump_eq wfCheck_ret_eq wfCheck_exit_eq
  wfCheck_hlt_eq wfCheckB_nil_eq
  denote_let_eq denote_roAddr_eq denote_load_eq denote_store_eq denote_call_eq
  denote_callTable_eq denote_stackalloc_eq denote_jnz_eq
  denote_group_eq denoteB_cons_eq denote_jump_eq denote_ret_eq denote_exit_eq
  denote_hlt_eq denoteB_nil_eq
  pushTypes_nil_eq pushTypes_cons_eq pushTup_nil_eq pushTup_cons_eq
  listGet?_nil_eq listGet?_cons_zero_eq listGet?_cons_succ_eq
  pushTup_append pushTypes_append pushTypes_length CtxTypes_length CtxTypes_append
  listGet?_append_mid_lt listGet?_append_mid_ge lookupV_append_mid
  lookupL_append_mid_lt lookupL_append_mid_ge lookupL_append_drop
  denoteArg_shiftArgAbove denoteArgs_shiftTupAbove
  checkArg_shiftArgAbove checkArgs_shiftTupAbove
  wfCheck_shiftTFlat wfCheck_shiftTBlocks denote_shiftTFlat denoteB_shiftTBlocks
  callsOk_shiftTFlat callsOkB_shiftTBlocks
  wfCheck_shiftLabelsTFlat wfCheckB_shiftLabelsTBlocks
  denote_shiftLabelsTFlat denoteB_shiftLabelsTBlocks
  callsOk_shiftLabelsTFlat callsOkB_shiftLabelsTBlocks)

public theorem wp_call_eq {Γ : Env} {rs as bs : List Ty} {hint : InlineHint} {Q : Post rs}
    {X : XPost} {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} :
    wp Γ Q X (.call f (hint := hint) args k) m =
      ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
        (∀ r m', P r m' → wp Γ Q X (k r) m') ∧
        (∀ g cs xs m', E g cs xs m' → X g cs xs m') := rfl

/-! ## `letBindTup` lemmas -/

public theorem denoteArgs_singleton_eq {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} (a : Arg K t) :
    denoteArgs vs (ts := [t]) (a, ()) =
      match denoteArg vs a with
      | some a' => some (a', ())
      | none => none := by
  rw [denoteArgs_cons_eq (ts := []), denoteArgs_nil_eq]
  cases denoteArg vs a <;> rfl

public theorem wfCheck_letBindTup {rs : List Ty} {D : List (List Ty)} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (GAcc GBase : List Ty) → (cont : TFlat rs) →
    checkArgs GBase args = true →
    cont.wfCheck (pushTypes ts (GAcc ++ GBase)) D = true →
    (letBindTup args GAcc.length cont).wfCheck (GAcc ++ GBase) D = true
  | [], (), _, _, _, _, hcont => hcont
  | t :: ts, (a, args), GAcc, GBase, cont, hargs, hcont => by
    dsimp only [checkArgs] at hargs; rw [Bool.and_eq_true] at hargs
    have ha : checkArg (GAcc ++ GBase) t (shiftArgAbove 0 GAcc.length a) = true :=
      (checkArg_shiftArgAbove [] GAcc GBase t a).trans hargs.1
    dsimp only [letBindTup]
    rw [wfCheck_let_eq]
    dsimp only [op1, checkArgs]; rw [Bool.and_true, ha, Bool.true_and]
    rw [pushTypes_cons_eq] at hcont ⊢
    rw [← List.cons_append] at hcont
    exact wfCheck_letBindTup args (t :: GAcc) GBase cont hargs.2 hcont

public theorem denote_letBindTup_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (acc vsBase : List ((t : Ty) × Val t)) →
    (ls : List ((ts : List Ty) × Cont ts)) → (cont : TFlat rs) → (m : Mem 64) →
    {valArgs : Tup (Arg Val) ts} → denoteArgs vsBase args = some valArgs →
    wp Γ Q X (denote Val Cont cont (pushTup (vals valArgs) (acc ++ vsBase)) ls) m →
    wp Γ Q X (denote Val Cont (letBindTup args acc.length cont) (acc ++ vsBase) ls) m
  | [], (), _, _, _, _, _, _, _, hwp => hwp
  | t :: ts, (a, args), acc, vsBase, ls, cont, m, valArgs, hargs, hwp => by
    rw [denoteArgs_cons_eq] at hargs
    cases hda : denoteArg vsBase a with
    | none => rw [hda] at hargs; cases hargs
    | some av =>
      cases hdr : denoteArgs vsBase args with
      | none => rw [hda, hdr] at hargs; cases hargs
      | some rest =>
        rw [hda, hdr] at hargs
        cases hargs
        have ha' : denoteArg (acc ++ vsBase) (shiftArgAbove 0 acc.length a) = some av :=
          (denoteArg_shiftArgAbove [] acc vsBase a).trans hda
        dsimp only [letBindTup]
        rw [denote_let_eq]
        dsimp only [op1]
        rw [denoteArgs_singleton_eq, ha']
        dsimp only
        rw [wp_let]
        dsimp only [Op.wp]; rw [OpCode.wp_copy]
        dsimp only [vals, pushTup] at hwp ⊢
        rw [← List.cons_append] at hwp
        exact denote_letBindTup_wp args (⟨t, av.val⟩ :: acc) vsBase ls cont m hdr hwp

/-! ## `lfp` unrolling and `inlineJump0` / `peelSingle` correctness -/

private theorem diagV_zip : {ts : List Ty} → (xs : Tup Val ts) → {G : Ctx Val Val} → DiagV G →
    DiagV (xs.zip xs ++ G)
  | [], (), _, hG => hG
  | _ :: _, (x, xs), _, hG => fun p hp => by
    simp only [Tup.zip, List.cons_append, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact diagV_zip xs hG p hp

public theorem lfp_unroll_single {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val Val} {D : Ctx Cont Cont}
    {bodies : Tup Cont [ts0] → Blocks Val Cont rs [ts0]}
    (hG : DiagV G) (hD : MonoD D)
    (hwf : ∀ Js₁ Js₂ : Tup Cont [ts0], WfB G (Js₁.zip Js₂ ++ D) (bodies Js₁) (bodies Js₂)) :
    ∀ (xs : Tup Val ts0) (m : Mem 64),
      (lfp Γ Q X bodies).1 xs m → wp Γ Q X ((bodies (lfp Γ Q X bodies)).get .here xs) m := by
  let JsStar := lfp Γ Q X bodies
  let JStep : Tup Cont [ts0] :=
    (fun xs m' => wp Γ Q X ((bodies JsStar).get .here xs) m', ())
  have hclStar := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD hwf
  rw [closed_iff] at hclStar
  have hle : ∀ xs m', JStep.1 xs m' → JsStar.1 xs m' := fun xs m' hs => hclStar .here xs m' hs
  have hclStep : Closed Γ Q X (bodies JStep) JStep := by
    rw [closed_iff]
    intro _ i xs m' hb
    cases i with
    | here =>
      have hwfb := hwf JStep JsStar
      have hm : MonoD (JStep.zip JsStar ++ D) := by
        intro p hp
        simp only [Tup.zip, List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact fun xs' m'' h => hle xs' m'' h
        · exact hD p hp
      have hrel := hwfb.get .here xs xs
      exact wp_label_mono hrel (diagV_zip xs hG) hm m' hb
    | there i => exact nomatch i
  intro xs m h
  exact lfp_le hclStep .here xs m h

public theorem wfCheck_inlineJump0 {rs : List Ty} {ts0 : List Ty} {G : List Ty}
    {D : List (List Ty)} {body : TFlat rs}
    (hbody : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true) :
    (k : TFlat rs) → {GLocal : List Ty} →
      hasGroup k = false →
      k.wfCheck (GLocal ++ G) (ts0 :: D) = true →
      (inlineJump0 body ts0 GLocal.length k).wfCheck (GLocal ++ G) (ts0 :: D) = true
  | .let_ (ts := ts) op k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_let_eq, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_let_eq, Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := pushTypes ts GLocal) hg
      (by rw [← pushTypes_append]; exact hk.2)
    rw [← pushTypes_append, pushTypes_length] at hrec; exact hrec
  | .roAddr _ k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    dsimp only [inlineJump0, TFlat.wfCheck] at hk ⊢
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := i64 :: GLocal) hg
      (by rw [List.cons_append]; exact hk)
    rw [List.length_cons, List.cons_append] at hrec; exact hrec
  | .load t a k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_load_eq, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_load_eq, Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := t :: GLocal) hg
      (by rw [List.cons_append]; exact hk.2)
    rw [List.length_cons, List.cons_append] at hrec; exact hrec
  | .store v a k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_store_eq, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_store_eq, Bool.and_eq_true]
    exact ⟨hk.1, wfCheck_inlineJump0 hbody k hg hk.2⟩
  | .call f bs args k _, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_call_eq, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_call_eq, Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := pushTypes bs GLocal) hg
      (by rw [← pushTypes_append]; exact hk.2)
    rw [← pushTypes_append, pushTypes_length] at hrec; exact hrec
  | .callTable tbl bs idx args k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := pushTypes bs GLocal) hg
      (by rw [← pushTypes_append]; exact hk.2)
    rw [← pushTypes_append, pushTypes_length] at hrec; exact hrec
  | .stackalloc size align ts b k, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have hrec := wfCheck_inlineJump0 hbody k (GLocal := pushTypes ts GLocal) hg
      (by rw [← pushTypes_append]; exact hk.2)
    rw [← pushTypes_append, pushTypes_length] at hrec; exact hrec
  | .jnz c t e, GLocal, hg, hk => by
    dsimp only [hasGroup] at hg; rw [Bool.or_eq_false_iff] at hg
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
    dsimp only [inlineJump0]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hk.1.1, wfCheck_inlineJump0 hbody t hg.1 hk.1.2⟩,
      wfCheck_inlineJump0 hbody e hg.2 hk.2⟩
  | .jump (ts := ts) j args, GLocal, _, hk => by
    dsimp only [inlineJump0]
    split
    · split
      · next h =>
        subst h
        rw [wfCheck_jump_eq, Bool.and_eq_true] at hk
        refine wfCheck_letBindTup args [] (GLocal ++ G) _ hk.2 ?_
        have hsh := wfCheck_shiftTFlat (pushTypes ts []) GLocal G (ts :: D) body
        rw [pushTypes_length, List.length_nil, Nat.zero_add,
          ← pushTypes_append, ← pushTypes_append] at hsh
        rw [List.nil_append] at hsh ⊢
        rw [hsh]; exact hbody
      · exact hk
    · exact hk
  | .ret _, _, _, hk => hk
  | .exit _ _, _, _, hk => hk
  | .hlt, _, _, hk => hk
  | .group _ _, _, hg, _ => by dsimp only [hasGroup] at hg; cases hg

public theorem castListTy_self {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases listTyDecEq ts ts with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

public theorem inlineJump0_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hvs : CtxTypes G vs) (hls : CtxTypes D ls)
    {body : TFlat rs} {JStar : Cont ts0}
    (hUnroll : ∀ xs m, JStar xs m →
      wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨ts0, JStar⟩ :: ls)) m) :
    (k : TFlat rs) → {GLocal : List Ty} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
      CtxTypes GLocal vsLocal →
      hasGroup k = false →
      k.wfCheck (GLocal ++ G) (ts0 :: D) = true →
      wp Γ Q X (denote Val Cont k (vsLocal ++ vs) (⟨ts0, JStar⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont (inlineJump0 body ts0 GLocal.length k)
        (vsLocal ++ vs) (⟨ts0, JStar⟩ :: ls)) m
  | .let_ (ts := ts) op k, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_let_eq, Bool.and_eq_true] at hk
    have hargs := denoteArgs_isSome_of_checkArgs (CtxTypes_append hvLoc hvs) hk.1
    cases hda : denoteArgs (vsLocal ++ vs) op.args with
    | none => rw [hda] at hargs; cases hargs
    | some args' =>
      rw [denote_let_eq, hda, wp_let] at hwp
      dsimp only [inlineJump0]
      rw [denote_let_eq, hda, wp_let]
      refine Op.wp_mono (fun res hr => ?_) hwp
      have hrec := inlineJump0_wp hvs hls hUnroll k (GLocal := pushTypes ts GLocal)
        (vsLocal := pushTup res vsLocal) (CtxTypes.push res hvLoc) hg
        (by rw [← pushTypes_append]; exact hk.2) (by rw [← pushTup_append]; exact hr)
      rw [pushTypes_length, ← pushTup_append] at hrec; exact hrec
  | .roAddr _ _, _, _, _, _, _, _, hwp => False.elim hwp
  | .load t a k, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_load_eq, Bool.and_eq_true] at hk
    have ha := denoteArg_isSome_of_checkArg (CtxTypes_append hvLoc hvs) hk.1
    cases hda : denoteArg (vsLocal ++ vs) a with
    | none => rw [hda] at ha; cases ha
    | some a' =>
      rw [denote_load_eq, hda, wp_load] at hwp
      rcases hwp with ⟨v, hv, hk_wp⟩
      dsimp only [inlineJump0]
      rw [denote_load_eq, hda, wp_load]
      refine ⟨v, hv, ?_⟩
      have hrec := inlineJump0_wp hvs hls hUnroll k (GLocal := t :: GLocal)
        (vsLocal := ⟨t, v⟩ :: vsLocal) (.cons hvLoc) hg
        (by rw [List.cons_append]; exact hk.2) (by rw [List.cons_append]; exact hk_wp)
      rw [List.length_cons, List.cons_append] at hrec; exact hrec
  | .store v a k, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
    have hct := CtxTypes_append hvLoc hvs
    have hv := denoteArg_isSome_of_checkArg hct hk.1.1
    have ha := denoteArg_isSome_of_checkArg hct hk.1.2
    cases hdv : denoteArg (vsLocal ++ vs) v with
    | none => rw [hdv] at hv; cases hv
    | some v' =>
      cases hda : denoteArg (vsLocal ++ vs) a with
      | none => rw [hda] at ha; cases ha
      | some a' =>
        rw [denote_store_eq, hdv, hda, wp_store] at hwp
        dsimp only [inlineJump0]
        rw [denote_store_eq, hdv, hda, wp_store]
        exact ⟨hwp.1, inlineJump0_wp hvs hls hUnroll k hvLoc hg hk.2 hwp.2⟩
  | .call f bs args k _, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_call_eq, Bool.and_eq_true] at hk
    have hargs := denoteArgs_isSome_of_checkArgs (CtxTypes_append hvLoc hvs) hk.1
    cases hda : denoteArgs (vsLocal ++ vs) args with
    | none => rw [hda] at hargs; cases hargs
    | some args' =>
      rw [denote_call_eq, hda, wp_call_eq] at hwp
      rcases hwp with ⟨P, E, hG', hP, hE⟩
      dsimp only [inlineJump0]
      rw [denote_call_eq, hda, wp_call_eq]
      refine ⟨P, E, hG', fun res m' hres => ?_, hE⟩
      have hrec := inlineJump0_wp hvs hls hUnroll k (GLocal := pushTypes bs GLocal)
        (vsLocal := pushTup res vsLocal) (CtxTypes.push res hvLoc) hg
        (by rw [← pushTypes_append]; exact hk.2)
        (by rw [← pushTup_append]; exact hP res m' hres)
      rw [pushTypes_length, ← pushTup_append] at hrec; exact hrec
  | .callTable tbl bs idx args k, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
    have hidx := denoteArg_isSome_of_checkArg (CtxTypes_append hvLoc hvs) hk.1.1
    have hargs := denoteArgs_isSome_of_checkArgs (CtxTypes_append hvLoc hvs) hk.1.2
    cases hdi : denoteArg (vsLocal ++ vs) idx with
    | none => rw [hdi] at hidx; cases hidx
    | some idx' =>
      cases hda : denoteArgs (vsLocal ++ vs) args with
      | none => rw [hda] at hargs; cases hargs
      | some args' =>
        rw [denote_callTable_eq, hdi, hda] at hwp
        dsimp only [wp] at hwp
        rcases hwp with ⟨f, hf, P, E, hG', hP, hE⟩
        dsimp only [inlineJump0]
        rw [denote_callTable_eq, hdi, hda]
        dsimp only [wp]
        refine ⟨f, hf, P, E, hG', fun res m' hres => ?_, hE⟩
        have hrec := inlineJump0_wp hvs hls hUnroll k (GLocal := pushTypes bs GLocal)
          (vsLocal := pushTup res vsLocal) (CtxTypes.push res hvLoc) hg
          (by rw [← pushTypes_append]; exact hk.2)
          (by rw [← pushTup_append]; exact hP res m' hres)
        rw [pushTypes_length, ← pushTup_append] at hrec; exact hrec
  | .stackalloc size align ts b k, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at hk
    rw [denote_stackalloc_eq] at hwp
    dsimp only [inlineJump0]
    rw [denote_stackalloc_eq]
    dsimp only [wp] at hwp ⊢
    refine ⟨hwp.1, fun p bs hal hlen m_all hsep done hd₂ =>
      hwp.2 p bs hal hlen m_all hsep done fun res m_out ⟨m', hm', hkr⟩ =>
        hd₂ res m_out ⟨m', hm', ?_⟩⟩
    have hrec := inlineJump0_wp hvs hls hUnroll k (GLocal := pushTypes ts GLocal)
      (vsLocal := pushTup res vsLocal) (CtxTypes.push res hvLoc) hg
      (by rw [← pushTypes_append]; exact hk.2) (by rw [← pushTup_append]; exact hkr)
    rw [pushTypes_length, ← pushTup_append] at hrec; exact hrec
  | .jnz c t e, GLocal, vsLocal, m, hvLoc, hg, hk, hwp => by
    dsimp only [hasGroup] at hg; rw [Bool.or_eq_false_iff] at hg
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
    have hc := denoteArg_isSome_of_checkArg (CtxTypes_append hvLoc hvs) hk.1.1
    cases hdc : denoteArg (vsLocal ++ vs) c with
    | none => rw [hdc] at hc; cases hc
    | some c' =>
      rw [denote_jnz_eq, hdc, wp_jnz] at hwp
      dsimp only [inlineJump0]
      rw [denote_jnz_eq, hdc, wp_jnz]
      exact ⟨fun h => inlineJump0_wp hvs hls hUnroll t hvLoc hg.1 hk.1.2 (hwp.1 h),
        fun h => inlineJump0_wp hvs hls hUnroll e hvLoc hg.2 hk.2 (hwp.2 h)⟩
  | .jump (ts := ts) j args, GLocal, vsLocal, m, hvLoc, _, hk, hwp => by
    dsimp only [inlineJump0]
    cases j with
    | zero =>
      rw [ite_eq_left (by decide)]
      split
      · next h =>
        subst h
        rw [wfCheck_jump_eq, Bool.and_eq_true] at hk
        have hargs := denoteArgs_isSome_of_checkArgs (CtxTypes_append hvLoc hvs) hk.2
        cases hda : denoteArgs (vsLocal ++ vs) args with
        | none => rw [hda] at hargs; cases hargs
        | some args' =>
          rw [denote_jump_eq, hda] at hwp
          dsimp only [lookupL, listGet?] at hwp
          rw [castListTy_self] at hwp
          dsimp only at hwp
          rw [wp_jump] at hwp
          rw [← CtxTypes_length hvLoc]
          refine denote_letBindTup_wp args [] (vsLocal ++ vs) (⟨ts, JStar⟩ :: ls) _ m hda ?_
          have hsh := denote_shiftTFlat Val Cont body (pushTup (vals args') []) vsLocal vs
            (⟨ts, JStar⟩ :: ls)
          rw [pushTup_length, List.length_nil, Nat.zero_add] at hsh
          rw [pushTup_append (vals args') [] (vsLocal ++ vs), hsh,
            ← pushTup_append (vals args') [] vs]
          exact hUnroll (vals args') m hwp
      · exact hwp
    | succ _ => exact hwp
  | .ret _, _, _, _, _, _, _, hwp => hwp
  | .exit _ _, _, _, _, _, _, _, hwp => hwp
  | .hlt, _, _, _, _, _, _, hwp => hwp
  | .group _ _, _, _, _, _, hg, _, _ => by dsimp only [hasGroup] at hg; cases hg

public theorem wfCheck_peelSingle {cfg : ZeroPeelConfig} {rs ts0 : List Ty}
    {G : List Ty} {D : List (List Ty)} {body k g : TFlat rs}
    (hb : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hk : k.wfCheck G (ts0 :: D) = true)
    (hp : peelSingle cfg ts0 body k = some g) :
    g.wfCheck G D = true := by
  dsimp only [peelSingle] at hp
  split at hp
  · next hcond =>
    cases hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hhg : hasGroup k = false := hcond.1.2
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq]
    dsimp only [pushTypes]; rw [Bool.and_true, Bool.and_eq_true]
    exact ⟨hb, wfCheck_inlineJump0 hb k (GLocal := []) hhg hk⟩
  · cases hp

public theorem ctx_diagV_of_vs {vs : List ((t : Ty) × Val t)} :
    DiagV (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs) := by
  intro p hp
  rcases List.mem_map.1 hp with ⟨⟨t, v⟩, _, rfl⟩
  rfl

public theorem ctx_monoD_of_ls {ls : List ((ts : List Ty) × Cont ts)} :
    MonoD (List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) := by
  intro p hp
  rcases List.mem_map.1 hp with ⟨_, _, rfl⟩
  exact fun _ _ h => h

public theorem ctxRel_refl_vs {V : Ty → Type} {vs : List ((t : Ty) × V t)} :
    CtxRel (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs) vs vs := by
  induction vs with
  | nil => exact .nil
  | cons _ _ ih =>
    exact .cons List.mem_cons_self (CtxRel.mono (fun _ => List.mem_cons_of_mem _) ih)

public theorem ctxRel_refl_ls {L : List Ty → Type} {ls : List ((ts : List Ty) × L ts)} :
    CtxRel (List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) ls ls := by
  induction ls with
  | nil => exact .nil
  | cons _ _ ih =>
    exact .cons List.mem_cons_self (CtxRel.mono (fun _ => List.mem_cons_of_mem _) ih)

public theorem peelSingle_wp {cfg : ZeroPeelConfig} {Γ : Env} {rs ts0 : List Ty}
    {Q : Post rs} {X : XPost} {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hvs : CtxTypes G vs) (hls : CtxTypes D ls)
    {body k g : TFlat rs} {m : Mem 64}
    (hkWf : k.wfCheck G (ts0 :: D) = true)
    (hp : peelSingle cfg ts0 body k = some g)
    (hSrc : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont g vs ls) m := by
  dsimp only [peelSingle] at hp
  split at hp
  · next hcond =>
    cases hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hhg : hasGroup k = false := hcond.1.2
    let bodies : Tup Cont [ts0] → Blocks Val Cont rs [ts0] := fun Js =>
      denoteB Val Cont (.cons body .nil) vs (pushTup Js ls)
    let kSrc : Tup Cont [ts0] → Expr Val Cont rs := fun Js =>
      denote Val Cont k vs (pushTup Js ls)
    let kPeel : Tup Cont [ts0] → Expr Val Cont rs := fun Js =>
      denote Val Cont (inlineJump0 body ts0 0 k) vs (pushTup Js ls)
    have hG := ctx_diagV_of_vs (vs := vs)
    have hD := ctx_monoD_of_ls (ls := ls)
    have hwfB : ∀ Js₁ Js₂ : Tup Cont [ts0],
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
          (bodies Js₁) (bodies Js₂) := fun Js₁ Js₂ =>
      denoteB_wf (.cons body .nil) ctxRel_refl_vs (ctxRel_pushTup Js₁ Js₂ ctxRel_refl_ls)
    have hwfKSrc : ∀ Js₁ Js₂ : Tup Cont [ts0],
        Wf (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
          (kSrc Js₁) (kSrc Js₂) := fun Js₁ Js₂ =>
      denote_wf k ctxRel_refl_vs (ctxRel_pushTup Js₁ Js₂ ctxRel_refl_ls)
    have hwfKPeel : ∀ Js₁ Js₂ : Tup Cont [ts0],
        Wf (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
          (kPeel Js₁) (kPeel Js₂) := fun Js₁ Js₂ =>
      denote_wf (inlineJump0 body ts0 0 k) ctxRel_refl_vs (ctxRel_pushTup Js₁ Js₂ ctxRel_refl_ls)
    rw [denote_group_eq] at hSrc
    rw [denote_group_eq]
    change wp Γ Q X (.group bodies kSrc) m at hSrc
    change wp Γ Q X (.group bodies kPeel) m
    rw [wp_group_iff hG hD hwfB hwfKSrc] at hSrc
    rw [wp_group_iff hG hD hwfB hwfKPeel]
    let JsStar := lfp Γ Q X bodies
    have hUnroll : ∀ xs m', JsStar.1 xs m' →
        wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨ts0, JsStar.1⟩ :: ls)) m' :=
      fun xs m' hj => lfp_unroll_single hG hD hwfB xs m' hj
    exact inlineJump0_wp hvs hls hUnroll k (GLocal := []) (vsLocal := []) .nil hhg hkWf hSrc
  · cases hp

/-! ## Byte-splatting & `Mem.storeBytes` algebra -/

private theorem toBytes_toInt_eq_toNat (n : Nat) (v : BitVec (8 * n)) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : Int) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  have hlt := v.isLt
  have hc := BitVec.toInt_eq_toNat_cond v
  have hp : ((2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := by push_cast; rfl
  rw [← hp]
  split at hc
  · rw [hc]
  · rw [hc]
    have hmod :
        ((v.toNat : Int) - ((2 ^ (8 * n) : Nat) : Int)) % ((2 ^ (8 * n) : Nat) : Int) =
          (v.toNat : Int) % ((2 ^ (8 * n) : Nat) : Int) := by
      have h1 : (v.toNat : Int) - ((2 ^ (8 * n) : Nat) : Int) =
          (v.toNat : Int) + (-1) * ((2 ^ (8 * n) : Nat) : Int) := by omega
      rw [h1, Int.add_mul_emod_self_right]
    rw [hmod]

private theorem toBytes_add (a b : Nat) (x : Nat) :
    Int.toBytes (a + b) (x : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b ((x / 256 ^ a : Nat) : Int) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [Int.toBytes]
    congr 1
    have hd : ((x : Int) / 256) = ((x / 256 : Nat) : Int) := by omega
    rw [hd, ih (x / 256), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

private theorem toBytes_add_mul (a b x y : Nat) (hx : x < 2 ^ (8 * a)) :
    Int.toBytes (a + b) ((x + 2 ^ (8 * a) * y : Nat) : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b (y : Int) := by
  have hp : 256 ^ a = 2 ^ (8 * a) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [toBytes_add, hp]
  congr 1
  · rw [← Int.toBytes_emod a ((x + 2 ^ (8 * a) * y : Nat) : Int), ← Int.toBytes_emod a (x : Int)]
    congr 1
    simp only [Int.take]
    have hpz : ((2 ^ (8 * a) : Nat) : Int) = (2 : Int) ^ (8 * a) := by push_cast; rfl
    rw [← hpz]
    push_cast
    rw [Int.add_mul_emod_self_left]
  · have hd : (x + 2 ^ (8 * a) * y) / 2 ^ (8 * a) = y := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx]; omega
    rw [hd]

private theorem nat_lor_two_mul (a b : Nat) :
    a ||| (2 * b) = 2 * ((a / 2) ||| b) + a % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * b) / 2 = b := by omega
    have h2 : (2 * ((a / 2) ||| b) + a % 2) / 2 = (a / 2) ||| b := by omega
    rw [h1, h2, Nat.testBit_or]

private theorem nat_lor_shiftLeft (k x y : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + 2 ^ k * y := by
  induction k generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hsh : y <<< (k + 1) = 2 * (y <<< k) := by rw [Nat.shiftLeft_succ, Nat.mul_comm]
    rw [hsh, nat_lor_two_mul, ih (x / 2) y (by rw [Nat.pow_succ] at hx; omega)]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    omega

private theorem dupHalf_toNat_eq (k : Nat) (x : BitVec 64)
    (hk : 2 * (8 * k) ≤ 64) (hx : x.toNat < 2 ^ (8 * k)) :
    (x ||| (x <<< (8 * k))).toNat = x.toNat + 2 ^ (8 * k) * x.toNat := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hpow : 2 ^ (2 * (8 * k)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hpow2 : (2 ^ (8 * k)) * (2 ^ (8 * k)) = 2 ^ (2 * (8 * k)) := by
    rw [← Nat.pow_add, Nat.two_mul]
  have hsh : x.toNat <<< (8 * k) = 2 ^ (8 * k) * x.toNat := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have hsh_lt : x.toNat <<< (8 * k) < 2 ^ 64 := by
    rw [hsh]
    calc 2 ^ (8 * k) * x.toNat < 2 ^ (8 * k) * 2 ^ (8 * k) :=
          Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide))
      _ = 2 ^ (2 * (8 * k)) := hpow2
      _ ≤ 2 ^ 64 := hpow
  rw [Nat.mod_eq_of_lt hsh_lt, nat_lor_shiftLeft (8 * k) x.toNat x.toNat hx]

private theorem dupHalf_toNat_lt (k : Nat) (x : BitVec 64)
    (hk : 2 * (8 * k) ≤ 64) (hx : x.toNat < 2 ^ (8 * k)) :
    (x ||| (x <<< (8 * k))).toNat < 2 ^ (2 * (8 * k)) := by
  rw [dupHalf_toNat_eq k x hk hx]
  have hpow2 : 2 ^ (2 * (8 * k)) = 2 ^ (8 * k) * 2 ^ (8 * k) := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [hpow2]
  have h1 : x.toNat + 2 ^ (8 * k) * x.toNat < 2 ^ (8 * k) + 2 ^ (8 * k) * x.toNat :=
    Nat.add_lt_add_right hx _
  calc x.toNat + 2 ^ (8 * k) * x.toNat < 2 ^ (8 * k) * (x.toNat + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ 2 ^ (8 * k) * 2 ^ (8 * k) := Nat.mul_le_mul_left _ hx

private theorem toBytes_bv64_mod (m : Nat) (hm : 8 * m ≤ 64) (x : BitVec 64) :
    Int.toBytes m x.toInt = Int.toBytes m (x.toNat : Int) := by
  rw [← Int.toBytes_emod m x.toInt, ← Int.toBytes_emod m (x.toNat : Int)]
  congr 1
  simp only [Int.take]
  have hc := BitVec.toInt_eq_toNat_cond x
  have hd : ((2 : Int) ^ (8 * m)) ∣ ((2 ^ 64 : Nat) : Int) := by
    refine ⟨(2 : Int) ^ (64 - 8 * m), ?_⟩
    have h1 : (2 : Int) ^ (8 * m) * (2 : Int) ^ (64 - 8 * m) = (2 : Int) ^ 64 := by
      rw [← Int.pow_add, Nat.add_sub_cancel' hm]
    exact_mod_cast h1.symm
  split at hc
  · rw [hc]
  · rw [hc]
    obtain ⟨q, hq⟩ := hd
    have heq : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) =
        (x.toNat : Int) + (-q) * ((2 : Int) ^ (8 * m)) := by
      rw [hq, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_comm q]
    rw [heq, Int.add_mul_emod_self_right]

private theorem dupHalf_toBytes (k : Nat) (x : BitVec 64)
    (hk : 2 * (8 * k) ≤ 64) (hx : x.toNat < 2 ^ (8 * k)) :
    Int.toBytes (2 * k) (x ||| (x <<< (8 * k))).toInt =
      Int.toBytes k x.toInt ++ Int.toBytes k x.toInt := by
  let y := x ||| (x <<< (8 * k))
  have hy_nat : y.toNat = x.toNat + 2 ^ (8 * k) * x.toNat := dupHalf_toNat_eq k x hk hx
  have hy_bv : Int.toBytes (2 * k) y.toInt = Int.toBytes (2 * k) (y.toNat : Int) :=
    toBytes_bv64_mod (2 * k) (by omega) y
  have hx_bv : Int.toBytes k x.toInt = Int.toBytes k (x.toNat : Int) :=
    toBytes_bv64_mod k (by omega) x
  rw [hy_bv, hy_nat, show 2 * k = k + k by omega, toBytes_add_mul k k x.toNat x.toNat hx, hx_bv]

private theorem setWidth64_toNat_lt {n : Nat} (hn : n ≤ 64) (v : BitVec n) :
    (v.setWidth 64).toNat < 2 ^ n := by
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt
    (Nat.pow_le_pow_right (by decide) hn))]
  exact v.isLt

private theorem toBytes_setWidth64_eq {n k : Nat} (hn : n ≤ 64) (hmul : 8 * k = n) (v : BitVec n) :
    Int.toBytes k (v.setWidth 64).toInt = Int.toBytes k v.toInt := by
  subst hmul
  rw [toBytes_toInt_eq_toNat k v, toBytes_bv64_mod k hn (v.setWidth 64)]
  have hsw : (v.setWidth 64).toNat = v.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt
      (Nat.pow_le_pow_right (by decide) hn))]
  rw [hsw]

private theorem list_append_eq {α : Type} (xs ys : List α) : xs.append ys = xs ++ ys := rfl

public theorem splatVal64_spec {t : Ty} (v : Val t) {shift : Nat} {fill64 : BitVec 64}
    (h : splatVal64 v = some (shift, fill64)) :
    shift ≤ 3 ∧ t.bytes = 2 ^ shift ∧ (8 >>> shift) * t.bytes = 8 ∧
    Int.toBytes 8 fill64.toInt =
      List.flatten (List.replicate (8 >>> shift)
        (Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt)) := by
  dsimp only [splatVal64] at h
  split at h
  · next v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hx1 : (v.setWidth 64).toNat < 2 ^ 8 := setWidth64_toNat_lt (by decide) v
    have h8 := dupHalf_toBytes 1 (v.setWidth 64) (by decide) hx1
    have hx2_lt : ((v.setWidth 64) ||| ((v.setWidth 64) <<< 8)).toNat < 2 ^ 16 :=
      dupHalf_toNat_lt 1 (v.setWidth 64) (by decide) hx1
    have h16 := dupHalf_toBytes 2 ((v.setWidth 64) ||| ((v.setWidth 64) <<< 8)) (by decide) hx2_lt
    have hx4_lt : (((v.setWidth 64) ||| ((v.setWidth 64) <<< 8)) |||
        (((v.setWidth 64) ||| ((v.setWidth 64) <<< 8)) <<< 16)).toNat < 2 ^ 32 :=
      dupHalf_toNat_lt 2 _ (by decide) hx2_lt
    have h32 := dupHalf_toBytes 4 _ (by decide) hx4_lt
    have hb1 : Int.toBytes 1 (v.setWidth 64).toInt = Int.toBytes 1 v.toInt :=
      toBytes_setWidth64_eq (n := 8) (k := 1) (by decide) rfl v
    have hb1' : Int.toBytes (Ty.bits 8).bytes ((toBits (.bits 8) v).setWidth
        (8 * (Ty.bits 8).bytes)).toInt = Int.toBytes 1 v.toInt := rfl
    refine ⟨by decide, rfl, by decide, ?_⟩
    change Int.toBytes (2 * 4) _ = _
    rw [h32, h16, h8, hb1, ← hb1']
    simp only [show (8 >>> 0 : Nat) = 8 by decide, List.replicate, List.flatten, list_append_eq,
      List.append_assoc, List.append_nil]
  · next v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hx2 : (v.setWidth 64).toNat < 2 ^ 16 := setWidth64_toNat_lt (by decide) v
    have h16 := dupHalf_toBytes 2 (v.setWidth 64) (by decide) hx2
    have hx4_lt : ((v.setWidth 64) ||| ((v.setWidth 64) <<< 16)).toNat < 2 ^ 32 :=
      dupHalf_toNat_lt 2 (v.setWidth 64) (by decide) hx2
    have h32 := dupHalf_toBytes 4 _ (by decide) hx4_lt
    have hb2 : Int.toBytes 2 (v.setWidth 64).toInt = Int.toBytes 2 v.toInt :=
      toBytes_setWidth64_eq (n := 16) (k := 2) (by decide) rfl v
    have hb2' : Int.toBytes (Ty.bits 16).bytes ((toBits (.bits 16) v).setWidth
        (8 * (Ty.bits 16).bytes)).toInt = Int.toBytes 2 v.toInt := rfl
    refine ⟨by decide, rfl, by decide, ?_⟩
    change Int.toBytes (2 * 4) _ = _
    rw [h32, h16, hb2, ← hb2']
    simp only [show (8 >>> 1 : Nat) = 4 by decide, List.replicate, List.flatten, list_append_eq,
      List.append_assoc, List.append_nil]
  · next v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hx4 : (v.setWidth 64).toNat < 2 ^ 32 := setWidth64_toNat_lt (by decide) v
    have h32 := dupHalf_toBytes 4 (v.setWidth 64) (by decide) hx4
    have hb4 : Int.toBytes 4 (v.setWidth 64).toInt = Int.toBytes 4 v.toInt :=
      toBytes_setWidth64_eq (n := 32) (k := 4) (by decide) rfl v
    have hb4' : Int.toBytes (Ty.bits 32).bytes ((toBits (.bits 32) v).setWidth
        (8 * (Ty.bits 32).bytes)).toInt = Int.toBytes 4 v.toInt := rfl
    refine ⟨by decide, rfl, by decide, ?_⟩
    change Int.toBytes (2 * 4) _ = _
    rw [h32, hb4, ← hb4']
    simp only [show (8 >>> 2 : Nat) = 2 by decide, List.replicate, List.flatten, list_append_eq,
      List.append_nil]
  · next v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by decide, rfl, by decide, ?_⟩
    simp only [show (8 >>> 3 : Nat) = 1 by decide, List.replicate, List.flatten, list_append_eq,
      List.append_nil, Ty.bytes, toBits]
    rfl
  · cases h

private theorem union_assoc (m₁ m₂ m₃ : Mem 64) :
    (m₁.union m₂).union m₃ = m₁.union (m₂.union m₃) := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  open scoped MemGrind in grind

public theorem storeBytes_nil (m : Mem 64) (a : BitVec 64) :
    m.storeBytes a [] = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  open scoped MemGrind in grind [mem_storeBytes_def, list_At_nil_getElem?]

public theorem storeBytes_append (m : Mem 64) (a : BitVec 64) (bs1 bs2 : List UInt8)
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    (m.storeBytes a bs1).storeBytes (a + BitVec.ofNat 64 bs1.length) bs2 =
      m.storeBytes a (bs1 ++ bs2) := by
  simp only [mem_storeBytes_def, union_assoc, ← List.At_append bs1 bs2 a hlen]

public theorem storeMem_eq_storeBytes (m : Mem 64) (t : Ty) (a : BitVec 64) (v : Val t) :
    storeMem m t a v =
      m.storeBytes a (Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt) := by
  dsimp only [storeMem]; rw [mem_storeInt_def]

private theorem list_mapM_some_iff {α β : Type} (f : α → Option β) :
    (xs : List α) → (∃ rs, List.mapM f xs = some rs) ↔ ∀ x ∈ xs, (f x).isSome = true
  | [] => by simp
  | x :: xs => by
    constructor
    · rintro ⟨rs, hrs⟩ y hy
      cases hfx : f x with
      | none =>
        have hnone : List.mapM f (x :: xs) = none := by simp [List.mapM_cons, hfx]
        simp [hnone] at hrs
      | some v =>
        simp only [List.mapM_cons, hfx, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.bind_eq_some_iff] at hrs
        rcases hrs with ⟨rest, hrest, _⟩
        cases hy with
        | head => simp [hfx]
        | tail _ hy => exact (list_mapM_some_iff f xs).1 ⟨rest, hrest⟩ y hy
    · intro h
      have hx := h x List.mem_cons_self
      cases hfx : f x with
      | none => simp [hfx] at hx
      | some v =>
        obtain ⟨rest, hrest⟩ :=
          (list_mapM_some_iff f xs).2 (fun y hy => h y (List.mem_cons_of_mem _ hy))
        exact ⟨v :: rest, by simp [List.mapM_cons, hfx, hrest]⟩

public theorem storeOk_iff_forall_mem (m : Mem 64) (t : Ty) (a : BitVec 64) :
    storeOk m t a ↔ ∀ j < t.bytes, (m.get? (a + BitVec.ofNat 64 j)).isSome = true := by
  have h1 : storeOk m t a ↔ ∃ bs, m.loadBytes a t.bytes = some bs := by
    constructor
    · rintro ⟨i, hi⟩
      simp only [mem_loadInt_def, Option.map_eq_some_iff] at hi
      exact ⟨hi.choose, hi.choose_spec.1⟩
    · rintro ⟨bs, hbs⟩
      exact ⟨Int.ofBytes bs, by simp [mem_loadInt_def, hbs]⟩
  have hlb : m.loadBytes a t.bytes =
      List.mapM (fun j => m.get? (a + BitVec.ofNat 64 j)) (List.range t.bytes) := by
    simp [mem_loadBytes_def, List.mapM_map, Function.comp_def]
  rw [h1, hlb, list_mapM_some_iff]
  constructor
  · intro hall j hj; exact hall j (List.mem_range.2 hj)
  · intro hall j hj; exact hall j (List.mem_range.1 hj)

private theorem get?_storeBytes_isSome_of_all_mem (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hmem : ∀ j < bs.length, (m.get? (a + BitVec.ofNat 64 j)).isSome = true) (k : BitVec 64) :
    ((m.storeBytes a bs).get? k).isSome = (m.get? k).isSome := by
  open scoped MemGrind in
  grind [mem_storeBytes_def, mem_At_iff, Std.ExtHashMap.getElem?_eq_none,
    Std.ExtHashMap.mem_iff_isSome_getElem?]

public theorem storeOk_storeBytes_iff (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hmem : ∀ j < bs.length, (m.get? (a + BitVec.ofNat 64 j)).isSome = true)
    (u : Ty) (b : BitVec 64) :
    storeOk (m.storeBytes a bs) u b ↔ storeOk m u b := by
  simp only [storeOk_iff_forall_mem, get?_storeBytes_isSome_of_all_mem m a bs hmem]

public theorem storeOk_storeMem_iff (m : Mem 64) (t : Ty) (a : BitVec 64) (v : Val t)
    (hOk : storeOk m t a) (u : Ty) (b : BitVec 64) :
    storeOk (storeMem m t a v) u b ↔ storeOk m u b := by
  rw [storeOk_iff_forall_mem] at hOk
  rw [storeMem_eq_storeBytes]
  exact storeOk_storeBytes_iff m a _ (by simpa [Int.toBytes_length] using hOk) u b

public theorem storeOk_split_8 (m : Mem 64) (t : Ty) (ptr0 : BitVec 64)
    (unrollN k64 : Nat) (hk64 : k64 * t.bytes = 8) (ht_pos : 0 < t.bytes)
    (hScalar : ∀ j < unrollN * k64, storeOk m t (ptr0 + BitVec.ofNat 64 (t.bytes * j))) :
    ∀ r < unrollN, storeOk m i64 (ptr0 + BitVec.ofNat 64 (8 * r)) := by
  intro r hr
  rw [storeOk_iff_forall_mem]
  intro b hb
  change b < 8 at hb
  let j := k64 * r + b / t.bytes
  let rem := b % t.bytes
  have hdiv_lt : b / t.bytes < k64 := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm, hk64]
    exact hb
  have hj_lt : j < unrollN * k64 := by
    calc j = k64 * r + b / t.bytes := rfl
      _ < k64 * r + k64 := Nat.add_lt_add_left hdiv_lt _
      _ = k64 * (r + 1) := by rw [Nat.mul_succ]
      _ ≤ k64 * unrollN := Nat.mul_le_mul_left k64 hr
      _ = unrollN * k64 := Nat.mul_comm _ _
  have hrem_lt : rem < t.bytes := Nat.mod_lt b ht_pos
  have hS := (storeOk_iff_forall_mem m t (ptr0 + BitVec.ofNat 64 (t.bytes * j))).1
    (hScalar j hj_lt) rem hrem_lt
  have hidx : 8 * r + b = t.bytes * j + rem := by
    have hdm : t.bytes * (b / t.bytes) + rem = b := Nat.div_add_mod b t.bytes
    calc 8 * r + b = (k64 * t.bytes) * r + b := by rw [hk64]
      _ = t.bytes * (k64 * r) + (t.bytes * (b / t.bytes) + rem) := by
          rw [Nat.mul_comm k64 t.bytes, Nat.mul_assoc, hdm]
      _ = t.bytes * (k64 * r + b / t.bytes) + rem := by rw [Nat.mul_add, Nat.add_assoc]
  have haddr : (ptr0 + BitVec.ofNat 64 (8 * r)) + BitVec.ofNat 64 b =
      (ptr0 + BitVec.ofNat 64 (t.bytes * j)) + BitVec.ofNat 64 rem := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hidx]
  exact haddr ▸ hS

private theorem list_replicate_add {α : Type} (n m : Nat) (x : α) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

public theorem flatten_replicate_flatten {α : Type} (n k : Nat) (xs : List α) :
    List.flatten (List.replicate n (List.flatten (List.replicate k xs))) =
      List.flatten (List.replicate (n * k) xs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (n * k) k,
      list_replicate_add, List.flatten_append]

/-! ## Symbolic loop-body analysis & `widenFillSingle` proofs -/

public theorem array_getElem!_append_left {α : Type} [Inhabited α] (a b : Array α) (i : Nat)
    (hi : i < a.size) : (a ++ b)[i]! = a[i]! := by
  have hi2 : i < (a ++ b).size := by simp [Array.size_append]; omega
  rw [getElem!_pos (a ++ b) i hi2, getElem!_pos a i hi, Array.getElem_append_left hi]

public theorem array_getElem!_push_last {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a ++ #[x])[a.size]! = x := by
  have hi : a.size < (a ++ #[x]).size := by simp
  rw [getElem!_pos (a ++ #[x]) a.size hi, Array.getElem_append_right (Nat.le_refl _)]
  simp

public theorem array_getElem!_append_right {α : Type} [Inhabited α] (a b : Array α) (i : Nat)
    (hle : a.size ≤ i) (hlt : i < a.size + b.size) : (a ++ b)[i]! = b[i - a.size]! := by
  have hi : i < (a ++ b).size := by simp [Array.size_append]; exact hlt
  have hb : i - a.size < b.size := by omega
  rw [getElem!_pos (a ++ b) i hi, getElem!_pos b (i - a.size) hb, Array.getElem_append_right hle]

public theorem evalSymOp_len (env : Array Sym64) {ts : List Ty} (op : Op K ts) :
    (evalSymOp env op).length = ts.length := by
  dsimp only [evalSymOp]
  cases evalSymOp1 env op <;> cases ts with
  | nil => rfl
  | cons _ ts' => cases ts' <;> simp only [List.length_map] <;> rfl

public theorem denoteArgs_pair_eq {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2) :
    denoteArgs vs (ts := [t1, t2]) (a, b, ()) =
      match denoteArg vs a, denoteArg vs b with
      | some a', some b' => some (a', b', ())
      | _, _ => none := by
  rw [denoteArgs_cons_eq (ts := [t2]), denoteArgs_singleton_eq]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

public theorem checkArgs_pair_eq (G : List Ty) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2) :
    checkArgs G (ts := [t1, t2]) (a, b, ()) = (checkArg G t1 a && checkArg G t2 b) := by
  dsimp only [checkArgs]; rw [Bool.and_true]

public theorem lookupV_append_drop {V : Ty → Type} :
    (vsLocal vsRest : List ((t : Ty) × V t)) → (t : Ty) → (idx : Nat) →
    vsLocal.length ≤ idx →
    lookupV (vsLocal ++ vsRest) t idx = lookupV vsRest t (idx - vsLocal.length)
  | [], _, _, _, _ => rfl
  | _ :: vsLocal, _, _, 0, hi => by simp at hi
  | _ :: vsLocal, vsRest, t, idx + 1, hi => by
    have h1 : idx + 1 - (vsLocal.length + 1) = idx - vsLocal.length := by omega
    rw [List.length_cons, h1]
    exact lookupV_append_drop vsLocal vsRest t idx (Nat.le_of_succ_le_succ hi)

public theorem listGet?_append_drop {α : Type} :
    (GLocal GRest : List α) → (idx : Nat) → GLocal.length ≤ idx →
    listGet? (GLocal ++ GRest) idx = listGet? GRest (idx - GLocal.length)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, hi => by simp at hi
  | _ :: GLocal, GRest, idx + 1, hi => by
    have h1 : idx + 1 - (GLocal.length + 1) = idx - GLocal.length := by omega
    rw [List.length_cons, h1]
    exact listGet?_append_drop GLocal GRest idx (Nat.le_of_succ_le_succ hi)


/-! ## WF of Wide Store Chain & Wrapper (`mkStoreChain`, `mkWideBody`, `mkWideWrapper`) -/

public theorem wfCheck_tArgShift (GLocal GOuter : List Ty) {t : Ty} (a : Arg K t) :
    checkArg (GLocal ++ GOuter) t (tArgShift GLocal.length a) = checkArg GOuter t a := by
  simpa [tArgShift] using checkArg_shiftArgAbove [] GLocal GOuter t a

public theorem wfCheck_mkStoreChainGoRest {rs : List Ty} (fill64 : BitVec 64)
    (stepK : Nat) (DOuter : List (List Ty)) :
    (remStores m curIDepth : Nat) → (GLocal : List Ty) →
    1 ≤ m →
    listGet? GLocal (m - 1) = some i64 →
    listGet? GLocal curIDepth = some i64 →
    (mkStoreChainGoRest (rs := rs) fill64 stepK m remStores curIDepth).wfCheck
      GLocal ([i64] :: DOuter) = true
  | 0, m, curIDepth, GLocal, _, _, hi => by
    dsimp only [mkStoreChainGoRest, op2]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hci : checkArg GLocal i64 (.var curIDepth) = true := by
      dsimp only [checkArg]; rw [hi]; rfl
    refine ⟨⟨hci, rfl⟩, ?_⟩
    rw [wfCheck_jump_eq]; dsimp only [pushTypes, checkArgs, checkArg, listGet?]
    rw [Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, rfl⟩
  | r + 1, m, curIDepth, GLocal, hm, hp, hi => by
    dsimp only [mkStoreChainGoRest, op2]
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hcp : checkArg GLocal i64 (.var (m - 1)) = true := by
      dsimp only [checkArg]; rw [hp]; rfl
    refine ⟨⟨hcp, rfl⟩, ?_⟩
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨rfl, by dsimp only [checkArg, pushTypes, listGet?]; rfl⟩, ?_⟩
    have hm1 : 1 ≤ m + 1 := by omega
    have hp1 : listGet? (pushTypes [i64] GLocal) ((m + 1) - 1) = some i64 := by
      have hm_eq : (m + 1) - 1 = (m - 1) + 1 := by omega
      rw [pushTypes_cons_eq, pushTypes_nil_eq, hm_eq]
      exact hp
    have hi1 : listGet? (pushTypes [i64] GLocal) (curIDepth + 1) = some i64 := by
      rw [pushTypes_cons_eq, pushTypes_nil_eq]
      exact hi
    exact wfCheck_mkStoreChainGoRest fill64 stepK DOuter r (m + 1) (curIDepth + 1)
      (i64 :: GLocal) hm1 hp1 hi1

public theorem wfCheck_mkStoreChain {rs : List Ty} (fill64 : BitVec 64)
    (stepK unrollN iDepth : Nat) (DOuter : List (List Ty)) (GLocal : List Ty)
    (hunroll : 0 < unrollN)
    (hp : listGet? GLocal 0 = some i64) (hi : listGet? GLocal iDepth = some i64) :
    (mkStoreChain (rs := rs) fill64 stepK unrollN iDepth).wfCheck
      GLocal ([i64] :: DOuter) = true := by
  cases unrollN with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [Nat.zero_add]; dsimp only [mkStoreChain]
      rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨rfl, by dsimp only [checkArg]; rw [hp]; rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by dsimp only [checkArg]; rw [hi]; rfl, rfl⟩, ?_⟩
      rw [wfCheck_jump_eq]; dsimp only [pushTypes, checkArgs, checkArg, listGet?]
      rw [Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, rfl⟩
    | succ r =>
      dsimp only [mkStoreChain]
      rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨rfl, by dsimp only [checkArg]; rw [hp]; rfl⟩, ?_⟩
      exact wfCheck_mkStoreChainGoRest fill64 stepK DOuter (r + 1) 1 iDepth GLocal
        (Nat.le_refl _) hp hi

public theorem wfCheck_mkWideBody {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {spec : FillSpec} {unrollN : Nat} (hunroll : 0 < unrollN)
    (hLim : listGet? GOuter 0 = some i64)
    (hBound : checkArg GOuter i64 spec.bound = true)
    (hBase : checkArg GOuter i64 spec.base = true)
    (hOff : spec.off?.all (checkArg GOuter i64) = true) :
    (mkWideBody (rs := rs) spec unrollN).wfCheck
      (pushTypes [i64] GOuter) ([i64] :: [i64] :: [i64] :: DOuter) = true := by
  dsimp only [mkWideBody]
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hlim1 : checkArg (i64 :: GOuter) i64 (.var 1) = true := by
    dsimp only [checkArg, listGet?]; rw [hLim]; rfl
  refine ⟨⟨by dsimp only [checkArg, pushTypes, listGet?]; rfl, hlim1⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hBnd2 : checkArg ([Ty.bool, i64] ++ GOuter) i64 (tArgShift 2 spec.bound) = true := by
    have h2 : ([Ty.bool, i64] : List Ty).length = 2 := rfl
    rw [← h2, wfCheck_tArgShift]; exact hBound
  have hFalse :
      (TFlat.let_ (op2 (.cmp (if spec.isLt then .ult else .ule) (.bits 64) .bool rfl)
        (.var 1) (tArgShift 2 spec.bound))
        (.jnz (.var 0)
          (.jump (ts := [i64]) 1 (.var 2, ()))
          (.jump (ts := [i64]) 2 (.var 2, ()))) : TFlat rs).wfCheck
        ([Ty.bool, i64] ++ GOuter) ([i64] :: [i64] :: [i64] :: DOuter) = true := by
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨by dsimp only [checkArg, listGet?]; rfl, hBnd2⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hJump12 : ∀ j, j = 1 ∨ j = 2 →
        (TFlat.jump (rs := rs) (ts := [i64]) j (.var 2, ())).wfCheck
          ([Ty.bool, Ty.bool, i64] ++ GOuter) ([i64] :: [i64] :: [i64] :: DOuter) = true := by
      intro j hj
      rcases hj with rfl | rfl <;>
        · rw [wfCheck_jump_eq]; dsimp only [listGet?, checkArgs, checkArg]
          rw [Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, rfl⟩
    exact ⟨⟨by dsimp only [checkArg, listGet?]; rfl, hJump12 1 (Or.inl rfl)⟩,
      hJump12 2 (Or.inr rfl)⟩
  refine ⟨⟨by dsimp only [checkArg, pushTypes, listGet?]; rfl, ?_⟩, hFalse⟩
  have hBaseAt : ∀ d idxVar GPre, GPre.length = d → 1 ≤ d →
      checkArg (GPre ++ GOuter) i64 idxVar = true →
      listGet? (GPre ++ GOuter) (d - 1) = some i64 →
      (TFlat.let_ (op2 (.add i64) (tArgShift d spec.base) idxVar)
        (mkStoreChain (rs := rs) spec.fill64
          (unrollN * (8 >>> spec.shift)) unrollN d)).wfCheck
        (GPre ++ GOuter) ([i64] :: [i64] :: [i64] :: DOuter) = true := by
    intro d idxVar GPre hd hd_pos hidx hiPrev
    subst hd
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hbase' : checkArg (GPre ++ GOuter) i64 (tArgShift GPre.length spec.base) = true := by
      rw [wfCheck_tArgShift GPre GOuter spec.base]; exact hBase
    refine ⟨⟨hbase', hidx⟩, ?_⟩
    have hp0 : listGet? (pushTypes [i64] (GPre ++ GOuter)) 0 = some i64 := rfl
    have hi0 : listGet? (pushTypes [i64] (GPre ++ GOuter)) GPre.length = some i64 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : GPre.length ≠ 0)
      rw [hk, Nat.succ_sub_one] at hiPrev
      rw [hk, pushTypes_cons_eq, pushTypes_nil_eq]
      exact hiPrev
    exact wfCheck_mkStoreChain spec.fill64 _ unrollN GPre.length _ (i64 :: GPre ++ GOuter)
      hunroll hp0 hi0
  have hShiftAt : ∀ d idxVar GPre, GPre.length = d → 1 ≤ d →
      checkArg (GPre ++ GOuter) i64 idxVar = true →
      listGet? (GPre ++ GOuter) (d - 1) = some i64 →
      (if (spec.shift == 0) = true then
        TFlat.let_ (op2 (.add i64) (tArgShift d spec.base) idxVar)
          (mkStoreChain (rs := rs) spec.fill64
            (unrollN * (8 >>> spec.shift)) unrollN d)
       else
        TFlat.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 spec.shift)))
          (TFlat.let_ (op2 (.add i64) (tArgShift (d + 1) spec.base) (.var 0))
            (mkStoreChain (rs := rs) spec.fill64
              (unrollN * (8 >>> spec.shift)) unrollN (d + 1)))).wfCheck
        (GPre ++ GOuter) ([i64] :: [i64] :: [i64] :: DOuter) = true := by
    intro d idxVar GPre hd hd_pos hidx hiPrev
    split
    · exact hBaseAt d idxVar GPre hd hd_pos hidx hiPrev
    · rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hidx, rfl⟩, ?_⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hlen1 : (i64 :: GPre).length = d + 1 := by simp [hd]
      have h0 : checkArg ((i64 :: GPre) ++ GOuter) i64 (.var 0) = true := by
        dsimp only [checkArg, listGet?]; rfl
      have hi1 : listGet? ((i64 :: GPre) ++ GOuter) ((d + 1) - 1) = some i64 := by
        rw [hk, Nat.succ_sub_one] at hiPrev
        rw [hk, Nat.add_sub_cancel]
        exact hiPrev
      exact hBaseAt (d + 1) (.var 0) (i64 :: GPre) hlen1 (by omega) h0 hi1
  cases hoff : spec.off? with
  | none =>
    exact hShiftAt 2 (.var 1) [.bool, i64] rfl (by omega)
      (by dsimp only [checkArg, listGet?]; rfl) rfl
  | some off =>
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hvar1 : checkArg ([.bool, i64] ++ GOuter) i64 (.var 1) = true := by
      dsimp only [checkArg, listGet?]; rfl
    have hoff' : checkArg ([.bool, i64] ++ GOuter) i64 (tArgShift 2 off) = true := by
      have h2 : ([.bool, i64] : List Ty).length = 2 := rfl
      rw [← h2, wfCheck_tArgShift]
      simpa [hoff] using hOff
    refine ⟨⟨hvar1, hoff'⟩, ?_⟩
    exact hShiftAt 3 (.var 0) [i64, .bool, i64] rfl (by omega)
      (by dsimp only [checkArg, listGet?]; rfl) rfl

mutual
public theorem wfCheck_inlineJumpTarget {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    (tf : TFlat rs) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    tf.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTarget nextBody ivTy DPre.length GLocal.length tf).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | .let_ (ts := ts) op k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .roAddr _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_roAddr_eq] at h ⊢
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (i64 :: GLocal) DPre h
    rwa [List.length_cons] at hk
  | .load t a k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_load_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (t :: GLocal) DPre h.2
    rwa [List.length_cons] at hk
  | .store v a k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_store_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_inlineJumpTarget nextBody ivTy hNext k GLocal DPre h.2⟩
  | .call f bs args k _, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_call_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .callTable tbl bs idx args k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes bs GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .stackalloc _ _ ts _ k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.2)
    rwa [← pushTypes_append, pushTypes_length] at hk
  | .jnz c t e, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, wfCheck_inlineJumpTarget nextBody ivTy hNext t GLocal DPre h.1.2⟩,
      wfCheck_inlineJumpTarget nextBody ivTy hNext e GLocal DPre h.2⟩
  | .jump (ts := ts) j args, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]
    by_cases hj : (j == DPre.length) = true
    · have hjEq : j = DPre.length := beq_iff_eq.mp hj; subst hjEq
      rw [ite_eq_left hj]
      rw [wfCheck_jump_eq, Bool.and_eq_true, listGet?_append_drop DPre _ DPre.length
        (Nat.le_refl _), Nat.sub_self, listGet?_cons_zero_eq] at h
      dsimp only at h
      have hTs : ts = [ivTy] := by
        cases hdec : listTyDecEq [ivTy] ts with
        | isTrue heq => exact heq.symm
        | isFalse _ => rw [hdec] at h; cases h.1
      rw [dite_eq_left hTs]; subst hTs
      refine wfCheck_letBindTup args [] (GLocal ++ ivTy :: GOuter) _ h.2 ?_
      have hSh := wfCheck_shiftTFlat [ivTy] (GLocal ++ [ivTy]) GOuter
        (DPre ++ [ivTy] :: DOuter) (shiftLabelsTFlat 0 DPre.length nextBody)
      rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
      rw [List.append_assoc] at hSh; simp only [List.singleton_append] at hSh
      rw [List.nil_append, pushTypes_cons_eq, pushTypes_nil_eq, hSh]
      have hShL := wfCheck_shiftLabelsTFlat (ivTy :: GOuter) [] DPre ([ivTy] :: DOuter) nextBody
      rw [List.length_nil, List.nil_append, List.nil_append] at hShL
      rw [hShL]; exact hNext
    · rw [ite_eq_right hj]; exact h
  | .ret _, _, _, h | .exit _ _, _, _, h | .hlt, _, _, h => h
  | .group (sig := sig) bs k, GLocal, DPre, h => by
    dsimp only [inlineJumpTarget]; rw [wfCheck_group_eq, Bool.and_eq_true] at h ⊢
    have hb := wfCheckB_inlineJumpTargetB nextBody ivTy hNext bs GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.1)
    have hk := wfCheck_inlineJumpTarget nextBody ivTy hNext k GLocal (pushTypes sig DPre)
      (by rw [← pushTypes_append]; exact h.2)
    rw [pushTypes_length] at hb hk
    rw [← pushTypes_append] at hb hk
    exact ⟨hb, hk⟩

public theorem wfCheckB_inlineJumpTargetB {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    {GOuter : List Ty} {DOuter : List (List Ty)}
    (hNext : nextBody.wfCheck (ivTy :: GOuter) ([ivTy] :: DOuter) = true) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (GLocal : List Ty) → (DPre : List (List Ty)) →
    bs.wfCheck (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true →
    (inlineJumpTargetB nextBody ivTy DPre.length GLocal.length bs).wfCheck
      (GLocal ++ ivTy :: GOuter) (DPre ++ [ivTy] :: DOuter) = true
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, GLocal, DPre, h => by
    dsimp only [inlineJumpTargetB]; rw [wfCheckB_cons_eq, Bool.and_eq_true] at h ⊢
    have hb := wfCheck_inlineJumpTarget nextBody ivTy hNext b (pushTypes ts GLocal) DPre
      (by rw [← pushTypes_append]; exact h.1)
    rw [pushTypes_length, ← pushTypes_append] at hb
    exact ⟨hb, wfCheckB_inlineJumpTargetB nextBody ivTy hNext bs GLocal DPre h.2⟩
end

public theorem wfCheck_stripJnzTrue {rs : List Ty} :
    (tf : TFlat rs) → (G : List Ty) → (D : List (List Ty)) →
    tf.wfCheck G D = true → (stripJnzTrue tf).wfCheck G D = true
  | .let_ _ k, G, D, h => by
    dsimp only [stripJnzTrue]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_stripJnzTrue k _ D h.2⟩
  | .jnz _ _ _, G, D, h => by
    dsimp only [stripJnzTrue]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.2
  | .roAddr _ _, _, _, h | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _ _, _, _, h
  | .callTable _ _ _ _ _, _, _, h | .stackalloc _ _ _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h
  | .hlt, _, _, h | .group _ _, _, _, h => h

public theorem wfCheck_stripJnzFalse {rs : List Ty} :
    (tf : TFlat rs) → (G : List Ty) → (D : List (List Ty)) →
    tf.wfCheck G D = true → (stripJnzFalse tf).wfCheck G D = true
  | .let_ _ k, G, D, h => by
    dsimp only [stripJnzFalse]; rw [wfCheck_let_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_stripJnzFalse k _ D h.2⟩
  | .jnz _ _ _, G, D, h => by
    dsimp only [stripJnzFalse]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.2
  | .roAddr _ _, _, _, h | .load _ _ _, _, _, h | .store _ _ _, _, _, h | .call _ _ _ _ _, _, _, h
  | .callTable _ _ _ _ _, _, _, h | .stackalloc _ _ _ _ _, _, _, h
  | .jump _ _, _, _, h | .ret _, _, _, h | .exit _ _, _, _, h
  | .hlt, _, _, h | .group _ _, _, _, h => h

public theorem wfCheck_mkDoWhileBody {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {w : Nat} {isLt : Bool} {bound : Arg K (.bits w)} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes [.bits w] GOuter) ([.bits w] :: DOuter) = true)
    (hBnd : checkArg GOuter (.bits w) bound = true) :
    (mkDoWhileBody w isLt bound body).wfCheck
      ([.bits w] ++ GOuter) ([.bits w] :: [.bits w] :: DOuter) = true := by
  dsimp only [mkDoWhileBody]
  have hStep0 : (stripJnzTrue body).wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true :=
    wfCheck_stripJnzTrue body _ _ hBody
  have hStepSh :
      (shiftLabelsTFlat 1 1 (stripJnzTrue body)).wfCheck
        ([] ++ [.bits w] ++ GOuter) ([] ++ [[.bits w]] ++ ([.bits w] :: DOuter)) = true := by
    have hSh := wfCheck_shiftLabelsTFlat ([.bits w] ++ GOuter) [[.bits w]] [[.bits w]] DOuter
      (stripJnzTrue body)
    simp only [List.length_singleton, List.nil_append, List.singleton_append] at hSh ⊢
    exact hSh.trans hStep0
  have hJNext :
      (TFlat.let_ (rs := rs)
        (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl) (.var 0) (tArgShift 1 bound))
        (.jnz (.var 0)
          (.jump (ts := [.bits w]) 0 (.var 1, ()))
          (.jump (ts := [.bits w]) 1 (.var 1, ())))).wfCheck
        ([.bits w] ++ GOuter) ([.bits w] :: [.bits w] :: DOuter) = true := by
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hBnd1 : checkArg ([.bits w] ++ GOuter) (.bits w) (tArgShift 1 bound) = true := by
      have h1 : ([.bits w] : List Ty).length = 1 := rfl
      rw [← h1, wfCheck_tArgShift]; exact hBnd
    have hV0 : checkArg ([.bits w] ++ GOuter) (.bits w) (.var 0) = true := by
      dsimp only [checkArg, listGet?, List.cons_append]
      cases tyDecEq (.bits w) (.bits w) with
      | isTrue _ => rfl | isFalse h => exact absurd rfl h
    refine ⟨⟨hV0, hBnd1⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hJmp : ∀ j, j = 0 ∨ j = 1 →
        (TFlat.jump (rs := rs) (ts := [.bits w]) j (.var 1, ())).wfCheck
          ([Ty.bool, .bits w] ++ GOuter) ([.bits w] :: [.bits w] :: DOuter) = true := by
      intro j hj
      have hV1 : checkArg ([Ty.bool, .bits w] ++ GOuter) (.bits w) (.var 1) = true := by
        dsimp only [checkArg, listGet?, List.cons_append]
        cases tyDecEq (.bits w) (.bits w) with
        | isTrue _ => rfl | isFalse h => exact absurd rfl h
      rcases hj with rfl | rfl <;>
        · rw [wfCheck_jump_eq]; simp only [listGet?, checkArgs, Bool.and_true]
          cases listTyDecEq [.bits w] [.bits w] with
          | isTrue _ => simpa using hV1 | isFalse h => exact absurd rfl h
    exact ⟨⟨by dsimp only [checkArg, listGet?]; rfl, hJmp 0 (Or.inl rfl)⟩, hJmp 1 (Or.inr rfl)⟩
  have hJNext' :
      (TFlat.let_ (rs := rs)
        (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl) (.var 0) (tArgShift 1 bound))
        (.jnz (.var 0)
          (.jump (ts := [.bits w]) 0 (.var 1, ()))
          (.jump (ts := [.bits w]) 1 (.var 1, ())))).wfCheck
        (.bits w :: GOuter) ([.bits w] :: [.bits w] :: DOuter) = true := by
    simpa only [List.singleton_append] using hJNext
  have hStepSh' :
      (shiftLabelsTFlat 1 1 (stripJnzTrue body)).wfCheck
        ([] ++ .bits w :: GOuter) ([] ++ [.bits w] :: [.bits w] :: DOuter) = true := by
    simpa only [List.nil_append, List.singleton_append] using hStepSh
  have hInl := wfCheck_inlineJumpTarget (GOuter := GOuter) (DOuter := [.bits w] :: DOuter)
    _ (.bits w) hJNext' (shiftLabelsTFlat 1 1 (stripJnzTrue body)) [] [] hStepSh'
  simpa only [List.nil_append, List.length_nil, List.singleton_append] using hInl

public theorem wfCheck_mkDoWhileTail {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {w : Nat} {isLt : Bool} {bound : Arg K (.bits w)} {body innerK : TFlat rs}
    (hBody : body.wfCheck (pushTypes [.bits w] GOuter) ([.bits w] :: DOuter) = true)
    (hBnd : checkArg GOuter (.bits w) bound = true)
    (hK : innerK.wfCheck GOuter ([.bits w] :: [.bits w] :: DOuter) = true) :
    (mkDoWhileTail w isLt bound body innerK).wfCheck GOuter DOuter = true := by
  dsimp only [mkDoWhileTail]
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
  refine ⟨wfCheck_stripJnzFalse body _ _ hBody, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
  exact ⟨wfCheck_mkDoWhileBody hBody hBnd, hK⟩

public theorem wfCheck_mkWideWrapper {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {spec : FillSpec} {unrollN : Nat} {initArg : Arg K i64} {body : TFlat rs}
    (hunroll : 0 < unrollN)
    (hInit : checkArg GOuter i64 initArg = true)
    (hBound : checkArg GOuter i64 spec.bound = true)
    (hBase : checkArg GOuter i64 spec.base = true)
    (hOff : spec.off?.all (checkArg GOuter i64) = true)
    (hBody : body.wfCheck (pushTypes [i64] GOuter) ([i64] :: DOuter) = true) :
    (mkWideWrapper (rs := rs) spec unrollN initArg body).wfCheck GOuter DOuter = true := by
  dsimp only [mkWideWrapper]
  have hSh : ∀ (GPre : List Ty) (a : Arg K i64), checkArg GOuter i64 a = true →
      checkArg (GPre ++ GOuter) i64 (tArgShift GPre.length a) = true := fun GPre a ha => by
    rw [wfCheck_tArgShift GPre GOuter a]; exact ha
  have hJmp : ∀ (j : Nat) (GPre : List Ty), j = 0 ∨ j = 1 →
      (TFlat.jump (rs := rs) (ts := [i64]) j (tArgShift GPre.length initArg, ())).wfCheck
        (GPre ++ GOuter) ([i64] :: [i64] :: DOuter) = true := fun j GPre hj => by
    rcases hj with rfl | rfl <;>
      · rw [wfCheck_jump_eq]; dsimp only [listGet?, checkArgs]
        rw [Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, hSh GPre initArg hInit⟩
  refine wfCheck_mkDoWhileTail hBody hBound ?_
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInit, hBound⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by dsimp only [pushTypes, checkArg, listGet?]; rfl, ?_⟩, hJmp 1 [.bool] (Or.inr rfl)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hSh [.bool] spec.bound hBound, hSh [.bool] initArg hInit⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by dsimp only [pushTypes, checkArg, listGet?]; rfl, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by dsimp only [pushTypes, checkArg, listGet?]; rfl, ?_⟩,
    hJmp 0 [.bool, i64, .bool] (Or.inl rfl)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hSh [.bool, i64, .bool] spec.bound hBound, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hBound4 :
      checkArg ([i64, .bool, i64, .bool] ++ GOuter) i64 (tArgShift 4 spec.bound) = true :=
    hSh [i64, .bool, i64, .bool] spec.bound hBound
  have hBase4 : checkArg ([i64, .bool, i64, .bool] ++ GOuter) i64 (tArgShift 4 spec.base) = true :=
    hSh [i64, .bool, i64, .bool] spec.base hBase
  have hOff4 : (spec.off?.map (tArgShift 4)).all
      (checkArg ([i64, .bool, i64, .bool] ++ GOuter) i64) = true := by
    cases hoff : spec.off? with
    | none => rfl
    | some off =>
      dsimp only [Option.map, Option.all]
      exact hSh [i64, .bool, i64, .bool] off (by simpa [hoff] using hOff)
  refine ⟨⟨wfCheck_mkWideBody hunroll rfl hBound4 hBase4 hOff4, rfl⟩, ?_⟩
  rw [wfCheck_jump_eq]; dsimp only [pushTypes, listGet?, checkArgs]
  rw [Bool.and_eq_true, Bool.and_true]
  exact ⟨rfl, hSh [i64, .bool, i64, .bool] initArg hInit⟩

mutual
public theorem callsOk_inlineJumpTarget {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) : (targetL d : Nat) → (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (inlineJumpTarget nextBody ivTy targetL d tf)
  | targetL, d, .let_ (ts := ts) _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + ts.length) k h
  | targetL, d, .roAddr _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + 1) k h
  | targetL, d, .load _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + 1) k h
  | targetL, d, .store _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL d k h
  | targetL, d, .call _ bs _ k _, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .callTable _ bs _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .stackalloc _ _ ts _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + ts.length) k h.2⟩
  | targetL, d, .jnz _ t e, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_inlineJumpTarget nextBody ivTy hNext targetL d t h.1,
      callsOk_inlineJumpTarget nextBody ivTy hNext targetL d e h.2⟩
  | targetL, d, .jump _ _, h => by
    dsimp only [inlineJumpTarget]; split
    · split
      · have hLb : ∀ (ts' : List Ty) (a' : Tup (Arg K) ts') (c' : TFlat rs),
            PassFlatKit.callsOkTF allowed exits c' →
            ∀ (n' : Nat), PassFlatKit.callsOkTF allowed exits (letBindTup a' n' c') := by
          intro ts' a' c' hc' n'
          induction ts' generalizing n' with
          | nil => exact hc'
          | cons _ _ ih =>
            rcases a' with ⟨_, rest⟩; dsimp only [letBindTup]
            simp only [PassFlatKit.callsOkTF_let]; exact ih rest _
        exact hLb _ _ _
          (callsOk_shiftTFlat 1 (d + 1) _ (callsOk_shiftLabelsTFlat 0 targetL nextBody hNext)) 0
      · exact h
    · exact h
  | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | targetL, d, .group (sig := sig) bs k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact callsOkB_inlineJumpTargetB nextBody ivTy hNext (targetL + sig.length) d bs h.1 |>
      fun h1 => ⟨h1, callsOk_inlineJumpTarget nextBody ivTy hNext (targetL + sig.length) d k h.2⟩

public theorem callsOkB_inlineJumpTargetB {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) :
    (targetL d : Nat) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (inlineJumpTargetB nextBody ivTy targetL d bs)
  | _, _, _, .nil, _ => trivial
  | targetL, d, _, .cons (ts := ts) b bs, h => by
    dsimp only [inlineJumpTargetB]; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + ts.length) b h.1,
      callsOkB_inlineJumpTargetB nextBody ivTy hNext targetL d bs h.2⟩
end

public theorem callsOk_stripJnzTrue {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf → PassFlatKit.callsOkTF allowed exits (stripJnzTrue tf)
  | .let_ _ k, h => by
    dsimp only [stripJnzTrue]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzTrue k h
  | .jnz _ _ _, h => by
    dsimp only [stripJnzTrue]; simp only [PassFlatKit.callsOkTF_jnz] at h; exact h.1
  | .roAddr _ _, h | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _ _, h
  | .callTable _ _ _ _ _, h | .stackalloc _ _ _ _ _, h
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

public theorem callsOk_stripJnzFalse {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf → PassFlatKit.callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_stripJnzFalse k h
  | .jnz _ _ _, h => by
    dsimp only [stripJnzFalse]; simp only [PassFlatKit.callsOkTF_jnz] at h; exact h.2
  | .roAddr _ _, h | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _ _, h
  | .callTable _ _ _ _ _, h | .stackalloc _ _ _ _ _, h
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

public theorem callsOk_mkDoWhileBody {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (isLt : Bool) (bound : Arg K (.bits w)) {body : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body) :
    PassFlatKit.callsOkTF allowed exits (mkDoWhileBody w isLt bound body) := by
  dsimp only [mkDoWhileBody]
  exact callsOk_inlineJumpTarget _ (.bits w) (by simp) 0 0 _
    (callsOk_shiftLabelsTFlat 1 1 _ (callsOk_stripJnzTrue body hb))

public theorem callsOk_mkDoWhileTail {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (w : Nat) (isLt : Bool) (bound : Arg K (.bits w)) {body innerK : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hk : PassFlatKit.callsOkTF allowed exits innerK) :
    PassFlatKit.callsOkTF allowed exits (mkDoWhileTail w isLt bound body innerK) := by
  dsimp only [mkDoWhileTail]
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil]
  exact ⟨⟨callsOk_stripJnzFalse body hb, trivial⟩,
    ⟨⟨callsOk_mkDoWhileBody w isLt bound hb, trivial⟩, hk⟩⟩


/-! ## Stack, Tuple & Store-Chain Semantic Helpers -/

public theorem listGet?_eq_getElem? {α : Type} (l : List α) (i : Nat) :
    listGet? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ j => rw [listGet?_cons_succ_eq, List.getElem?_cons_succ]; exact ih j

public theorem castTy_some_eq {f : Ty → Type} :
    {a b : Ty} → {v : f a} → {w : f b} →
    castTy a b v = some w → (⟨a, v⟩ : (t : Ty) × f t) = ⟨b, w⟩
  | .bool, .bool, _, _, h => by cases h; rfl
  | .bits m, .bits n, _, _, h => by
    dsimp only [castTy] at h
    by_cases hmn : m = n
    · subst hmn; rw [dite_eq_left rfl] at h; cases h; rfl
    · rw [dite_eq_right hmn] at h; cases h
  | .float f, .float g, _, _, h => by
    dsimp only [castTy] at h
    by_cases hfg : f = g
    · subst hfg; rw [dite_eq_left rfl] at h; cases h; rfl
    · rw [dite_eq_right hfg] at h; cases h
  | .pair a1 a2, .pair b1 b2, _, _, h => by
    dsimp only [castTy] at h
    cases h1 : tyDecEq a1 b1 with
    | isFalse _ => rw [h1] at h; cases h
    | isTrue ha =>
      cases h2 : tyDecEq a2 b2 with
      | isFalse _ => rw [h1, h2] at h; cases h
      | isTrue hb => subst ha; subst hb; rw [h1, h2] at h; cases h; rfl
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    cases h

public theorem sigma_val_eq {t : Ty} {a b : Val t}
    (h : (⟨t, a⟩ : (t : Ty) × Val t) = ⟨t, b⟩) : a = b := by
  cases h; rfl

public theorem pushTup_eq_append {α : Type} {f : α → Type} {ts : List α}
    (xs : Tup f ts) (acc : List ((x : α) × f x)) :
    pushTup xs acc = pushTup xs [] ++ acc := by
  simpa [List.nil_append] using pushTup_append xs [] acc

public theorem pushTup_append_assoc {α : Type} {f : α → Type} {ts : List α}
    (xs : Tup f ts) (vs1 vs2 : List ((x : α) × f x)) :
    pushTup xs (vs1 ++ vs2) = pushTup xs vs1 ++ vs2 := by
  rw [pushTup_eq_append, pushTup_eq_append xs vs1, List.append_assoc]

public theorem pushTup_length {α : Type} {f : α → Type} :
    ∀ (ts : List α) (xs : Tup f ts) (acc : List ((x : α) × f x)),
      (pushTup xs acc).length = acc.length + ts.length
  | [], _, acc => by cases ‹Tup f []›; rfl
  | _ :: ts, (_, xs), acc => by
    rw [pushTup_cons_eq, pushTup_length ts xs, List.length_cons, List.length_cons]
    omega

public theorem toBytes_length (n : Nat) (z : Int) : (Int.toBytes n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih => dsimp only [Int.toBytes]; rw [List.length_cons, ih]

public theorem length_flatten_replicate {α : Type} (k : Nat) (xs : List α) :
    (List.replicate k xs).flatten.length = k * xs.length := by
  induction k with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

public theorem bv64_shl_add (a b : BitVec 64) (s : Nat) :
    (a + b) <<< s = (a <<< s) + (b <<< s) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]

public theorem bv64_ofNat_shl (j s : Nat) :
    BitVec.ofNat 64 j <<< s = BitVec.ofNat 64 (j * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

public theorem wp_hlt_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (h : wp Γ Q X Expr.hlt m) : False := h


public theorem runScalarMem_step {JLoop : Cont [i64]}
    {t_atom : Ty} {fillAtom : Val t_atom} {sh : Nat} {baseVal bndVal oVal : BitVec 64}
    (hShift : sh ≤ 3) (hBytesEq : t_atom.bytes = 2 ^ sh) (hBytesPos : 0 < t_atom.bytes)
    (hStep : ∀ (i' : BitVec 64) (m' : Mem 64),
      i'.toNat < bndVal.toNat → JLoop (i', ()) m' →
      storeOk m' t_atom (baseVal + ((i' + oVal) <<< sh)) ∧
      JLoop (i' + 1#64, ()) (storeMem m' t_atom (baseVal + ((i' + oVal) <<< sh)) fillAtom))
    (iVal : BitVec 64) (hi : iVal.toNat ≤ bndVal.toNat) (m : Mem 64) (hJ : JLoop (iVal, ()) m) :
    ∀ (k : Nat), k ≤ bndVal.toNat - iVal.toNat → k * t_atom.bytes ≤ 2 ^ 64 →
      let ptr0 := baseVal + ((iVal + oVal) <<< sh)
      let atomBytes :=
        Int.toBytes t_atom.bytes (BitVec.setWidth (8 * t_atom.bytes) (toBits t_atom fillAtom)).toInt
      (∀ (j : Nat), j < k → storeOk m t_atom (ptr0 + BitVec.ofNat 64 (t_atom.bytes * j))) ∧
      JLoop (iVal + BitVec.ofNat 64 k, ()) (m.storeBytes ptr0 (List.replicate k atomBytes).flatten)
  | 0, _, _ =>
    ⟨fun _ hj => by omega, by simpa [storeBytes_nil] using hJ⟩
  | k + 1, hk, hkBnd => by
    dsimp only
    let ptr0 := baseVal + ((iVal + oVal) <<< sh)
    let atomBytes :=
      Int.toBytes t_atom.bytes (BitVec.setWidth (8 * t_atom.bytes) (toBits t_atom fillAtom)).toInt
    have hk' : k ≤ bndVal.toNat - iVal.toNat := by omega
    have hkBnd' : k * t_atom.bytes ≤ 2 ^ 64 := by
      have : k * t_atom.bytes ≤ (k + 1) * t_atom.bytes := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨hOkPrev, hJk⟩ :=
      runScalarMem_step hShift hBytesEq hBytesPos hStep iVal hi m hJ k hk' hkBnd'
    have hiK : (iVal + BitVec.ofNat 64 k).toNat < bndVal.toNat := by
      have hSum : iVal.toNat + k < bndVal.toNat := by omega
      have hLt64 : iVal.toNat + k < 2 ^ 64 := Nat.lt_trans hSum bndVal.isLt
      have hK64 : k < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK64, Nat.mod_eq_of_lt hLt64]
      exact hSum
    obtain ⟨hOkCur, hJNext⟩ := hStep (iVal + BitVec.ofNat 64 k) _ hiK hJk
    have hAtomLen : atomBytes.length = t_atom.bytes := toBytes_length ..
    have hBsLen : (List.replicate k atomBytes).flatten.length = k * t_atom.bytes := by
      rw [length_flatten_replicate, hAtomLen]
    have hAllMapped : ∀ (j : Nat), j < (List.replicate k atomBytes).flatten.length →
        (Std.ExtHashMap.get? m (ptr0 + BitVec.ofNat 64 j)).isSome = true := by
      intro j hj
      rw [hBsLen] at hj
      have hq : j / t_atom.bytes < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr : j % t_atom.bytes < t_atom.bytes := Nat.mod_lt _ hBytesPos
      have hMem := (storeOk_iff_forall_mem m t_atom
        (ptr0 + BitVec.ofNat 64 (t_atom.bytes * (j / t_atom.bytes)))).mp
        (hOkPrev (j / t_atom.bytes) hq) (j % t_atom.bytes) hr
      have hSplit : t_atom.bytes * (j / t_atom.bytes) + j % t_atom.bytes = j :=
        Nat.div_add_mod j t_atom.bytes
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hSplit] at hMem
    have hOkIff := storeOk_storeBytes_iff m ptr0 (List.replicate k atomBytes).flatten hAllMapped
    have hPtrEq : baseVal + (((iVal + BitVec.ofNat 64 k) + oVal) <<< sh) =
        ptr0 + BitVec.ofNat 64 (t_atom.bytes * k) := by
      have hAdd : (iVal + BitVec.ofNat 64 k) + oVal = (iVal + oVal) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) oVal, ← BitVec.add_assoc]
      rw [hAdd, bv64_shl_add, bv64_ofNat_shl, ← hBytesEq, Nat.mul_comm k t_atom.bytes]
      dsimp only [ptr0]; rw [BitVec.add_assoc]
    rw [hPtrEq] at hOkCur hJNext
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hjLt : j < k
      · exact hOkPrev j hjLt
      · have hjEq : j = k := by omega
        subst hjEq
        exact (hOkIff t_atom (ptr0 + BitVec.ofNat 64 (t_atom.bytes * j))).mp hOkCur
    · rw [storeMem_eq_storeBytes] at hJNext
      have hOffset : ptr0 + BitVec.ofNat 64 (t_atom.bytes * k) =
          ptr0 + BitVec.ofNat 64 (List.replicate k atomBytes).flatten.length := by
        rw [hBsLen, Nat.mul_comm]
      have hLenBound :
          (List.replicate k atomBytes).flatten.length + atomBytes.length ≤ 2 ^ 64 := by
        rw [hBsLen, hAtomLen]; rwa [Nat.add_mul, Nat.one_mul] at hkBnd
      rw [hOffset, storeBytes_append _ _ _ _ hLenBound] at hJNext
      have hRep : (List.replicate (k + 1) atomBytes).flatten =
          (List.replicate k atomBytes).flatten ++ atomBytes := by
        rw [list_replicate_add k 1 atomBytes, List.flatten_append]; simp
      have hStepI : (iVal + BitVec.ofNat 64 k) + 1#64 = iVal + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rwa [hRep, ← hStepI]

public theorem bv64_setWidth_toBits (v : BitVec 64) :
    (BitVec.setWidth (8 * (Ty.bits 64).bytes) (toBits (Ty.bits 64) v)).toInt = v.toInt := rfl

public theorem storeMem_i64_prepend_bytes (mem : Mem 64) (p fill64 : BitVec 64) (k : Nat)
    (hk : 8 * (k + 1) ≤ 2 ^ 64) :
    (storeMem mem i64 p fill64).storeBytes (p + BitVec.ofNat 64 8)
      (List.replicate k (Int.toBytes 8 fill64.toInt)).flatten =
    mem.storeBytes p (List.replicate (k + 1) (Int.toBytes 8 fill64.toInt)).flatten := by
  have hi64B : i64.bytes = 8 := rfl
  have hWLen : (Int.toBytes 8 fill64.toInt).length = 8 := toBytes_length ..
  have hRLen : (List.replicate k (Int.toBytes 8 fill64.toInt)).flatten.length = 8 * k := by
    rw [length_flatten_replicate, hWLen, Nat.mul_comm]
  have hLenBound : (Int.toBytes 8 fill64.toInt).length +
      (List.replicate k (Int.toBytes 8 fill64.toInt)).flatten.length ≤ 2 ^ 64 := by
    rw [hWLen, hRLen]; omega
  have hp8 : p + BitVec.ofNat 64 8 =
      p + BitVec.ofNat 64 (Int.toBytes 8 fill64.toInt).length := by rw [hWLen]
  rw [storeMem_eq_storeBytes, bv64_setWidth_toBits, hi64B, hp8,
    storeBytes_append _ _ _ _ hLenBound, List.replicate_succ, List.flatten_cons]

public theorem mkStoreChainGoRest_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fill64 : BitVec 64} {stepK : Nat} {JWide : Cont [i64]} {ptr0 iVal : BitVec 64} :
    ∀ (remStores m curIDepth : Nat) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (mem : Mem 64),
      1 ≤ m → 8 * (remStores + 1) ≤ 2 ^ 64 →
      lookupV vs i64 (m - 1) = some ptr0 → lookupV vs i64 curIDepth = some iVal →
      lookupL ls [i64] 0 = some JWide →
      (∀ (r : Nat), r < remStores → storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * (m + r)))) →
      JWide (iVal + BitVec.ofNat 64 stepK, ())
        (mem.storeBytes (ptr0 + BitVec.ofNat 64 (8 * m))
          (List.replicate remStores (Int.toBytes 8 fill64.toInt)).flatten) →
      wp Γ Q X (denote Val Cont (mkStoreChainGoRest fill64 stepK m remStores curIDepth) vs ls)
        mem
  | 0, m, curIDepth, vs, ls, mem, _, _, _, hI, hL, _, hPost => by
    dsimp only [mkStoreChainGoRest, op2]
    rw [denote_let_eq, denoteArgs_pair_eq]
    have hVar : denoteArg vs (.var curIDepth : Arg K i64) = some (.var iVal) := by
      dsimp only [denoteArg]; rw [hI]
    have hImm : denoteArg vs (.imm (BitVec.ofNat 64 stepK) : Arg K i64) =
        some (.imm (BitVec.ofNat 64 stepK)) := rfl
    rw [hVar, hImm]
    rw [wp_let]; dsimp only [Op.wp, vals]; rw [OpCode.wp_add]
    dsimp only [lift2, vals, Arg.val, pushTup, i64, Ty.hasFloat]
    rw [denote_jump_eq, denoteArgs_singleton_eq]
    have hVar0 : denoteArg (⟨i64, iVal + BitVec.ofNat 64 stepK⟩ :: vs) (.var 0 : Arg K i64) =
        some (.var (iVal + BitVec.ofNat 64 stepK)) := by
      dsimp only [denoteArg, lookupV, listGet?, castTy]; rfl
    rw [hL, hVar0]
    rw [wp_jump]; dsimp only [vals, Arg.val]
    simpa [storeBytes_nil] using hPost
  | r + 1, m, curIDepth, vs, ls, mem, hmGe, hBnd, hPtr, hI, hL, hOk, hPost => by
    dsimp only [mkStoreChainGoRest, op2]
    rw [denote_let_eq, denoteArgs_pair_eq]
    have hImm : denoteArg vs (.imm (BitVec.ofNat 64 (8 * m)) : Arg K i64) =
        some (.imm (BitVec.ofNat 64 (8 * m))) := rfl
    have hVarM : denoteArg vs (.var (m - 1) : Arg K i64) = some (.var ptr0) := by
      dsimp only [denoteArg]; rw [hPtr]
    rw [hVarM, hImm]
    rw [wp_let]; dsimp only [Op.wp, vals]; rw [OpCode.wp_add]
    dsimp only [lift2, vals, Arg.val, pushTup, i64, Ty.hasFloat]
    rw [denote_store_eq]
    have hVar0 : denoteArg (⟨i64, ptr0 + BitVec.ofNat 64 (8 * m)⟩ :: vs) (.var 0 : Arg K i64) =
        some (.var (ptr0 + BitVec.ofNat 64 (8 * m))) := by
      dsimp only [denoteArg, lookupV, listGet?, castTy]; rfl
    have hImmF : denoteArg (⟨i64, ptr0 + BitVec.ofNat 64 (8 * m)⟩ :: vs)
        (.imm fill64 : Arg K i64) = some (.imm fill64) := rfl
    rw [hImmF, hVar0]
    rw [wp_store]; dsimp only [Arg.val]
    have hOk0 : storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * m)) := by
      simpa using hOk 0 (Nat.zero_lt_succ r)
    refine ⟨hOk0, ?_⟩
    let mem₁ := storeMem mem i64 (ptr0 + BitVec.ofNat 64 (8 * m)) fill64
    have hPtr' : lookupV (⟨i64, ptr0 + BitVec.ofNat 64 (8 * m)⟩ :: vs) i64 ((m + 1) - 1) =
        some ptr0 := by
      have hmSub : m = (m - 1) + 1 := by omega
      change lookupV (⟨i64, ptr0 + BitVec.ofNat 64 (8 * m)⟩ :: vs) i64 m = some ptr0
      rw [hmSub]; exact hPtr
    have hOk' : ∀ (r' : Nat), r' < r →
        storeOk mem₁ i64 (ptr0 + BitVec.ofNat 64 (8 * (m + 1 + r'))) := by
      intro r' hr'
      rw [storeOk_storeMem_iff mem i64 (ptr0 + BitVec.ofNat 64 (8 * m)) fill64 hOk0]
      have hR : m + 1 + r' = m + (r' + 1) := by omega
      rw [hR]; exact hOk (r' + 1) (Nat.succ_lt_succ hr')
    have hPost' : JWide (iVal + BitVec.ofNat 64 stepK, ())
        (mem₁.storeBytes (ptr0 + BitVec.ofNat 64 (8 * (m + 1)))
          (List.replicate r (Int.toBytes 8 fill64.toInt)).flatten) := by
      have hPtrNext : ptr0 + BitVec.ofNat 64 (8 * (m + 1)) =
          (ptr0 + BitVec.ofNat 64 (8 * m)) + BitVec.ofNat 64 8 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      rw [hPtrNext]
      dsimp only [mem₁]
      rwa [storeMem_i64_prepend_bytes mem (ptr0 + BitVec.ofNat 64 (8 * m)) fill64 r (by omega)]
    exact mkStoreChainGoRest_wp r (m + 1) (curIDepth + 1) _ ls mem₁
      (by omega) (by omega) hPtr' hI hL hOk' hPost'

public theorem mkStoreChain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fill64 : BitVec 64} {stepK unrollN iDepth : Nat} {JWide : Cont [i64]}
    {ptr0 iVal : BitVec 64} {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} {mem : Mem 64}
    (hunroll : 1 ≤ unrollN) (hBnd : 8 * unrollN ≤ 2 ^ 64)
    (hPtr : lookupV vs i64 0 = some ptr0) (hI : lookupV vs i64 iDepth = some iVal)
    (hL : lookupL ls [i64] 0 = some JWide)
    (hOk : ∀ (r : Nat), r < unrollN → storeOk mem i64 (ptr0 + BitVec.ofNat 64 (8 * r)))
    (hPost : JWide (iVal + BitVec.ofNat 64 stepK, ())
      (mem.storeBytes ptr0 (List.replicate unrollN (Int.toBytes 8 fill64.toInt)).flatten)) :
    wp Γ Q X (denote Val Cont (mkStoreChain fill64 stepK unrollN iDepth) vs ls) mem := by
  cases unrollN with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [Nat.zero_add]; dsimp only [mkStoreChain]
      rw [denote_store_eq]
      have hVar0 : denoteArg vs (.var 0 : Arg K i64) = some (.var ptr0) := by
        dsimp only [denoteArg]; rw [hPtr]
      have hImmF : denoteArg vs (.imm fill64 : Arg K i64) = some (.imm fill64) := rfl
      rw [hImmF, hVar0]
      rw [wp_store]; dsimp only [Arg.val]
      have hOk0 : storeOk mem i64 ptr0 := by simpa using hOk 0 (by omega)
      refine ⟨hOk0, ?_⟩
      dsimp only [op2]
      rw [denote_let_eq, denoteArgs_pair_eq]
      have hVarI : denoteArg vs (.var iDepth : Arg K i64) = some (.var iVal) := by
        dsimp only [denoteArg]; rw [hI]
      have hImmS : denoteArg vs (.imm (BitVec.ofNat 64 stepK) : Arg K i64) =
          some (.imm (BitVec.ofNat 64 stepK)) := rfl
      rw [hVarI, hImmS]
      rw [wp_let]; dsimp only [Op.wp, vals]; rw [OpCode.wp_add]
      dsimp only [lift2, vals, Arg.val, pushTup, i64, Ty.hasFloat]
      rw [denote_jump_eq, denoteArgs_singleton_eq]
      have hVarNew : denoteArg (⟨i64, iVal + BitVec.ofNat 64 stepK⟩ :: vs) (.var 0 : Arg K i64) =
          some (.var (iVal + BitVec.ofNat 64 stepK)) := by
        dsimp only [denoteArg, lookupV, listGet?, castTy]; rfl
      rw [hL, hVarNew]
      rw [wp_jump]; dsimp only [vals, Arg.val]
      have hi64B : i64.bytes = 8 := rfl
      rw [storeMem_eq_storeBytes, bv64_setWidth_toBits, hi64B]
      simpa using hPost
    | succ r =>
      dsimp only [mkStoreChain]
      rw [denote_store_eq]
      have hVar0 : denoteArg vs (.var 0 : Arg K i64) = some (.var ptr0) := by
        dsimp only [denoteArg]; rw [hPtr]
      have hImmF : denoteArg vs (.imm fill64 : Arg K i64) = some (.imm fill64) := rfl
      rw [hImmF, hVar0]
      rw [wp_store]; dsimp only [Arg.val]
      have hOk0 : storeOk mem i64 ptr0 := by simpa using hOk 0 (by omega)
      refine ⟨hOk0, ?_⟩
      let mem₁ := storeMem mem i64 ptr0 fill64
      have hOkRest : ∀ (r' : Nat), r' < r + 1 →
          storeOk mem₁ i64 (ptr0 + BitVec.ofNat 64 (8 * (1 + r'))) := by
        intro r' hr'
        rw [storeOk_storeMem_iff mem i64 ptr0 fill64 hOk0]
        exact hOk (1 + r') (by omega)
      have hPostRest : JWide (iVal + BitVec.ofNat 64 stepK, ())
          (mem₁.storeBytes (ptr0 + BitVec.ofNat 64 (8 * 1))
            (List.replicate (r + 1) (Int.toBytes 8 fill64.toInt)).flatten) := by
        rw [Nat.mul_one]
        dsimp only [mem₁]
        rwa [storeMem_i64_prepend_bytes mem ptr0 fill64 (r + 1) (by omega)]
      exact mkStoreChainGoRest_wp (r + 1) 1 iDepth vs ls mem₁
        (by omega) (by omega) hPtr hI hL hOkRest hPostRest

public theorem wideBody_withBase_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {spec : FillSpec} {unrollN : Nat} {JWide : Cont [i64]} {idxVar : Arg K i64}
    {vsOuter vsLocal : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {baseA idxA : Arg Val i64} {iVal oVal : BitVec 64} {mem : Mem 64}
    (hunroll : 1 ≤ unrollN) (hBnd : unrollN ≤ 64)
    (hLen : vsLocal.length ≥ 1)
    (hBase : denoteArg vsOuter spec.base = some baseA)
    (hIdx : denoteArg (vsLocal ++ vsOuter) idxVar = some idxA)
    (hIdxVal : idxA.val = (iVal + oVal) <<< spec.shift)
    (hI : lookupV (vsLocal ++ vsOuter) i64 (vsLocal.length - 1) = some iVal)
    (hOk : ∀ (r : Nat), r < unrollN →
      storeOk mem i64 ((baseA.val + ((iVal + oVal) <<< spec.shift)) + BitVec.ofNat 64 (8 * r)))
    (hPost : JWide (iVal + BitVec.ofNat 64 (unrollN * (8 >>> spec.shift)), ())
      (mem.storeBytes (baseA.val + ((iVal + oVal) <<< spec.shift))
        (List.replicate unrollN (Int.toBytes 8 spec.fill64.toInt)).flatten)) :
    wp Γ Q X (denote Val Cont
      (TFlat.let_ (op2 (OpCode.add i64) (tArgShift vsLocal.length spec.base) idxVar)
        (mkStoreChain spec.fill64 (unrollN * (8 >>> spec.shift)) unrollN vsLocal.length))
      (vsLocal ++ vsOuter) (⟨[i64], JWide⟩ :: ls)) mem := by
  dsimp only [op2]
  rw [denote_let_eq, denoteArgs_pair_eq]
  have hBaseSh : denoteArg (vsLocal ++ vsOuter) (tArgShift vsLocal.length spec.base) =
      some baseA := by
    have hSh := denoteArg_shiftArgAbove (vsPre := []) vsLocal vsOuter spec.base
    simpa [tArgShift] using hSh.trans hBase
  rw [hBaseSh, hIdx]
  rw [wp_let]; dsimp only [Op.wp, vals]; rw [OpCode.wp_add]
  dsimp only [lift2, pushTup, i64, Ty.hasFloat]; rw [hIdxVal]
  let ptr0 := baseA.val + ((iVal + oVal) <<< spec.shift)
  have hPtr0 : lookupV (⟨i64, ptr0⟩ :: (vsLocal ++ vsOuter)) i64 0 = some ptr0 := by
    dsimp only [lookupV, listGet?, castTy]; rfl
  have hISucc : lookupV (⟨i64, ptr0⟩ :: (vsLocal ++ vsOuter)) i64 vsLocal.length = some iVal := by
    have : vsLocal.length = (vsLocal.length - 1) + 1 := by omega
    rw [this]; exact hI
  have hL0 : lookupL (⟨[i64], JWide⟩ :: ls) [i64] 0 = some JWide := by
    dsimp only [lookupL, listGet?]; exact castListTy_self [i64] JWide
  exact mkStoreChain_wp hunroll (by omega) hPtr0 hISucc hL0 hOk hPost

private theorem zpJumps_group {l : Nat} {rs : List Ty} {sig : List (List Ty)}
    (bs : TBlocks rs sig) (k : TFlat rs) :
    zpJumps l (.group bs k) = zpJumpsB (l + sig.length) bs + zpJumps (l + sig.length) k := rfl

private theorem zpJumpsB_cons {l : Nat} {rs : List Ty} {ts : List Ty} {sig : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig) :
    zpJumpsB l (.cons (ts := ts) b bs) = zpJumps l b + zpJumpsB l bs := rfl

mutual
public theorem wfCheck_unshiftLabelsTFlat {rs : List Ty} (G : List Ty) (ts0 : List Ty)
    (DPre DPost : List (List Ty)) : (tf : TFlat rs) →
    zpJumps DPre.length tf = 0 →
    (unshiftLabelsTFlat DPre.length tf).wfCheck G (DPre ++ DPost) =
      tf.wfCheck G (DPre ++ ts0 :: DPost)
  | .let_ _ k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_let_eq, wfCheck_let_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .roAddr _ k, hz => by
    unfold unshiftLabelsTFlat; dsimp only [TFlat.wfCheck]
    exact wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz
  | .load _ _ k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_load_eq, wfCheck_load_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .store _ _ k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_store_eq, wfCheck_store_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .call _ _ _ k _, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_call_eq, wfCheck_call_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .callTable _ _ _ _ k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_callTable_eq, wfCheck_callTable_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .stackalloc _ _ _ _ k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_stackalloc_eq, wfCheck_stackalloc_eq]
    exact congrArg _ (wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost k hz)
  | .jnz _ t e, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_jnz_eq, wfCheck_jnz_eq]
    have hzt : zpJumps DPre.length t = 0 := by dsimp only [zpJumps] at hz; omega
    have hze : zpJumps DPre.length e = 0 := by dsimp only [zpJumps] at hz; omega
    rw [wfCheck_unshiftLabelsTFlat G ts0 DPre DPost t hzt,
      wfCheck_unshiftLabelsTFlat G ts0 DPre DPost e hze]
  | .jump j _, hz => by
    have hjNe : j ≠ DPre.length := by
      dsimp only [zpJumps] at hz
      intro hEq; simp [hEq] at hz
    unfold unshiftLabelsTFlat
    by_cases hj : DPre.length < j
    · simp only [gt_iff_lt, hj, ↓reduceIte, wfCheck_jump_eq]
      have hGe := listGet?_append_mid_ge DPre [ts0] DPost (j - 1) (by omega)
      rw [show (j - 1) + [ts0].length = j by simp; omega, List.singleton_append] at hGe
      rw [hGe]
    · have hlt : j < DPre.length := by omega
      simp only [gt_iff_lt, hj, ↓reduceIte, wfCheck_jump_eq]
      have hLt := listGet?_append_mid_lt DPre [ts0] DPost j hlt
      rw [List.singleton_append] at hLt
      rw [hLt]
  | .ret _, _ | .exit _ _, _ | .hlt, _ => by unfold unshiftLabelsTFlat; rfl
  | .group (sig := sig) bs k, hz => by
    unfold unshiftLabelsTFlat; rw [wfCheck_group_eq, wfCheck_group_eq]
    have hzb : zpJumpsB (DPre.length + sig.length) bs = 0 := by
      rw [zpJumps_group] at hz; omega
    have hzk : zpJumps (DPre.length + sig.length) k = 0 := by
      rw [zpJumps_group] at hz; omega
    have hb := wfCheckB_unshiftLabelsTBlocks G ts0 (pushTypes sig DPre) DPost bs
      (by rw [pushTypes_length]; exact hzb)
    have hk := wfCheck_unshiftLabelsTFlat G ts0 (pushTypes sig DPre) DPost k
      (by rw [pushTypes_length]; exact hzk)
    rw [pushTypes_length] at hb hk
    rw [pushTypes_append, pushTypes_append, hb, hk]

public theorem wfCheckB_unshiftLabelsTBlocks {rs : List Ty} (G : List Ty) (ts0 : List Ty)
    (DPre DPost : List (List Ty)) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    zpJumpsB DPre.length bs = 0 →
    (unshiftLabelsTBlocks DPre.length bs).wfCheck G (DPre ++ DPost) =
      bs.wfCheck G (DPre ++ ts0 :: DPost)
  | _, .nil, _ => by unfold unshiftLabelsTBlocks; rfl
  | _, .cons b bs, hz => by
    unfold unshiftLabelsTBlocks
    have hzb : zpJumps DPre.length b = 0 := by rw [zpJumpsB_cons] at hz; omega
    have hzbs : zpJumpsB DPre.length bs = 0 := by rw [zpJumpsB_cons] at hz; omega
    rw [wfCheckB_cons_eq, wfCheckB_cons_eq,
      wfCheck_unshiftLabelsTFlat _ ts0 DPre DPost b hzb,
      wfCheckB_unshiftLabelsTBlocks G ts0 DPre DPost bs hzbs]
end

mutual
public theorem denote_unshiftLabelsTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {ts0 : List Ty} (J0 : L ts0) :
    (tf : TFlat rs) → (vs : List ((t : Ty) × V t)) →
    (lsPre lsPost : List ((ts : List Ty) × L ts)) →
    zpJumps lsPre.length tf = 0 →
    denote V L (unshiftLabelsTFlat lsPre.length tf) vs (lsPre ++ lsPost) =
      denote V L tf vs (lsPre ++ ⟨ts0, J0⟩ :: lsPost)
  | .let_ op k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_let_eq, denote_let_eq]
    cases denoteArgs vs op.args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      exact denote_unshiftLabelsTFlat V L J0 k (pushTup res vs) lsPre lsPost hz
  | .roAddr _ k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; dsimp only [denote]
    congr 1; funext v
    exact denote_unshiftLabelsTFlat V L J0 k (⟨i64, v⟩ :: vs) lsPre lsPost hz
  | .load t a k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_load_eq, denote_load_eq]
    cases denoteArg vs a with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext v
      exact denote_unshiftLabelsTFlat V L J0 k (⟨t, v⟩ :: vs) lsPre lsPost hz
  | .store v a k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_store_eq, denote_store_eq,
      denote_unshiftLabelsTFlat V L J0 k vs lsPre lsPost hz]
  | .call f bs args k _, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_call_eq, denote_call_eq]
    cases denoteArgs vs args with
    | none => rfl
    | some _ =>
      dsimp only; congr 1; funext res
      exact denote_unshiftLabelsTFlat V L J0 k (pushTup res vs) lsPre lsPost hz
  | .callTable tbl bs idx args k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_callTable_eq, denote_callTable_eq]
    cases denoteArg vs idx with
    | none => rfl
    | some _ =>
      cases denoteArgs vs args with
      | none => rfl
      | some _ =>
        dsimp only; congr 1; funext res
        exact denote_unshiftLabelsTFlat V L J0 k (pushTup res vs) lsPre lsPost hz
  | .stackalloc size align ts b k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_stackalloc_eq, denote_stackalloc_eq]
    congr 1; funext res
    exact denote_unshiftLabelsTFlat V L J0 k (pushTup res vs) lsPre lsPost hz
  | .jnz c t e, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_jnz_eq, denote_jnz_eq]
    have hzt : zpJumps lsPre.length t = 0 := by dsimp only [zpJumps] at hz; omega
    have hze : zpJumps lsPre.length e = 0 := by dsimp only [zpJumps] at hz; omega
    rw [denote_unshiftLabelsTFlat V L J0 t vs lsPre lsPost hzt,
      denote_unshiftLabelsTFlat V L J0 e vs lsPre lsPost hze]
  | .jump (ts := ts) j args, vs, lsPre, lsPost, hz => by
    have hjNe : j ≠ lsPre.length := by
      dsimp only [zpJumps] at hz
      intro hEq; simp [hEq] at hz
    unfold unshiftLabelsTFlat
    by_cases hj : lsPre.length < j
    · simp only [gt_iff_lt, hj, ↓reduceIte, denote_jump_eq]
      have hGe := lookupL_append_mid_ge lsPre [⟨ts0, J0⟩] lsPost ts (i := j - 1) (by omega)
      rw [show (j - 1) + ([⟨ts0, J0⟩] : List ((ts : List Ty) × L ts)).length = j by simp; omega,
        List.singleton_append] at hGe
      rw [hGe]
    · have hlt : j < lsPre.length := by omega
      simp only [gt_iff_lt, hj, ↓reduceIte, denote_jump_eq]
      have hLt := lookupL_append_mid_lt lsPre [⟨ts0, J0⟩] lsPost ts hlt
      rw [List.singleton_append] at hLt
      rw [hLt]
  | .ret _, _, _, _, _ | .exit _ _, _, _, _, _ | .hlt, _, _, _, _ => by
    unfold unshiftLabelsTFlat; rfl
  | .group (sig := sig) bs k, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTFlat; rw [denote_group_eq, denote_group_eq]
    have hzb : zpJumpsB (lsPre.length + sig.length) bs = 0 := by
      rw [zpJumps_group] at hz; omega
    have hzk : zpJumps (lsPre.length + sig.length) k = 0 := by
      rw [zpJumps_group] at hz; omega
    congr 1
    · funext Js
      have hb := denoteB_unshiftLabelsTBlocks V L J0 bs vs (pushTup Js lsPre) lsPost
        (by rw [pushTup_length]; exact hzb)
      rw [pushTup_length] at hb
      rw [pushTup_append, pushTup_append]; exact hb
    · funext Js
      have hk := denote_unshiftLabelsTFlat V L J0 k vs (pushTup Js lsPre) lsPost
        (by rw [pushTup_length]; exact hzk)
      rw [pushTup_length] at hk
      rw [pushTup_append, pushTup_append]; exact hk

public theorem denoteB_unshiftLabelsTBlocks (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {ts0 : List Ty} (J0 : L ts0) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → (vs : List ((t : Ty) × V t)) →
    (lsPre lsPost : List ((ts : List Ty) × L ts)) →
    zpJumpsB lsPre.length bs = 0 →
    denoteB V L (unshiftLabelsTBlocks lsPre.length bs) vs (lsPre ++ lsPost) =
      denoteB V L bs vs (lsPre ++ ⟨ts0, J0⟩ :: lsPost)
  | _, .nil, _, _, _, _ => by unfold unshiftLabelsTBlocks; rfl
  | _, .cons b bs, vs, lsPre, lsPost, hz => by
    unfold unshiftLabelsTBlocks; rw [denoteB_cons_eq, denoteB_cons_eq]
    have hzb : zpJumps lsPre.length b = 0 := by rw [zpJumpsB_cons] at hz; omega
    have hzbs : zpJumpsB lsPre.length bs = 0 := by rw [zpJumpsB_cons] at hz; omega
    congr 1
    · funext xs; exact denote_unshiftLabelsTFlat V L J0 b (pushTup xs vs) lsPre lsPost hzb
    · exact denoteB_unshiftLabelsTBlocks V L J0 bs vs lsPre lsPost hzbs
end

/-! ## Small Constant-Fill Straight-Line Store Chain (`mkConstStoreRun`, `mkSmallFill`) -/

private theorem bv64_setWidth_splat8 (v : BitVec 8) :
    (let x : BitVec 64 := v.setWidth 64
     let x2 := x ||| (x <<< 8)
     let x4 := x2 ||| (x2 <<< 16)
     x4 ||| (x4 <<< 32)).setWidth 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv64_setWidth_splat16 (v : BitVec 16) :
    (let x : BitVec 64 := v.setWidth 64
     let x2 := x ||| (x <<< 16)
     x2 ||| (x2 <<< 32)).setWidth 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv64_setWidth_splat32 (v : BitVec 32) :
    (let x : BitVec 64 := v.setWidth 64
     x ||| (x <<< 32)).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

mutual
public theorem callsOk_unshiftLabelsTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (unshiftLabelsTFlat dl tf)
  | .let_ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .roAddr _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .load _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .store _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_unshiftLabelsTFlat dl k h
  | .call _ _ _ k _, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_unshiftLabelsTFlat dl k h.2⟩
  | .callTable _ _ _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, callsOk_unshiftLabelsTFlat dl k h.2⟩
  | .stackalloc _ _ _ _ k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨h.1, callsOk_unshiftLabelsTFlat dl k h.2⟩
  | .jnz _ t e, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_unshiftLabelsTFlat dl t h.1, callsOk_unshiftLabelsTFlat dl e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => by unfold unshiftLabelsTFlat; trivial
  | .exit _ _, h => by unfold unshiftLabelsTFlat; exact h
  | .group (sig := sig) bs k, h => by
    unfold unshiftLabelsTFlat; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOkB_unshiftLabelsTBlocks (dl + sig.length) bs h.1,
      callsOk_unshiftLabelsTFlat (dl + sig.length) k h.2⟩

public theorem callsOkB_unshiftLabelsTBlocks {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (dl : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (unshiftLabelsTBlocks dl bs)
  | _, .nil, _ => by unfold unshiftLabelsTBlocks; simp [PassFlatKit.callsOkBs_nil]
  | _, .cons b bs, h => by
    unfold unshiftLabelsTBlocks; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_unshiftLabelsTFlat dl b h.1, callsOkB_unshiftLabelsTBlocks dl bs h.2⟩
end

public theorem wfCheck_mkConstStoreRun {rs : List Ty} (t : Ty) (v : Val t)
    (stride : Nat) (D : List (List Ty)) (cont : Nat → Nat → TFlat rs) :
    (count ptrDepth byteOff : Nat) → (GLocal : List Ty) →
    listGet? GLocal ptrDepth = some i64 →
    (∀ (GExtra : List Ty) (off' : Nat),
      (cont (ptrDepth + GExtra.length) off').wfCheck (GExtra ++ GLocal) D = true) →
    (mkConstStoreRun (rs := rs) t v stride count ptrDepth byteOff cont).wfCheck GLocal D = true
  | 0, ptrDepth, byteOff, GLocal, _, hCont => by
    dsimp only [mkConstStoreRun]
    have h0 := hCont [] byteOff
    simpa only [List.length_nil, Nat.add_zero, List.nil_append] using h0
  | r + 1, ptrDepth, byteOff, GLocal, hPtr, hCont => by
    dsimp only [mkConstStoreRun]
    by_cases hb0 : byteOff = 0
    · subst hb0; simp only [beq_self_eq_true, ite_true]
      rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨rfl, by dsimp only [checkArg]; rw [hPtr]; rfl⟩, ?_⟩
      exact wfCheck_mkConstStoreRun t v stride D cont r ptrDepth (0 + stride) GLocal hPtr hCont
    · rw [ite_eq_right (beq_false_of_ne hb0 ▸ Bool.false_ne_true)]
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by dsimp only [checkArg]; rw [hPtr]; rfl, rfl⟩, ?_⟩
      rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨rfl, by dsimp only [checkArg, pushTypes, listGet?]; rfl⟩, ?_⟩
      rw [pushTypes_cons_eq, pushTypes_nil_eq]
      have hPtr' : listGet? (i64 :: GLocal) (ptrDepth + 1) = some i64 := hPtr
      refine wfCheck_mkConstStoreRun t v stride D cont r (ptrDepth + 1) (byteOff + stride)
        (i64 :: GLocal) hPtr' ?_
      intro GExtra off'
      have h0 := hCont (GExtra ++ [i64]) off'
      simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 GExtra.length, List.append_assoc, List.singleton_append] using h0

public theorem callsOk_mkConstStoreRun {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (t : Ty) (v : Val t) (stride : Nat) (cont : Nat → Nat → TFlat rs)
    (hCont : ∀ p off, PassFlatKit.callsOkTF allowed exits (cont p off)) :
    ∀ count ptrDepth byteOff,
      PassFlatKit.callsOkTF allowed exits (mkConstStoreRun t v stride count ptrDepth byteOff cont)
  | 0, ptrDepth, byteOff => hCont ptrDepth byteOff
  | r + 1, ptrDepth, byteOff => by
    dsimp only [mkConstStoreRun]
    split
    · simp only [PassFlatKit.callsOkTF_store]
      exact callsOk_mkConstStoreRun t v stride cont hCont r ptrDepth (byteOff + stride)
    · simp only [PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_store]
      exact callsOk_mkConstStoreRun t v stride cont hCont r (ptrDepth + 1) (byteOff + stride)

public theorem wfCheck_mkSmallFill {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {w : Nat} (initVal : BitVec w) (trip : Nat) {st : StoreSpec} {fls : TFlat rs}
    (hBase : checkArg GOuter i64 st.base = true)
    (hOff : st.off?.all (checkArg GOuter i64) = true)
    (hFls : fls.wfCheck ([.bits w] ++ GOuter) ([.bits w] :: DOuter) = true)
    (hJmp0 : zpJumps 0 fls = 0) :
    (mkSmallFill w initVal trip st fls).wfCheck GOuter DOuter = true := by
  dsimp only [mkSmallFill]
  have hUn : (unshiftLabelsTFlat 0 fls).wfCheck ([.bits w] ++ GOuter) DOuter = true := by
    have h0 := wfCheck_unshiftLabelsTFlat ([.bits w] ++ GOuter) [.bits w] [] DOuter fls hJmp0
    simpa only [List.length_nil, List.nil_append] using h0 |>.trans hFls
  have hEnd : ∀ (GPre : List Ty),
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 GPre.length (unshiftLabelsTFlat 0 fls))).wfCheck (GPre ++ GOuter) DOuter =
          true := by
    intro GPre
    rw [wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op1, checkArgs]; rw [Bool.and_true]
    refine ⟨rfl, ?_⟩
    have hSh := wfCheck_shiftTFlat [.bits w] GPre GOuter DOuter (unshiftLabelsTFlat 0 fls)
    rw [List.length_singleton] at hSh
    simpa only [pushTypes_cons_eq, pushTypes_nil_eq, List.singleton_append] using hSh.trans hUn
  have hEmitStores : ∀ (GPre : List Ty), 1 ≤ GPre.length → listGet? GPre 0 = some i64 →
      (mkConstStoreRun (rs := rs) i64 st.fill64 8 (trip / (8 >>> st.shift)) 0 0 fun p1 off1 =>
        match st.shift with
        | 0 => mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (GPre.length + p2) (unshiftLabelsTFlat 0 fls))
        | 1 => mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (GPre.length + p2) (unshiftLabelsTFlat 0 fls))
        | 2 => mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (GPre.length + p2) (unshiftLabelsTFlat 0 fls))
        | _ => mkConstStoreRun i64 st.fill64 8 (trip % (8 >>> st.shift)) p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (GPre.length + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
        (GPre ++ GOuter) DOuter = true := by
    intro GPre hLen1 hG0
    have hGPre0 : listGet? (GPre ++ GOuter) 0 = some i64 := by
      cases GPre with | nil => cases hLen1 | cons _ _ => exact hG0
    refine wfCheck_mkConstStoreRun i64 st.fill64 8 DOuter _ (trip / (8 >>> st.shift)) 0 0
      (GPre ++ GOuter) hGPre0 ?_
    intro GEx1 off1
    rw [Nat.zero_add]
    have hP1 : listGet? (GEx1 ++ (GPre ++ GOuter)) GEx1.length = some i64 := by
      rw [listGet?_append_drop GEx1 _ _ (Nat.le_refl _), Nat.sub_self]
      exact hGPre0
    have mkRem : ∀ (r : Nat) (t : Ty) (v : Val t) (stride : Nat),
        (mkConstStoreRun (rs := rs) t v stride r GEx1.length off1
          fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (GPre.length + p2) (unshiftLabelsTFlat 0 fls))).wfCheck
          (GEx1 ++ (GPre ++ GOuter)) DOuter = true := by
      intro r t v stride
      refine wfCheck_mkConstStoreRun t v stride DOuter _ r GEx1.length off1
        (GEx1 ++ (GPre ++ GOuter)) hP1 ?_
      intro GEx2 _
      have hL : GPre.length + (GEx1.length + GEx2.length) = (GEx2 ++ (GEx1 ++ GPre)).length := by
        simp [List.length_append]; omega
      have hE := hEnd (GEx2 ++ (GEx1 ++ GPre))
      rw [List.append_assoc, List.append_assoc] at hE
      rwa [hL]
    cases hSh : st.shift with
    | zero => exact mkRem _ (.bits 8) (st.fill64.setWidth 8) 1
    | succ s1 =>
      cases s1 with
      | zero => exact mkRem _ (.bits 16) (st.fill64.setWidth 16) 2
      | succ s2 =>
        cases s2 with
        | zero => exact mkRem _ (.bits 32) (st.fill64.setWidth 32) 4
        | succ _ => exact mkRem _ i64 st.fill64 8
  cases hoff : st.off? with
  | none =>
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨hBase, rfl⟩, ?_⟩
    exact hEmitStores [i64] (Nat.le_refl _) rfl
  | some off =>
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨by simpa [hoff] using hOff, rfl⟩, ?_⟩
    by_cases hS0 : st.shift = 0
    · rw [ite_eq_left (by simp [hS0])]
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hB1 : checkArg ([i64] ++ GOuter) i64 (tArgShift 1 st.base) = true := by
        have h1 : ([i64] : List Ty).length = 1 := rfl
        rw [← h1, wfCheck_tArgShift]; exact hBase
      refine ⟨⟨hB1, rfl⟩, ?_⟩
      exact hEmitStores [i64, i64] (by decide) rfl
    · rw [ite_eq_right (beq_false_of_ne hS0 ▸ Bool.false_ne_true)]
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨by dsimp only [checkArg, pushTypes, listGet?]; rfl, rfl⟩, ?_⟩
      rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hB2 : checkArg ([i64, i64] ++ GOuter) i64 (tArgShift 2 st.base) = true := by
        have h2 : ([i64, i64] : List Ty).length = 2 := rfl
        rw [← h2, wfCheck_tArgShift]; exact hBase
      refine ⟨⟨hB2, by dsimp only [checkArg, pushTypes, listGet?]; rfl⟩, ?_⟩
      exact hEmitStores [i64, i64, i64] (by decide) rfl

public theorem callsOk_mkSmallFill {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (w : Nat) (initVal : BitVec w) (trip : Nat) (st : StoreSpec) {fls : TFlat rs}
    (hFls : PassFlatKit.callsOkTF allowed exits fls) :
    PassFlatKit.callsOkTF allowed exits (mkSmallFill w initVal trip st fls) := by
  dsimp only [mkSmallFill]
  have hEnd : ∀ p, PassFlatKit.callsOkTF allowed exits
      (TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
        (shiftTFlat 1 p (unshiftLabelsTFlat 0 fls))) := fun p => by
    simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_shiftTFlat 1 p _ (callsOk_unshiftLabelsTFlat 0 fls hFls)
  have hStores : ∀ b, PassFlatKit.callsOkTF allowed exits
      (mkConstStoreRun i64 st.fill64 8 (trip / (8 >>> st.shift)) 0 0 fun p1 off1 =>
        match st.shift with
        | 0 => mkConstStoreRun (.bits 8) (st.fill64.setWidth 8) 1 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (b + p2) (unshiftLabelsTFlat 0 fls))
        | 1 => mkConstStoreRun (.bits 16) (st.fill64.setWidth 16) 2 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (b + p2) (unshiftLabelsTFlat 0 fls))
        | 2 => mkConstStoreRun (.bits 32) (st.fill64.setWidth 32) 4 (trip % (8 >>> st.shift))
            p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (b + p2) (unshiftLabelsTFlat 0 fls))
        | _ => mkConstStoreRun i64 st.fill64 8 (trip % (8 >>> st.shift)) p1 off1 fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm (initVal + BitVec.ofNat w trip)))
              (shiftTFlat 1 (b + p2) (unshiftLabelsTFlat 0 fls))) := fun b =>
    callsOk_mkConstStoreRun i64 st.fill64 8 _ (fun _ _ => by
      split <;> exact callsOk_mkConstStoreRun _ _ _ _ (fun p2 _ => hEnd (b + p2)) _ _ _) _ _ _
  cases st.off? with
  | none => simp only [PassFlatKit.callsOkTF_let]; exact hStores 1
  | some _ =>
    simp only [PassFlatKit.callsOkTF_let]
    split
    · simp only [PassFlatKit.callsOkTF_let]; exact hStores 2
    · simp only [PassFlatKit.callsOkTF_let]; exact hStores 3

public theorem mkConstStoreRun_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (t : Ty) (v : Val t) (stride : Nat) (hStride : stride = t.bytes) (hBytesPos : 0 < t.bytes) :
    (count ptrDepth byteOff : Nat) →
    (vs : List ((t : Ty) × Val t)) → (ls : List ((ts : List Ty) × Cont ts)) →
    {ptr0 : BitVec 64} → {mem : Mem 64} →
    lookupV vs i64 ptrDepth = some ptr0 →
    byteOff + count * t.bytes ≤ 2 ^ 64 →
    (∀ j < count, storeOk mem t (ptr0 + BitVec.ofNat 64 (byteOff + t.bytes * j))) →
    (cont : Nat → Nat → TFlat rs) →
    (∀ (extra : List ((t : Ty) × Val t)),
      wp Γ Q X
        (denote Val Cont (cont (ptrDepth + extra.length) (byteOff + count * stride))
          (extra ++ vs) ls)
        (mem.storeBytes (ptr0 + BitVec.ofNat 64 byteOff)
          (List.replicate count (Int.toBytes t.bytes
            (BitVec.setWidth (8 * t.bytes) (toBits t v)).toInt)).flatten)) →
    wp Γ Q X (denote Val Cont (mkConstStoreRun t v stride count ptrDepth byteOff cont) vs ls) mem
  | 0, ptrDepth, byteOff, vs, ls, ptr0, mem, _, _, _, cont, hCont => by
    dsimp only [mkConstStoreRun]
    have h0 := hCont []
    simpa [Nat.zero_mul, Nat.add_zero, storeBytes_nil] using h0
  | r + 1, ptrDepth, byteOff, vs, ls, ptr0, mem, hPtr, hBnd, hOk, cont, hCont => by
    subst hStride
    dsimp only [mkConstStoreRun]
    let ab := Int.toBytes t.bytes (BitVec.setWidth (8 * t.bytes) (toBits t v)).toInt
    have hAbLen : ab.length = t.bytes := toBytes_length ..
    have hOk0 : storeOk mem t (ptr0 + BitVec.ofNat 64 byteOff) := by
      simpa [Nat.mul_zero, Nat.add_zero] using hOk 0 (Nat.zero_lt_succ r)
    have hPrepend : ∀ (mem1 : Mem 64), mem1 = storeMem mem t (ptr0 + BitVec.ofNat 64 byteOff) v →
        mem1.storeBytes (ptr0 + BitVec.ofNat 64 (byteOff + t.bytes))
          (List.replicate r ab).flatten =
        mem.storeBytes (ptr0 + BitVec.ofNat 64 byteOff)
          (List.replicate (r + 1) ab).flatten := by
      intro mem1 rfl
      have hRLen : (List.replicate r ab).flatten.length = r * t.bytes := by
        rw [length_flatten_replicate, hAbLen]
      have hLB : ab.length + (List.replicate r ab).flatten.length ≤ 2 ^ 64 := by
        rw [hAbLen, hRLen]; rw [Nat.succ_mul] at hBnd; omega
      have hp : ptr0 + BitVec.ofNat 64 (byteOff + t.bytes) =
          (ptr0 + BitVec.ofNat 64 byteOff) + BitVec.ofNat 64 ab.length := by
        rw [hAbLen, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [storeMem_eq_storeBytes, hp, storeBytes_append _ _ _ _ hLB,
        List.replicate_succ, List.flatten_cons]
    have hOkRest : ∀ j < r,
        storeOk (storeMem mem t (ptr0 + BitVec.ofNat 64 byteOff) v) t
          (ptr0 + BitVec.ofNat 64 (byteOff + t.bytes + t.bytes * j)) := by
      intro j hj
      rw [storeOk_storeMem_iff mem t _ v hOk0]
      have hR : byteOff + t.bytes + t.bytes * j = byteOff + t.bytes * (j + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hR]
      exact hOk (j + 1) (Nat.succ_lt_succ hj)
    by_cases hb0 : byteOff = 0
    · subst hb0; simp only [beq_self_eq_true, ite_true, denote_store_eq]
      have hVP : denoteArg vs (.var ptrDepth : Arg K i64) = some (.var ptr0) := by
        dsimp only [denoteArg]; rw [hPtr]
      have hImmV : denoteArg vs (.imm v : Arg K t) = some (.imm v) := rfl
      rw [hImmV, hVP, wp_store]; dsimp only [Arg.val]
      refine ⟨by simpa [BitVec.add_zero] using hOk0, ?_⟩
      let mem1 := storeMem mem t ptr0 v
      refine mkConstStoreRun_wp t v t.bytes rfl hBytesPos r ptrDepth (0 + t.bytes) vs ls
        hPtr (by rw [Nat.succ_mul] at hBnd; omega)
        (by simpa [BitVec.add_zero] using hOkRest) cont ?_
      intro extra
      have hMemEq := hPrepend mem1 (by simp [mem1, BitVec.add_zero])
      simp only [mem1, BitVec.add_zero] at hMemEq
      rw [hMemEq, show 0 + t.bytes + r * t.bytes = (r + 1) * t.bytes by
        rw [Nat.succ_mul]; omega]
      simpa only [ab, BitVec.add_zero, Nat.zero_add] using hCont extra
    · rw [ite_eq_right (beq_false_of_ne hb0 ▸ Bool.false_ne_true)]
      dsimp only [op2]; rw [denote_let_eq, denoteArgs_pair_eq]
      have hVP : denoteArg vs (.var ptrDepth : Arg K i64) = some (.var ptr0) := by
        dsimp only [denoteArg]; rw [hPtr]
      have hImmB : denoteArg vs (.imm (BitVec.ofNat 64 byteOff) : Arg K i64) =
          some (.imm (BitVec.ofNat 64 byteOff)) := rfl
      rw [hVP, hImmB, wp_let]; dsimp only [Op.wp]; rw [OpCode.wp_add]
      dsimp only [lift2, vals, Arg.val, i64, Ty.hasFloat, pushTup]
      rw [denote_store_eq]
      have hV0 : denoteArg (⟨i64, ptr0 + BitVec.ofNat 64 byteOff⟩ :: vs)
          (.var 0 : Arg K i64) = some (.var (ptr0 + BitVec.ofNat 64 byteOff)) := by
        dsimp only [denoteArg, lookupV, listGet?, castTy]; rfl
      have hImmV : denoteArg (⟨i64, ptr0 + BitVec.ofNat 64 byteOff⟩ :: vs)
          (.imm v : Arg K t) = some (.imm v) := rfl
      rw [hImmV, hV0, wp_store]; dsimp only [Arg.val]
      refine ⟨hOk0, ?_⟩
      let mem1 := storeMem mem t (ptr0 + BitVec.ofNat 64 byteOff) v
      have hPtr' : lookupV (⟨i64, ptr0 + BitVec.ofNat 64 byteOff⟩ :: vs) i64 (ptrDepth + 1) =
          some ptr0 := hPtr
      refine mkConstStoreRun_wp t v t.bytes rfl hBytesPos r (ptrDepth + 1) (byteOff + t.bytes)
        _ ls hPtr' (by rw [Nat.succ_mul] at hBnd; omega) hOkRest cont ?_
      intro extra
      have hApp := hCont (extra ++ [⟨i64, ptr0 + BitVec.ofNat 64 byteOff⟩])
      rw [List.append_assoc] at hApp
      have hMemEq := hPrepend mem1 rfl
      rw [hMemEq, show byteOff + t.bytes + r * t.bytes = byteOff + (r + 1) * t.bytes by
        rw [Nat.succ_mul]; omega]
      have hD : ptrDepth + 1 + extra.length =
          ptrDepth +
            (extra ++ [(⟨i64, ptr0 + BitVec.ofNat 64 byteOff⟩ : (t : Ty) × Val t)]).length := by
        simp [List.length_append]; omega
      rw [hD]; exact hApp

public theorem splatVal64_shift_bytes :
    {t : Ty} → (v : Val t) → {sh : Nat} → {f64 : BitVec 64} →
    splatVal64 v = some (sh, f64) →
    (sh = 0 → (⟨t, v⟩ : (u : Ty) × Val u) = ⟨.bits 8, f64.setWidth 8⟩) ∧
    (sh = 1 → (⟨t, v⟩ : (u : Ty) × Val u) = ⟨.bits 16, f64.setWidth 16⟩) ∧
    (sh = 2 → (⟨t, v⟩ : (u : Ty) × Val u) = ⟨.bits 32, f64.setWidth 32⟩) ∧
    (sh ≥ 3 → sh = 3 ∧ (⟨t, v⟩ : (u : Ty) × Val u) = ⟨i64, f64⟩)
  | .bits w, v, sh, f64, hs => by
    by_cases hw8 : w = 8
    · subst hw8; dsimp only [splatVal64] at hs; injection hs with hP; injection hP with h1 h2
      subst h1 h2
      refine ⟨fun _ => congrArg (@Sigma.mk Ty Val (Ty.bits 8)) (bv64_setWidth_splat8 v).symm,
        fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => by omega⟩
    · by_cases hw16 : w = 16
      · subst hw16; dsimp only [splatVal64] at hs; injection hs with hP; injection hP with h1 h2
        subst h1 h2
        refine ⟨fun h => absurd h (by omega),
          fun _ => congrArg (@Sigma.mk Ty Val (Ty.bits 16)) (bv64_setWidth_splat16 v).symm,
          fun h => absurd h (by omega), fun h => by omega⟩
      · by_cases hw32 : w = 32
        · subst hw32; dsimp only [splatVal64] at hs; injection hs with hP; injection hP with h1 h2
          subst h1 h2
          refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
            fun _ => congrArg (@Sigma.mk Ty Val (Ty.bits 32)) (bv64_setWidth_splat32 v).symm,
            fun h => by omega⟩
        · by_cases hw64 : w = 64
          · subst hw64; dsimp only [splatVal64] at hs; injection hs with hP; injection hP with h1 h2
            subst h1 h2
            exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
              fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩⟩
          · dsimp only [splatVal64] at hs
            split at hs <;> simp_all
  | .bool, _, _, _, hs | .float _, _, _, _, hs | .pair _ _, _, _, _, hs => by cases hs

end ZeroPeel

end LeanQbe.T
