module

public import LeanQbe.T.Opt
public import LeanQbe.T.Main
public import LeanQbe.T.Scc
public import LeanQbe.T.MainLinkReuseLegalCalls
import LeanQbe.T.OptLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CanonLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.GvnLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.PassFlatKit
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.PeelLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LicmRoLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.AssumeBitsLemmas
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.TailDupLemmas

/-!
# Mid-End Call & Exit Preservation (`MainLinkReuseCalls`)

Proves every pass in `Fn.mid` preserves `Expr.callsOk` using shared `Wf.induct` and
`Expr.induct` structural traversal combinators, culminating in `Fn.earlyOpt_callsOk` and
`Fn.mid_callsOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T

/-- Deduplicated pre-legal callees of `f` (delegating to `Fn.callees`). -/
public abbrev Fn.rawCalls (f : Fn) : List SigEntry := f.callees

mutual
/-- Collect deduplicated abnormal-exit symbols from expressions. -/
@[expose] public def Expr.rawExitsAux {rs : List Ty} (acc : List Sym) :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List Sym
  | .let_ _ k => Expr.rawExitsAux acc (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k => Expr.rawExitsAux acc (k ())
  | .load _ _ k => Expr.rawExitsAux acc (k ())
  | .store _ _ k => Expr.rawExitsAux acc k
  | .call _ (bs := bs) _ k _ => Expr.rawExitsAux acc (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k | .callInd _ (bs := bs) _ k =>
    Expr.rawExitsAux acc (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
    Expr.rawExitsAux (Expr.rawExitsAux acc (body () ())) (k (Tup.units ts))
  | .jnz _ t e => Expr.rawExitsAux (Expr.rawExitsAux acc t) e
  | .jump _ _ | .ret _ | .hlt => acc
  | .exit g _ => if g ∈ acc then acc else g :: acc
  | .group (sig := sig) bodies k =>
    Expr.rawExitsAux (Blocks.rawExitsAux acc (bodies (Tup.units sig))) (k (Tup.units sig))

/-- Block-list companion of `Expr.rawExitsAux`. -/
@[expose] public def Blocks.rawExitsAux {rs : List Ty} (acc : List Sym) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → List Sym
  | _, .nil => acc
  | ts :: _, .cons b bs => Blocks.rawExitsAux (Expr.rawExitsAux acc (b (Tup.units ts))) bs
end

/-- Deduplicated abnormal-exit symbols of `f`. -/
@[expose] public def Fn.rawExits (f : Fn) : List Sym :=
  (Expr.rawExitsAux [] (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))).reverse

private theorem tup_units_unit_eq {α : Type} :
    ∀ {ts : List α} (xs : Tup (fun _ => Unit) ts), xs = Tup.units ts
  | [], () => rfl
  | _ :: _, ((), r) => congrArg ((), ·) (tup_units_unit_eq r)

private theorem blocks_callsOk_of_get_rw {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig),
      (∀ {ts} (i : Member ts sig), (bs.get i (Tup.units ts)).callsOk a x) → bs.callsOk a x
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨h .here, blocks_callsOk_of_get_rw _ fun i => h (.there i)⟩

/-- `Expr.callsOk` is monotone in both `allowed` and `exits`. -/
public theorem Expr.callsOk_mono_both {a₁ a₂ : List SigEntry} {x₁ x₂ : List Sym}
    (ha : ∀ c, c ∈ a₁ → c ∈ a₂) (hx : ∀ g, g ∈ x₁ → g ∈ x₂) {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) (hc : e.callsOk a₁ x₁) : e.callsOk a₂ x₂ := by
  induction e using Expr.induct with
  | let_ _ _ ih | roAddr _ _ ih | fnAddr _ _ ih | load _ _ _ ih | callInd _ _ _ ih => exact ih _ hc
  | store _ _ _ ih => exact ih hc
  | call _ _ _ ih => exact ⟨ha _ hc.1, ih _ hc.2⟩
  | callTable _ _ _ _ ih => exact ⟨fun f hf => ha _ (hc.1 f hf), ih _ hc.2⟩
  | stackalloc _ _ _ _ ihb ihk => exact ⟨ihb () () hc.1, ihk _ hc.2⟩
  | jnz _ _ _ iht ihe => exact ⟨iht hc.1, ihe hc.2⟩
  | jump _ _ | ret _ | hlt => exact hc
  | exit _ _ => exact hx _ hc
  | group _ _ ihb ihk =>
    exact ⟨blocks_callsOk_of_get_rw _ fun i =>
      ihb (Tup.units _) i (Tup.units _) (Blocks.callsOk_get hc.1 i), ihk (Tup.units _) hc.2⟩

private theorem addCalleeEntry_self {e : SigEntry} {cs : List SigEntry} :
    e ∈ addCalleeEntry e cs := by
  dsimp only [addCalleeEntry]; split
  · rename_i h; obtain ⟨_, hx, hb⟩ := List.any_eq_true.mp h
    exact (SigEntry.beq_iff_eq.mp (by simpa [SigEntry.beq] using hb)) ▸ hx
  · exact List.mem_cons_self

private theorem addCalleeEntry_mem {x e : SigEntry} {cs : List SigEntry} (hx : x ∈ cs) :
    x ∈ addCalleeEntry e cs := by
  dsimp only [addCalleeEntry]; split; exact hx; exact List.mem_cons_of_mem _ hx

private theorem foldl_addCalleeEntry_mem {as bs : List Ty} :
    ∀ (ts : List Sym) (acc : List SigEntry) {x},
      x ∈ acc → x ∈ ts.foldl (fun a f => addCalleeEntry (f, as, bs) a) acc
  | [], _, _, hx => hx
  | _ :: ts, _, _, hx => foldl_addCalleeEntry_mem ts _ (addCalleeEntry_mem hx)

private theorem foldl_addCalleeEntry_self {as bs : List Ty} :
    ∀ (ts : List Sym) (acc : List SigEntry) {f},
      f ∈ ts → (f, as, bs) ∈ ts.foldl (fun a g => addCalleeEntry (g, as, bs) a) acc
  | [], _, _, hf => nomatch hf
  | _ :: ts, _, _, hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact foldl_addCalleeEntry_mem ts _ addCalleeEntry_self
    · exact foldl_addCalleeEntry_self ts _ hf

mutual
private theorem expr_rawSpec {rs : List Ty} (acc : List SigEntry) (eacc : List Sym) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    (∀ x ∈ acc, x ∈ Expr.calleesAux e acc) ∧ (∀ g ∈ eacc, g ∈ Expr.rawExitsAux eacc e) ∧
    e.callsOk (Expr.calleesAux e acc) (Expr.rawExitsAux eacc e)
  | .let_ _ k => expr_rawSpec acc eacc (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k => expr_rawSpec acc eacc (k ())
  | .load _ _ k => expr_rawSpec acc eacc (k ())
  | .store _ _ k => expr_rawSpec acc eacc k
  | .call _ (bs := bs) _ k _ =>
    let ih := expr_rawSpec (addCalleeEntry _ acc) eacc (k (Tup.units bs))
    ⟨fun _ hx => ih.1 _ (addCalleeEntry_mem hx), ih.2.1, ⟨ih.1 _ addCalleeEntry_self, ih.2.2⟩⟩
  | .callTable tbl (as := as) (bs := bs) _ _ k =>
    let acc' := tbl.targets.foldl (fun a f => addCalleeEntry (f, as, bs) a) acc
    let ih := expr_rawSpec acc' eacc (k (Tup.units bs))
    ⟨fun _ hx => ih.1 _ (foldl_addCalleeEntry_mem tbl.targets acc hx), ih.2.1,
      ⟨fun _ hf => ih.1 _ (foldl_addCalleeEntry_self tbl.targets acc hf), ih.2.2⟩⟩
  | .callInd _ (bs := bs) _ k => expr_rawSpec acc eacc (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
    let hb := expr_rawSpec acc eacc (body () ())
    let hk := expr_rawSpec (Expr.calleesAux (body () ()) acc)
      (Expr.rawExitsAux eacc (body () ())) (k (Tup.units ts))
    ⟨fun _ hx => hk.1 _ (hb.1 _ hx), fun _ hx => hk.2.1 _ (hb.2.1 _ hx),
      ⟨Expr.callsOk_mono_both hk.1 hk.2.1 _ hb.2.2, hk.2.2⟩⟩
  | .jnz _ t e =>
    let ht := expr_rawSpec acc eacc t
    let he := expr_rawSpec (Expr.calleesAux t acc) (Expr.rawExitsAux eacc t) e
    ⟨fun _ hx => he.1 _ (ht.1 _ hx), fun _ hx => he.2.1 _ (ht.2.1 _ hx),
      ⟨Expr.callsOk_mono_both he.1 he.2.1 t ht.2.2, he.2.2⟩⟩
  | .jump _ _ | .ret _ | .hlt => ⟨fun _ hx => hx, fun _ hx => hx, trivial⟩
  | .exit g _ => by
    refine ⟨fun _ hx => hx, ?_, ?_⟩ <;> dsimp only [Expr.rawExitsAux] <;> split
    · exact fun _ hx => hx
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    · assumption
    · exact List.mem_cons_self
  | .group (sig := sig) bodies k =>
    let bs := bodies (Tup.units sig)
    let hk := expr_rawSpec acc (Blocks.rawExitsAux eacc bs) (k (Tup.units sig))
    let hb := blocks_rawSpec (Expr.calleesAux (k (Tup.units sig)) acc) eacc bs
    ⟨fun _ hx => hb.1 _ (hk.1 _ hx), fun _ hx => hk.2.1 _ (hb.2.1 _ hx),
      ⟨blocks_callsOk_of_get_rw _ fun i =>
        Expr.callsOk_mono_both (fun _ h => h) hk.2.1 _ (Blocks.callsOk_get hb.2.2 i),
        Expr.callsOk_mono_both hb.1 (fun _ h => h) _ hk.2.2⟩⟩

private theorem blocks_rawSpec {rs : List Ty} (acc : List SigEntry) (eacc : List Sym) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    (∀ x ∈ acc, x ∈ Blocks.calleesAux bs acc) ∧ (∀ g ∈ eacc, g ∈ Blocks.rawExitsAux eacc bs) ∧
    bs.callsOk (Blocks.calleesAux bs acc) (Blocks.rawExitsAux eacc bs)
  | _, .nil => ⟨fun _ hx => hx, fun _ hx => hx, trivial⟩
  | ts :: _, .cons b bs =>
    let hb := expr_rawSpec acc eacc (b (Tup.units ts))
    let hbs := blocks_rawSpec (Expr.calleesAux (b (Tup.units ts)) acc)
      (Expr.rawExitsAux eacc (b (Tup.units ts))) bs
    ⟨fun _ hx => hbs.1 _ (hb.1 _ hx), fun _ hx => hbs.2.1 _ (hb.2.1 _ hx),
      ⟨Expr.callsOk_mono_both hbs.1 hbs.2.1 _ hb.2.2, hbs.2.2⟩⟩
end

/-- Every closed function satisfies `Fn.callsOk f.rawCalls f.rawExits`. -/
public theorem Fn.callsOk_raw (f : Fn) : f.callsOk f.rawCalls f.rawExits :=
  Expr.callsOk_mono_both (fun _ h => List.mem_reverse.mpr h) (fun _ h => List.mem_reverse.mpr h)
    _ (expr_rawSpec [] [] (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))).2.2

/-! ## Generic `Wf` / `Expr` `callsOk` traversal combinators -/

private theorem wf_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {V₁ : Ty → Type} {L₁ : List Ty → Type} {S : Type}
    {G : Ctx V₁ (fun _ => Unit)} {D : Ctx L₁ (fun _ => Unit)}
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (tr : S → Expr V₁ L₁ rs → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (LblOk : S → Ctx L₁ (fun _ => Unit) → Prop)
    (hwf : Wf G D e₁ e₂) (s : S) (hD : LblOk s D) (hc : e₂.callsOk a x)
    (hlet : ∀ {D ts} (op : Op V₁ ts) (k : Tup V₁ ts → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ xs s', LblOk s' D → (tr s' (k xs)).callsOk a x) → (tr s (.let_ op k)).callsOk a x)
    (hroAddr : ∀ {D} (sym : Sym) (k : V₁ i64 → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ p s', LblOk s' D → (tr s' (k p)).callsOk a x) → (tr s (.roAddr sym k)).callsOk a x)
    (hfnAddr : ∀ {D} (sym : Sym) (k : V₁ i64 → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ p s', LblOk s' D → (tr s' (k p)).callsOk a x) → (tr s (.fnAddr sym k)).callsOk a x)
    (hload : ∀ {D} t (arg : Arg V₁ i64) (k : V₁ t → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ v s', LblOk s' D → (tr s' (k v)).callsOk a x) → (tr s (.load t arg k)).callsOk a x)
    (hstore : ∀ {D t} (v : Arg V₁ t) (arg : Arg V₁ i64) (k : Expr V₁ L₁ rs) s, LblOk s D →
      (∀ s', LblOk s' D → (tr s' k).callsOk a x) → (tr s (.store v arg k)).callsOk a x)
    (hcall : ∀ {D as bs} {hint : InlineHint} f (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ L₁ rs) s,
      LblOk s D → (f, as, bs) ∈ a →
      (∀ xs s', LblOk s' D → (tr s' (k xs)).callsOk a x) →
      (tr s (.call f (hint := hint) args k)).callsOk a x)
    (hcallTable : ∀ {D as bs} tbl (idx : Arg V₁ i32) (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ L₁ rs) s, LblOk s D → (∀ f ∈ tbl.targets, (f, as, bs) ∈ a) →
      (∀ xs s', LblOk s' D → (tr s' (k xs)).callsOk a x) →
      (tr s (.callTable tbl idx args k)).callsOk a x)
    (hcallInd : ∀ {D as bs} (fn : Arg V₁ i64) (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ xs s', LblOk s' D → (tr s' (k xs)).callsOk a x) →
      (tr s (.callInd fn args k)).callsOk a x)
    (hstackalloc : ∀ {D ts} size align (body : V₁ i64 → L₁ ts → Expr V₁ L₁ rs)
      (k : Tup V₁ ts → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ p d s', LblOk s' [⟨ts, d, ()⟩] → (tr s' (body p d)).callsOk a x) →
      (∀ xs s', LblOk s' D → (tr s' (k xs)).callsOk a x) →
      (tr s (.stackalloc size align body k)).callsOk a x)
    (hjnz : ∀ {D} (c : Arg V₁ .bool) (t e : Expr V₁ L₁ rs) s, LblOk s D →
      (∀ s', LblOk s' D → (tr s' t).callsOk a x) →
      (∀ s', LblOk s' D → (tr s' e).callsOk a x) → (tr s (.jnz c t e)).callsOk a x)
    (hjump : ∀ {D ts j₂} (j₁ : L₁ ts) (args : Tup (Arg V₁) ts) s,
      LblOk s D → ⟨ts, j₁, j₂⟩ ∈ D → (tr s (.jump j₁ args)).callsOk a x)
    (hret : ∀ {D} (vs : Tup (Arg V₁) rs) s, LblOk s D → (tr s (.ret vs)).callsOk a x)
    (hexit : ∀ {D as} f (args : Tup (Arg V₁) as) s, LblOk s D → f ∈ x →
      (tr s (.exit f args)).callsOk a x)
    (hhlt : ∀ {D} s, LblOk s D → (tr s .hlt).callsOk a x)
    (hgroup : ∀ {D sig} (b₁ : Tup L₁ sig → Blocks V₁ L₁ rs sig)
      (k₁ : Tup L₁ sig → Expr V₁ L₁ rs) s, LblOk s D →
      (∀ Js₁ {ts} (i : Member ts sig) xs s', LblOk s' (Tup.zip Js₁ (Tup.units sig) ++ D) →
        (tr s' ((b₁ Js₁).get i xs)).callsOk a x) →
      (∀ Js₁ s', LblOk s' (Tup.zip Js₁ (Tup.units sig) ++ D) →
        (tr s' (k₁ Js₁)).callsOk a x) →
      (tr s (.group b₁ k₁)).callsOk a x) :
    (tr s e₁).callsOk a x := by
  induction hwf using Wf.induct generalizing s with
  | let_ _ _ ih => exact hlet _ _ s hD fun xs s' hD' => ih xs (Tup.units _) s' hD' hc
  | roAddr _ _ ih => exact hroAddr _ _ s hD fun p s' hD' => ih p () s' hD' hc
  | fnAddr _ _ ih => exact hfnAddr _ _ s hD fun p s' hD' => ih p () s' hD' hc
  | load t _ _ ih => exact hload t _ _ s hD fun v s' hD' => ih v () s' hD' hc
  | store _ _ _ ih => exact hstore _ _ _ s hD fun s' hD' => ih s' hD' hc
  | call f _ _ ih => exact hcall f _ _ s hD hc.1 fun xs s' hD' => ih xs (Tup.units _) s' hD' hc.2
  | callTable tbl _ _ _ ih =>
    exact hcallTable tbl _ _ _ s hD hc.1 fun xs s' hD' => ih xs (Tup.units _) s' hD' hc.2
  | callInd _ _ _ ih =>
    exact hcallInd _ _ _ s hD fun xs s' hD' => ih xs (Tup.units _) s' hD' hc
  | stackalloc size align _ _ ihb ihk =>
    exact hstackalloc size align _ _ s hD
      (fun p d s' hD' => ihb p () d () s' hD' hc.1)
      (fun xs s' hD' => ihk xs (Tup.units _) s' hD' hc.2)
  | jnz _ _ _ iht ihe =>
    exact hjnz _ _ _ s hD (fun s' hD' => iht s' hD' hc.1) (fun s' hD' => ihe s' hD' hc.2)
  | jump hj _ => exact hjump _ _ s hD hj
  | ret _ => exact hret _ s hD
  | exit f _ => exact hexit f _ s hD hc
  | hlt => exact hhlt s hD
  | group _ _ ihb ihk =>
    exact hgroup _ _ s hD
      (fun Js₁ _ i xs s' hD' => ihb Js₁ (Tup.units _) i xs (Tup.units _) s' hD'
        (Blocks.callsOk_get hc.1 i))
      (fun Js₁ s' hD' => ihk Js₁ (Tup.units _) s' hD' hc.2)

private theorem wf_callsOk4 {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {V₁ : Ty → Type} {A B C D_ : Type}
    {G : Ctx V₁ (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ : Expr V₁ (fun _ => Unit) rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (tr : A → B → C → D_ → Expr V₁ (fun _ => Unit) rs → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hwf : Wf G D e₁ e₂) (pa : A) (pb : B) (pc : C) (pd : D_) (hc : e₂.callsOk a x)
    (hlet : ∀ {ts} (op : Op V₁ ts) (k : Tup V₁ ts → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ xs a' b' c' d', (tr a' b' c' d' (k xs)).callsOk a x) →
      (tr pa pb pc pd (.let_ op k)).callsOk a x)
    (hroAddr : ∀ (sym : Sym) (k : V₁ i64 → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ p a' b' c' d', (tr a' b' c' d' (k p)).callsOk a x) →
      (tr pa pb pc pd (.roAddr sym k)).callsOk a x)
    (hfnAddr : ∀ (sym : Sym) (k : V₁ i64 → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ p a' b' c' d', (tr a' b' c' d' (k p)).callsOk a x) →
      (tr pa pb pc pd (.fnAddr sym k)).callsOk a x)
    (hload : ∀ t (arg : Arg V₁ i64) (k : V₁ t → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ v a' b' c' d', (tr a' b' c' d' (k v)).callsOk a x) →
      (tr pa pb pc pd (.load t arg k)).callsOk a x)
    (hstore : ∀ {t} (v : Arg V₁ t) (arg : Arg V₁ i64) (k : Expr V₁ (fun _ => Unit) rs)
      pa pb pc pd, (∀ a' b' c' d', (tr a' b' c' d' k).callsOk a x) →
      (tr pa pb pc pd (.store v arg k)).callsOk a x)
    (hcall : ∀ {as bs} {hint : InlineHint} f (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ (fun _ => Unit) rs)
      pa pb pc pd, (f, as, bs) ∈ a →
      (∀ xs a' b' c' d', (tr a' b' c' d' (k xs)).callsOk a x) →
      (tr pa pb pc pd (.call f (hint := hint) args k)).callsOk a x)
    (hcallTable : ∀ {as bs} tbl (idx : Arg V₁ i32) (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ f ∈ tbl.targets, (f, as, bs) ∈ a) →
      (∀ xs a' b' c' d', (tr a' b' c' d' (k xs)).callsOk a x) →
      (tr pa pb pc pd (.callTable tbl idx args k)).callsOk a x)
    (hcallInd : ∀ {as bs} (fn : Arg V₁ i64) (args : Tup (Arg V₁) as)
      (k : Tup V₁ bs → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ xs a' b' c' d', (tr a' b' c' d' (k xs)).callsOk a x) →
      (tr pa pb pc pd (.callInd fn args k)).callsOk a x)
    (hstackalloc : ∀ {ts} size align (body : V₁ i64 → Unit → Expr V₁ (fun _ => Unit) rs)
      (k : Tup V₁ ts → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ p a' b' c' d', (tr a' b' c' d' (body p ())).callsOk a x) →
      (∀ xs a' b' c' d', (tr a' b' c' d' (k xs)).callsOk a x) →
      (tr pa pb pc pd (.stackalloc size align body k)).callsOk a x)
    (hjnz : ∀ (c : Arg V₁ .bool) (t e : Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ a' b' c' d', (tr a' b' c' d' t).callsOk a x) →
      (∀ a' b' c' d', (tr a' b' c' d' e).callsOk a x) →
      (tr pa pb pc pd (.jnz c t e)).callsOk a x)
    (hjump : ∀ {ts} j (args : Tup (Arg V₁) ts) pa pb pc pd,
      (tr pa pb pc pd (.jump j args)).callsOk a x)
    (hret : ∀ (vs : Tup (Arg V₁) rs) pa pb pc pd, (tr pa pb pc pd (.ret vs)).callsOk a x)
    (hexit : ∀ {as} f (args : Tup (Arg V₁) as) pa pb pc pd, f ∈ x →
      (tr pa pb pc pd (.exit f args)).callsOk a x)
    (hhlt : ∀ pa pb pc pd, (tr pa pb pc pd .hlt).callsOk a x)
    (hgroup : ∀ {sig} (b₁ : Tup (fun _ => Unit) sig → Blocks V₁ (fun _ => Unit) rs sig)
      (k₁ : Tup (fun _ => Unit) sig → Expr V₁ (fun _ => Unit) rs) pa pb pc pd,
      (∀ Js₁ {ts} (i : Member ts sig) xs a' b' c' d',
        (tr a' b' c' d' ((b₁ Js₁).get i xs)).callsOk a x) →
      (∀ Js₁ a' b' c' d', (tr a' b' c' d' (k₁ Js₁)).callsOk a x) →
      (tr pa pb pc pd (.group b₁ k₁)).callsOk a x) :
    (tr pa pb pc pd e₁).callsOk a x := by
  induction hwf using Wf.induct generalizing pa pb pc pd with
  | let_ _ _ ih =>
    exact hlet _ _ pa pb pc pd fun xs a' b' c' d' => ih xs (Tup.units _) a' b' c' d' hc
  | roAddr _ _ ih =>
    exact hroAddr _ _ pa pb pc pd fun p a' b' c' d' => ih p () a' b' c' d' hc
  | fnAddr _ _ ih =>
    exact hfnAddr _ _ pa pb pc pd fun p a' b' c' d' => ih p () a' b' c' d' hc
  | load t _ _ ih => exact hload t _ _ pa pb pc pd fun v a' b' c' d' => ih v () a' b' c' d' hc
  | store _ _ _ ih => exact hstore _ _ _ pa pb pc pd fun a' b' c' d' => ih a' b' c' d' hc
  | call f _ _ ih =>
    exact hcall f _ _ pa pb pc pd hc.1 fun xs a' b' c' d' => ih xs (Tup.units _) a' b' c' d' hc.2
  | callTable tbl _ _ _ ih =>
    exact hcallTable tbl _ _ _ pa pb pc pd hc.1 fun xs a' b' c' d' =>
      ih xs (Tup.units _) a' b' c' d' hc.2
  | callInd _ _ _ ih =>
    exact hcallInd _ _ _ pa pb pc pd fun xs a' b' c' d' =>
      ih xs (Tup.units _) a' b' c' d' hc
  | stackalloc size align _ _ ihb ihk =>
    exact hstackalloc size align _ _ pa pb pc pd
      (fun p a' b' c' d' => ihb p () () () a' b' c' d' hc.1)
      (fun xs a' b' c' d' => ihk xs (Tup.units _) a' b' c' d' hc.2)
  | jnz _ _ _ iht ihe =>
    exact hjnz _ _ _ pa pb pc pd (fun a' b' c' d' => iht a' b' c' d' hc.1)
      (fun a' b' c' d' => ihe a' b' c' d' hc.2)
  | jump _ _ => exact hjump _ _ pa pb pc pd
  | ret _ => exact hret _ pa pb pc pd
  | exit f _ => exact hexit f _ pa pb pc pd hc
  | hlt => exact hhlt pa pb pc pd
  | group _ _ ihb ihk =>
    exact hgroup _ _ pa pb pc pd
      (fun Js₁ _ i xs a' b' c' d' => ihb Js₁ (Tup.units _) i xs (Tup.units _) a' b' c' d'
        (Blocks.callsOk_get hc.1 i))
      (fun Js₁ a' b' c' d' => ihk Js₁ (Tup.units _) a' b' c' d' hc.2)

private theorem expr_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (tr : Expr (fun _ => Unit) (fun _ => Unit) rs → Expr (fun _ => Unit) (fun _ => Unit) rs)
    {e : Expr (fun _ => Unit) (fun _ => Unit) rs} (hc : e.callsOk a x)
    (hlet : ∀ {ts} op (k : Tup (fun _ => Unit) ts → _),
      (∀ xs, (tr (k xs)).callsOk a x) → (tr (.let_ op k)).callsOk a x)
    (hroAddr : ∀ sym (k : Unit → _), (tr (k ())).callsOk a x → (tr (.roAddr sym k)).callsOk a x)
    (hfnAddr : ∀ sym (k : Unit → _), (tr (k ())).callsOk a x → (tr (.fnAddr sym k)).callsOk a x)
    (hload : ∀ t arg (k : Unit → _), (tr (k ())).callsOk a x → (tr (.load t arg k)).callsOk a x)
    (hstore : ∀ {t} (v : Arg (fun _ => Unit) t) (arg : Arg (fun _ => Unit) i64) k,
      (tr k).callsOk a x → (tr (.store v arg k)).callsOk a x)
    (hcall : ∀ {as bs} {hint : InlineHint} f (args : Tup (Arg (fun _ => Unit)) as)
      (k : Tup (fun _ => Unit) bs → _),
      (f, as, bs) ∈ a → (∀ xs, (tr (k xs)).callsOk a x) →
      (tr (.call f (hint := hint) args k)).callsOk a x)
    (hcallTable : ∀ {as bs} tbl (idx : Arg (fun _ => Unit) i32)
      (args : Tup (Arg (fun _ => Unit)) as)
      (k : Tup (fun _ => Unit) bs → _),
      (∀ f ∈ tbl.targets, (f, as, bs) ∈ a) → (∀ xs, (tr (k xs)).callsOk a x) →
      (tr (.callTable tbl idx args k)).callsOk a x)
    (hcallInd : ∀ {as bs} (fn : Arg (fun _ => Unit) i64)
      (args : Tup (Arg (fun _ => Unit)) as)
      (k : Tup (fun _ => Unit) bs → _),
      (∀ xs, (tr (k xs)).callsOk a x) →
      (tr (.callInd fn args k)).callsOk a x)
    (hstackalloc : ∀ {ts} size align (body : Unit → Unit → Expr (fun _ => Unit) (fun _ => Unit) rs)
      (k : Tup (fun _ => Unit) ts → _),
      (tr (body () ())).callsOk a x → (∀ xs, (tr (k xs)).callsOk a x) →
      (tr (.stackalloc size align body k)).callsOk a x)
    (hjnz : ∀ c t e, (tr t).callsOk a x → (tr e).callsOk a x → (tr (.jnz c t e)).callsOk a x)
    (hjump : ∀ {ts} j (args : Tup (Arg (fun _ => Unit)) ts), (tr (.jump j args)).callsOk a x)
    (hret : ∀ (vs : Tup (Arg (fun _ => Unit)) rs), (tr (.ret vs)).callsOk a x)
    (hexit : ∀ {as} f (args : Tup (Arg (fun _ => Unit)) as), f ∈ x →
      (tr (.exit f args)).callsOk a x)
    (hhlt : (tr .hlt).callsOk a x)
    (hgroup : ∀ {sig} (b : Tup (fun _ => Unit) sig → _) (k : Tup (fun _ => Unit) sig → _),
      (∀ {ts} (i : Member ts sig) xs, (tr ((b (Tup.units sig)).get i xs)).callsOk a x) →
      (tr (k (Tup.units sig))).callsOk a x → (tr (.group b k)).callsOk a x) :
    (tr e).callsOk a x := by
  induction e using Expr.induct with
  | let_ _ _ ih => exact hlet _ _ fun xs => ih xs (tup_units_unit_eq xs ▸ hc)
  | roAddr _ _ ih => exact hroAddr _ _ (ih () hc)
  | fnAddr _ _ ih => exact hfnAddr _ _ (ih () hc)
  | load _ _ _ ih => exact hload _ _ _ (ih () hc)
  | store _ _ _ ih => exact hstore _ _ _ (ih hc)
  | call _ _ _ ih => exact hcall _ _ _ hc.1 fun xs => ih xs (tup_units_unit_eq xs ▸ hc.2)
  | callTable _ _ _ _ ih =>
    exact hcallTable _ _ _ _ hc.1 fun xs => ih xs (tup_units_unit_eq xs ▸ hc.2)
  | callInd _ _ _ ih =>
    exact hcallInd _ _ _ fun xs => ih xs (tup_units_unit_eq xs ▸ hc)
  | stackalloc size align _ _ ihb ihk =>
    exact hstackalloc size align _ _ (ihb () () hc.1) fun xs => ihk xs (tup_units_unit_eq xs ▸ hc.2)
  | jnz _ _ _ iht ihe => exact hjnz _ _ _ (iht hc.1) (ihe hc.2)
  | jump _ _ => exact hjump _ _
  | ret _ => exact hret _
  | exit _ _ => exact hexit _ _ hc
  | hlt => exact hhlt
  | group _ _ ihb ihk =>
    exact hgroup _ _ (fun i xs => tup_units_unit_eq xs ▸
      ihb (Tup.units _) i (Tup.units _) (Blocks.callsOk_get hc.1 i)) (ihk (Tup.units _) hc.2)

local macro "exact_s" f:term "," h:ident : tactic =>
  `(tactic| (first | exact $f _ $h | exact $f () $h | exact $f (_, _) $h))

local macro "calls_wf_std" unfoldFn:tactic bget:tactic : tactic =>
  `(tactic| (all_goals try (first
    | ((intro _ _ _ s hD ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact_s (ih _), hD); done)
    | ((intro _ _ _ _ s hD ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact_s (ih _), hD); done)
    | ((intro _ _ _ _ _ s hD ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact_s ih, hD); done)
    | ((intro _ _ _ _ _ _ s hD ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact_s (ih _), hD); done)
    | ((intro _ _ _ _ _ _ s hD hm ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨hm, ?_⟩; exact_s (ih _), hD); done)
    | ((intro _ _ _ _ _ _ _ s hD hm ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨hm, ?_⟩; exact_s (ih _), hD); done)
    | ((intro _ _ _ _ s hD iht ihe; $unfoldFn; (try dsimp only [Expr.callsOk]);
        constructor; exact_s iht, hD; exact_s ihe, hD); done)
    | ((intro _ _ _ _ _ _ s hD ihb ihk; $unfoldFn; (try dsimp only [Expr.callsOk]);
        constructor; exact_s (ihb _ _), trivial; exact_s (ihk _), hD); done)
    | ((intros; (first | ($unfoldFn; exact trivial) | exact trivial)); done)
    | ((intro _ _ _ _ s hD hx; (first | ($unfoldFn; exact hx) | exact hx)); done)
    | ((intro _ _ _ _ s hD ihb ihk; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨blocks_callsOk_of_get_rw _ fun i => ?_, ?_⟩;
        ($bget; exact_s (ihb _ i _), hD); exact_s (ihk _), hD); done))))

local macro "exact4" f:term : tactic =>
  `(tactic| (first | exact $f _ _ _ _ | exact $f _ _ _ ()))

local macro "calls_wf4_std" unfoldFn:tactic bget:tactic : tactic =>
  `(tactic| (all_goals try (first
    | ((intro _ _ a b c d ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact4 (ih _)); done)
    | ((intro _ _ _ a b c d ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact4 (ih _)); done)
    | ((intro _ _ _ _ a b c d ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact4 ih); done)
    | ((intro _ _ _ _ _ a b c d ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        exact4 (ih _)); done)
    | ((intro _ _ _ _ _ a b c d hm ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨hm, ?_⟩; exact4 (ih _)); done)
    | ((intro _ _ _ _ _ _ a b c d hm ih; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨hm, ?_⟩; exact4 (ih _)); done)
    | ((intro _ _ _ a b c d iht ihe; $unfoldFn; (try dsimp only [Expr.callsOk]);
        constructor; exact4 iht; exact4 ihe); done)
    | ((intro _ _ _ _ _ a b c d ihb ihk; $unfoldFn; (try dsimp only [Expr.callsOk]);
        constructor; exact4 (ihb _); exact4 (ihk _)); done)
    | ((intros; (first | ($unfoldFn; exact trivial) | exact trivial)); done)
    | ((intro _ _ _ a b c d hx; (first | ($unfoldFn; exact hx) | exact hx)); done)
    | ((intro _ _ _ a b c d ihb ihk; $unfoldFn; (try dsimp only [Expr.callsOk]);
        refine ⟨blocks_callsOk_of_get_rw _ fun i => ?_, ?_⟩;
        ($bget; exact4 (ihb _ i _)); exact4 (ihk _)); done))))

/-! ## Core passes: `fold`, `canon`, `copy`, `gvn`, `divConst`, `memLoad` -/

private theorem fold_let' {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (op : Op (FVal V) ts) (k : Tup (FVal V) ts → Expr (FVal V) L rs) :
    _root_.LeanQbe.T.fold next (.let_ op k) =
      match op.simpAct with
      | some act => _root_.LeanQbe.T.fold next (k (act.apply op.args))
      | none =>
        match op.simpProv? with
        | some res => _root_.LeanQbe.T.fold next (k res)
        | none =>
          let step := op.foldEmit next k
          .let_ step.op fun xs =>
            _root_.LeanQbe.T.fold (next + step.ts'.length) (k (step.wrap xs)) := by
  delta _root_.LeanQbe.T.fold; dsimp only [Expr.brecOn, Expr.rec, _root_.LeanQbe.T.fold._f]
  cases op.simpAct <;> cases op.simpProv? <;> rfl

private theorem fold_callTable' {V : Ty → Type} {L : List Ty → Type} {as bs rs : List Ty}
    (next : Nat) (tbl : CallTable) (idx : Arg (FVal V) i32) (args : Tup (Arg (FVal V)) as)
    (k : Tup (FVal V) bs → Expr (FVal V) L rs) :
    _root_.LeanQbe.T.fold next (.callTable tbl idx args k) =
      match idx.fout with
      | .imm c =>
        match tbl.targets[c.toNat]? with
        | some f => .call f (tupMapArg (fun _ => Arg.fout) args) fun xs =>
            _root_.LeanQbe.T.fold (next + bs.length) (k (freshFVals bs xs next))
        | none => .hlt
      | .var v => .callTable tbl (.var v) (tupMapArg (fun _ => Arg.fout) args) fun xs =>
          _root_.LeanQbe.T.fold (next + bs.length) (k (freshFVals bs xs next)) := by
  delta _root_.LeanQbe.T.fold; dsimp only [Expr.brecOn, Expr.rec, _root_.LeanQbe.T.fold._f]
  cases idx.fout with
  | imm c => cases tbl.targets[c.toNat]? <;> rfl
  | var _ => rfl

/-- `Func.fold` preserves `Expr.callsOk`. -/
public theorem Func.fold_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.fold f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  refine wf_callsOk (fun b e => _root_.LeanQbe.T.fold b e) (fun _ _ => True)
    (hf (FVal _) _ _ _ (freshFVals as (Tup.units as) 0) _) as.length trivial hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf_std (dsimp only [_root_.LeanQbe.T.fold]) (rw [foldB_get])
  · intro _ _ op _ _ _ ih; rw [fold_let']
    cases op.simpAct with
    | some _ => exact ih _ _ trivial
    | none => cases op.simpProv? <;> exact ih _ _ trivial
  · intro _ _ _ tbl idx _ _ _ _ hm ih; rw [fold_callTable']
    cases idx.fout with
    | imm c =>
      dsimp only
      cases ht : tbl.targets[c.toNat]? with
      | some f => dsimp only [Expr.callsOk]; exact ⟨hm f (List.mem_of_getElem? ht), ih _ _ trivial⟩
      | none => exact trivial
    | var _ => dsimp only [Expr.callsOk]; exact ⟨hm, ih _ _ trivial⟩
  · intro _ c _ _ _ _ iht ihe; dsimp only [_root_.LeanQbe.T.fold]
    cases c.fout with
    | imm bv => cases bv <;> first | exact iht _ trivial | exact ihe _ trivial
    | var _ => exact ⟨iht _ trivial, ihe _ trivial⟩

/-- `Func.canon` preserves `Expr.callsOk`. -/
public theorem Func.canon_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.canon f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  refine wf_callsOk (fun b e => _root_.LeanQbe.T.canon b e) (fun _ _ => True)
    (hf (CanonVal _) _ _ _ (freshCanonVals as (Tup.units as) 0) _) as.length trivial hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf_std (dsimp only [_root_.LeanQbe.T.canon]) (rw [canonB_get])

private theorem copy_let' {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (op : Op (CVal V) ts) (k : Tup (CVal V) ts → Expr (CVal V) L rs) :
    _root_.LeanQbe.T.copy next (.let_ op k) =
      match op.copyLet next with
      | .elim res => _root_.LeanQbe.T.copy next (k res)
      | .emit op' next' wrap =>
        .let_ op' fun xs => _root_.LeanQbe.T.copy next' (k (wrap xs)) := by
  delta _root_.LeanQbe.T.copy; dsimp only [Expr.brecOn, Expr.rec, _root_.LeanQbe.T.copy._f]
  cases op.copyLet next <;> rfl

/-- `Func.copy` preserves `Expr.callsOk`. -/
public theorem Func.copy_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.copy f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  refine wf_callsOk (fun b e => _root_.LeanQbe.T.copy b e) (fun _ _ => True)
    (hf (CVal _) _ _ _ (freshCVals as (Tup.units as) 0) _) as.length trivial hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf_std (dsimp only [_root_.LeanQbe.T.copy]) (rw [copyB_get])
  · intro _ _ op _ b _ ih; rw [copy_let']
    cases op.copyLet b <;> exact ih _ _ trivial

private theorem gvn_let' {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (tbl : GvnTbl V) (op : Op (GVal V) ts)
    (k : Tup (GVal V) ts → Expr (GVal V) L rs) :
    _root_.LeanQbe.T.gvn next tbl (.let_ op k) =
      if op.code.isEffectful then
        .let_ { sig := op.sig, code := op.code, args := tupGOut op.args } fun xs =>
          _root_.LeanQbe.T.gvn (next + ts.length) tbl (k (freshGVals ts xs next))
      else
        match tbl.find op.sig ts op.code (tupGKey op.args) with
        | some cached => _root_.LeanQbe.T.gvn next tbl (k cached)
        | none =>
          .let_ { sig := op.sig, code := op.code, args := tupGOut op.args } fun xs =>
            let gs := freshGVals ts xs next
            _root_.LeanQbe.T.gvn (next + ts.length)
              (tbl.insert op.sig ts op.code (tupGKey op.args) gs) (k gs) := by
  delta _root_.LeanQbe.T.gvn; dsimp only [Expr.brecOn, Expr.rec, _root_.LeanQbe.T.gvn._f]
  cases op.code.isEffectful
  · cases tbl.find op.sig ts op.code (tupGKey op.args) <;> rfl
  · rfl

/-- `Func.gvn` preserves `Expr.callsOk`. -/
public theorem Func.gvn_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.gvn f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  refine wf_callsOk (fun (s : Nat × GvnTbl (fun _ => Unit)) e => _root_.LeanQbe.T.gvn s.1 s.2 e)
    (fun _ _ => True) (hf (GVal _) _ _ _ (freshGVals as (Tup.units as) 0) _) (as.length, .empty)
    trivial hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf_std (dsimp only [_root_.LeanQbe.T.gvn]) (rw [gvnB_get])
  · intro _ _ op _ s _ ih; rw [gvn_let']
    by_cases heff : op.code.isEffectful = true
    · simp only [heff, ↓reduceIte]; dsimp only [Expr.callsOk]; exact ih _ (_, _) trivial
    · simp only [heff]
      cases s.2.find op.sig _ op.code (tupGKey op.args) with
      | some _ => exact ih _ (_, _) trivial
      | none => dsimp only [Expr.callsOk]; exact ih _ (_, _) trivial

section DivConstCalls

private theorem emitUDiv_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (n : Nat) (v : Arg (fun _ => Unit) (.bits n)) (d : BitVec n)
    (k : Arg (fun _ => Unit) (.bits n) → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ r, (k r).callsOk a x) : ∀ e, emitUDivConst n v d k = some e → e.callsOk a x := by
  intro e he; dsimp only [emitUDivConst] at he; repeat' split at he
  all_goals cases he; all_goals ((try dsimp only [Expr.callsOk]); exact hk _)

private theorem emitURem_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (n : Nat) (v : Arg (fun _ => Unit) (.bits n)) (d : BitVec n)
    (k : Arg (fun _ => Unit) (.bits n) → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ r, (k r).callsOk a x) : ∀ e, emitURemConst n v d k = some e → e.callsOk a x := by
  intro e he; dsimp only [emitURemConst] at he; repeat' split at he
  all_goals try cases he
  all_goals first
    | ((try dsimp only [Expr.callsOk]); exact hk _)
    | exact emitUDiv_callsOk n v d _ (fun _ => by (try dsimp only [Expr.callsOk]); exact hk _) e he

private theorem emitSDiv_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (n : Nat) (v : Arg (fun _ => Unit) (.bits n)) (d : BitVec n)
    (k : Arg (fun _ => Unit) (.bits n) → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ r, (k r).callsOk a x) : ∀ e, emitSDivConst n v d k = some e → e.callsOk a x := by
  intro e he; dsimp only [emitSDivConst] at he; repeat' split at he
  all_goals cases he; all_goals try dsimp only
  all_goals repeat' (first | ((try dsimp only [Expr.callsOk]); exact hk _) | split)

private theorem emitSRem_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (n : Nat) (v : Arg (fun _ => Unit) (.bits n)) (d : BitVec n)
    (k : Arg (fun _ => Unit) (.bits n) → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ r, (k r).callsOk a x) : ∀ e, emitSRemConst n v d k = some e → e.callsOk a x := by
  intro e he; dsimp only [emitSRemConst] at he; repeat' split at he
  all_goals try cases he
  all_goals first
    | ((try dsimp only [Expr.callsOk]); exact hk _)
    | exact emitSDiv_callsOk n v d _ (fun _ => by (try dsimp only [Expr.callsOk]); exact hk _) e he

private theorem option_getD_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    {o : Option (Expr (fun _ => Unit) (fun _ => Unit) rs)}
    {fb : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (ho : ∀ e, o = some e → e.callsOk a x) (hfb : fb.callsOk a x) :
    (o.getD fb).callsOk a x := by
  cases o with
  | none => exact hfb
  | some e => exact ho e rfl

private theorem divConstOp_callsOk {a : List SigEntry} {x : List Sym} {rs ts : List Ty}
    (op : Op (Arg (fun _ => Unit)) ts)
    (k : Tup (Arg (fun _ => Unit)) ts → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ res, (k res).callsOk a x) : (divConstOp op k).callsOk a x := by
  dsimp only [divConstOp]
  rcases flattenOp op with ⟨code, args⟩
  cases code with
  | udiv n =>
    rcases args with ⟨v, b, ⟨⟩⟩
    cases b with
    | var _ => dsimp only [Expr.callsOk]; exact hk _
    | imm d =>
      exact option_getD_callsOk (emitUDiv_callsOk n v d _ (fun _ => hk _))
        (by dsimp only [Expr.callsOk]; exact hk _)
  | urem n =>
    rcases args with ⟨v, b, ⟨⟩⟩
    cases b with
    | var _ => dsimp only [Expr.callsOk]; exact hk _
    | imm d =>
      exact option_getD_callsOk (emitURem_callsOk n v d _ (fun _ => hk _))
        (by dsimp only [Expr.callsOk]; exact hk _)
  | sdiv n =>
    rcases args with ⟨v, b, ⟨⟩⟩
    cases b with
    | var _ => dsimp only [Expr.callsOk]; exact hk _
    | imm d =>
      exact option_getD_callsOk (emitSDiv_callsOk n v d _ (fun _ => hk _))
        (by dsimp only [Expr.callsOk]; exact hk _)
  | srem n =>
    rcases args with ⟨v, b, ⟨⟩⟩
    cases b with
    | var _ => dsimp only [Expr.callsOk]; exact hk _
    | imm d =>
      exact option_getD_callsOk (emitSRem_callsOk n v d _ (fun _ => hk _))
        (by dsimp only [Expr.callsOk]; exact hk _)
  | _ => all_goals (dsimp only [Expr.callsOk]; exact hk _)

private theorem divConstB_get_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (Arg V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
    (divConstB bs).get i xs = divConst (bs.get i (toArgTup xs))
  | _ :: _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ bt, _, .there i', xs => divConstB_get_eq bt i' xs

end DivConstCalls

/-- `Func.divConst` preserves `Expr.callsOk`. -/
public theorem Func.divConst_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.divConst f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  refine wf_callsOk (fun (_ : Unit) e => _root_.LeanQbe.T.divConst e) (fun _ _ => True)
    (hf (Arg _) _ _ _ (toArgTup (Tup.units as)) _) () trivial hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf_std (dsimp only [_root_.LeanQbe.T.divConst]) (rw [divConstB_get_eq])
  · intro _ _ op _ _ _ ih; exact divConstOp_callsOk op _ fun res => ih res () trivial

private def mstGet' :
    MemSumBlocks → {sig : List (List Ty)} → {ts : List Ty} → Member ts sig → MemSumTree
  | .nil, _, _, _ => .leaf
  | .cons kh _, _, _, .here => kh
  | .cons _ kt, _, _, .there i => mstGet' kt i

private theorem memLoadSweepB_get_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (bo : BaseOffMap) (ca : List (CacheEntry V)) :
    {sig : List (List Ty)} → (mbs : MemSumBlocks) → (bs : Blocks (MVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
    (memLoadSweepB n bo ca mbs bs).get i xs =
      memLoadSweep (n + ts.length) bo ca (mstGet' mbs i) (bs.get i (freshMVals ts xs n))
  | _ :: _, .nil, .cons _ _, _, .here, _ | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .nil, .cons _ bt, _, .there i', xs => memLoadSweepB_get_eq n bo ca .nil bt i' xs
  | _ :: _, .cons _ kt, .cons _ bt, _, .there i', xs => memLoadSweepB_get_eq n bo ca kt bt i' xs

/-- `Func.memLoad` preserves `Expr.callsOk`. -/
public theorem Func.memLoad_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.memLoad f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  refine wf_callsOk4 (fun n bo ca mst e => memLoadSweep n bo ca mst e)
    (hf (MVal _) _ _ _ (freshMVals as (Tup.units as) 0) _) as.length .empty [] _ hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals calls_wf4_std (dsimp only [memLoadSweep]) (rw [memLoadSweepB_get_eq])
  · intro t arg _ _ pb pc pd ih
    rw [MemLoadImpl.memLoadSweep_load']; dsimp only
    cases lookupCache (resolveKey pb arg.mkey) t (applySeed pc pd).1 <;>
      first | exact ih _ _ _ _ _ | (dsimp only [Expr.callsOk]; exact ih _ _ _ _ _)

/-! ## DCE, `assumeElim`, `mergeRets` -/

private theorem dceSweepB_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (kbs : KeepBlocks) →
    (bs : Blocks (OptV (fun _ => Unit)) (fun _ => Unit) rs sig) →
    (∀ {ts} (i : Member ts sig) (xs : Tup (OptV (fun _ => Unit)) ts) (kt : KeepTree),
      (dceSweep kt (bs.get i xs)).callsOk a x) →
    (dceSweepB kbs bs).callsOk a x
  | _, _, .nil, _ => trivial
  | _, .nil, .cons _ bt, h => ⟨trivial, dceSweepB_callsOk .nil bt fun i => h (.there i)⟩
  | _, .cons kh kt, .cons _ bt, h =>
    ⟨h .here (someTup _ (Tup.units _)) kh, dceSweepB_callsOk kt bt fun i => h (.there i)⟩

private theorem dceSweepBP_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (kbs : DceParam.PBlocks) →
    (bs : Blocks (OptV (fun _ => Unit)) (DceParam.NLabel (fun _ => Unit)) rs sig) →
    (∀ {ts} (i : Member ts sig) (xs : Tup (OptV (fun _ => Unit)) ts) (kt : DceParam.PTree),
      (DceParam.dceSweepP kt (bs.get i xs)).callsOk a x) →
    (DceParam.dceSweepBP kbs bs).callsOk a x
  | [], _, .nil, _ => trivial
  | _ :: _, kbs, .cons _ bt, h =>
    ⟨h .here _ kbs.hd, dceSweepBP_callsOk kbs.tl bt fun i => h (.there i)⟩

local macro "calls_dce" unfoldFn:tactic bthm:ident : tactic =>
  `(tactic| (all_goals first
    | ((intro _ _ _ kt _ ih; cases kt with
        | node1 kt' => $unfoldFn; exact ih _ kt' trivial
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ kt _ ih; cases kt with
        | letNode keep kt' => cases keep <;> ($unfoldFn; exact ih _ kt' trivial)
        | _ => (first | ($unfoldFn; exact trivial) | exact trivial)); done)
    | ((intro _ _ _ _ _ kt _ ih; cases kt with
        | node1 kt' => $unfoldFn; exact ih kt' trivial
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ _ _ kt _ ih; cases kt with
        | node1 kt' => $unfoldFn; exact ih _ kt' trivial
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ _ _ kt _ hm ih; cases kt with
        | node1 kt' => $unfoldFn; exact ⟨hm, ih _ kt' trivial⟩
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ _ _ _ kt _ hm ih; cases kt with
        | node1 kt' => $unfoldFn; exact ⟨hm, ih _ kt' trivial⟩
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ kt _ iht ihe; cases kt with
        | node2 ktt kte => $unfoldFn; exact ⟨iht ktt trivial, ihe kte trivial⟩
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ _ _ kt _ ihb ihk; cases kt with
        | node2 ktb ktk => $unfoldFn; exact ⟨ihb _ _ ktb trivial, ihk _ ktk trivial⟩
        | _ => $unfoldFn; exact trivial); done)
    | ((intro _ _ _ _ kt _ hx; (first | ($unfoldFn; exact hx) | exact hx)); done)
    | ((intro _ _ _ _ kt _ ihb ihk; cases kt with
        | groupNode kbs ktk =>
          $unfoldFn
          exact ⟨$bthm kbs _ fun i xs kt' => ihb _ i xs kt' trivial, ihk _ ktk trivial⟩
        | _ => $unfoldFn; exact trivial); done)
    | ((intros; (first | ($unfoldFn; exact trivial) | exact trivial)); done)))

/-- `Func.dceWith` (including `Func.dce` and `Func.deadLoadElim`) preserves `Expr.callsOk`. -/
public theorem Func.dceWith_callsOk (dropLets dropLoads : Bool)
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.dceWith dropLets dropLoads f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  refine wf_callsOk (fun (kt : KeepTree) e => dceSweep kt e) (fun _ _ => True)
    (hf (OptV _) _ _ _ (someTup as (Tup.units as)) _) _ trivial hc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  calls_dce (dsimp only [dceSweep]) dceSweepB_callsOk

/-- `Func.dce` preserves `Expr.callsOk`. -/
public theorem Func.dce_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.dce f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.dceWith_callsOk true false hf hc

/-- `Func.deadLoadElim` preserves `Expr.callsOk`. -/
public theorem Func.deadLoadElim_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.deadLoadElim f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  Func.dceWith_callsOk false true hf hc

/-- `Func.dcePWith` (including `Func.dceP`) preserves `Expr.callsOk`. -/
public theorem Func.dcePWith_callsOk (dl dld : Bool) (rounds : Nat := 0)
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.dcePWith dl dld rounds f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.dcePWith]; split
  · refine wf_callsOk (fun (kt : DceParam.PTree) e => DceParam.dceSweepP kt e) (fun _ _ => True)
      (hf (OptV _) _ (DceParam.NLabel _) _ (someTup as (Tup.units as)) _) _ trivial hc
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    calls_dce (dsimp only [DceParam.dceSweepP]) dceSweepBP_callsOk
  · exact Func.dceWith_callsOk dl dld hf hc

/-- `Func.dceP` preserves `Expr.callsOk`. -/
public theorem Func.dceP_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) (rounds : Nat := 0)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.dceP f rounds) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.dcePWith_callsOk true false rounds hf hc

mutual
private theorem callsOkTF_assumeElim {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    (tf : TFlat rs) → PassFlatKit.callsOkTF a x tf → PassFlatKit.callsOkTF a x tf.assumeElim
  | .let_ _ k, h => by
    dsimp only [TFlat.assumeElim]
    split
    · trivial
    · exact callsOkTF_assumeElim k h
  | .roAddr _ k, h | .fnAddr _ k, h => by
    dsimp only [TFlat.assumeElim]
    first
    | exact callsOkTF_assumeElim k h
    | (split; · trivial; · exact callsOkTF_assumeElim k h)
  | .load _ _ k, h => by
    dsimp only [TFlat.assumeElim]
    split
    · trivial
    · exact callsOkTF_assumeElim k h
  | .store _ _ k, h => by
    dsimp only [TFlat.assumeElim]
    split
    · trivial
    · exact callsOkTF_assumeElim k h
  | .call _ _ _ k _, h => ⟨h.1, callsOkTF_assumeElim k h.2⟩
  | .callTable _ _ _ _ k, h => ⟨h.1, callsOkTF_assumeElim k h.2⟩
  | .callInd _ _ _ k, h => callsOkTF_assumeElim k h
  | .stackalloc _ _ _ body k, h => ⟨callsOkTF_assumeElim body h.1, callsOkTF_assumeElim k h.2⟩
  | .jnz _ t e, h => by
    dsimp only [TFlat.assumeElim, TFlat.mkJnzAssume]
    split
    · split
      · trivial
      · exact callsOkTF_assumeElim t h.1
    · split
      · exact callsOkTF_assumeElim e h.2
      · exact ⟨callsOkTF_assumeElim t h.1, callsOkTF_assumeElim e h.2⟩
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
  | .group bs k, h => by
    dsimp only [TFlat.assumeElim]
    split
    · trivial
    · exact ⟨callsOkBs_assumeElim bs h.1, callsOkTF_assumeElim k h.2⟩

private theorem callsOkBs_assumeElim {a : List SigEntry} {x : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    PassFlatKit.callsOkBs a x tb → PassFlatKit.callsOkBs a x tb.assumeElim
  | _, .nil, h => h
  | _, .cons b bs, h => ⟨callsOkTF_assumeElim b h.1, callsOkBs_assumeElim bs h.2⟩
end

/-- `Func.assumeElim` preserves `Expr.callsOk`. -/
public theorem Func.assumeElim_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.assumeElim f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.assumeElim]
  rw [PassFlatKit.denoteFunc_callsOk_iff
    (TFlat.wfCheck_assumeElim (PassFlatKit.reifyFunc_wfCheck hf))]
  exact callsOkTF_assumeElim (reifyFunc f) ((PassFlatKit.callsOkTF_reify_iff hf).2 hc)

private theorem callsOkBs_mkConstRetTBlocks {a : List SigEntry} {e : List Sym}
    {rs : List Ty} (exitIdx : Nat) :
    (consts : List (Tup Val rs)) →
    PassFlatKit.callsOkBs a e (mkConstRetTBlocks exitIdx consts)
  | [] => trivial
  | _ :: cs => ⟨trivial, callsOkBs_mkConstRetTBlocks exitIdx cs⟩

mutual
private theorem callsOkTF_mergeRetsAux {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (baseIdx : Nat) (consts : List (Tup Val rs)) :
    (tf : TFlat rs) → PassFlatKit.callsOkTF a x tf →
    PassFlatKit.callsOkTF a x (tf.mergeRetsAux baseIdx consts)
  | .let_ _ k, h | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h =>
    callsOkTF_mergeRetsAux baseIdx consts k h
  | .call _ _ _ k _, h => ⟨h.1, callsOkTF_mergeRetsAux baseIdx consts k h.2⟩
  | .callTable _ _ _ _ k, h => ⟨h.1, callsOkTF_mergeRetsAux baseIdx consts k h.2⟩
  | .callInd _ _ _ k, h => callsOkTF_mergeRetsAux baseIdx consts k h
  | .stackalloc _ _ _ _ k, h => ⟨h.1, callsOkTF_mergeRetsAux baseIdx consts k h.2⟩
  | .jnz _ t e, h =>
    ⟨callsOkTF_mergeRetsAux baseIdx consts t h.1,
     callsOkTF_mergeRetsAux baseIdx consts e h.2⟩
  | .jump _ _, h | .exit _ _, h | .hlt, h => h
  | .ret vs, _ => by
    dsimp only [TFlat.mergeRetsAux]
    cases tupImm? vs with
    | none => exact trivial
    | some v =>
      dsimp only
      cases findConstOffset consts v <;> exact trivial
  | .group (sig := sig) bs k, h =>
    ⟨callsOkBs_mergeRetsAux (baseIdx + sig.length) consts bs h.1,
     callsOkTF_mergeRetsAux (baseIdx + sig.length) consts k h.2⟩

private theorem callsOkBs_mergeRetsAux {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (baseIdx : Nat) (consts : List (Tup Val rs)) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    PassFlatKit.callsOkBs a x tb → PassFlatKit.callsOkBs a x (tb.mergeRetsAux baseIdx consts)
  | _, .nil, h => h
  | _, .cons b bs, h =>
    ⟨callsOkTF_mergeRetsAux baseIdx consts b h.1,
     callsOkBs_mergeRetsAux baseIdx consts bs h.2⟩
end

private theorem callsOkTF_mergeRets {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (tf : TFlat rs) (h : PassFlatKit.callsOkTF a x tf) :
    PassFlatKit.callsOkTF a x tf.mergeRets := by
  dsimp only [TFlat.mergeRets]
  split
  · refine ⟨⟨trivial, callsOkBs_mkConstRetTBlocks _ _⟩, callsOkTF_mergeRetsAux 0 _ tf h⟩
  · exact h

/-- `Func.mergeRets` preserves `Expr.callsOk`. -/
public theorem Func.mergeRets_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.mergeRets f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.mergeRets_eq]; dsimp only; split
  · rw [PassFlatKit.denoteFunc_callsOk_iff
      (TFlat.wfCheck_mergeRets (PassFlatKit.reifyFunc_wfCheck hf))]
    exact callsOkTF_mergeRets (reifyFunc f) ((PassFlatKit.callsOkTF_reify_iff hf).2 hc)
  · exact hc

/-! ## Group simplification & loop peeling -/

/-- `Func.simplifyGroupPlan` preserves `Expr.callsOk`. -/
public theorem Func.simplifyGroupPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.simplifyGroupPlan f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  SgpImpl.simplifyGroupPlanFlat_callsOk (reifyFunc f) (PassFlatKit.reifyFunc_wfCheck hf)
    (by simpa [Func.renorm] using Func.renorm_callsOk hf hc)

/-- `Func.simplifyGroupFast` preserves `Expr.callsOk`. -/
public theorem Func.simplifyGroupFast_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.simplifyGroupFast f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.simplifyGroupFast_eq]; dsimp only
  have hden : ((denoteFunc (as := as) (reifyFunc f)) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
    simpa [Func.renorm] using Func.renorm_callsOk hf hc
  split
  · exact SgpImpl.simplifyGroupPlanFlat_callsOk (reifyFunc f)
      (PassFlatKit.reifyFunc_wfCheck hf) hden
  · exact hden

/-- `Func.peel` preserves `Expr.callsOk`. -/
public theorem Func.peel_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (maxLoopSize : Nat := 40)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.peel f maxLoopSize) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.peel]
  by_cases hsite : Peel.hasPeelSite maxLoopSize (reifyFunc f) 0 .empty = true
  · simp only [hsite, ↓reduceIte]
    have hpeel := Peel.peelFlat_callsOk (reifyFunc f) maxLoopSize
      (PassFlatKit.reifyFunc_wfCheck hf) ((PassFlatKit.callsOkTF_reify_iff hf).2 hc)
    have hwf' := Peel.peelFlat_wfCheck (reifyFunc f) maxLoopSize (PassFlatKit.reifyFunc_wfCheck hf)
    dsimp only [Peel.peelFlat] at hpeel hwf'
    simp only [hsite, ↓reduceIte] at hpeel hwf'
    exact (PassFlatKit.denoteFunc_callsOk_iff hwf').2 hpeel
  · simp only [hsite, Bool.false_eq_true, ↓reduceIte]
    exact hc

/-- `Func.peelFastWith` preserves `Expr.callsOk`. -/
public theorem Func.peelFastWith_callsOk (budget maxSize : Nat) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.peelFastWith budget maxSize f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [Func.peelFastWith_eq budget maxSize]; dsimp only
  split
  · rw [PassFlatKit.denoteFunc_callsOk_iff
      (Peel.peelFlat_wfCheck (reifyFunc f) budget (PassFlatKit.reifyFunc_wfCheck hf))]
    exact Peel.peelFlat_callsOk (reifyFunc f) budget (PassFlatKit.reifyFunc_wfCheck hf)
      ((PassFlatKit.callsOkTF_reify_iff hf).2 hc)
  · simpa [Func.renorm] using Func.renorm_callsOk hf hc

/-- `Func.peelFast` preserves `Expr.callsOk`. -/
public theorem Func.peelFast_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (budget : Nat := 24)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.peelFast f budget) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.peelFast_def f budget]
  exact Func.peelFastWith_callsOk budget 40 hf hc

/-! ## `licmPure`, `licm`, `addrRangeOptWith`, pipeline compositions -/

section LicmCalls

private theorem emitHoists_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (cont : Nat → VEnv (fun _ => Unit) → GvnTbl (fun _ => Unit) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hcont : ∀ b env tbl, (cont b env tbl).callsOk a x) :
    ∀ (hoists : List HoistOp) b env tbl, (emitHoists hoists b env tbl cont).callsOk a x
  | [], b, env, tbl => hcont b env tbl
  | _ :: rest, b, env, tbl => by
    dsimp only [emitHoists]; repeat' (first
      | exact emitHoists_callsOk cont hcont rest _ _ _
      | (dsimp only [Expr.callsOk]; exact emitHoists_callsOk cont hcont rest _ _ _) | split)

private def rbGet : RoBlocks → {sig : List (List Ty)} → {ts : List Ty} → Member ts sig → RoPlan
  | .nil, _, _, _ => .leaf
  | .cons kh _, _, _, .here => kh
  | .cons _ kt, _, _, .there i => rbGet kt i

private theorem roSweepB_get_eq' {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (b : Nat) (env : VEnv V) :
    {sig : List (List Ty)} → (rbs : RoBlocks) → (bs : Blocks V L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
    (roSweepB b env rbs bs).get i xs =
      roSweep (b + ts.length) (envInsertTup env b xs) (rbGet rbs i) (bs.get i xs)
  | _ :: _, .nil, .cons _ _, _, .here, _ | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .nil, .cons _ bt, _, .there i', xs => roSweepB_get_eq' b env .nil bt i' xs
  | _ :: _, .cons _ rbt, .cons _ bt, _, .there i', xs => roSweepB_get_eq' b env rbt bt i' xs

private theorem emitRoHoists_callsOk {a : List SigEntry} {x : List Sym} {rs : List Ty}
    (cont : Nat → VEnv (fun _ => Unit) → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hcont : ∀ b env, (cont b env).callsOk a x) :
    ∀ (hoists : List HoistLoad) b env, (emitRoHoists hoists b env cont).callsOk a x
  | [], b, env => hcont b env
  | _ :: rest, b, env => by
    dsimp only [emitRoHoists]; repeat' (first
      | exact emitRoHoists_callsOk cont hcont rest _ _
      | (dsimp only [Expr.callsOk]; exact emitRoHoists_callsOk cont hcont rest _ _) | split)

end LicmCalls

private theorem licmSweep_let' {V : Ty → Type} {L : List Ty → Type} {ts rs : List Ty}
    (next : Nat) (env : VEnv V) (tbl : GvnTbl V) (plan : HoistPlan) (op : Op (GVal V) ts)
    (k : Tup (GVal V) ts → Expr (GVal V) L rs) :
    licmSweep next env tbl plan (.let_ op k) =
      let kPlan := match plan with | .node1 p => p | _ => .leaf
      match tbl.find op.sig ts op.code (tupGKey op.args) with
      | some cached => licmSweep next env tbl kPlan (k cached)
      | none =>
        .let_ { sig := op.sig, code := op.code, args := tupGOut op.args } fun xs =>
          licmSweep (next + ts.length) (envInsertTup env next xs) tbl kPlan
            (k (freshGVals ts xs next)) := by
  delta licmSweep; dsimp only [Expr.brecOn, Expr.rec, licmSweep._f]
  cases plan <;> cases tbl.find op.sig ts op.code (tupGKey op.args) <;> rfl

/-- `Func.licmPure` preserves `Expr.callsOk`. -/
public theorem Func.licmPure_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.licmPure f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.licmPure]; split
  · refine wf_callsOk4 (fun b env tbl pl e => licmSweep b env tbl pl e)
      (hf (GVal _) _ _ _ (freshGVals as (Tup.units as) 0) _)
      as.length (envInsertTup .empty 0 (Tup.units as)) .empty _ hc
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals calls_wf4_std (dsimp only [licmSweep]) (rw [licmSweepB_get_eq])
    · intro _ op _ _ _ pc pl ih; rw [licmSweep_let']; dsimp only
      cases pc.find op.sig _ op.code (tupGKey op.args) <;>
        first | exact ih _ _ _ _ _ | (dsimp only [Expr.callsOk]; exact ih _ _ _ _ _)
    · intro _ _ _ b env tbl _ ihb ihk; dsimp only [licmSweep]
      refine emitHoists_callsOk _ ?_ _ b env tbl
      intro _ _ _; dsimp only [Expr.callsOk]
      exact ⟨blocks_callsOk_of_get_rw _ fun i => by
          rw [licmSweepB_get_eq]; exact ihb _ i _ _ _ _ _, ihk _ _ _ _ _⟩
  · exact hc

private theorem roSweep_load' {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (env : VEnv V) (plan : RoPlan) (t : Ty) (a : Arg V i64)
    (k : V t → Expr V L rs) :
    roSweep next env plan (.load t a k) =
      match plan with
      | .fwdLoad lvl kPlan =>
        match env.find? lvl with
        | some ⟨t', v⟩ =>
          if h : t' = t then roSweep next env kPlan (k (h ▸ v))
          else .load t a fun v => roSweep (next + 1) (env.insert next ⟨t, v⟩) kPlan (k v)
        | none => .load t a fun v => roSweep (next + 1) (env.insert next ⟨t, v⟩) kPlan (k v)
      | _ =>
        let kPlan := match plan with | .node1 p => p | _ => .leaf
        .load t a fun v => roSweep (next + 1) (env.insert next ⟨t, v⟩) kPlan (k v) := by
  delta roSweep; dsimp only [Expr.brecOn, Expr.rec, roSweep._f]; cases plan <;> rfl

/-- `Func.licm` preserves `Expr.callsOk`. -/
public theorem Func.licm_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.licm f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  dsimp only [Func.licm]; have hf1 := Func.licmPure_wf hf; have hc1 := Func.licmPure_callsOk hf hc
  split
  · refine Func.licmPure_callsOk (roSweepFunc_wf hf1) ?_
    refine wf_callsOk4 (fun b env pl (_ : Unit) e => roSweep b env pl e) (hf1 _ _ _ _ _ _)
      as.length (envInsertTup .empty 0 (Tup.units as)) _ () hc1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals calls_wf4_std (dsimp only [roSweep]) (rw [roSweepB_get_eq'])
    · intro t _ _ _ pb pl _ ih; rw [roSweep_load']
      cases pl with
      | fwdLoad lvl _ =>
        dsimp only
        cases pb.find? lvl with
        | none => dsimp only [Expr.callsOk]; exact ih _ _ _ _ ()
        | some p =>
          dsimp only
          by_cases h : p.1 = t
          · simp only [h, ↓reduceDIte]; exact ih _ _ _ _ ()
          · simp only [h, ↓reduceDIte]; dsimp only [Expr.callsOk]; exact ih _ _ _ _ ()
      | _ => dsimp only [Expr.callsOk]; exact ih _ _ _ _ ()
    · intro _ _ _ b env _ _ ihb ihk; dsimp only [roSweep]
      refine emitRoHoists_callsOk _ ?_ _ b env
      intro _ _; dsimp only [Expr.callsOk]
      exact ⟨blocks_callsOk_of_get_rw _ fun i => by
          rw [roSweepB_get_eq']; exact ihb _ i _ _ _ _ (), ihk _ _ _ _ ()⟩
  · exact hc1

/-- `Func.earlyCore` preserves `Expr.callsOk`. -/
public theorem Func.earlyCore_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.earlyCore f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.earlyCore_eq]; have h1 := Func.fold_wf hf; have h2 := Func.canon_wf h1
  have h3 := Func.copy_wf h2; have h4 := Func.gvn_wf h3
  exact Func.fold_callsOk (Func.copy_wf h4) (Func.copy_callsOk h4 (Func.gvn_callsOk h3
    (Func.copy_callsOk h2 (Func.canon_callsOk h1 (Func.fold_callsOk hf hc)))))

private structure CallsPass (allowed : List SigEntry) (exits : List Sym) (as rs : List Ty) where
  run : Func as rs → Func as rs
  wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf
  callsOk : ∀ {f : Func as rs}, f.Wf →
    (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
    ((run f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits

private def CallsPass.when {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (en : Bool) (p : CallsPass allowed exits as rs) : CallsPass allowed exits as rs where
  run f := if en then p.run f else f
  wf hf := by
    cases en
    · exact hf
    · exact p.wf hf
  callsOk hf hc := by
    cases en
    · exact hc
    · exact p.callsOk hf hc

private def CallsPass.whenPred {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (en : Bool) (pred : Func as rs → Bool) (p : CallsPass allowed exits as rs) :
    CallsPass allowed exits as rs where
  run f := if en && pred f then p.run f else f
  wf {f} hf := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.wf hf
    · exact hf
  callsOk {f} hf hc := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.callsOk hf hc
    · exact hc

private def CallsPass.runList {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (ps : List (CallsPass allowed exits as rs)) (f : Func as rs) : Func as rs :=
  ps.foldl (fun cur p => p.run cur) f

private theorem CallsPass.runList_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} :
    ∀ (ps : List (CallsPass allowed exits as rs)) {f : Func as rs}, f.Wf →
      (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
      ((CallsPass.runList ps f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
        allowed exits
  | [], _, _, hc => hc
  | p :: ps, _, hf, hc => CallsPass.runList_callsOk ps (p.wf hf) (p.callsOk hf hc)

private abbrev cpOf {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (run : Func as rs → Func as rs)
    (wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf)
    (callsOk : ∀ {f : Func as rs}, f.Wf →
      (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
      ((run f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    CallsPass allowed exits as rs :=
  ⟨run, wf, callsOk⟩

private def cpDcePCfg {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (cfg : OptConfig) : CallsPass allowed exits as rs where
  run f :=
    if cfg.dceP then
      let rds :=
        if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f) then 0 else cfg.dcePRounds
      Func.dceP f rds
    else f
  wf hf := by
    cases cfg.dceP
    · exact hf
    · exact Func.dceP_wf hf _
  callsOk hf hc := by
    cases cfg.dceP
    · exact hc
    · exact Func.dceP_callsOk hf _ hc

private def cpRenorm {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} :
    CallsPass allowed exits as rs where
  run := Func.renorm
  wf _ := Func.renorm_wf _
  callsOk hf hc := Func.renorm_callsOk hf hc

private def earlyOptCallsPasses (allowed : List SigEntry) (exits : List Sym)
    (cfg : OptConfig) (as rs : List Ty) : List (CallsPass allowed exits as rs) :=
  [ cpOf Func.earlyCore Func.earlyCore_wf Func.earlyCore_callsOk
  , CallsPass.whenPred cfg.ifOpt
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (cpOf Func.ifOpt Func.ifOpt_wf Func.ifOpt_callsOk)
  , CallsPass.when cfg.simplifyGroup
      (cpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_callsOk)
  , CallsPass.when cfg.peel
      (cpOf (Func.peelFastWith cfg.peelBudget cfg.peelMaxSize)
        (fun {_} _ => Func.peelFastWith_wf _ _ _)
        (Func.peelFastWith_callsOk _ _))
  , CallsPass.whenPred cfg.zeroPeel
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (cpOf (Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget })
        (Func.zeroPeelWith_wf _) (Func.zeroPeelWith_callsOk _))
  , cpOf Func.copy Func.copy_wf Func.copy_callsOk
  , cpOf Func.fold Func.fold_wf Func.fold_callsOk
  , cpDcePCfg cfg
  , cpRenorm ]

/-- Config-parameterized pre-`Legal` mid-end (`Func.earlyOptWith`) preserves `Expr.callsOk`. -/
public theorem Func.earlyOptWith_callsOk (cfg : OptConfig) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.earlyOptWith cfg f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.earlyOptWith_eq]
  by_cases he : cfg.enableEarly = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact CallsPass.runList_callsOk (earlyOptCallsPasses allowed exits cfg as rs) hf hc
  · simp only [he, Bool.not_false, ↓reduceIte]
    exact Func.renorm_callsOk hf hc

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) preserves `Expr.callsOk`. -/
public theorem Func.earlyOpt_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.earlyOpt f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.earlyOpt_eq]
  exact Func.earlyOptWith_callsOk {} hf hc

/-- Named-function wrapper for `Func.earlyOpt_callsOk`. -/
public theorem Fn.earlyOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {f : Fn} (hf : f.Wf) (hc : f.callsOk allowed exits) : f.earlyOpt.callsOk allowed exits :=
  Func.earlyOpt_callsOk hf hc

/-- `Func.lateCorePre` preserves `Expr.callsOk`. -/
public theorem Func.lateCorePre_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCorePre f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCorePre_eq]; have h1 := Func.fold_wf hf; have h2 := Func.canon_wf h1
  exact Func.copy_callsOk (Func.divConst_wf h2)
    (Func.divConst_callsOk h2 (Func.canon_callsOk h1 (Func.fold_callsOk hf hc)))

/-- `Func.loadGather` preserves `Expr.callsOk`. -/
public theorem Func.loadGather_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.loadGather f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.loadGather]
  have hwf0 := PassFlatKit.reifyFunc_wfCheck hf
  have hren := Func.renorm_callsOk hf hc
  cases (OptFlatLoadGather.planLoadGather as.length .empty .empty (reifyFunc f)).2.2 with
  | false => exact hren
  | true =>
    exact Func.dceWith_callsOk true true (Func.wf_of_denote _ rfl)
      (OptFlatLoadGather.loadGatherCoreFlat_callsOk (reifyFunc f) hwf0 hren)

/-- `Func.lateCorePost` preserves `Expr.callsOk`. -/
public theorem Func.lateCorePost_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCorePost f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCorePost_eq]
  have h1 := Func.memLoad_wf hf
  have h1g := Func.loadGather_wf (Func.memLoad f)
  have h2 := Func.gvn_wf h1g
  exact Func.fold_callsOk (Func.assumeBits_wf h2)
    (Func.assumeBits_callsOk h2 (Func.gvn_callsOk h1g
      (Func.loadGather_callsOk h1 (Func.memLoad_callsOk hf hc))))

/-- `Func.addrRangeOptWith` preserves `Expr.callsOk`. -/
public theorem Func.addrRangeOptWith_callsOk (foldDisp : Bool) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.addrRangeOptWith foldDisp f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.addrRangeOptWith]
  cases hw : (AddrRangeOpt.buildAddrPlan foldDisp as.length (reifyFunc f)).2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hc
  | true =>
    simp only [↓reduceIte]
    have hco := AddrRangeOpt.addrRangeOptFlatWith_callsOk foldDisp (as := as) (reifyFunc f)
      ((PassFlatKit.callsOkTF_reify_iff hf).2 hc)
    have hwf' := AddrRangeOpt.addrRangeOptFlatWith_wfCheck foldDisp (as := as) (reifyFunc f)
      (PassFlatKit.reifyFunc_wfCheck hf)
    dsimp only [AddrRangeOpt.addrRangeOptFlatWith] at hco hwf'
    rw [hw] at hco hwf'
    exact (PassFlatKit.denoteFunc_callsOk_iff hwf').2 hco

/-- `Func.addrRangeOpt` preserves `Expr.callsOk`. -/
public theorem Func.addrRangeOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.addrRangeOpt f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  Func.addrRangeOptWith_callsOk false hf hc

private def lateCfgPreCallsPasses (allowed : List SigEntry) (exits : List Sym)
    (cfg : OptConfig) (foldAddrDisp useVec16 : Bool) (as rs : List Ty) :
    List (CallsPass allowed exits as rs) :=
  [ CallsPass.when cfg.ifOpt
      (cpOf Func.ifOptBits (fun hf => Func.ifOptBits_wf hf) Func.ifOptBits_callsOk)
  , CallsPass.when cfg.simplifyGroup
      (cpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_callsOk)
  , CallsPass.when cfg.assumeElim
      (cpOf Func.assumeElim (fun hf => Func.assumeElim_wf hf) Func.assumeElim_callsOk)
  , CallsPass.when cfg.deadLoadElim
      (cpOf Func.deadLoadElim Func.deadLoadElim_wf Func.deadLoadElim_callsOk)
  , cpOf Func.fold Func.fold_wf Func.fold_callsOk
  , CallsPass.whenPred cfg.copyWiden
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (cpOf (Func.copyWidenWith { useVec16 })
        (Func.copyWidenWith_wf _) (Func.copyWidenWith_callsOk _))
  , CallsPass.when cfg.addrRange
      (cpOf (Func.addrRangeOptWith foldAddrDisp)
        (Func.addrRangeOptWith_wf foldAddrDisp) (Func.addrRangeOptWith_callsOk foldAddrDisp))
  , CallsPass.when cfg.gvn (cpOf Func.gvn Func.gvn_wf Func.gvn_callsOk) ]

/-- `Func.lateCfgPreWithCfg` preserves `Expr.callsOk`. -/
public theorem Func.lateCfgPreWithCfg_callsOk (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [Func.lateCfgPreWithCfg_eq]
  exact CallsPass.runList_callsOk
    (lateCfgPreCallsPasses allowed exits cfg foldAddrDisp useVec16 as rs) hf hc

/-- `Func.lateCfgPreWith` preserves `Expr.callsOk`. -/
public theorem Func.lateCfgPreWith_callsOk (foldAddrDisp useVec16 : Bool)
    {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCfgPreWith foldAddrDisp useVec16 f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCfgPreWith_eq]
  exact Func.lateCfgPreWithCfg_callsOk {} foldAddrDisp useVec16 hf hc

/-- `Func.lateCfgPre` preserves `Expr.callsOk`. -/
public theorem Func.lateCfgPre_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCfgPre f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCfgPre_eq]
  exact Func.lateCfgPreWith_callsOk false false hf hc

private def lateCfgPostCallsPasses (allowed : List SigEntry) (exits : List Sym)
    (cfg : OptConfig) (as rs : List Ty) : List (CallsPass allowed exits as rs) :=
  [ CallsPass.whenPred cfg.licm
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (cpOf Func.licm Func.licm_wf Func.licm_callsOk)
  , cpDcePCfg cfg ]

/-- `Func.lateCfgPostWith` preserves `Expr.callsOk`. -/
public theorem Func.lateCfgPostWith_callsOk (cfg : OptConfig) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCfgPostWith cfg f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCfgPostWith_eq]
  exact CallsPass.runList_callsOk (lateCfgPostCallsPasses allowed exits cfg as rs) hf hc

/-- `Func.lateCfgPost` preserves `Expr.callsOk`. -/
public theorem Func.lateCfgPost_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCfgPost f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCfgPost_eq]
  exact Func.lateCfgPostWith_callsOk {} hf hc

private def cpLoopRotate {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty}
    (cfg : OptConfig) : CallsPass allowed exits as rs :=
  CallsPass.whenPred cfg.loopRotate
    (fun g => !cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc g))
    (cpOf Func.loopRotate Func.loopRotate_wf
      (fun {_} hf hc => Func.loopRotate_callsOk hf _ hc))

/-- `Func.lateLoopRotateWith` preserves `Expr.callsOk`. -/
public theorem Func.lateLoopRotateWith_callsOk (cfg : OptConfig) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateLoopRotateWith cfg f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateLoopRotateWith_eq]
  exact (cpLoopRotate cfg).callsOk (Func.lateCfgPostWith_wf cfg hf)
    (Func.lateCfgPostWith_callsOk cfg hf hc)

/-- `Func.lateLoopRotate` preserves `Expr.callsOk`. -/
public theorem Func.lateLoopRotate_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateLoopRotate f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateLoopRotate_eq]
  exact Func.lateLoopRotateWith_callsOk {} hf hc

private def lateTailCleanCallsPasses (allowed : List SigEntry) (exits : List Sym)
    (cfg : OptConfig) (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (loops size : Nat) (hasG : Bool) (as rs : List Ty) : List (CallsPass allowed exits as rs) :=
  [ CallsPass.when cfg.gvn (cpOf Func.gvn Func.gvn_wf Func.gvn_callsOk)
  , CallsPass.when cfg.memLoad (cpOf Func.memLoad Func.memLoad_wf Func.memLoad_callsOk)
  , CallsPass.when (cfg.licm && (!cfg.skipLeafLoopPasses || hasG))
      (cpOf Func.licmPure Func.licmPure_wf Func.licmPure_callsOk)
  , cpOf Func.fold Func.fold_wf Func.fold_callsOk
  , CallsPass.when (cfg.pathCond && loops > 0 && size ≥ cfg.pathCondMinSize)
      (cpOf (fun g => Func.fold (Func.pathCondOptWith p34? g))
        (fun hf => Func.fold_wf (Func.pathCondOptWith_wf p34? hf))
        (fun hf hc => Func.fold_callsOk (Func.pathCondOptWith_wf p34? hf)
          (Func.pathCondOptWith_callsOk p34? hf hc)))
  , CallsPass.when cfg.dceP
      (cpOf (Func.dceP · (if cfg.skipLeafLoopPasses && !hasG then 0 else cfg.dcePRounds))
        (fun hf => Func.dceP_wf hf _) (fun hf hc => Func.dceP_callsOk hf _ hc))
  , cpRenorm ]

/-- `Func.lateTailCleanWithCfg` preserves `Expr.callsOk`. -/
public theorem Func.lateTailCleanWithCfg_callsOk (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateTailCleanWithCfg cfg p34? f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [Func.lateTailCleanWithCfg_eq]
  dsimp only
  have hden : ((denoteFunc (as := as) (reifyFunc f)) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
    simpa [Func.renorm] using Func.renorm_callsOk hf hc
  have hdwf : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote _ rfl
  by_cases hcond :
      (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ cfg.lateTailMinSize) = true
  · simp only [hcond, ↓reduceIte]
    exact CallsPass.runList_callsOk
      (lateTailCleanCallsPasses allowed exits cfg p34? (tflatLoops (reifyFunc f))
        (tflatSize (reifyFunc f)) (hasAnyGroup (reifyFunc f)) as rs)
      hdwf hden
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact hden

/-- `Func.lateTailCleanWith` preserves `Expr.callsOk`. -/
public theorem Func.lateTailCleanWith_callsOk {allowed : List SigEntry} {exits : List Sym}
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateTailCleanWith p34? f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateTailCleanWith_eq]
  exact Func.lateTailCleanWithCfg_callsOk {} p34? hf hc

/-- `Func.lateTailClean` preserves `Expr.callsOk`. -/
public theorem Func.lateTailClean_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateTailClean f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [Func.lateTailClean_eq]
  exact Func.lateTailCleanWithCfg_callsOk {} none hf hc

private def lateCondThreadCallsPasses (allowed : List SigEntry) (exits : List Sym)
    (cfg : OptConfig) (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as rs : List Ty) : List (CallsPass allowed exits as rs) :=
  [ CallsPass.when cfg.condThread
      (cpOf (Func.condThreadLateOptWith p12?)
        (fun {_} _ => Func.condThreadLateOptWith_wf p12? _)
        (Func.condThreadLateOptWith_callsOk p12?))
  , cpOf Func.fold Func.fold_wf Func.fold_callsOk
  , cpDcePCfg cfg
  , CallsPass.whenPred cfg.tailDup
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (cpOf (Func.tailDup · {}) (fun hf => Func.tailDup_wf hf {})
        (fun hf hc => Func.tailDup_callsOk hf {} hc))
  , cpOf (Func.lateTailCleanWithCfg cfg p34?)
      (fun {_} _ => Func.lateTailCleanWithCfg_wf cfg p34? _)
      (Func.lateTailCleanWithCfg_callsOk cfg p34?)
  , CallsPass.when cfg.mergeRets
      (cpOf Func.mergeRets Func.mergeRets_wf (fun hf hc => Func.mergeRets_callsOk hf hc)) ]

/-- `Func.lateCondThreadWithCfg` preserves `Expr.callsOk`. -/
public theorem Func.lateCondThreadWithCfg_callsOk (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCondThreadWithCfg cfg p12? p34? f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [Func.lateCondThreadWithCfg_eq]
  exact CallsPass.runList_callsOk
    (lateCondThreadCallsPasses allowed exits cfg p12? p34? as rs) hf hc

/-- `Func.lateCondThreadWith` preserves `Expr.callsOk`. -/
public theorem Func.lateCondThreadWith_callsOk {allowed : List SigEntry} {exits : List Sym}
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCondThreadWith p12? p34? f) (fun _ => Unit) (fun _ => Unit)
        (Tup.units as)).callsOk allowed exits := by
  rw [Func.lateCondThreadWith_eq]
  exact Func.lateCondThreadWithCfg_callsOk {} p12? p34? hf hc

/-- `Func.lateCondThread` preserves `Expr.callsOk`. -/
public theorem Func.lateCondThread_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.lateCondThread f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  rw [Func.lateCondThread_eq]
  exact Func.lateCondThreadWithCfg_callsOk {} none none hf hc

/-- Full mid-end (`Fn.mid lt f`) satisfies `callsOk` with `(f.rawCalls.map (sigEntryLegal lt))`
and `f.rawExits`, without evaluating `Fn.mid` in the kernel. -/
public theorem Fn.mid_callsOk (lt : LegalTarget) {f : Fn} (hf : f.Wf) :
    (f.mid lt).callsOk (f.rawCalls.map (sigEntryLegal lt)) f.rawExits := by
  dsimp only [Fn.callsOk, Fn.mid, Fn.midFromEarly]; rw [Fn.midStage_eq]
  let f1 := f.body.earlyOpt; have hw1 := Func.earlyOpt_wf hf
  let f2 := Func.legal lt f1; have hw2 := Func.legal_wf lt hw1
  let f3 := Func.lateCorePre f2; have hw3 := Func.lateCorePre_wf hw2
  let f4 := Func.renorm f3; have hw4 := Func.renorm_wf f3
  let f5 := Func.lateCorePost f4; have hw5 := Func.lateCorePost_wf hw4
  let f6 := Func.renorm f5; have hw6 := Func.renorm_wf f5
  let f7 := Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32) f6
  have hw7 := Func.lateCfgPreWith_wf lt.foldAddrDisp (lt.keepsPacked v4i32) hw6
  let f8 := Func.renorm f7; have hw8 := Func.renorm_wf f7
  let f9 := Func.lateLoopRotate f8; have hw9 := Func.lateLoopRotate_wf hw8
  have hw10 := Func.renorm_wf f9
  have hc1 := Func.earlyOpt_callsOk hf (Fn.callsOk_raw f)
  have hc2 := Func.legal_callsOk lt hw1 hc1; have hc3 := Func.lateCorePre_callsOk hw2 hc2
  have hc4 := Func.renorm_callsOk hw3 hc3; have hc5 := Func.lateCorePost_callsOk hw4 hc4
  have hc6 := Func.renorm_callsOk hw5 hc5
  have hc7 := Func.lateCfgPreWith_callsOk lt.foldAddrDisp (lt.keepsPacked v4i32) hw6 hc6
  have hc8 := Func.renorm_callsOk hw7 hc7; have hc9 := Func.lateLoopRotate_callsOk hw8 hc8
  have hc10 := Func.renorm_callsOk hw9 hc9
  exact Func.renorm_callsOk (Func.lateCondThread_wf hw10) (Func.lateCondThread_callsOk hw10 hc10)

/-- `Fn.midWith lt cd f` satisfies `callsOk` with `(f.rawCalls.map (sigEntryLegal lt))` and
`f.rawExits` for any `cd : List Nat`, without evaluating `Fn.midWith` in the kernel. -/
public theorem Fn.midWith_callsOk (lt : LegalTarget) (cd : List Nat) {f : Fn} (hf : f.Wf) :
    (Fn.midWith lt cd f).callsOk (f.rawCalls.map (sigEntryLegal lt)) f.rawExits := by
  dsimp only [Fn.callsOk, Fn.midWith, Fn.midFromEarlyWith]
  by_cases hcdEmpty : cd.isEmpty
  · simp only [hcdEmpty, ↓reduceIte]
    exact Fn.mid_callsOk lt hf
  · simp only [hcdEmpty, Bool.false_eq_true, ↓reduceIte]
    cases hdec : CondThreadOpt.decodeCrossPlans cd with
    | none => exact Fn.mid_callsOk lt hf
    | some p =>
      rcases p with ⟨p1, p2, p34?⟩
      dsimp only
      rw [Fn.midStageWith_eq]
      let f1 := f.body.earlyOpt; have hw1 := Func.earlyOpt_wf hf
      let f2 := Func.legal lt f1; have hw2 := Func.legal_wf lt hw1
      let f3 := Func.lateCorePre f2; have hw3 := Func.lateCorePre_wf hw2
      let f4 := Func.renorm f3; have hw4 := Func.renorm_wf f3
      let f5 := Func.lateCorePost f4; have hw5 := Func.lateCorePost_wf hw4
      let f6 := Func.renorm f5; have hw6 := Func.renorm_wf f5
      let f7 := Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32) f6
      have hw7 := Func.lateCfgPreWith_wf lt.foldAddrDisp (lt.keepsPacked v4i32) hw6
      let f8 := Func.renorm f7; have hw8 := Func.renorm_wf f7
      let f9 := Func.lateLoopRotate f8; have hw9 := Func.lateLoopRotate_wf hw8
      have hw10 := Func.renorm_wf f9
      have hc1 := Func.earlyOpt_callsOk hf (Fn.callsOk_raw f)
      have hc2 := Func.legal_callsOk lt hw1 hc1
      have hc3 := Func.lateCorePre_callsOk hw2 hc2
      have hc4 := Func.renorm_callsOk hw3 hc3
      have hc5 := Func.lateCorePost_callsOk hw4 hc4
      have hc6 := Func.renorm_callsOk hw5 hc5
      have hc7 := Func.lateCfgPreWith_callsOk lt.foldAddrDisp (lt.keepsPacked v4i32) hw6 hc6
      have hc8 := Func.renorm_callsOk hw7 hc7
      have hc9 := Func.lateLoopRotate_callsOk hw8 hc8
      have hc10 := Func.renorm_callsOk hw9 hc9
      exact Func.renorm_callsOk (Func.lateCondThreadWith_wf (some (p1, p2)) p34? hw10)
        (Func.lateCondThreadWith_callsOk (some (p1, p2)) p34? hw10 hc10)

end LeanQbe.T
