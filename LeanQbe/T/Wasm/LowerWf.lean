module

public import LeanQbe.T.Wasm.LowerCore
public import LeanQbe.T.Wasm.BulkLowerWf
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Well-Formedness (`Wf`) Proofs for `LowerCore` (`LeanQbe.T.Wasm.LowerWf`)

Proves `Wf` preservation across all scalar, control, memory, and function emitters in
`LeanQbe.T.Wasm.LowerCore`, culminating in `lowerFuncBody_wf`, `lowerModule_wf`, and
`lowerModule_namesNodup`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

/-! ## Well-Formedness (`Wf`) Preservation -/

section WfProofs

local macro "wf_hk0" hk:ident hf:term:max hlocs:term:max s:term:max : tactic =>
  `(tactic| exact $hk (fun _ h => h) (fun _ h => h) $hf $hlocs $s)

local macro "wf_hk1" hk:ident h1:term "," hf:term:max hlocs:term:max s:term:max : tactic =>
  `(tactic| exact $hk $h1 (fun _ h => h) (ArgRel.mono $h1 $hf) (TRel_ArgRel_mono $h1 $hlocs) $s)

local macro "wasm_ret" hk:ident : tactic => `(tactic| (
  (try dsimp only [WValTy.toTy, WMemWidth.memTy, SValRel]); apply $hk
  · wasm_sub
  · wasm_arg))

theorem emitPopcntCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (m1 m2 m4 mul sh : BitVec n)
    {x₁ : Arg V₁ (.bits n)} {x₂ : Arg V₂ (.bits n)} (hx : ArgRel G (.bits n) x₁ x₂)
    {k₁ : Arg V₁ (.bits n) → Expr V₁ L₁ rs} {k₂ : Arg V₂ (.bits n) → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' (.bits n) y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitPopcntCore n m1 m2 m4 mul sh x₁ k₁) (emitPopcntCore n m1 m2 m4 mul sh x₂ k₂) := by
  dsimp only [emitPopcntCore]; wasm_wf!; wasm_ret hk

theorem emitPopcnt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ rs} {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitPopcnt w x₁ k₁) (emitPopcnt w x₂ k₂) := by
  cases w <;> exact emitPopcntCore_wf _ _ _ _ _ _ hx hk

theorem emitUnOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂)
    (w : WValTy) (op : WUnOp) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy} (hx : ArgRel G w.toTy x₁ x₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitUnOp retTys f₁ w op x₁ k₁) (emitUnOp retTys f₂ w op x₂ k₂) := by
  cases w <;> cases op <;> simp only [emitUnOp] <;>
    first | exact emitPopcnt_wf _ hx hk | (wasm_wf!; try wasm_ret hk)

theorem emitDivRemCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (n : Nat) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n]) {a₁ b₁ : Arg V₁ (.bits n)}
    {a₂ b₂ : Arg V₂ (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ (.bits n) → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ (.bits n) → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' (.bits n) y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitDivRemCore retTys f₁ n minC neg1C signed trapOvf code a₁ b₁ k₁)
           (emitDivRemCore retTys f₂ n minC neg1C signed trapOvf code a₂ b₂ k₂) := by
  cases signed <;> cases trapOvf <;>
    simp only [emitDivRemCore, ↓reduceIte, Bool.false_eq_true] <;> wasm_wf! <;> try wasm_ret hk

theorem emitBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (retTys : List WValTy) {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂)
    (w : WValTy) (op : WBinOp) {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ w.toTy → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ w.toTy → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' w.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitBinOp retTys f₁ w op a₁ b₁ k₁) (emitBinOp retTys f₂ w op a₂ b₂ k₂) := by
  cases op <;> cases w <;> simp only [emitBinOp] <;>
    first | exact emitDivRemCore_wf retTys hf _ _ _ _ _ _ ha hb hk | (wasm_wf!; wasm_ret hk)

theorem emitLoadCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂) (resTy : WValTy)
    (width : WMemWidth) (signed : Bool) (r₁ : V₁ width.memTy) (r₂ : V₂ width.memTy)
    (hr : ⟨width.memTy, r₁, r₂⟩ ∈ G) {k₁ : Arg V₁ resTy.toTy → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ resTy.toTy → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂,
      ArgRel G' resTy.toTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitLoadCast t₁ resTy width signed r₁ k₁)
           (emitLoadCast t₂ resTy width signed r₂ k₂) := by
  cases resTy <;> cases width <;> cases signed <;> simp only [emitLoadCast] <;>
    first | exact ht | (wasm_wf!; wasm_ret hk)

theorem emitStoreCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂)
    (srcTy : WValTy) (width : WMemWidth) {v₁ : Arg V₁ srcTy.toTy} {v₂ : Arg V₂ srcTy.toTy}
    (hv : ArgRel G srcTy.toTy v₁ v₂) {k₁ : Arg V₁ width.memTy → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ width.memTy → Expr V₂ L₂ rs} (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') →
      ∀ y₁ y₂, ArgRel G' width.memTy y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitStoreCast t₁ srcTy width v₁ k₁) (emitStoreCast t₂ srcTy width v₂ k₂) := by
  cases srcTy <;> cases width <;> simp only [emitStoreCast] <;>
    first | exact ht | (wasm_wf!; wasm_ret hk)

theorem emitBrTable_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂}
    (locTys retTys : List WValTy) {labs₁ : List (WLabel V₁ L₁ locTys)}
    {labs₂ : List (WLabel V₂ L₂ locTys)} (hlabs : LabsRel D locTys labs₁ labs₂)
    {def₁ : WLabel V₁ L₁ locTys} {def₂ : WLabel V₂ L₂ locTys} (hdef : LabRel D locTys def₁ def₂)
    (har : def₁.argTys = def₂.argTys) :
    ∀ {G : Ctx V₁ V₂} {locs₁ : Tup (Arg V₁) (locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (locTys.map WValTy.toTy)} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
      {idx₁ : Arg V₁ T.i32} {idx₂ : Arg V₂ T.i32}
      {ba₁ : Tup (Arg V₁) (def₁.argTys.map WValTy.toTy)}
      {ba₂ : Tup (Arg V₂) (def₂.argTys.map WValTy.toTy)},
      TRel (ArgRel G) locs₁ locs₂ → ArgRel G T.i64 f₁ f₂ → ArgRel G T.i32 idx₁ idx₂ →
      TRel (ArgRel G) ba₁ (har ▸ ba₂) → ∀ (i : Nat) (ts : List Nat),
        Wf G D (emitBrTable locTys retTys labs₁ locs₁ f₁ idx₁ def₁ ba₁ i ts)
               (emitBrTable locTys retTys labs₂ locs₂ f₂ idx₂ def₂ ba₂ i ts) := by
  obtain ⟨hdeq, hdmm, hdm⟩ := hdef
  rcases def₁ with ⟨dt, dm, dl₁⟩; rcases def₂ with ⟨dt2, dm2, dl₂⟩
  dsimp only at hdeq hdmm har hdm; subst har; subst hdmm
  intro G locs₁ locs₂ f₁ f₂ idx₁ idx₂ ba₁ ba₂ hlocs hf hidx hba i ts
  induction ts generalizing G i with
  | nil =>
    exact .jump hdm (.cons hf (tupAppend_rel (tupMaskProject_rel dm locTys hlocs) hba))
  | cons t rest ih =>
    simp only [emitBrTable]
    rcases LabsRel_getElem?_rel hlabs t with
      ⟨hn1, hn2⟩ | ⟨⟨lt₁, lm₁, ll₁⟩, ⟨lt₂, lm₂, ll₂⟩, hs1, hs2, hl⟩
    · simp [hn1, hn2, mkTrapExpr_wf _ _ hf]
    · simp only [hs1, hs2]; rcases hl with ⟨hl_eq, hl_mm, hl_m⟩
      dsimp only at hl_eq hl_mm hl_m; subst hl_eq; subst hl_mm
      by_cases hlt : lt₁ = dt
      · simp only [hlt, ↓reduceDIte]; subst hlt
        refine wf_let2 (.cmp .eq T.i32) hidx (.imm _) fun h1 _ _ heq =>
          .jnz heq (.jump hl_m (.cons (ArgRel.mono h1 hf)
            (tupAppend_rel (tupMaskProject_rel lm₁ locTys (TRel_ArgRel_mono h1 hlocs))
              (TRel_ArgRel_mono h1 hba))))
            (ih (TRel_ArgRel_mono h1 hlocs) (ArgRel.mono h1 hf) (ArgRel.mono h1 hidx)
              (TRel_ArgRel_mono h1 hba) (i + 1))
      · simp only [hlt, ↓reduceDIte]; exact mkTrapExpr_wf _ _ hf

theorem emitSelectFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs}
    (ht : Wf G D t₁ t₂) {c₁ : Arg V₁ .bool} {c₂ : Arg V₂ .bool} (hc : ArgRel G .bool c₁ c₂)
    {v₁₁ v₂₁ : SVal V₁} {v₁₂ v₂₂ : SVal V₂} (hv₁ : SValRel G v₁₁ v₁₂)
    (hv₂ : SValRel G v₂₁ v₂₂) {k₁ : SVal V₁ → Expr V₁ L₁ rs} {k₂ : SVal V₂ → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, SValRel G' y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitSelectFlag t₁ c₁ v₁₁ v₂₁ k₁) (emitSelectFlag t₂ c₂ v₁₂ v₂₂ k₂) := by
  cases v₁₁ <;> cases v₁₂ <;> cases v₂₁ <;> cases v₂₂ <;>
    simp only [SValRel, emitSelectFlag] at hv₁ hv₂ ⊢ <;>
    first
    | contradiction | exact ht
    | exact wf_let3 (.select T.i32) hc hv₁.2 hv₂.2 fun h _ _ hr => hk h _ _ ⟨rfl, hr⟩
    | exact wf_let3 (.select T.i64) hc hv₁ hv₂ fun h _ _ hr => hk h _ _ hr

theorem emitSelect_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs} (ht : Wf G D t₁ t₂)
    {c₁ : Arg V₁ T.i32} {c₂ : Arg V₂ T.i32} (hc : ArgRel G T.i32 c₁ c₂)
    {v₁₁ v₂₁ : SVal V₁} {v₁₂ v₂₂ : SVal V₂} (hv₁ : SValRel G v₁₁ v₁₂) (hv₂ : SValRel G v₂₁ v₂₂)
    {k₁ : SVal V₁ → Expr V₁ L₁ rs} {k₂ : SVal V₂ → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, SValRel G' y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitSelect t₁ c₁ v₁₁ v₂₁ k₁) (emitSelect t₂ c₂ v₁₂ v₂₂ k₂) := by
  cases v₁₁ <;> cases v₁₂ <;> cases v₂₁ <;> cases v₂₂ <;> simp only [emitSelect] <;>
    first
    | exact False.elim hv₁ | exact False.elim hv₂ | exact ht
    | exact wf_let2 (.cmp .ne T.i32) hc (.imm _) fun h _ _ hb =>
        emitSelectFlag_wf (ht.weaken_G h) hb (SValRel.mono h hv₁) (SValRel.mono h hv₂)
          fun h' _ _ y => hk (fun _ hp => h' _ (h _ hp)) _ _ y

theorem emitEqzFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂) {k₁ : Arg V₁ .bool → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' .bool y₁ y₂ →
      Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitEqzFlag w x₁ k₁) (emitEqzFlag w x₂ k₂) := by
  cases w <;> dsimp only [emitEqzFlag] <;> wasm_wf! <;> wasm_ret hk

theorem emitEqz_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (w : WValTy) {x₁ : Arg V₁ w.toTy} {x₂ : Arg V₂ w.toTy}
    (hx : ArgRel G w.toTy x₁ x₂) {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' T.i32 y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitEqz w x₁ k₁) (emitEqz w x₂ k₂) := by
  cases w <;> dsimp only [emitEqz] <;> wasm_wf! <;> wasm_ret hk

theorem emitRelOpFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (w : WValTy) (op : WRelOp)
    {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ .bool → Expr V₁ L₁ rs} {k₂ : Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' .bool y₁ y₂ →
      Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitRelOpFlag w op a₁ b₁ k₁) (emitRelOpFlag w op a₂ b₂ k₂) := by
  cases w <;> dsimp only [emitRelOpFlag] <;> wasm_wf! <;> wasm_ret hk

theorem emitRelOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (w : WValTy) (op : WRelOp) {a₁ b₁ : Arg V₁ w.toTy} {a₂ b₂ : Arg V₂ w.toTy}
    (ha : ArgRel G w.toTy a₁ a₂) (hb : ArgRel G w.toTy b₁ b₂)
    {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' T.i32 y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (emitRelOp w op a₁ b₁ k₁) (emitRelOp w op a₂ b₂ k₂) := by
  cases w <;> dsimp only [emitRelOp] <;> wasm_wf! <;> wasm_ret hk

theorem orCmpFlag_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ : Expr V₁ L₁ rs} {t₂ : Expr V₂ L₂ rs}
    (ht : Wf G D t₁ t₂) {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
    (hstk : StkRel G stk₁ stk₂) (instr : WInstr)
    {k₁ : Arg V₁ .bool → List (SVal V₁) → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ .bool → List (SVal V₂) → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ b₁ b₂ s₁ s₂, ArgRel G' .bool b₁ b₂ →
      StkRel G' s₁ s₂ → Wf G' D (k₁ b₁ s₁) (k₂ b₂ s₂))
    {fb₁ : Unit → Expr V₁ L₁ rs} {fb₂ : Unit → Expr V₂ L₂ rs}
    (hfb : Wf G D (fb₁ ()) (fb₂ ())) :
    Wf G D (orCmpFlag t₁ stk₁ k₁ fb₁ instr) (orCmpFlag t₂ stk₂ k₂ fb₂ instr) := by
  cases instr with
  | eqz w =>
    rcases popAny_rel hstk with ⟨rfl, rfl⟩ | ⟨x₁, x₂, _, _, rfl, rfl, hv, hrest⟩
    · cases w <;> exact ht
    · cases w <;> cases x₁ <;> cases x₂ <;> simp only [SValRel, orCmpFlag] at hv ⊢ <;> first
      | exact ht
      | exact emitEqzFlag_wf _ hv.2 fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h hrest)
      | exact emitEqzFlag_wf _ hv fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h hrest)
  | relop w op =>
    simp only [orCmpFlag]; wasm_pop_all
    exact emitRelOpFlag_wf w op ‹_› ‹_› fun h _ _ b => hk h _ _ _ _ b (StkRel.mono h ‹_›)
  | _ => exact hfb

theorem emitBrIfBranch_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} (hstk : StkRel G stk₁ stk₂)
    {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
    (hlabs : LabsRel D ctx.locTys labs₁ labs₂) (checked : CheckedBnd) (depth : Nat)
    {mc₁ : (Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)) →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {mc₂ : (Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)) →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hmc : ∀ {k₁ : Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
      {k₂ : Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)},
      (∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ b₁ b₂, ArgRel G' .bool b₁ b₂ →
        Wf G' D (k₁ b₁) (k₂ b₂)) →
      Wf G D (mc₁ k₁) (mc₂ k₂))
    {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hk : ContWf ctx.locTys ctx.retTys G D k₁ k₂) :
    Wf G D (emitBrIfBranch ctx f₁ locs₁ stk₁ labs₁ checked depth mc₁ k₁)
           (emitBrIfBranch ctx f₂ locs₂ stk₂ labs₂ checked depth mc₂ k₂) := by
  have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
  simp only [emitBrIfBranch]; wasm_pop_all
  rcases ‹LabRel D ctx.locTys _ _› with ⟨har, hmm, hm⟩
  (try dsimp only at har hmm hm); subst har; subst hmm
  wasm_pop_all
  exact hmc fun hGG' _ _ htk =>
    .jnz htk (.jump hm (.cons (ArgRel.mono hGG' hf)
      (tupAppend_rel (tupMaskProject_rel _ ctx.locTys (TRel_ArgRel_mono hGG' hlocs))
        (TRel_ArgRel_mono hGG' ‹_›))))
      (by wf_hk1 hk hGG', hf hlocs (StkRel.mono hGG' hstk))

theorem emitMemAccess_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂)
    (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂) (hf : ArgRel G T.i64 f₁ f₂)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂) (orig : Option Nat)
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) (checked : CheckedBnd)
    (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    {k₁ : Arg V₁ T.i64 → CheckedBnd → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {k₂ : Arg V₂ T.i64 → CheckedBnd → Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ p₁ p₂ cb,
      ArgRel G' T.i64 p₁ p₂ → Wf G' D' (k₁ p₁ cb) (k₂ p₂ cb)) :
    Wf G D (emitMemAccess ctx vc₁ mb₁ ml₁ f₁ i₁ orig s₁ checked rest arg bytes isLoad k₁)
           (emitMemAccess ctx vc₂ mb₂ ml₂ f₂ i₂ orig s₂ checked rest arg bytes isLoad k₂) := by
  have hmap := hs.map_bndTarget_eq
  cases hi with
  | imm c =>
    simp only [emitMemAccess, hmap]
    split
    · exact emitMemAddrUnchecked_wf hmb (.imm c) arg fun h1 _ _ hp => hk h1 (fun _ h => h) _ _ _ hp
    · exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.imm c) arg _ fun h1 hD1 _ _ hp =>
        hk h1 hD1 _ _ _ hp
  | var hv =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.var hv) arg _ fun h1 hD1 _ _ hp =>
        hk h1 hD1 _ _ _ hp
    | some idx =>
      simp only [emitMemAccess, hmap]
      split
      · exact emitMemAddrUnchecked_wf hmb (.var hv) arg fun h1 _ _ hp =>
          hk h1 (fun _ h => h) _ _ _ hp
      · exact emitMemBounds_wf ctx.retTys hvc hmb hml hf (.var hv) arg _ fun h1 hD1 _ _ hp =>
          hk h1 hD1 _ _ _ hp

local macro "wf_cont_push" hk:ident hf:ident hlocs:ident w:term : term =>
  `(fun h _ _ y => by wf_hk1 $hk h, $hf $hlocs (.cons (SValRel.ofArg $w y) (StkRel.mono h ‹_›)))

theorem lowerSimpleInstr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ mb₁ ml₁ ab₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ ab₂ f₂ : Arg V₂ T.i64}
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)}
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
    {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
    (checked : CheckedBnd) (rest : List WInstr) (instr : WInstr)
    {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂)
    (hab : ArgRel G T.i64 ab₁ ab₂) (hf : ArgRel G T.i64 f₁ f₂)
    (hlocs : TRel (ArgRel G) locs₁ locs₂) (hstk : StkRel G stk₁ stk₂)
    (hlabs : LabsRel D ctx.locTys labs₁ labs₂) (hk : ContWf ctx.locTys ctx.retTys G D k₁ k₂) :
    Wf G D (lowerSimpleInstr ctx vc₁ mb₁ ml₁ ab₁ f₁ locs₁ stk₁ labs₁ checked rest instr k₁)
           (lowerSimpleInstr ctx vc₂ mb₂ ml₂ ab₂ f₂ locs₂ stk₂ labs₂ checked rest instr k₂) := by
  have htrap : Wf G D (mkTrapExpr (L := L₁) ctx.retTys 1#32 f₁)
      (mkTrapExpr (L := L₂) ctx.retTys 1#32 f₂) := mkTrapExpr_wf ctx.retTys 1#32 hf
  wasm_dispatch! instr, (first
    | (wf_hk0 hk hf hlocs (by first
        | exact .cons ‹_› ‹_› | exact .cons ⟨rfl, .imm _⟩ hstk
        | exact .cons (.imm _) hstk | exact ‹StkRel _ _ _›))
    | exact emitMemSize_wf hvc (wf_cont_push hk hf hlocs .i32)
    | exact emitUnOp_wf ctx.retTys hf _ _ ‹_› (wf_cont_push hk hf hlocs _)
    | exact emitBinOp_wf ctx.retTys hf _ _ ‹_› ‹_› (wf_cont_push hk hf hlocs _)
    | exact emitRelOp_wf _ _ ‹_› ‹_› (wf_cont_push hk hf hlocs .i32)
    | exact wf_let1 (.trunc 64 32) ‹_› (wf_cont_push hk hf hlocs .i32)
    | exact wf_let1 _ ‹_› (wf_cont_push hk hf hlocs .i64))
  case br_if depth =>
    wasm_pop_all
    exact emitBrIfBranch_wf ctx hf hlocs ‹_› hlabs checked depth
      (fun hkf => wf_let2 (.cmp .ne T.i32) ‹_› (.imm _) fun h1 _ _ htk => hkf h1 _ _ htk) hk
  case call fnIdx =>
    wasm_pop_all; wasm_wf!
    refine .call _ (.cons (by wasm_arg) (.cons (by wasm_arg)
      (TRel_ArgRel_mono (G := G) (by wasm_sub) ‹_›))) fun ⟨st₁, rf₁, rets₁⟩ ⟨st₂, rf₂, rets₂⟩ => ?_
    wasm_wf!
    · exact hk (by wasm_sub) (fun _ h => h) (by wasm_arg) (TRel_ArgRel_mono (by wasm_sub) hlocs)
        (pushArgsAux_rel _ (TRel_ArgRel_mono (fun _ hp => by
          try dsimp only [wasmAbiResults, Tup.zip] at hp ⊢
          wasm_mem) varsTup_rel_nil) (StkRel.mono (G := G) (by wasm_sub) ‹_›))
    · exact .ret (.cons (by wasm_arg) (.cons (by wasm_arg) (zeroArgs_rel _ ctx.retTys)))
  case select =>
    wasm_pop_all
    exact emitSelect_wf htrap ‹_› ‹_› ‹_› fun h _ _ y => by
      wf_hk1 hk h, hf hlocs (.cons y (StkRel.mono h ‹_›))
  case local_set idx =>
    wasm_pop_all
    rw [(‹SValRel _ _ _›).i32Origin_eq]; wf_hk0 hk hf ‹_› (clearStkOrigin_rel idx ‹_›)
  case local_tee idx =>
    wasm_pop_all
    rw [(‹SValRel _ _ _›).i32Origin_eq]
    wf_hk0 hk hf ‹_› (.cons (SValRel.setOrigin idx ‹_›) (clearStkOrigin_rel idx ‹_›))
  case global_get idx =>
    wasm_pop_all
    cases hty : (‹WGlobalDecl›).ty
    · dsimp only; wf_hk0 hk hf hlocs (.cons ⟨rfl, .imm _⟩ hstk)
    · dsimp only; wf_hk0 hk hf hlocs (.cons (.imm _) hstk)
  case load resTy width signed arg =>
    wasm_pop_all
    refine emitMemAccess_wf ctx hvc hmb hml hf ‹_› _ ‹_› checked rest arg width.bytes true
      fun h1 hD1 _ _ _ hp => .load width.memTy hp fun raw₁ raw₂ =>
        emitLoadCast_wf (mkTrapExpr_wf _ 1#32 (ArgRel.mono (fun _ h => .tail _ (h1 _ h)) hf))
          resTy width signed raw₁ raw₂ List.mem_cons_self fun h2 _ _ hy => by
          have h12 := fun q hq => h2 q (.tail _ (h1 q hq))
          exact hk h12 hD1 (ArgRel.mono h12 hf) (TRel_ArgRel_mono h12 hlocs)
            (.cons (SValRel.ofArg resTy hy) (StkRel.mono h12 ‹_›))
  case store srcTy width arg =>
    wasm_pop_all
    refine emitMemAccess_wf ctx hvc hmb hml hf ‹_› _ ‹_› checked rest arg width.bytes false
      fun h1 hD1 _ _ _ hp => emitStoreCast_wf (mkTrapExpr_wf _ 1#32 (ArgRel.mono h1 hf))
        srcTy width (ArgRel.mono h1 ‹_›) fun h2 _ _ hmv =>
          have h12 := fun q hq => h2 q (h1 q hq)
          .store hmv (ArgRel.mono h2 hp)
            (hk h12 hD1 (ArgRel.mono h12 hf) (TRel_ArgRel_mono h12 hlocs) (StkRel.mono h12 ‹_›))
  case aux_load resTy arg =>
    wasm_pop_all
    exact emitAuxBounds_wf ctx.retTys hab hf ctx.auxBytes ‹_› arg resTy.bytes fun h1 _ _ hp =>
      .load resTy.toTy hp fun _ _ =>
        hk (fun _ hq => .tail _ (h1 _ hq)) (fun _ hq => hq)
          (ArgRel.mono (fun _ hq => .tail _ (h1 _ hq)) hf)
          (TRel_ArgRel_mono (fun _ hq => .tail _ (h1 _ hq)) hlocs)
          (.cons (SValRel.ofArg resTy (.var List.mem_cons_self))
            (StkRel.mono (fun _ hq => .tail _ (h1 _ hq)) ‹_›))
  case aux_store srcTy arg =>
    wasm_pop_all
    exact emitAuxBounds_wf ctx.retTys hab hf ctx.auxBytes ‹_› arg srcTy.bytes fun h1 _ _ hp =>
      .store (ArgRel.mono h1 ‹_›) hp
        (hk h1 (fun _ hq => hq) (ArgRel.mono h1 hf) (TRel_ArgRel_mono h1 hlocs)
          (StkRel.mono h1 ‹_›))
  case memory_grow =>
    wasm_pop_all
    exact emitMemGrow_wf ctx.retTys ctx.memMaxBytes hvc hmb hf ‹_› fun h1 hD1 _ _ _ _ hf' hrs =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs)
        (.cons (SValRel.ofArg .i32 hrs) (StkRel.mono h1 ‹_›))
  case memory_fill =>
    wasm_pop_all
    exact emitMemFill_wf ctx.retTys hvc hmb hf ‹_› ‹_› ‹_› fun h1 hD1 _ _ hf' =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs) (StkRel.mono h1 ‹_›)
  case memory_copy =>
    wasm_pop_all
    exact emitMemCopy_wf ctx.retTys hvc hmb hf ‹_› ‹_› ‹_› fun h1 hD1 _ _ hf' =>
      hk h1 hD1 hf' (TRel_ArgRel_mono h1 hlocs) (StkRel.mono h1 ‹_›)
  case eqz w =>
    rcases popAny_rel hstk with ⟨rfl, rfl⟩ | ⟨x₁, x₂, _, _, rfl, rfl, hv, hrest⟩
    · cases w <;> exact htrap
    · cases w <;> cases x₁ <;> cases x₂ <;> simp only [SValRel] at hv ⊢ <;> first
        | exact htrap
        | exact emitEqz_wf _ hv.2 (wf_cont_push hk hf hlocs .i32)
        | exact emitEqz_wf _ hv (wf_cont_push hk hf hlocs .i32)

theorem lowerGroupJoin_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (ft : WFuncTy) (modMask : List Bool)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {sa₁ : List (SVal V₁)} {sa₂ : List (SVal V₂)} (hsa : StkRel G sa₁ sa₂) (checked : CheckedBnd)
    {body₁ : WLabel V₁ L₁ ctx.locTys → WCont V₁ L₁ ctx.locTys ctx.retTys →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {body₂ : WLabel V₂ L₂ ctx.locTys → WCont V₂ L₂ ctx.locTys ctx.retTys →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    {after₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {after₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hafter : ContWf ctx.locTys ctx.retTys G D after₁ after₂)
    (hbody : ∀ (j₁ : L₁ (labelSig (maskedLocTys modMask ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys modMask ctx.locTys) ft.results))
      (fall₁ : WCont V₁ L₁ ctx.locTys ctx.retTys) (fall₂ : WCont V₂ L₂ ctx.locTys ctx.retTys),
      let sig0 := labelSig (maskedLocTys modMask ctx.locTys) ft.results
      let D' := Tup.zip (as := [sig0]) (j₁, ()) (j₂, ()) ++ D
      (∀ p ∈ D, p ∈ D') → (⟨sig0, j₁, j₂⟩ ∈ D') →
      ContWf ctx.locTys ctx.retTys G D' fall₁ fall₂ →
      Wf G D' (body₁ ⟨ft.results, modMask, j₁⟩ fall₁) (body₂ ⟨ft.results, modMask, j₂⟩ fall₂)) :
    Wf G D (lowerGroupJoin ctx ft modMask locs₁ sa₁ checked body₁ after₁)
           (lowerGroupJoin ctx ft modMask locs₂ sa₂ checked body₂ after₂) :=
  let modLocTys := maskedLocTys modMask ctx.locTys
  .group (sig := [labelSig modLocTys ft.results])
    (fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => .cons (fun ⟨fx₁, xlocs₁⟩ ⟨fx₂, xlocs₂⟩ => by
      have hsp := tupSplit_rel
        (G := Tup.zip (as := labelSig modLocTys ft.results) (fx₁, xlocs₁) (fx₂, xlocs₂) ++ G)
        (TRel_ArgRel_mono (by wasm_sub) (varsTup_rel_nil (xs₁ := xlocs₁) (xs₂ := xlocs₂)))
      exact hafter (by wasm_sub) (by wasm_sub) (.var (by wasm_mem))
        (tupMaskMerge_rel modMask ctx.locTys (TRel_ArgRel_mono (by wasm_sub) hlocs) hsp.1)
        (pushArgsAux_rel ft.results hsp.2
          (clearStkOriginMask_rel modMask (StkRel.mono (by wasm_sub) hsa)))) .nil)
    fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => hbody j₁ j₂ _ _ (by wasm_sub) (by wasm_mem)
      fun {_ D''} _ hDD'' {_ _ _ _ _ _ _} hfe hle hse => by
        have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D'') ctx.retTys 1#32 hfe
        wasm_pop_all
        exact .jump (hDD'' _ (by wasm_mem))
          (.cons hfe (tupAppend_rel (tupMaskProject_rel modMask ctx.locTys hle) ‹_›))

theorem lowerResolvedIf_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂)
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (hlocs : TRel (ArgRel G) locs₁ locs₂)
    {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} (hstk : StkRel G stk₁ stk₂)
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc₁ : (Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)) →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {mc₂ : (Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)) →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hmc : ∀ {G' D'} {k₁ : Arg V₁ .bool → Expr V₁ L₁ (wasmRetSig ctx.retTys)}
      {k₂ : Arg V₂ .bool → Expr V₂ L₂ (wasmRetSig ctx.retTys)},
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      (∀ {G''}, (∀ p ∈ G', p ∈ G'') → ∀ b₁ b₂, ArgRel G'' .bool b₁ b₂ →
        Wf G'' D' (k₁ b₁) (k₂ b₂)) →
      Wf G' D' (mc₁ k₁) (mc₂ k₂))
    {bt₁ be₁ : WLabel V₁ L₁ ctx.locTys → List (SVal V₁) → WCont V₁ L₁ ctx.locTys ctx.retTys →
      Expr V₁ L₁ (wasmRetSig ctx.retTys)}
    {bt₂ be₂ : WLabel V₂ L₂ ctx.locTys → List (SVal V₂) → WCont V₂ L₂ ctx.locTys ctx.retTys →
      Expr V₂ L₂ (wasmRetSig ctx.retTys)}
    (hbt : ∀ {G' D'} (j₁ : L₁ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results)),
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      ⟨_, j₁, j₂⟩ ∈ D' →
      ∀ init₁ init₂ fall₁ fall₂, StkRel G' init₁ init₂ →
      ContWf ctx.locTys ctx.retTys G' D' fall₁ fall₂ →
      let modMask := writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody
      Wf G' D' (bt₁ ⟨ft.results, modMask, j₁⟩ init₁ fall₁)
               (bt₂ ⟨ft.results, modMask, j₂⟩ init₂ fall₂))
    (hbe : ∀ {G' D'} (j₁ : L₁ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results))
      (j₂ : L₂ (labelSig (maskedLocTys (writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody) ctx.locTys) ft.results)),
      (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      ⟨_, j₁, j₂⟩ ∈ D' →
      ∀ init₁ init₂ fall₁ fall₂, StkRel G' init₁ init₂ →
      ContWf ctx.locTys ctx.retTys G' D' fall₁ fall₂ →
      let modMask := writtenSeq ctx.locTys.length
        (writtenLocals ctx.locTys.length thenBody) elseBody
      Wf G' D' (be₁ ⟨ft.results, modMask, j₁⟩ init₁ fall₁)
               (be₂ ⟨ft.results, modMask, j₂⟩ init₂ fall₂))
    {after₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {after₂ : WCont V₂ L₂ ctx.locTys ctx.retTys}
    (hafter : ContWf ctx.locTys ctx.retTys G D after₁ after₂) :
    Wf G D (lowerResolvedIf ctx f₁ locs₁ stk₁ checked ft thenBody elseBody mc₁ bt₁ be₁ after₁)
           (lowerResolvedIf ctx f₂ locs₂ stk₂ checked ft thenBody elseBody mc₂ bt₂ be₂ after₂) := by
  have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
  simp only [lowerResolvedIf]
  rcases popArgsAux_rel ft.params hstk with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, hia, hsa⟩
  · simp [_hn1, _hn2] <;> wasm_trap
  · simp only [_hp1, _hp2]; try dsimp only
    let modMask :=
      writtenSeq ctx.locTys.length (writtenLocals ctx.locTys.length thenBody) elseBody
    refine lowerGroupJoin_wf ctx ft modMask hlocs hsa checked hafter
      fun j₁ j₂ _ _ hDD' hj hfall => by
      refine hmc (fun _ h => h) hDD' fun hGG' _ _ hflag => .jnz hflag ?_ ?_
      · exact hbt j₁ j₂ hGG' hDD' hj _ _ _ _
          (pushArgsAux_rel ft.params (TRel_ArgRel_mono hGG' hia) .nil)
          (hfall.mono hGG' fun _ hp => hp)
      · exact hbe j₁ j₂ hGG' hDD' hj _ _ _ _
          (pushArgsAux_rel ft.params (TRel_ArgRel_mono hGG' hia) .nil)
          (hfall.mono hGG' fun _ hp => hp)

theorem lowerSeq_wf_aux (ctx : WLowerCtx) :
    ∀ (sz : Nat) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {vc₁ mb₁ ml₁ ab₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ ml₂ ab₂ f₂ : Arg V₂ T.i64}
      {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)}
      {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)}
      {labs₁ : List (WLabel V₁ L₁ ctx.locTys)} {labs₂ : List (WLabel V₂ L₂ ctx.locTys)}
      (checked : CheckedBnd) (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz)
      {k₁ : WCont V₁ L₁ ctx.locTys ctx.retTys} {k₂ : WCont V₂ L₂ ctx.locTys ctx.retTys},
      ArgRel G T.i64 vc₁ vc₂ → ArgRel G T.i64 mb₁ mb₂ → ArgRel G T.i64 ml₁ ml₂ →
      ArgRel G T.i64 ab₁ ab₂ → ArgRel G T.i64 f₁ f₂ → TRel (ArgRel G) locs₁ locs₂ →
      StkRel G stk₁ stk₂ → LabsRel D ctx.locTys labs₁ labs₂ →
      ContWf ctx.locTys ctx.retTys G D k₁ k₂ →
      Wf G D (lowerSeq ctx vc₁ mb₁ ml₁ ab₁ f₁ locs₁ stk₁ labs₁ checked instrs k₁)
             (lowerSeq ctx vc₂ mb₂ ml₂ ab₂ f₂ locs₂ stk₂ labs₂ checked instrs k₂) := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro V₁ V₂ L₁ L₂ G D vc₁ mb₁ ml₁ ab₁ f₁ vc₂ mb₂ ml₂ ab₂ f₂ locs₁ locs₂ stk₁ stk₂
    labs₁ labs₂ checked instrs hsz k₁ k₂ hvc hmb hml hab hf hlocs hstk hlabs hk
  cases instrs with
  | nil => simp only [lowerSeq]; wf_hk0 hk hf hlocs hstk
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    have htrap := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32 hf
    let hafter : ContWf ctx.locTys ctx.retTys G D
        (fun f' l' s' c' => lowerSeq ctx vc₁ mb₁ ml₁ ab₁ f' l' s' labs₁ c' rest k₁)
        (fun f' l' s' c' => lowerSeq ctx vc₂ mb₂ ml₂ ab₂ f' l' s' labs₂ c' rest k₂) :=
      fun {_ _} hGG' hDD' {_ _ _ _ _ _ cb'} hf' hl' hs' =>
        ih _ (hlt (by simp +arith)) cb' rest (Nat.le_refl _) (ArgRel.mono hGG' hvc)
          (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hab) hf' hl' hs'
          (LabsRel.mono hDD' hlabs) (hk.mono hGG' hDD')
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc), lowerSeq_simple_step (hi := hc)]
      dsimp only
      have hfb (j : WInstr) : Wf G D
          (lowerSimpleInstr ctx vc₁ mb₁ ml₁ ab₁ f₁ locs₁ stk₁ labs₁ checked rest j
            fun f' l' s' c' => lowerSeq ctx vc₁ mb₁ ml₁ ab₁ f' l' s' labs₁ c' rest k₁)
          (lowerSimpleInstr ctx vc₂ mb₂ ml₂ ab₂ f₂ locs₂ stk₂ labs₂ checked rest j
            fun f' l' s' c' => lowerSeq ctx vc₂ mb₂ ml₂ ab₂ f' l' s' labs₂ c' rest k₂) :=
        lowerSimpleInstr_wf ctx checked rest j hvc hmb hml hab hf hlocs hstk hlabs hafter
      wasm_seq_fused! hfb, rest, rest', (
        let hafter' : ContWf ctx.locTys ctx.retTys G D
            (fun f' l' s' c' => lowerSeq ctx vc₁ mb₁ ml₁ ab₁ f' l' s' labs₁ c' rest' k₁)
            (fun f' l' s' c' => lowerSeq ctx vc₂ mb₂ ml₂ ab₂ f' l' s' labs₂ c' rest' k₂) :=
          fun {_ _} hGG' hDD' {_ _ _ _ _ _ cb'} hf' hl' hs' =>
            ih _ (hlt (by simp +arith)) cb' rest' (Nat.le_refl _) (ArgRel.mono hGG' hvc)
              (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hab) hf' hl' hs'
              (LabsRel.mono hDD' hlabs) (hk.mono hGG' hDD')
        first
        | exact orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' =>
            emitBrIfBranch_wf ctx (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hs'
              (LabsRel.mono (fun _ h => h) hlabs) checked _
              (fun hkf => hkf (fun _ h => h) _ _ hcf) (hafter'.mono hGG' fun _ h => h)) (hfb _)
        | (refine orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' => ?_) (hfb _)
           have htrap' := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32
             (ArgRel.mono hGG' hf)
           rcases popAny_rel hs' with ⟨rfl, rfl⟩ | ⟨v₂₁, v₂₂, _, _, rfl, rfl, hv₂, hs₂⟩
           · exact htrap'
           · rcases popAny_rel hs₂ with ⟨rfl, rfl⟩ | ⟨v₁₁, v₁₂, _, _, rfl, rfl, hv₁, hs₃⟩
             · cases v₂₁ <;> cases v₂₂ <;> exact htrap'
             · exact emitSelectFlag_wf htrap' hcf hv₁ hv₂ fun h' _ _ y =>
                 hafter' (fun _ h => h' _ (hGG' _ h)) (fun _ h => h)
                   (ArgRel.mono (fun _ h => h' _ (hGG' _ h)) hf)
                   (TRel_ArgRel_mono (fun _ h => h' _ (hGG' _ h)) hlocs)
                   (.cons y (StkRel.mono h' hs₃)))
        | (refine orCmpFlag_wf htrap hstk _ (fun hGG' _ _ _ _ hcf hs' => ?_) (hfb _)
           have htrap' := mkTrapExpr_wf (L₁ := L₁) (L₂ := L₂) (D := D) ctx.retTys 1#32
             (ArgRel.mono hGG' hf)
           cases WBlockTy.resolve ctx.types ‹_› with | none => exact htrap' | some ft =>
           exact lowerResolvedIf_wf ctx (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hs'
             checked ft _ _ (fun hG'' _ hkf => hkf (fun _ h => h) _ _ (ArgRel.mono hG'' hcf))
             (fun j₁ j₂ hG'' hDD' hj _ _ _ _ hi hfall =>
               ih _ (hlt (by simp +arith)) checked _ (Nat.le_refl _)
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hvc)) (ArgRel.mono hG'' (ArgRel.mono hGG' hmb))
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hml)) (ArgRel.mono hG'' (ArgRel.mono hGG' hab))
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hf))
                 (TRel_ArgRel_mono hG'' (TRel_ArgRel_mono hGG' hlocs)) hi
                 (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
             (fun j₁ j₂ hG'' hDD' hj _ _ _ _ hi hfall =>
               ih _ (hlt (by simp +arith)) checked _ (Nat.le_refl _)
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hvc)) (ArgRel.mono hG'' (ArgRel.mono hGG' hmb))
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hml)) (ArgRel.mono hG'' (ArgRel.mono hGG' hab))
                 (ArgRel.mono hG'' (ArgRel.mono hGG' hf))
                 (TRel_ArgRel_mono hG'' (TRel_ArgRel_mono hGG' hlocs)) hi
                 (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
             (hafter'.mono hGG' fun _ h => h)))
    cases i with
    | unreachable => simp only [lowerSeq]; exact htrap
    | br depth =>
      simp only [lowerSeq]; wasm_pop_all
      rcases ‹LabRel D ctx.locTys _ _› with ⟨har, hmm, hm⟩
      (try dsimp only at har hmm hm); subst har; subst hmm
      wasm_pop_all
      exact .jump hm (.cons hf (tupAppend_rel (tupMaskProject_rel _ ctx.locTys hlocs) ‹_›))
    | br_table targets defTarget =>
      simp only [lowerSeq]; wasm_pop_all
      obtain ⟨hdeq, _, _⟩ := ‹LabRel D ctx.locTys _ _›
      have hdeq' : _ = _ := hdeq; subst hdeq'
      wasm_pop_all
      exact emitBrTable_wf ctx.locTys ctx.retTys hlabs ‹_› rfl hlocs hf ‹_› ‹_› 0 targets
    | return_ =>
      simp only [lowerSeq]; wasm_pop_all
      exact .ret (.cons (.imm _) (.cons hf ‹_›))
    | block bt body =>
      simp only [lowerSeq]
      cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      rcases popArgsAux_rel ft.params hstk with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, hia, hsa⟩
      · simp [_hn1, _hn2] <;> wasm_trap
      · simp only [_hp1, _hp2]; try dsimp only
        exact lowerGroupJoin_wf ctx ft (writtenLocals ctx.locTys.length body) hlocs hsa checked
          hafter fun j₁ j₂ _ _ hDD' hj hfall =>
            ih _ (hlt (by simp +arith)) checked body (Nat.le_refl _) hvc hmb hml hab hf hlocs
              (pushArgsAux_rel ft.params hia .nil) (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs))
              hfall
    | loop bt body =>
      simp only [lowerSeq]
      cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      rcases popArgsAux_rel ft.params hstk with ⟨_hn1, _hn2⟩ | ⟨_, _, _, _, _hp1, _hp2, hia, hsa⟩
      · simp [_hn1, _hn2] <;> wasm_trap
      · simp only [_hp1, _hp2]; try dsimp only
        let modMask := writtenLocals ctx.locTys.length body
        let modLocTys := maskedLocTys modMask ctx.locTys
        refine lowerGroupJoin_wf ctx ft modMask hlocs hsa checked hafter
          fun j₁ j₂ _ _ hDD₁ _ hfall =>
          .group (sig := [labelSig modLocTys ft.params])
            (fun ⟨lh₁, ()⟩ ⟨lh₂, ()⟩ => .cons (fun ⟨fh₁, xlocs₁⟩ ⟨fh₂, xlocs₂⟩ => by
              let G₀ :=
                Tup.zip (as := labelSig modLocTys ft.params) (fh₁, xlocs₁) (fh₂, xlocs₂) ++ G
              have hG1 : ∀ p ∈ G, p ∈ G₀ := fun _ h => List.mem_append_right _ h
              have hsp := tupSplit_rel (G := G₀)
                (TRel_ArgRel_mono (fun _ h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
                  (varsTup_rel_nil (xs₁ := xlocs₁) (xs₂ := xlocs₂)))
              have hfH : ArgRel G₀ T.i64 (.var fh₁) (.var fh₂) :=
                .var (List.mem_append_left _ List.mem_cons_self)
              refine wf_let2 (.cmp .eq T.i64) hfH (.imm _) fun h1 _ _ hisZ =>
                .jnz hisZ (mkTrapExpr_wf _ _ (ArgRel.mono h1 hfH))
                  (wf_let2 (.sub T.i64) (ArgRel.mono h1 hfH) (.imm _) fun h2 _ _ hfN => ?_)
              have h12 : ∀ p ∈ G, p ∈ _ := fun _ h => h2 _ (h1 _ (hG1 _ h))
              exact ih _ (hlt (by simp +arith)) (checked.filterMask modMask) body (Nat.le_refl _)
                (ArgRel.mono h12 hvc) (ArgRel.mono h12 hmb)
                (ArgRel.mono h12 hml) (ArgRel.mono h12 hab) hfN
                (tupMaskMerge_rel modMask ctx.locTys (TRel_ArgRel_mono h12 hlocs)
                  (TRel_ArgRel_mono (fun _ h => h2 _ (h1 _ h)) hsp.1))
                (pushArgsAux_rel ft.params
                  (TRel_ArgRel_mono (fun _ h => h2 _ (h1 _ h)) hsp.2) .nil)
                (.cons ⟨rfl, rfl, List.mem_append_left _ List.mem_cons_self⟩
                  (LabsRel.mono (fun _ hp => List.mem_append_right _ (hDD₁ _ hp)) hlabs))
                (hfall.mono h12 (fun _ hp => List.mem_append_right _ hp))) .nil)
            fun _ _ =>
              .jump List.mem_cons_self
                (.cons hf (tupAppend_rel (tupMaskProject_rel modMask ctx.locTys hlocs) hia))
    | if_ bt thenBody elseBody =>
      simp only [lowerSeq]
      cases bt.resolve ctx.types with | none => exact htrap | some ft =>
      dsimp only
      rcases pop32_rel hstk with ⟨hn1, hn2⟩ | ⟨_, _, _, _, hp1, hp2, hc, hr⟩
      · simp [hn1, hn2] <;> wasm_trap
      · simp only [hp1, hp2]
        refine lowerResolvedIf_wf ctx hf hlocs hr checked ft thenBody elseBody
          (fun hGG' _ hkf => wf_let2 (.cmp .ne T.i32) (ArgRel.mono hGG' hc) (.imm _)
            fun h1 _ _ hb => hkf h1 _ _ hb)
          (fun j₁ j₂ hGG' hDD' hj _ _ _ _ hi hfall =>
            ih _ (hlt (by simp +arith)) checked thenBody (Nat.le_refl _) (ArgRel.mono hGG' hvc)
              (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hab)
              (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hi
              (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
          (fun j₁ j₂ hGG' hDD' hj _ _ _ _ hi hfall =>
            ih _ (hlt (by simp +arith)) checked elseBody (Nat.le_refl _) (ArgRel.mono hGG' hvc)
              (ArgRel.mono hGG' hmb) (ArgRel.mono hGG' hml) (ArgRel.mono hGG' hab)
              (ArgRel.mono hGG' hf) (TRel_ArgRel_mono hGG' hlocs) hi
              (.cons ⟨rfl, rfl, hj⟩ (LabsRel.mono hDD' hlabs)) hfall)
          hafter
    | _ => contradiction

private theorem lowerFuncBodyCore_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (ctx : WLowerCtx)
    {G : Ctx V₁ V₂} {vc₁ mb₁ ml₁ ab₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ ml₂ ab₂ f₂ : Arg V₂ T.i64}
    {locs₁ : Tup (Arg V₁) (ctx.locTys.map WValTy.toTy)}
    {locs₂ : Tup (Arg V₂) (ctx.locTys.map WValTy.toTy)} (body : List WInstr)
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂)
    (hab : ArgRel G T.i64 ab₁ ab₂) (hf : ArgRel G T.i64 f₁ f₂)
    (hlocs : TRel (ArgRel G) locs₁ locs₂) :
    Wf G [] (lowerFuncBodyCore (L := L₁) ctx vc₁ mb₁ ml₁ ab₁ f₁ locs₁ body)
            (lowerFuncBodyCore (L := L₂) ctx vc₂ mb₂ ml₂ ab₂ f₂ locs₂ body) :=
  .group (sig := [labelSig [] ctx.retTys])
    (fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => .cons (fun ⟨rf₁, rlocs₁⟩ ⟨rf₂, rlocs₂⟩ => by
      have hrets := TRel_ArgRel_mono (G := Tup.zip rlocs₁ rlocs₂)
        (G' := Tup.zip (as := labelSig [] ctx.retTys) (rf₁, rlocs₁) (rf₂, rlocs₂) ++ G)
        (fun _ hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp))
        (varsTup_rel_nil (xs₁ := rlocs₁) (xs₂ := rlocs₂))
      exact .ret (.cons (.imm _) (.cons (.var (by wasm_mem)) hrets))) .nil)
    fun ⟨j₁, ()⟩ ⟨j₂, ()⟩ => lowerSeq_wf_aux ctx (sizeOf body) CheckedBnd.empty body (Nat.le_refl _)
      hvc hmb hml hab hf hlocs .nil (.cons ⟨rfl, rfl, List.mem_cons_self⟩ .nil)
      fun {_ D'} _ _ {_ _ _ _ _ _ _} hfe _ hse => by
        have htrap := mkTrapExpr_wf (L₁ := _) (L₂ := _) (D := D') ctx.retTys 1#32 hfe
        wasm_pop_all; exact .ret (.cons (.imm _) (.cons hfe ‹_›))

theorem lowerFuncBody_wf (m : WModule) (f : WFunc) (ft : WFuncTy) :
    (lowerFuncBody m f ft).Wf := fun _ _ _ _ ⟨vc₁, f₁, ps₁⟩ ⟨vc₂, f₂, ps₂⟩ => by
  simp only [lowerFuncBody]
  have hlocs : TRel (ArgRel (Tup.zip (as := wasmAbiParams ft) (vc₁, f₁, ps₁) (vc₂, f₂, ps₂)))
      (appendZeroLocals ft.params f.locals (varsTup ps₁))
      (appendZeroLocals ft.params f.locals (varsTup ps₂)) :=
    appendZeroLocals_rel ft.params f.locals
      (TRel_ArgRel_mono (by wasm_sub) (varsTup_rel_nil (xs₁ := ps₁) (xs₂ := ps₂)))
  refine withAuxBase_wf _ (ArgRel.var (by wasm_mem)) fun hA _ _ hab => by
    split
    · refine wf_load T.i64 (ArgRel.mono hA (ArgRel.var (by wasm_mem))) fun h1 _ _ hmb =>
        emitLoadMemLen_wf (ArgRel.mono h1 (ArgRel.mono hA (ArgRel.var (by wasm_mem))))
          fun h2 _ _ hml =>
            have h12 := fun q hq => h2 q (h1 q hq)
            have hA12 := fun q hq => h12 q (hA q hq)
            lowerFuncBodyCore_wf _ f.body (ArgRel.mono hA12 (ArgRel.var (by wasm_mem)))
              (ArgRel.mono h2 hmb) hml (ArgRel.mono h12 hab)
              (ArgRel.mono hA12 (ArgRel.var (by wasm_mem))) (TRel_ArgRel_mono hA12 hlocs)
    · exact lowerFuncBodyCore_wf _ f.body (ArgRel.mono hA (ArgRel.var (by wasm_mem))) (.imm _)
        (.imm _) hab (ArgRel.mono hA (ArgRel.var (by wasm_mem))) (TRel_ArgRel_mono hA hlocs)

/-- Universal well-formedness: every lowered function in `lowerModule m` satisfies `Fn.Wf`. -/
theorem lowerModule_wf (m : WModule) : ∀ fn ∈ (lowerModule m).fns, fn.Wf := fun _ hmem => by
  rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩; exact lowerFuncBody_wf m f _

/-- Lowered function names are pairwise distinct whenever `validateModule m = true`. -/
theorem lowerModule_namesNodup {m : WModule} (hv : validateModule m = true) :
    (lowerModule m).namesNodup := by
  simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using
    (validateModule_elim hv).1

end WfProofs

end LeanQbe.T.Wasm
