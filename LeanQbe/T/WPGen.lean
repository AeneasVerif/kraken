module

public import LeanQbe.T.WP

/-!
# Zero-Constructor Parametric `WPGen` Core (`D1`)

Defines the generic world-parameterized weakest precondition transformer `wpGen` over
`(W : Type, S : ObsSem W)` without adding any constructor to `Expr` (`IL.lean`) or `TFlat`
(`Flat.lean`):

* `ObsSem W`: semantic hooks (`onLet`, `onLoad`, `onStore`, `onJnz`, `onJump`, `onCall`, `onRet`,
  `onExit`, `onHlt`) parameterized by world state `W`.
* `ObsSem.plain : ObsSem Unit` (recovering `WP.wp` up to logical equivalence `wp_iff_wpGen`) and
  `ObsSem.prod S₁ S₂ : ObsSem (W₁ × W₂)` (unbundled conjunction via sequential CPS composition).
* `ContG W`, `PostG W`, `XPostG W`, `SpecG W`, `EnvG W`, `WpEnvG W`, `WpEnvG.ofEnv`, `WpEnvG.Prod`,
  `WpEnvG.lift`, `ClosedG`, `wpGen`, and `Func.wpGen` / `Func.specGen`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-- World-parameterized observation/effect semantics over untouched 10-constructor `Expr`. -/
structure ObsSem (W : Type) where
  /-- World transition for `.let_` after pure opcode evaluation. -/
  onLet : {sig rs : List Ty} → OpCode sig rs → Tup Val sig → W → (W → Prop) → Prop
  /-- World transition for memory load at `(t, addr)`. -/
  onLoad : Ty → BitVec 64 → W → (W → Prop) → Prop
  /-- World transition for memory store of `(v : Val t)` to `addr`. -/
  onStore : {t : Ty} → BitVec 64 → Val t → W → (W → Prop) → Prop
  /-- World transition for conditional branch `.jnz c t e`. -/
  onJnz : Bool → W → (W → Prop) → Prop
  /-- World transition for local block jump `.jump j args`. -/
  onJump : W → (W → Prop) → Prop
  /-- World transition before calling `f`. -/
  onCall : Sym → W → (W → Prop) → Prop := fun _ w k => k w
  /-- World transition before indirect table call `(tbl, idx) ↦ f` (defaults to `onCall f`). -/
  onCallTable : CallTable → BitVec 32 → Sym → W → (W → Prop) → Prop :=
    fun _ _ f w k => onCall f w k
  /-- World transition on `.fnAddr sym` materializing 64-bit code address `p` (default no-op). -/
  onFnAddr : Sym → BitVec 64 → W → (W → Prop) → Prop := fun _ _ w k => k w
  /-- World transition before indirect code-pointer call `.callInd target` (default no-op). -/
  onCallInd : BitVec 64 → W → (W → Prop) → Prop := fun _ w k => k w
  /-- World transition on `.stackalloc size align` at pointer `p`. -/
  onStackAlloc : Nat → Nat → BitVec 64 → W → (W → Prop) → Prop := fun _ _ _ w k => k w
  /-- World transition upon `.ret vs`. -/
  onRet : W → (W → Prop) → Prop := fun w k => k w
  /-- World transition upon `.exit f args`. -/
  onExit : Sym → W → (W → Prop) → Prop := fun _ w k => k w
  /-- Failure predicate at `.hlt` (default `False`). -/
  onHlt : W → Prop := fun _ => False

/-- Trivial `Unit`-world semantics matching standard `WP.wp`. -/
def ObsSem.plain : ObsSem Unit where
  onLet _ _ w k := k w
  onLoad _ _ w k := k w
  onStore _ _ w k := k w
  onJnz _ w k := k w
  onJump w k := k w

/-- Product of two `ObsSem` instances over product world `W₁ × W₂`.
Sequential CPS composition allows conjunction (`wpGen_conj_prod`) using only monotonicity. -/
def ObsSem.prod {W₁ W₂ : Type} (S₁ : ObsSem W₁) (S₂ : ObsSem W₂) : ObsSem (W₁ × W₂) where
  onLet code args w k :=
    S₁.onLet code args w.1 fun w₁' => S₂.onLet code args w.2 fun w₂' => k (w₁', w₂')
  onLoad t a w k :=
    S₁.onLoad t a w.1 fun w₁' => S₂.onLoad t a w.2 fun w₂' => k (w₁', w₂')
  onStore a v w k :=
    S₁.onStore a v w.1 fun w₁' => S₂.onStore a v w.2 fun w₂' => k (w₁', w₂')
  onJnz b w k := S₁.onJnz b w.1 fun w₁' => S₂.onJnz b w.2 fun w₂' => k (w₁', w₂')
  onJump w k := S₁.onJump w.1 fun w₁' => S₂.onJump w.2 fun w₂' => k (w₁', w₂')
  onCall f w k := S₁.onCall f w.1 fun w₁' => S₂.onCall f w.2 fun w₂' => k (w₁', w₂')
  onCallTable tbl idx f w k :=
    S₁.onCallTable tbl idx f w.1 fun w₁' => S₂.onCallTable tbl idx f w.2 fun w₂' => k (w₁', w₂')
  onFnAddr sym p w k :=
    S₁.onFnAddr sym p w.1 fun w₁' => S₂.onFnAddr sym p w.2 fun w₂' => k (w₁', w₂')
  onCallInd target w k :=
    S₁.onCallInd target w.1 fun w₁' => S₂.onCallInd target w.2 fun w₂' => k (w₁', w₂')
  onStackAlloc sz al p w k :=
    S₁.onStackAlloc sz al p w.1 fun w₁' => S₂.onStackAlloc sz al p w.2 fun w₂' => k (w₁', w₂')
  onRet w k := S₁.onRet w.1 fun w₁' => S₂.onRet w.2 fun w₂' => k (w₁', w₂')
  onExit f w k := S₁.onExit f w.1 fun w₁' => S₂.onExit f w.2 fun w₂' => k (w₁', w₂')
  onHlt w := S₁.onHlt w.1 ∧ S₂.onHlt w.2

/-- World-parameterized local block continuation. -/
abbrev ContG (W : Type) (ts : List Ty) : Type := Tup Val ts → Mem 64 → W → Prop

/-- World-parameterized function return postcondition. -/
abbrev PostG (W : Type) (rs : List Ty) : Type := Tup Val rs → Mem 64 → W → Prop

/-- World-parameterized terminating exit postcondition. -/
abbrev XPostG (W : Type) : Type := Sym → (as : List Ty) → Tup Val as → Mem 64 → W → Prop

/-- World-parameterized procedure specification `(as → bs)`. -/
abbrev SpecG (W : Type) (as bs : List Ty) : Type :=
  Tup Val as → Mem 64 → W → PostG W bs → XPostG W → Prop

/-- World-parameterized procedure environment. -/
abbrev EnvG (W : Type) : Type := Sym → (as bs : List Ty) → SpecG W as bs

/-- World-parameterized indirect code-pointer contract environment. -/
abbrev CodeSpecEnvG (W : Type) : Type := BitVec 64 → (as bs : List Ty) → SpecG W as bs

/-- Empty `CodeSpecEnvG` rejecting all indirect calls (`False`). -/
def CodeSpecEnvG.empty {W : Type} : CodeSpecEnvG W :=
  fun _ _ _ _ _ _ _ _ => False

/-- Pointwise refinement ordering on `CodeSpecEnvG W`. -/
def CodeSpecEnvG.Refines {W : Type} (Ψ₁ Ψ₂ : CodeSpecEnvG W) : Prop :=
  ∀ p as bs args m w Q X, Ψ₁ p as bs args m w Q X → Ψ₂ p as bs args m w Q X

/-- Structured world-parameterized verification environment. -/
structure WpEnvG (W : Type) where
  /-- Specification lookup for direct `.call f args`. -/
  call : EnvG W

/-- Lift a standard `Cont` into `ContG Unit`. -/
def Cont.toG {ts : List Ty} (j : Cont ts) : ContG Unit ts := fun xs m _ => j xs m

/-- Project a `ContG Unit` back to `Cont`. -/
def ContG.toPlain {ts : List Ty} (j : ContG Unit ts) : Cont ts := fun xs m => j xs m ()

/-- Lift a standard `Post` into `PostG Unit`. -/
def Post.toG {rs : List Ty} (Q : Post rs) : PostG Unit rs := fun vs m _ => Q vs m

/-- Project a `PostG Unit` back to `Post`. -/
def PostG.toPlain {rs : List Ty} (Q : PostG Unit rs) : Post rs := fun vs m => Q vs m ()

/-- Lift a standard `XPost` into `XPostG Unit`. -/
def XPost.toG (X : XPost) : XPostG Unit := fun f as vs m _ => X f as vs m

/-- Project an `XPostG Unit` back to `XPost`. -/
def XPostG.toPlain (X : XPostG Unit) : XPost := fun f as vs m => X f as vs m ()

/-- Lift a standard `Spec` into `SpecG Unit`. -/
def Spec.toG {as bs : List Ty} (sp : Spec as bs) : SpecG Unit as bs :=
  fun args m _ Q X => sp args m (PostG.toPlain Q) (XPostG.toPlain X)

/-- Lift a standard `WP.Env` into `WpEnvG Unit`. -/
def WpEnvG.ofEnv (Γ : Env) : WpEnvG Unit where
  call f as bs := (Γ f as bs).toG

/-- Pointwise conjunction of two `ContG`s over `W₁ × W₂`. -/
def ContG.Prod {W₁ W₂ : Type} {ts : List Ty}
    (j₁ : ContG W₁ ts) (j₂ : ContG W₂ ts) : ContG (W₁ × W₂) ts :=
  fun xs m w => j₁ xs m w.1 ∧ j₂ xs m w.2

/-- Pointwise conjunction of two `PostG`s over `W₁ × W₂`. -/
def PostG.Prod {W₁ W₂ : Type} {rs : List Ty}
    (Q₁ : PostG W₁ rs) (Q₂ : PostG W₂ rs) : PostG (W₁ × W₂) rs :=
  fun vs m w => Q₁ vs m w.1 ∧ Q₂ vs m w.2

/-- Pointwise conjunction of two `XPostG`s over `W₁ × W₂`. -/
def XPostG.Prod {W₁ W₂ : Type} (X₁ : XPostG W₁) (X₂ : XPostG W₂) : XPostG (W₁ × W₂) :=
  fun f as vs m w => X₁ f as vs m w.1 ∧ X₂ f as vs m w.2

/-- Conjunction combinator for `SpecG`: holds iff there exist component postconditions
satisfying `sp₁` and `sp₂` that jointly entail `(Q, X)`. Automatically monotonic. -/
def SpecG.Prod {W₁ W₂ : Type} {as bs : List Ty}
    (sp₁ : SpecG W₁ as bs) (sp₂ : SpecG W₂ as bs) : SpecG (W₁ × W₂) as bs :=
  fun args m w Q X =>
    ∃ (P₁ : PostG W₁ bs) (P₂ : PostG W₂ bs) (E₁ : XPostG W₁) (E₂ : XPostG W₂),
      sp₁ args m w.1 P₁ E₁ ∧ sp₂ args m w.2 P₂ E₂ ∧
      (∀ vs m' w₁' w₂', P₁ vs m' w₁' → P₂ vs m' w₂' → Q vs m' (w₁', w₂')) ∧
      (∀ f cs xs m' w₁' w₂', E₁ f cs xs m' w₁' → E₂ f cs xs m' w₂' → X f cs xs m' (w₁', w₂'))

/-- Conjunction of two verification environments `Γ₁`, `Γ₂` over `W₁ × W₂`. -/
def WpEnvG.Prod {W₁ W₂ : Type} (Γ₁ : WpEnvG W₁) (Γ₂ : WpEnvG W₂) : WpEnvG (W₁ × W₂) where
  call f as bs := (Γ₁.call f as bs).Prod (Γ₂.call f as bs)

/-- Frame-lift a `Spec` into an arbitrary world `W` preserving invariant `R : W → Prop`. -/
def Spec.liftFrame {W : Type} {as bs : List Ty} (R : W → Prop) (sp : Spec as bs) : SpecG W as bs :=
  fun args m w Q X =>
    R w ∧ ∃ (P : Post bs) (E : XPost), sp args m P E ∧
      (∀ r m' w', R w' → P r m' → Q r m' w') ∧
      (∀ f cs xs m' w', R w' → E f cs xs m' → X f cs xs m' w')

/-- Frame-lift a standard `WP.Env` into world `W` preserving `R : W → Prop`. -/
def WpEnvG.liftFrame {W : Type} (R : W → Prop) (Γ : Env) : WpEnvG W where
  call f as bs := (Γ f as bs).liftFrame R

/-- Frame-lift a `Post` into world `W` by conjoining `R : W → Prop`. -/
def Post.liftFrame {W : Type} {rs : List Ty} (R : W → Prop) (Q : Post rs) : PostG W rs :=
  fun vs m w => Q vs m ∧ R w

/-- Frame-lift an `XPost` into world `W` by conjoining `R : W → Prop`. -/
def XPost.liftFrame {W : Type} (R : W → Prop) (X : XPost) : XPostG W :=
  fun f as vs m w => X f as vs m ∧ R w

/-- Lift a standard `CodeSpecEnv` into `CodeSpecEnvG Unit`. -/
def CodeSpecEnv.toG (Ψ : CodeSpecEnv) : CodeSpecEnvG Unit :=
  fun p as bs => (Ψ p as bs).toG

/-- Conjunction of two indirect code-pointer environments over `W₁ × W₂`. -/
def CodeSpecEnvG.Prod {W₁ W₂ : Type} (Ψ₁ : CodeSpecEnvG W₁) (Ψ₂ : CodeSpecEnvG W₂) :
    CodeSpecEnvG (W₁ × W₂) :=
  fun p as bs => (Ψ₁ p as bs).Prod (Ψ₂ p as bs)

/-- Frame-lift a `CodeSpecEnv` into world `W` preserving `R : W → Prop`. -/
def CodeSpecEnv.liftFrame {W : Type} (R : W → Prop) (Ψ : CodeSpecEnv) : CodeSpecEnvG W :=
  fun p as bs => (Ψ p as bs).liftFrame R

mutual

/-- World-parameterized weakest precondition over `Expr Val (ContG W) rs`. -/
def wpGen {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) : Expr Val (ContG W) rs → Mem 64 → W → Prop
  | .let_ op k, m, w =>
    op.wp (fun r => S.onLet op.code (vals op.args) w fun w' => wpGen S Γ Q X (k r) m w')
  | .roAddr _ _, _, w => S.onHlt w
  | .fnAddr _ _, _, w => S.onHlt w
  | .load t a k, m, w =>
    ∃ v, loadVal m t a.val = some v ∧ S.onLoad t a.val w fun w' => wpGen S Γ Q X (k v) m w'
  | .store (t := t) v a k, m, w =>
    storeOk m t a.val ∧
      S.onStore a.val v.val w fun w' => wpGen S Γ Q X k (storeMem m t a.val v.val) w'
  | .call f (as := as) (bs := bs) args k _, m, w =>
    S.onCall f w fun w' =>
      ∃ (P : PostG W bs) (E : XPostG W), Γ.call f as bs (vals args) m w' P E ∧
        (∀ r m' w'', P r m' w'' → wpGen S Γ Q X (k r) m' w'') ∧
        (∀ g cs xs m' w'', E g cs xs m' w'' → X g cs xs m' w'')
  | .callTable tbl (as := as) (bs := bs) idx args k, m, w =>
    ∃ (f : Sym), tbl.targets[idx.val.toNat]? = some f ∧
      S.onCallTable tbl idx.val f w fun w' =>
        ∃ (P : PostG W bs) (E : XPostG W), Γ.call f as bs (vals args) m w' P E ∧
          (∀ r m' w'', P r m' w'' → wpGen S Γ Q X (k r) m' w'') ∧
          (∀ g cs xs m' w'', E g cs xs m' w'' → X g cs xs m' w'')
  | .callInd _ _ _, _, w => S.onHlt w
  | .stackalloc size align (ts := ts) body k, m, w =>
      StackAllocOk size align ∧
      ∀ (p : BitVec 64) (bs : List UInt8),
        aligned p align →
        bs.length = size →
        ∀ m_all, (Std.ExtHashMap.sep (Eq m) (bytes p bs)) m_all →
          S.onStackAlloc size align p w fun w' =>
            ∀ (done : ContG W ts),
              (∀ res m_out w'',
                (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
                  wpGen S Γ Q X (k res) m' w'') →
                done res m_out w'') →
              wpGen S Γ
                (fun r m_out w'' =>
                  ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' w'')
                (fun g cs xs m_out w'' =>
                  (Std.ExtHashMap.sep (fun m' => X g cs xs m' w'') (region p size)) m_out)
                (body p done) m_all w'
  | .jnz c t e, m, w =>
    S.onJnz c.val w fun w' =>
      (c.val = true → wpGen S Γ Q X t m w') ∧ (c.val = false → wpGen S Γ Q X e m w')
  | .jump j args, m, w => S.onJump w fun w' => j (vals args) m w'
  | .ret vs, m, w => S.onRet w fun w' => Q (vals vs) m w'
  | .exit f (as := as) args, m, w => S.onExit f w fun w' => X f as (vals args) m w'
  | .hlt, _, w => S.onHlt w
  | .group bodies k, m, w =>
    ∀ Js, ClosedG S Γ Q X (bodies Js) Js → wpGen S Γ Q X (k Js) m w

/-- Block-group closure invariant for `wpGen`: every block body implies its join continuation. -/
def ClosedG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) :
    {sig : List (List Ty)} → Blocks Val (ContG W) rs sig → Tup (ContG W) sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
    (∀ xs m w, wpGen S Γ Q X (b xs) m w → Js.1 xs m w) ∧ ClosedG S Γ Q X bs Js.2

end

/-- Weakest-precondition semantics of a closed PHOAS `Func` under `(S, Γ)`. -/
def Func.wpGen {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {as rs : List Ty}
    (f : Func as rs) : SpecG W as rs :=
  fun args m w Q X => _root_.LeanQbe.T.wpGen S Γ Q X (f Val (ContG W) args) m w

/-- Alias matching `Func.spec` in `WP.lean`. -/
abbrev Func.specGen {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {as rs : List Ty}
    (f : Func as rs) : SpecG W as rs :=
  Func.wpGen S Γ f

mutual
/-- Unified SLRO + indirect-call world-parameterized weakest precondition (`wpGenRo`):
combines `ro : RoState` (`roLoadMem`, `ro.addr`, `ro.codeAddr`, `P1-12` stackalloc disjointness)
with `ObsSem W` world hooks (`onFnAddr`, `onCallInd`, etc.) and `Ψ : CodeSpecEnvG W`. -/
def wpGenRo {W : Type} (ro : RoState) (S : ObsSem W) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W)
    {rs : List Ty} (Q : PostG W rs) (X : XPostG W) : Expr Val (ContG W) rs → Mem 64 → W → Prop
  | .let_ op k, m, w =>
    op.wp (fun r => S.onLet op.code (vals op.args) w fun w' => wpGenRo ro S Γ Ψ Q X (k r) m w')
  | .roAddr sym k, m, w =>
    ∃ p, ro.addr sym = some p ∧ wpGenRo ro S Γ Ψ Q X (k p) m w
  | .fnAddr sym k, m, w =>
    ∃ p, ro.codeAddr sym = some p ∧
      S.onFnAddr sym p w fun w' => wpGenRo ro S Γ Ψ Q X (k p) m w'
  | .load t a k, m, w =>
    ∃ v, loadVal (roLoadMem ro.mem m) t a.val = some v ∧
      S.onLoad t a.val w fun w' => wpGenRo ro S Γ Ψ Q X (k v) m w'
  | .store (t := t) v a k, m, w =>
    storeOk m t a.val ∧
      S.onStore a.val v.val w fun w' => wpGenRo ro S Γ Ψ Q X k (storeMem m t a.val v.val) w'
  | .call f (as := as) (bs := bs) args k _, m, w =>
    S.onCall f w fun w' =>
      ∃ (P : PostG W bs) (E : XPostG W), Γ.call f as bs (vals args) m w' P E ∧
        (∀ r m' w'', P r m' w'' → wpGenRo ro S Γ Ψ Q X (k r) m' w'') ∧
        (∀ g cs xs m' w'', E g cs xs m' w'' → X g cs xs m' w'')
  | .callTable tbl (as := as) (bs := bs) idx args k, m, w =>
    ∃ (f : Sym), tbl.targets[idx.val.toNat]? = some f ∧
      S.onCallTable tbl idx.val f w fun w' =>
        ∃ (P : PostG W bs) (E : XPostG W), Γ.call f as bs (vals args) m w' P E ∧
          (∀ r m' w'', P r m' w'' → wpGenRo ro S Γ Ψ Q X (k r) m' w'') ∧
          (∀ g cs xs m' w'', E g cs xs m' w'' → X g cs xs m' w'')
  | .callInd fn (as := as) (bs := bs) args k, m, w =>
    S.onCallInd fn.val w fun w' =>
      ∃ (P : PostG W bs) (E : XPostG W), Ψ fn.val as bs (vals args) m w' P E ∧
        (∀ r m' w'', P r m' w'' → wpGenRo ro S Γ Ψ Q X (k r) m' w'') ∧
        (∀ g cs xs m' w'', E g cs xs m' w'' → X g cs xs m' w'')
  | .stackalloc size align (ts := ts) body k, m, w =>
      StackAllocOk size align ∧
      ∀ (p : BitVec 64) (bs : List UInt8),
        aligned p align →
        bs.length = size →
        (bs.At p).inter ro.mem = ∅ →
        ∀ m_all, (Std.ExtHashMap.sep (Eq m) (bytes p bs)) m_all →
          S.onStackAlloc size align p w fun w' =>
            ∀ (done : ContG W ts),
              (∀ res m_out w'',
                (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
                  wpGenRo ro S Γ Ψ Q X (k res) m' w'') →
                done res m_out w'') →
              wpGenRo ro S Γ Ψ
                (fun r m_out w'' =>
                  ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' w'')
                (fun g cs xs m_out w'' =>
                  (Std.ExtHashMap.sep (fun m' => X g cs xs m' w'') (region p size)) m_out)
                (body p done) m_all w'
  | .jnz c t e, m, w =>
    S.onJnz c.val w fun w' =>
      (c.val = true → wpGenRo ro S Γ Ψ Q X t m w') ∧ (c.val = false → wpGenRo ro S Γ Ψ Q X e m w')
  | .jump j args, m, w => S.onJump w fun w' => j (vals args) m w'
  | .ret vs, m, w => S.onRet w fun w' => Q (vals vs) m w'
  | .exit f (as := as) args, m, w => S.onExit f w fun w' => X f as (vals args) m w'
  | .hlt, _, w => S.onHlt w
  | .group bodies k, m, w =>
    ∀ Js, ClosedGenRo ro S Γ Ψ Q X (bodies Js) Js → wpGenRo ro S Γ Ψ Q X (k Js) m w

/-- Block-group closure invariant for `wpGenRo`. -/
def ClosedGenRo {W : Type} (ro : RoState) (S : ObsSem W) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W)
    {rs : List Ty} (Q : PostG W rs) (X : XPostG W) :
    {sig : List (List Ty)} → Blocks Val (ContG W) rs sig → Tup (ContG W) sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
    (∀ xs m w, wpGenRo ro S Γ Ψ Q X (b xs) m w → Js.1 xs m w) ∧ ClosedGenRo ro S Γ Ψ Q X bs Js.2
end

/-- Unified SLRO + indirect-call world-parameterized specification of a closed `Func`. -/
def Func.wpGenRo {W : Type} (ro : RoState) (S : ObsSem W) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W)
    {as rs : List Ty} (f : Func as rs) : SpecG W as rs :=
  fun args m w Q X => _root_.LeanQbe.T.wpGenRo ro S Γ Ψ Q X (f Val (ContG W) args) m w

/-- Specification-form alias for `Func.wpGenRo`. -/
abbrev Func.specGenRo {W : Type} (ro : RoState) (S : ObsSem W) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W)
    {as rs : List Ty} (f : Func as rs) : SpecG W as rs :=
  Func.wpGenRo ro S Γ Ψ f

/-- Pointwise monotonicity of all world hooks of `ObsSem`. -/
structure ObsSem.Mono {W : Type} (S : ObsSem W) : Prop where
  let_mono : ∀ {sig rs : List Ty} (c : OpCode sig rs) args w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onLet c args w k₁ → S.onLet c args w k₂
  load_mono : ∀ t a w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onLoad t a w k₁ → S.onLoad t a w k₂
  store_mono : ∀ {t : Ty} a (v : Val t) w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onStore a v w k₁ → S.onStore a v w k₂
  jnz_mono : ∀ b w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onJnz b w k₁ → S.onJnz b w k₂
  jump_mono : ∀ w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onJump w k₁ → S.onJump w k₂
  call_mono : ∀ f w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onCall f w k₁ → S.onCall f w k₂
  callTable_mono : ∀ tbl idx f w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onCallTable tbl idx f w k₁ → S.onCallTable tbl idx f w k₂
  fnAddr_mono : ∀ sym p w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onFnAddr sym p w k₁ → S.onFnAddr sym p w k₂
  callInd_mono : ∀ target w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onCallInd target w k₁ → S.onCallInd target w k₂
  stackalloc_mono : ∀ sz al p w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onStackAlloc sz al p w k₁ → S.onStackAlloc sz al p w k₂
  ret_mono : ∀ w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onRet w k₁ → S.onRet w k₂
  exit_mono : ∀ f w (k₁ k₂ : W → Prop),
    (∀ w', k₁ w' → k₂ w') → S.onExit f w k₁ → S.onExit f w k₂

/-- Frame-step soundness condition allowing a pure `WP.wp` derivation to lift over `R : W → Prop`
under `(S : ObsSem W)`. -/
structure ObsSem.FrameInv {W : Type} (S : ObsSem W) (R : W → Prop) : Prop where
  mono : S.Mono
  let_frame : ∀ {sig rs : List Ty} (c : OpCode sig rs) args w, R w → S.onLet c args w R
  load_frame : ∀ t a w, R w → S.onLoad t a w R
  store_frame : ∀ {t : Ty} a (v : Val t) w, R w → S.onStore a v w R
  jnz_frame : ∀ b w, R w → S.onJnz b w R
  jump_frame : ∀ w, R w → S.onJump w R
  call_frame : ∀ f w, R w → S.onCall f w R
  callTable_frame : ∀ tbl idx f w, R w → S.onCallTable tbl idx f w R
  fnAddr_frame : ∀ sym p w, R w → S.onFnAddr sym p w R
  callInd_frame : ∀ target w, R w → S.onCallInd target w R
  stackalloc_frame : ∀ sz al p w, R w → S.onStackAlloc sz al p w R
  ret_frame : ∀ w, R w → S.onRet w R
  exit_frame : ∀ f w, R w → S.onExit f w R

/-- Ordering / refinement relation on `WpEnvG W`. -/
def WpEnvG.Refines {W : Type} (Γ₁ Γ₂ : WpEnvG W) : Prop :=
  ∀ f as bs args m w Q X, Γ₁.call f as bs args m w Q X → Γ₂.call f as bs args m w Q X

end LeanQbe.T
