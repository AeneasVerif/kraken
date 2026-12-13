module

public import LeanQbe.T.WPGen
public import LeanQbe.T.Wf
public import LeanQbe.T.Flat
public import LeanQbe.T.LegalBase
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas

/-!
# Track S2: DOIT Constant-Time Semantics, Noninterference, & `emitCountMod` DOIT Safety

Defines the unbundled S2 Constant-Time (Data-Operand Independent Timing / DOIT) semantics over
untouched 10-constructor `Expr` / `TFlat`:

* `OpCode.isDoitSafe`: statically and dynamically rejects variable-latency integer division/modulo
  (`.udiv`, `.sdiv`, `.urem`, `.srem`, `.udiv0`, `.sdiv0`) and floating-point opcodes while
  admitting constant-time integer, bitwise, shift, `.select`, `umulw`/`smulw`, and SIMD operations.
* `LeakEvent`, `LeakTrace`, and `ObsSem.ct : ObsSem LeakTrace` (`ObsSem.ct_mono`).
* SmoothCT-style unary constant-time contract `Func.IsCT` and 2-run trace noninterference theorem
  `Func.ct_noninterference` (secret inputs cannot influence memory addresses, branch directions, or
  executed opcodes).
* Modular composition `Func.wp_and_ct_conj` conjoining any legacy `Func.wp` functional proof with
  an `ObsSem.ct` proof via `Func.wpGen_conj_prod`.
* Static `tflatIsDoitSafe` / `fnIsDoitSafe` checker and proofs `emitCountModMul_isDoitSafe` /
  `emitCountMod_isDoitSafe` certifying that `LegalBase.emitCountMod` never emits variable-latency
  division/remainder for any bit-width `w` or modulus `n`. `.callTable` recurses into its
  continuation `k` because both `x64CallTable` and `armCallTable*` lower exclusively to DOIT /
  `FEAT_DIT`-safe instructions, while secret-dependence of the dispatch index is enforced
  semantically by `ObsSem.ct.onCallTable` (`[.callTable tbl.name idx, .call f]`).
* Public-index `.callTable` dispatch table contracts (`WpEnvG.HasTableCt`,
  `WpEnvG.HasUniformTableCt`), compositional `ObsSem.ct` stepping (`wpGen_ct_callTable`,
  `wpGen_ct_callTable_compose`), and `Func.IsCT` lifting (`Func.IsCT_of_callTable`) for
  method-struct dispatch (`EVP_MD`, `EVP_AEAD`, `EC_METHOD`, `SSL_PROTOCOL_METHOD`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.SemExt

/-- Microarchitectural leakage events under the sequential DOIT / `FEAT_DIT` model. -/
inductive LeakEvent where
  | load (t : Ty) (addr : BitVec 64)
  | store (t : Ty) (addr : BitVec 64)
  | prefetch (addr : BitVec 64)
  | branch (taken : Bool)
  | call (callee : Sym)
  | callTable (tbl : Sym) (idx : BitVec 32)
  | callInd (target : BitVec 64)
  | exit (callee : Sym)
  deriving DecidableEq, Repr

/-- Chronological leakage trace observed along an execution path. -/
abbrev LeakTrace := List LeakEvent

/-- True iff `code` lowers exclusively to constant-time DOIT / `FEAT_DIT` machine instructions
(excluding hardware integer division/modulo `.udiv`, `.sdiv`, `.urem`, `.srem`, `.udiv0`, `.sdiv0`
and floating-point operations). -/
def OpCode.isDoitSafe {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  match code with
  | .udiv _ | .sdiv _ | .urem _ | .srem _
  | .udiv0 _ | .sdiv0 _ | .urem0 _ | .srem0 _ => false
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _ | .fneg _ | .fabs _
  | .fcmp _ _ _ _ | .fptoui _ _ | .fptosi _ _ | .uitofp _ _ | .sitofp _ _
  | .fcvt _ _ | .vfcvt _ _ => false
  | .add t | .sub t | .mul t | .neg t | .shl t | .lshr t | .ashr t | .rotl t | .rotr t
  | .cmp _ t _ _ => !t.hasFloat
  | .copy t | .and t | .or t | .xor t | .not t | .ternlog t _ | .bswap t | .select t
  | .blend t _ _ => !t.hasFloat
  | .bitcast t u _ | .mkpair t u | .unpair t u => !t.hasFloat && !u.hasFloat
  | .shufd t _ | .shufb t | .alignr t _ | .blendw t _
  | .pcmpMask _ t | .vmovemask t | .perm128 t _ => !t.hasFloat
  | .splat s v | .insertLane v s _ | .extractLane v s _
  | .permd s v => !s.hasFloat && !v.hasFloat
  | .fshl _ | .fshr _ | .clz _ | .cls _ | .rbit _ | .ctz _ | .popcnt _
  | .zext _ _ | .sext _ _ | .trunc _ _ | .ofBool _ | .addc _ | .subb _ | .umulw _ | .smulw _
  | .sha256rnds2 | .sha256msg1 | .sha256msg2 | .prefetch _ | .declassify _ => true

/-- DOIT constant-time observation semantics: enforces `OpCode.isDoitSafe` on every `.let_` and
records all memory addresses (including `.prefetch` cache/TLB hints), branch directions (`.jnz`,
NOT branchless `.select`), calls, and exits. -/
@[reducible] def ObsSem.ct : ObsSem LeakTrace where
  onLet {sig rs} c args tr k :=
    OpCode.isDoitSafe c = true ∧
      match rs, c with
      | _ :: _, _ => k tr
      | [], c₀ =>
        (match (motive := (s : List Ty) → OpCode s [] → Tup Val s → Prop) sig, c₀ with
         | _, .prefetch _ => fun a => k (tr ++ [LeakEvent.prefetch a.1])
         | _, _ => fun _ => k tr) args
  onLoad t a tr k := k (tr ++ [.load t a])
  onStore {t} a _ tr k := k (tr ++ [.store t a])
  onJnz b tr k := k (tr ++ [.branch b])
  onJump tr k := k tr
  onCall f tr k := k (tr ++ [.call f])
  onCallTable tbl idx f tr k := k (tr ++ [.callTable tbl.name idx, .call f])
  onFnAddr _ _ tr k := k tr
  onCallInd target tr k := k (tr ++ [.callInd target])
  onExit f tr k := k (tr ++ [.exit f])
  onHlt _ := False

theorem ObsSem.ct_mono : ObsSem.ct.Mono where
  let_mono c _ _ _ _ h hk := ⟨hk.1, by cases c <;> exact h _ hk.2⟩
  load_mono _ _ _ _ _ h hk := h _ hk
  store_mono _ _ _ _ _ h hk := h _ hk
  jnz_mono _ _ _ _ h hk := h _ hk
  jump_mono _ _ _ h hk := h _ hk
  call_mono _ _ _ _ h hk := h _ hk
  callTable_mono _ _ _ _ _ _ h hk := h _ hk
  fnAddr_mono _ _ _ _ _ h hk := h _ hk
  callInd_mono _ _ _ _ h hk := h _ hk
  stackalloc_mono _ _ _ _ _ _ h hk := h _ hk
  ret_mono _ _ _ h hk := h _ hk
  exit_mono _ _ _ _ h hk := h _ hk

/-- `Func.renorm` preserves DOIT constant-time `wpGen ObsSem.ct` specifications identically. -/
theorem Func.renorm_ct_iff {Γ : WpEnvG LeakTrace} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} :
    (Func.renorm f).wpGen ObsSem.ct Γ xs m tr Q X ↔
      f.wpGen ObsSem.ct Γ xs m tr Q X :=
  Func.renorm_wpGen_iff ObsSem.ct_mono hf

/-- SmoothCT-style unary DOIT constant-time contract: for all secret inputs `sec : Sec` satisfying
`valid pub sec`, executing `f` from initial trace `tr₀` produces only `isDoitSafe` operations and
deterministically appends `pubLeak pub` (independent of `sec`). -/
def Func.IsCT {Pub Sec : Type} {as rs : List Ty} (Γ : WpEnvG LeakTrace) (f : Func as rs)
    (mkArgs : Pub → Sec → Tup Val as) (mkMem : Pub → Sec → Mem 64)
    (valid : Pub → Sec → Prop) (pubLeak : Pub → LeakTrace) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (tr₀ : LeakTrace), valid pub sec →
    f.wpGen ObsSem.ct Γ (mkArgs pub sec) (mkMem pub sec) tr₀
      (fun _ _ tr => tr = tr₀ ++ pubLeak pub)
      (fun _ _ _ _ _ => False)

/-- Two-run noninterference corollary of `Func.IsCT`: any two valid secret inputs `sec₁, sec₂`
under the same public input `pub` share the exact same leakage trace `pubLeak pub`. -/
theorem Func.ct_noninterference {Pub Sec : Type} {as rs : List Ty}
    {Γ : WpEnvG LeakTrace} {f : Func as rs}
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {pubLeak : Pub → LeakTrace}
    (hct : Func.IsCT Γ f mkArgs mkMem valid pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂) :
    ∃ L : LeakTrace,
      f.wpGen ObsSem.ct Γ (mkArgs pub sec₁) (mkMem pub sec₁) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      f.wpGen ObsSem.ct Γ (mkArgs pub sec₂) (mkMem pub sec₂) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  ⟨pubLeak pub, by simpa using hct pub sec₁ [] hv₁, by simpa using hct pub sec₂ [] hv₂⟩

/-- Combine a legacy functional `Func.wp` specification with a separate `ObsSem.ct` proof into a
single conjoined `(Unit × LeakTrace)` specification via `Func.wpGen_conj_prod`. -/
theorem Func.wp_and_ct_conj {Γ_fn : Env} {Γ_ct : WpEnvG LeakTrace}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : Post rs} {X : XPost} {Q_ct : PostG LeakTrace rs} {X_ct : XPostG LeakTrace}
    (hwp : f.wp Γ_fn args m Q X)
    (hct : f.wpGen ObsSem.ct Γ_ct args m tr₀ Q_ct X_ct) :
    f.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      args m ((), tr₀)
      (fun vs m' w => Q vs m' ∧ Q_ct vs m' w.2)
      (fun g cs xs m' w => X g cs xs m' ∧ X_ct g cs xs m' w.2) :=
  Func.wpGen_conj_prod ObsSem.plain_mono ObsSem.ct_mono hf
    ((Func.wp_iff_wpGen hf).mp hwp) hct

/-! ## Public-Index `.callTable` Dispatch (`ObsSem.ct` & `Func.IsCT`) -/

/-- Per-slot DOIT constant-time contract table for an indirect `CallTable`: every slot
`tbl.targets[i]? = some f` satisfies `S i` in `Γ : WpEnvG LeakTrace`. Used for heterogeneous
public-index method-struct dispatch (`EVP_MD`, `EVP_AEAD`, `EC_METHOD`, `SSL_PROTOCOL_METHOD`). -/
def WpEnvG.HasTableCt (Γ : WpEnvG LeakTrace) (tbl : CallTable) (as bs : List Ty)
    (S : Nat → SpecG LeakTrace as bs) : Prop :=
  ∀ (i : Nat) (f : Sym), tbl.targets[i]? = some f →
    ∀ xs m tr Q X, S i xs m tr Q X → Γ.call f as bs xs m tr Q X

/-- Uniform DOIT constant-time contract for an indirect `CallTable`: every target in `tbl.targets`
satisfies the same specification `S`. -/
abbrev WpEnvG.HasUniformTableCt (Γ : WpEnvG LeakTrace) (tbl : CallTable) (as bs : List Ty)
    (S : SpecG LeakTrace as bs) : Prop :=
  WpEnvG.HasTableCt Γ tbl as bs (fun _ => S)

/-- Construct `WpEnvG.HasTableCt` by discharging only in-bounds slots `i < tbl.targets.length`. -/
theorem WpEnvG.HasTableCt.of_lt {Γ : WpEnvG LeakTrace} {tbl : CallTable} {as bs : List Ty}
    {S : Nat → SpecG LeakTrace as bs}
    (h : ∀ (i : Nat) (hi : i < tbl.targets.length),
      ∀ xs m tr Q X, S i xs m tr Q X → Γ.call tbl.targets[i] as bs xs m tr Q X) :
    WpEnvG.HasTableCt Γ tbl as bs S := by
  intro i f hf xs m tr Q X hs
  by_cases hi : i < tbl.targets.length
  · rw [List.getElem?_eq_getElem hi] at hf
    rcases Option.some.inj hf with rfl
    exact h i hi xs m tr Q X hs
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hf
    cases hf

/-- Step `wpGen ObsSem.ct` through an in-bounds indirect `.callTable tbl idx args k` using
`WpEnvG.HasTableCt`, appending `[.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!]`
and composing with the callee's deterministic trace delta `calDelta` and continuation `k`. -/
theorem wpGen_ct_callTable {Γ : WpEnvG LeakTrace} {tbl : CallTable} {as bs rs : List Ty}
    {S : Nat → SpecG LeakTrace as bs} (htbl : WpEnvG.HasTableCt Γ tbl as bs S)
    {idx : Arg Val i32} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr₀ : LeakTrace}
    (hlt : idx.val.toNat < tbl.targets.length)
    {calPost : Tup Val bs → Mem 64 → Prop} {calDelta : LeakTrace}
    (hs : S idx.val.toNat (vals args) m
      (tr₀ ++ [.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!])
      (fun r m' tr' => calPost r m' ∧
        tr' = (tr₀ ++ [.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!]) ++
          calDelta)
      (fun _ _ _ _ _ => False))
    (hk : ∀ r m', calPost r m' →
      wpGen ObsSem.ct Γ Q X (k r) m'
        (tr₀ ++ ([.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!] ++ calDelta))) :
    wpGen ObsSem.ct Γ Q X (.callTable tbl idx args k) m tr₀ := by
  have hf : tbl.targets[idx.val.toNat]? = some tbl.targets[idx.val.toNat]! := by
    rw [List.getElem?_eq_getElem hlt, getElem!_pos tbl.targets idx.val.toNat hlt]
  dsimp only [wpGen, ObsSem.ct]
  refine ⟨tbl.targets[idx.val.toNat]!, hf, _, fun _ _ _ _ _ => False,
    htbl idx.val.toNat tbl.targets[idx.val.toNat]! hf (vals args) m _ _ _ hs,
    ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro r m' tr' ⟨hpost, rfl⟩
  rw [List.append_assoc]
  exact hk r m' hpost

/-- Compose a `.callTable` slot's postcondition `calPost` and deterministic trace delta `calDelta`
with a continuation `k` that establishes `(kPost, kDelta)` from any intermediate trace `tr_k`. -/
theorem wpGen_ct_callTable_compose {Γ : WpEnvG LeakTrace} {tbl : CallTable}
    {as bs rs : List Ty} {S : Nat → SpecG LeakTrace as bs}
    (htbl : WpEnvG.HasTableCt Γ tbl as bs S)
    {idx : Arg Val i32} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    {kPost : Tup Val rs → Mem 64 → Prop} {X : XPostG LeakTrace}
    {m : Mem 64} {tr₀ : LeakTrace} (hlt : idx.val.toNat < tbl.targets.length)
    {calPost : Tup Val bs → Mem 64 → Prop} {calDelta kDelta : LeakTrace}
    (hs : S idx.val.toNat (vals args) m
      (tr₀ ++ [.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!])
      (fun r m' tr' => calPost r m' ∧
        tr' = (tr₀ ++ [.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!]) ++
          calDelta)
      (fun _ _ _ _ _ => False))
    (hk : ∀ r m' tr_k, calPost r m' →
      wpGen ObsSem.ct Γ (fun vs m'' tr'' => kPost vs m'' ∧ tr'' = tr_k ++ kDelta)
        X (k r) m' tr_k) :
    wpGen ObsSem.ct Γ
      (fun vs m'' tr'' => kPost vs m'' ∧
        tr'' = tr₀ ++ ([.callTable tbl.name idx.val, .call tbl.targets[idx.val.toNat]!] ++
          calDelta ++ kDelta))
      X (.callTable tbl idx args k) m tr₀ := by
  refine wpGen_ct_callTable htbl hlt hs fun r m' hp => ?_
  refine wpGen_mono ObsSem.ct_mono Γ ?_ (fun _ _ _ _ _ h => h) (k r) m' _ (hk r m' _ hp)
  rintro vs m'' tr'' ⟨hkpost, rfl⟩
  exact ⟨hkpost, by simp only [List.append_assoc]⟩

/-- Derive `Func.IsCT` for a function `f` executing a public-index `.callTable` dispatch
`tbl[idx]`, given `WpEnvG.HasTableCt` over `tbl`, prefix trace `preLeak pub`, per-slot callee
trace deltas `calLeak i pub`, and continuation trace `contLeak pub`. -/
theorem Func.IsCT_of_callTable {Pub Sec : Type} {as rs as_cal bs_cal : List Ty}
    {Γ : WpEnvG LeakTrace} {f : Func as rs} {tbl : CallTable}
    {S : Nat → SpecG LeakTrace as_cal bs_cal}
    (htbl : WpEnvG.HasTableCt Γ tbl as_cal bs_cal S)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop}
    (pubIdx : Pub → BitVec 32)
    (hlt : ∀ pub sec, valid pub sec → (pubIdx pub).toNat < tbl.targets.length)
    (preLeak : Pub → LeakTrace)
    (idx : Pub → Sec → Arg Val i32)
    (hidx : ∀ pub sec, valid pub sec → (idx pub sec).val = pubIdx pub)
    (calArgs : Pub → Sec → Tup (Arg Val) as_cal)
    (calMem : Pub → Sec → Mem 64)
    (calPost : Pub → Sec → Tup Val bs_cal → Mem 64 → Prop)
    (calLeak : Nat → Pub → LeakTrace)
    (k : Pub → Sec → Tup Val bs_cal → Expr Val (ContG LeakTrace) rs)
    (contLeak : Pub → LeakTrace)
    (hreduce : ∀ pub sec tr₀ Q X, valid pub sec →
      wpGen ObsSem.ct Γ Q X
        (.callTable tbl (idx pub sec) (calArgs pub sec) (k pub sec))
        (calMem pub sec) (tr₀ ++ preLeak pub) →
      f.wpGen ObsSem.ct Γ (mkArgs pub sec) (mkMem pub sec) tr₀ Q X)
    (hcal : ∀ pub sec tr_c, valid pub sec →
      S (pubIdx pub).toNat (vals (calArgs pub sec)) (calMem pub sec) tr_c
        (fun r m' tr' => calPost pub sec r m' ∧
          tr' = tr_c ++ calLeak (pubIdx pub).toNat pub)
        (fun _ _ _ _ _ => False))
    (hk : ∀ pub sec r m' tr_k, valid pub sec → calPost pub sec r m' →
      wpGen ObsSem.ct Γ
        (fun _ _ tr => tr = tr_k ++ contLeak pub)
        (fun _ _ _ _ _ => False)
        (k pub sec r) m' tr_k) :
    Func.IsCT Γ f mkArgs mkMem valid
      (fun pub => preLeak pub ++
        [.callTable tbl.name (pubIdx pub), .call tbl.targets[(pubIdx pub).toNat]!] ++
        calLeak (pubIdx pub).toNat pub ++ contLeak pub) := by
  intro pub sec tr₀ hv
  have hltp : (pubIdx pub).toNat < tbl.targets.length := hlt pub sec hv
  have hidx_eq : (idx pub sec).val = pubIdx pub := hidx pub sec hv
  have hidn : (idx pub sec).val.toNat = (pubIdx pub).toNat := congrArg BitVec.toNat hidx_eq
  have hlt_idx : (idx pub sec).val.toNat < tbl.targets.length := hidn ▸ hltp
  refine hreduce pub sec tr₀ _ _ hv ?_
  have hcomp := wpGen_ct_callTable_compose htbl hlt_idx
    (kPost := fun _ _ => True)
    (calPost := calPost pub sec)
    (calDelta := calLeak (pubIdx pub).toNat pub)
    (kDelta := contLeak pub)
    (X := fun _ _ _ _ _ => False)
    (m := calMem pub sec)
    (tr₀ := tr₀ ++ preLeak pub)
    (by rw [hidn]; exact hcal pub sec _ hv)
    (fun r m' tr_k hp => wpGen_mono ObsSem.ct_mono Γ (fun _ _ _ htr => ⟨trivial, htr⟩)
      (fun _ _ _ _ _ h => h) (k pub sec r) m' tr_k (hk pub sec r m' tr_k hv hp))
  refine wpGen_mono ObsSem.ct_mono Γ ?_ (fun _ _ _ _ _ h => h) _ _ _ hcomp
  rintro _ _ tr ⟨_, rfl⟩
  rw [hidn, hidx_eq]
  simp only [List.append_assoc]

/-! ## Public-Pointer `.callInd` Dispatch (`wpGenRo`, `ObsSem.ct`, & `Func.IsCTRo`) -/

/-- Unified SLRO + indirect-call DOIT constant-time contract over `(ro, Γ, Ψ)`. -/
def Func.IsCTRo {Pub Sec : Type} {as rs : List Ty} (ro : RoState)
    (Γ : WpEnvG LeakTrace) (Ψ : CodeSpecEnvG LeakTrace) (f : Func as rs)
    (mkArgs : Pub → Sec → Tup Val as) (mkMem : Pub → Sec → Mem 64)
    (valid : Pub → Sec → Prop) (pubLeak : Pub → LeakTrace) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (tr₀ : LeakTrace), valid pub sec →
    f.wpGenRo ro ObsSem.ct Γ Ψ (mkArgs pub sec) (mkMem pub sec) tr₀
      (fun _ _ tr => tr = tr₀ ++ pubLeak pub)
      (fun _ _ _ _ _ => False)

/-- Per-pointer DOIT constant-time contract table for open-world indirect `.callInd` dispatch:
every code pointer `p` satisfies `S p` in `Ψ : CodeSpecEnvG LeakTrace`. -/
def CodeSpecEnvG.HasIndCt (Ψ : CodeSpecEnvG LeakTrace) (as bs : List Ty)
    (S : BitVec 64 → SpecG LeakTrace as bs) : Prop :=
  ∀ (p : BitVec 64) xs m tr Q X, S p xs m tr Q X → Ψ p as bs xs m tr Q X

/-- Step `wpGenRo ro ObsSem.ct` through an indirect `.callInd fn args k` using
`CodeSpecEnvG.HasIndCt`, appending `[.callInd fn.val]` and composing with `calDelta` and `k`. -/
theorem wpGenRo_ct_callInd {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {as bs rs : List Ty} {S : BitVec 64 → SpecG LeakTrace as bs}
    (hind : CodeSpecEnvG.HasIndCt Ψ as bs S)
    {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr₀ : LeakTrace}
    {calPost : Tup Val bs → Mem 64 → Prop} {calDelta : LeakTrace}
    (hs : S fn.val (vals args) m (tr₀ ++ [.callInd fn.val])
      (fun r m' tr' => calPost r m' ∧ tr' = (tr₀ ++ [.callInd fn.val]) ++ calDelta)
      (fun _ _ _ _ _ => False))
    (hk : ∀ r m', calPost r m' →
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k r) m' (tr₀ ++ ([.callInd fn.val] ++ calDelta))) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.callInd fn args k) m tr₀ := by
  dsimp only [wpGenRo, ObsSem.ct]
  refine ⟨_, fun _ _ _ _ _ => False, hind fn.val (vals args) m _ _ _ hs, ?_,
    fun _ _ _ _ _ h => False.elim h⟩
  rintro r m' tr' ⟨hpost, rfl⟩
  rw [List.append_assoc]
  exact hk r m' hpost

/-- Derive `Func.IsCTRo` for a function `f` executing a public-pointer `.callInd` dispatch,
mirroring `Func.IsCT_of_callTable`. -/
theorem Func.IsCTRo_of_callInd {Pub Sec : Type} {as rs as_cal bs_cal : List Ty}
    {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace} {f : Func as rs}
    {S : BitVec 64 → SpecG LeakTrace as_cal bs_cal}
    (hind : CodeSpecEnvG.HasIndCt Ψ as_cal bs_cal S)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop}
    (pubPtr : Pub → BitVec 64)
    (preLeak : Pub → LeakTrace)
    (fnPtr : Pub → Sec → Arg Val i64)
    (hfn : ∀ pub sec, valid pub sec → (fnPtr pub sec).val = pubPtr pub)
    (calArgs : Pub → Sec → Tup (Arg Val) as_cal)
    (calMem : Pub → Sec → Mem 64)
    (calPost : Pub → Sec → Tup Val bs_cal → Mem 64 → Prop)
    (calLeak : BitVec 64 → Pub → LeakTrace)
    (k : Pub → Sec → Tup Val bs_cal → Expr Val (ContG LeakTrace) rs)
    (contLeak : Pub → LeakTrace)
    (hreduce : ∀ pub sec tr₀ Q X, valid pub sec →
      wpGenRo ro ObsSem.ct Γ Ψ Q X
        (.callInd (fnPtr pub sec) (calArgs pub sec) (k pub sec))
        (calMem pub sec) (tr₀ ++ preLeak pub) →
      f.wpGenRo ro ObsSem.ct Γ Ψ (mkArgs pub sec) (mkMem pub sec) tr₀ Q X)
    (hcal : ∀ pub sec tr_c, valid pub sec →
      S (pubPtr pub) (vals (calArgs pub sec)) (calMem pub sec) tr_c
        (fun r m' tr' => calPost pub sec r m' ∧ tr' = tr_c ++ calLeak (pubPtr pub) pub)
        (fun _ _ _ _ _ => False))
    (hk : ∀ pub sec r m' tr_k, valid pub sec → calPost pub sec r m' →
      wpGenRo ro ObsSem.ct Γ Ψ
        (fun _ _ tr => tr = tr_k ++ contLeak pub)
        (fun _ _ _ _ _ => False)
        (k pub sec r) m' tr_k) :
    Func.IsCTRo ro Γ Ψ f mkArgs mkMem valid
      (fun pub => preLeak pub ++ [.callInd (pubPtr pub)] ++
        calLeak (pubPtr pub) pub ++ contLeak pub) := by
  intro pub sec tr₀ hv
  have hfn_eq : (fnPtr pub sec).val = pubPtr pub := hfn pub sec hv
  refine hreduce pub sec tr₀ _ _ hv ?_
  refine wpGenRo_ct_callInd hind
    (calPost := calPost pub sec) (calDelta := calLeak (pubPtr pub) pub)
    (by rw [hfn_eq]; exact hcal pub sec _ hv)
    (fun r m' hp => ?_)
  have hk' := hk pub sec r m'
    ((tr₀ ++ preLeak pub) ++ ([.callInd (fnPtr pub sec).val] ++ calLeak (pubPtr pub) pub)) hv hp
  rw [hfn_eq] at hk' ⊢
  simpa only [List.append_assoc] using hk'

/-! ## Static `tflatIsDoitSafe` Checker & `LegalBase.emitCountMod` Certification -/

mutual

/-- Computable syntactic check that every `.let_` opcode in `TFlat rs` satisfies `isDoitSafe`. -/
def tflatIsDoitSafe {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => OpCode.isDoitSafe op.code && tflatIsDoitSafe k
  | .roAddr _ k => tflatIsDoitSafe k
  | .fnAddr _ k => tflatIsDoitSafe k
  | .load _ _ k => tflatIsDoitSafe k
  | .store _ _ k => tflatIsDoitSafe k
  | .call _ _ _ k _ => tflatIsDoitSafe k
  | .callTable _ _ _ _ k => tflatIsDoitSafe k
  | .callInd _ _ _ k => tflatIsDoitSafe k
  | .stackalloc _ _ _ body k => tflatIsDoitSafe body && tflatIsDoitSafe k
  | .jnz _ t e => tflatIsDoitSafe t && tflatIsDoitSafe e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => tblocksIsDoitSafe bodies && tflatIsDoitSafe k

/-- Computable syntactic check that every block in `TBlocks rs sig` satisfies `isDoitSafe`. -/
def tblocksIsDoitSafe {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatIsDoitSafe b && tblocksIsDoitSafe bs

end

/-- Computable syntactic DOIT check on a closed `Func as rs`. -/
def funcIsDoitSafe {as rs : List Ty} (f : Func as rs) : Bool :=
  tflatIsDoitSafe (reifyFunc f)

/-- Computable syntactic DOIT check on a named `Fn`. -/
def fnIsDoitSafe (f : Fn) : Bool :=
  funcIsDoitSafe f.body

/-- `emitCountModMul` emits exclusively `isDoitSafe` integer opcodes (`umulw`, `sub`, `lshr`,
`add`, `mul`). -/
theorem emitCountModMul_isDoitSafe {rs : List Ty} (w n nv nl : Nat) (x : Arg K (.bits w))
    {k : Arg K (.bits w) → Expr K KL rs}
    (hk : ∀ r nv', tflatIsDoitSafe (toTFlat (k r) nv' nl) = true) :
    tflatIsDoitSafe (toTFlat (emitCountModMul w n x k) nv nl) = true := by
  dsimp only [emitCountModMul, op2, toTFlat, tflatIsDoitSafe, OpCode.isDoitSafe, Ty.hasFloat]
  simp only [Bool.not_false, Bool.true_and]
  exact hk _ _

/-- `LegalBase.emitCountMod` is 100% free of variable-latency `.urem`/`.udiv` across ALL bit-widths
`w` and shift moduli `n`. -/
theorem emitCountMod_isDoitSafe {rs : List Ty} (n w nv nl : Nat) (c : Arg K (.bits w))
    {k : Arg K (.bits w) → Expr K KL rs}
    (hk : ∀ r nv', tflatIsDoitSafe (toTFlat (k r) nv' nl) = true) :
    tflatIsDoitSafe (toTFlat (emitCountMod n w c k) nv nl) = true := by
  cases c with
  | imm _ => exact hk _ _
  | var _ =>
    dsimp only [emitCountMod]
    split
    · exact hk _ _
    · split
      · exact hk _ _
      · split
        · dsimp only [op2, toTFlat, tflatIsDoitSafe, OpCode.isDoitSafe, Ty.hasFloat]
          simp only [Bool.not_false, Bool.true_and]
          exact hk _ _
        · split
          · exact emitCountModMul_isDoitSafe w n nv nl _ hk
          · dsimp only [op1, toTFlat, tflatIsDoitSafe, OpCode.isDoitSafe]
            simp only [Bool.true_and]
            refine emitCountModMul_isDoitSafe 64 n (nv + 1) nl _ fun rem nv' => ?_
            dsimp only [op1, toTFlat, tflatIsDoitSafe, OpCode.isDoitSafe]
            simp only [Bool.true_and]
            exact hk _ _

end LeanQbe.T.SemExt
