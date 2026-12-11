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
  division/remainder for any bit-width `w` or modulus `n`.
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
  | .fcmp _ _ _ _ | .fptoui _ _ | .fptosi _ _ | .uitofp _ _ | .sitofp _ _ | .fcvt _ _ => false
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

/-! ## Static `tflatIsDoitSafe` Checker & `LegalBase.emitCountMod` Certification -/

mutual

/-- Computable syntactic check that every `.let_` opcode in `TFlat rs` satisfies `isDoitSafe`. -/
def tflatIsDoitSafe {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => OpCode.isDoitSafe op.code && tflatIsDoitSafe k
  | .roAddr _ k => tflatIsDoitSafe k
  | .load _ _ k => tflatIsDoitSafe k
  | .store _ _ k => tflatIsDoitSafe k
  | .call _ _ _ k _ => tflatIsDoitSafe k
  | .callTable _ _ _ _ _ => false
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
