module

public import LeanQbe.T.IL

/-!
# DOIT/DIT Hardware Timing Profiles and Leakage Events (`CT/Profile`)

Defines target-parametric constant-time leakage events for `LeanQbe.T` (arXiv:2504.15550):
* `DoitProfile`: `.portable` (`Intel DOITM ∩ Arm FEAT_DIT`), `.x64Doit`, and `.arm64Dit`.
* `VarOpKind`, `LeakEvent`, and `LeakTrace`: chronological leakage trace including memory/prefetch
  addresses, branches, balanced `.call`/`.retFn` call brackets, `.exitFn`, explicit
  `OpCode.declassify` public values (`.publicVal`), and operand-leaking non-DOIT ops (`.varOp`).
* `OpCode.leakEvents` and `OpCode.isZeroLeak` (`OpCode.isZeroLeak_iff`), plus `ofBits_toBits`
  value reconstruction from `LeakEvent.publicVal`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.CT

/-- Target DOIT/DIT hardware timing guarantee profile:
* `.portable` (default): strict intersection `Intel DOITM ∩ Arm FEAT_DIT`.
* `.x64Doit`: Intel `IA32_UARCH_MISC_CTL[DOITM]` / AMD equivalent.
* `.arm64Dit`: Armv8.4-A `PSTATE.DIT = 1` (`FEAT_DIT`). -/
inductive DoitProfile where
  | portable
  | x64Doit
  | arm64Dit
  deriving DecidableEq, Repr, Inhabited

/-- Variable-latency / non-DOIT operation tags recorded in `LeakTrace`. -/
inductive VarOpKind where
  | udiv (n : Nat) | sdiv (n : Nat) | urem (n : Nat) | srem (n : Nat)
  | udiv0 (n : Nat) | sdiv0 (n : Nat) | urem0 (n : Nat) | srem0 (n : Nat)
  | clz (n : Nat) | cls (n : Nat) | ctz (n : Nat) | popcnt (n : Nat)
  | fadd (t : Ty) | fsub (t : Ty) | fmul (t : Ty) | fdiv (t : Ty)
  | ffma (t : Ty) | fsqrt (t : Ty) | fcmp (o : FCmpOp) (t : Ty)
  | fptoui (f : Fmt) (n : Nat) | fptosi (f : Fmt) (n : Nat)
  | uitofp (n : Nat) (f : Fmt) | sitofp (n : Nat) (f : Fmt) | fcvt (f g : Fmt) | vfcvt (s d : Ty)
  deriving DecidableEq, Repr, Inhabited

@[inline] instance instDecidableEqSizedBitVec : DecidableEq ((n : Nat) × BitVec n)
  | ⟨n₁, x₁⟩, ⟨n₂, x₂⟩ =>
    if hn : n₁ = n₂ then
      by
        subst hn
        exact if hx : x₁ = x₂ then isTrue (hx ▸ rfl)
          else isFalse fun h => hx (eq_of_heq (Sigma.mk.inj h).2)
    else
      isFalse fun h => hn (Sigma.mk.inj h).1

instance instReprSizedBitVec : Repr ((n : Nat) × BitVec n) where
  reprPrec
    | ⟨n, x⟩, p => Repr.addAppParen ("⟨" ++ repr n ++ ", " ++ repr x ++ "⟩") p

/-- Architectural and microarchitectural leakage events under CT-by-default omnisemantics.
Values in `.publicVal` are bit-packed via `toBits t v : BitVec t.size` (lossless via
`ofBits_toBits`) so `LeakEvent` has kernel `DecidableEq` across all `Ty`. -/
inductive LeakEvent where
  | load      (t : Ty) (addr : BitVec 64)
  | store     (t : Ty) (addr : BitVec 64)
  | prefetch  (addr : BitVec 64)
  | branch    (taken : Bool)
  | call      (callee : Sym)
  | callTable (tbl : Sym) (idx : BitVec 32)
  | callInd   (target : BitVec 64)
  | retFn
  | exitFn    (callee : Sym)
  | publicVal (t : Ty) (bits : BitVec t.size)
  | varOp     (k : VarOpKind) (args : List ((n : Nat) × BitVec n))
  deriving DecidableEq, Repr

/-- Chronological leakage trace accumulated along an execution. -/
abbrev LeakTrace := List LeakEvent

/-- Decode a typed value `Val t` from a matching `LeakEvent.publicVal t bits` event. -/
def LeakEvent.decodePublicVal? (t : Ty) : LeakEvent → Option (Val t)
  | .publicVal t' bits =>
    if h : t' = t then some (ofBits t (bits.cast (congrArg Ty.size h))) else none
  | _ => none

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT

/-- Leakage events emitted by `code` on concrete `args` under `prof`.
DOIT/DIT-safe opcodes emit `[]`; non-DOIT variable-latency opcodes emit `.varOp` with their
operand bit-patterns; `OpCode.declassify t` emits `.publicVal t (toBits t a)`. -/
def OpCode.leakEvents (prof : DoitProfile) :
    {sig rs : List Ty} → OpCode sig rs → Tup Val sig → LeakTrace
  | _, _, .declassify t, (a, ()) => [.publicVal t (toBits t a)]
  | _, _, .prefetch _, (a, ()) => [.prefetch a]
  | _, _, .udiv n, (a, b, ()) => [.varOp (.udiv n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .sdiv n, (a, b, ()) => [.varOp (.sdiv n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .urem n, (a, b, ()) => [.varOp (.urem n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .srem n, (a, b, ()) => [.varOp (.srem n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .udiv0 n, (a, b, ()) => [.varOp (.udiv0 n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .sdiv0 n, (a, b, ()) => [.varOp (.sdiv0 n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .urem0 n, (a, b, ()) => [.varOp (.urem0 n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .srem0 n, (a, b, ()) => [.varOp (.srem0 n) [⟨n, a⟩, ⟨n, b⟩]]
  | _, _, .clz n, (a, ()) =>
      if prof == .arm64Dit then [] else [.varOp (.clz n) [⟨n, a⟩]]
  | _, _, .cls n, (a, ()) =>
      if prof == .arm64Dit then [] else [.varOp (.cls n) [⟨n, a⟩]]
  | _, _, .ctz n, (a, ()) =>
      if prof == .arm64Dit then [] else [.varOp (.ctz n) [⟨n, a⟩]]
  | _, _, .popcnt n, (a, ()) => [.varOp (.popcnt n) [⟨n, a⟩]]
  | _, _, .fadd t, (a, b, ()) => [.varOp (.fadd t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩]]
  | _, _, .fsub t, (a, b, ()) => [.varOp (.fsub t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩]]
  | _, _, .fmul t, (a, b, ()) => [.varOp (.fmul t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩]]
  | _, _, .fdiv t, (a, b, ()) => [.varOp (.fdiv t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩]]
  | _, _, .ffma t, (a, b, c, ()) =>
      [.varOp (.ffma t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩, ⟨t.size, toBits t c⟩]]
  | _, _, .fsqrt t, (a, ()) => [.varOp (.fsqrt t) [⟨t.size, toBits t a⟩]]
  | _, _, .fcmp o t _ _, (a, b, ()) =>
      [.varOp (.fcmp o t) [⟨t.size, toBits t a⟩, ⟨t.size, toBits t b⟩]]
  | _, _, .fptoui f n, (a, ()) => [.varOp (.fptoui f n) [⟨f.width, a⟩]]
  | _, _, .fptosi f n, (a, ()) => [.varOp (.fptosi f n) [⟨f.width, a⟩]]
  | _, _, .uitofp n f, (a, ()) => [.varOp (.uitofp n f) [⟨n, a⟩]]
  | _, _, .sitofp n f, (a, ()) => [.varOp (.sitofp n f) [⟨n, a⟩]]
  | _, _, .fcvt f g, (a, ()) => [.varOp (.fcvt f g) [⟨f.width, a⟩]]
  | _, _, .vfcvt s d, (a, ()) => [.varOp (.vfcvt s d) [⟨s.size, toBits s a⟩]]
  | _, _, _, _ => []

/-- Static zero-leakage predicate: `true` iff `code.leakEvents prof args = []` for all `args`. -/
def OpCode.isZeroLeak (prof : DoitProfile) {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  match code with
  | .declassify _ | .prefetch _
  | .udiv _ | .sdiv _ | .urem _ | .srem _
  | .udiv0 _ | .sdiv0 _ | .urem0 _ | .srem0 _
  | .popcnt _
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _
  | .fcmp _ _ _ _ | .fptoui _ _ | .fptosi _ _ | .uitofp _ _ | .sitofp _ _
  | .fcvt _ _ | .vfcvt _ _ => false
  | .clz _ | .cls _ | .ctz _ => prof == .arm64Dit
  | _ => true

end LeanQbe.T
end

public section

namespace LeanQbe.T.CT

/-- Self-contained `ofBits`/`toBits` round-trip (kept `*Lemmas*`-free so executable mid-end passes
importing `CT.Profile` preserve the `M1` `metaTransTrace` firewall). -/
theorem ofBits_toBits : ∀ (t : Ty) (v : Val t), ofBits t (toBits t v) = v
  | .bool, b => by cases b <;> rfl
  | .bits _, _ => rfl
  | .float _, _ => rfl
  | .pair a b, (x, y) => by
    simp only [toBits, ofBits]
    have h1 : ((toBits b y ++ toBits a x).cast (Nat.add_comm b.size a.size)).extractLsb' 0 a.size =
        toBits a x := by
      ext i hi
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        Nat.zero_add, hi, ↓reduceIte]
      exact BitVec.getLsbD_eq_getElem hi
    have h2 :
        ((toBits b y ++ toBits a x).cast (Nat.add_comm b.size a.size)).extractLsb' a.size b.size =
          toBits b y := by
      ext i hi
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      have hge : ¬ a.size + i < a.size := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      exact BitVec.getLsbD_eq_getElem hi
    rw [h1, h2, ofBits_toBits a x, ofBits_toBits b y]

theorem toBits_inj {t : Ty} {x y : Val t} (h : toBits t x = toBits t y) : x = y := by
  have h' := congrArg (ofBits t) h
  simpa [ofBits_toBits] using h'

@[simp] theorem LeakEvent.decodePublicVal?_publicVal (t : Ty) (v : Val t) :
    LeakEvent.decodePublicVal? t (.publicVal t (toBits t v)) = some v := by
  simp [LeakEvent.decodePublicVal?, ofBits_toBits]

theorem LeakEvent.publicVal_toBits_inj {t : Ty} {x y : Val t} :
    LeakEvent.publicVal t (toBits t x) = LeakEvent.publicVal t (toBits t y) ↔ x = y := by
  constructor
  · intro h
    have hd := congrArg (LeakEvent.decodePublicVal? t) h
    simpa [LeakEvent.decodePublicVal?_publicVal] using hd
  · intro h
    subst h
    rfl

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT

private def zeroVal (t : Ty) : Val t :=
  (Val.inhabited t).default

theorem OpCode.leakEvents_eq_nil_of_isZeroLeak {prof : DoitProfile} {sig rs : List Ty}
    {code : OpCode sig rs} (hz : code.isZeroLeak prof = true) (args : Tup Val sig) :
    code.leakEvents prof args = [] := by
  cases code with
  | declassify _ | prefetch _
  | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
  | popcnt _
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _
  | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    cases hz
  | clz _ | cls _ | ctz _ =>
    rcases args with ⟨_, ⟨⟩⟩
    dsimp only [OpCode.isZeroLeak, OpCode.leakEvents] at hz ⊢
    rw [hz]
    rfl
  | _ => rfl

/-- Exact soundness and completeness of `OpCode.isZeroLeak` wrt `OpCode.leakEvents`. -/
theorem OpCode.isZeroLeak_iff (prof : DoitProfile) {sig rs : List Ty} (code : OpCode sig rs) :
    code.isZeroLeak prof = true ↔ ∀ args : Tup Val sig, code.leakEvents prof args = [] := by
  refine ⟨fun hz => OpCode.leakEvents_eq_nil_of_isZeroLeak hz, fun hall => ?_⟩
  cases code with
  | declassify t | fsqrt t | vfcvt t _ =>
    nomatch hall (zeroVal t, ())
  | prefetch _ =>
    nomatch hall (0#64, ())
  | popcnt n | uitofp n _ | sitofp n _ =>
    nomatch hall (0#n, ())
  | fptoui f _ | fptosi f _ | fcvt f _ =>
    nomatch hall (0#(f.width), ())
  | udiv n | sdiv n | urem n | srem n | udiv0 n | sdiv0 n | urem0 n | srem0 n =>
    nomatch hall (0#n, 0#n, ())
  | fadd t | fsub t | fmul t | fdiv t | fcmp _ t _ _ =>
    nomatch hall (zeroVal t, zeroVal t, ())
  | ffma t =>
    nomatch hall (zeroVal t, zeroVal t, zeroVal t, ())
  | clz n | cls n | ctz n =>
    have h0 := hall (0#n, ())
    cases prof <;> first | rfl | nomatch h0
  | _ => rfl

/-- Portable zero-leakage opcodes are zero-leakage under every hardware `DoitProfile`. -/
theorem OpCode.isZeroLeak_of_portable (prof : DoitProfile) {sig rs : List Ty}
    {code : OpCode sig rs} (hp : code.isZeroLeak .portable = true) :
    code.isZeroLeak prof = true := by
  cases code with
  | clz _ | cls _ | ctz _ => cases hp
  | _ => exact hp

/-- `OpCode.leakEvents` never emits `.call` or `.retFn` framing brackets. -/
theorem OpCode.leakEvents_no_call_ret (prof : DoitProfile) {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup Val sig) :
    ∀ e ∈ code.leakEvents prof args, (∀ f, e ≠ .call f) ∧ e ≠ .retFn := by
  intro e he
  cases code with
  | declassify _ | prefetch _ | popcnt _ | fsqrt _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    rcases args with ⟨_, ⟨⟩⟩
    cases List.mem_singleton.mp he
    exact ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
  | clz _ | cls _ | ctz _ =>
    rcases args with ⟨_, ⟨⟩⟩
    cases prof <;> dsimp only [OpCode.leakEvents] at he
    · cases List.mem_singleton.mp he
      exact ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
    · cases List.mem_singleton.mp he
      exact ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
    · nomatch he
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
  | fadd _ | fsub _ | fmul _ | fdiv _ | fcmp _ _ _ _ =>
    rcases args with ⟨_, _, ⟨⟩⟩
    cases List.mem_singleton.mp he
    exact ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
  | ffma _ =>
    rcases args with ⟨_, _, _, ⟨⟩⟩
    cases List.mem_singleton.mp he
    exact ⟨(fun _ h => nomatch h), fun h => nomatch h⟩
  | _ =>
    nomatch he

/-- `OpCode.leakEvents` never emits `.callInd` framing events. -/
theorem OpCode.leakEvents_no_callInd (prof : DoitProfile) {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup Val sig) :
    ∀ e ∈ code.leakEvents prof args, ∀ p, e ≠ .callInd p := by
  intro e he p
  cases code with
  | declassify _ | prefetch _ | popcnt _ | fsqrt _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    rcases args with ⟨_, ⟨⟩⟩
    cases List.mem_singleton.mp he; exact fun h => nomatch h
  | clz _ | cls _ | ctz _ =>
    rcases args with ⟨_, ⟨⟩⟩
    cases prof <;> dsimp only [OpCode.leakEvents] at he
    · cases List.mem_singleton.mp he; exact fun h => nomatch h
    · cases List.mem_singleton.mp he; exact fun h => nomatch h
    · nomatch he
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
  | fadd _ | fsub _ | fmul _ | fdiv _ | fcmp _ _ _ _ =>
    rcases args with ⟨_, _, ⟨⟩⟩
    cases List.mem_singleton.mp he; exact fun h => nomatch h
  | ffma _ =>
    rcases args with ⟨_, _, _, ⟨⟩⟩
    cases List.mem_singleton.mp he; exact fun h => nomatch h
  | _ => nomatch he

/-- All 7 core SIMD vector opcodes (`pcmpMask`, `vmovemask`, `splat`, `insertLane`, `extractLane`,
`perm128`, `permd`) are portable DOIT/DIT zero-leakage (`isZeroLeak prof = true`). -/
theorem OpCode.simdCore_isZeroLeak (prof : DoitProfile) (o : CmpOp) (t s v e idxTy : Ty)
    (i : Nat) (imm : BitVec 8) :
    (OpCode.pcmpMask o t).isZeroLeak prof = true ∧
    (OpCode.vmovemask t).isZeroLeak prof = true ∧
    (OpCode.splat s v).isZeroLeak prof = true ∧
    (OpCode.insertLane v e i).isZeroLeak prof = true ∧
    (OpCode.extractLane v e i).isZeroLeak prof = true ∧
    (OpCode.perm128 t imm).isZeroLeak prof = true ∧
    (OpCode.permd idxTy t).isZeroLeak prof = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T
end
