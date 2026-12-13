/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.OpsLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Shared DOIT Constant-Time Proof Kit (`LeanQbe.T.Examples.Crypto.CtKit`)

Per-opcode `isDoitSafe_*` equations (`:= rfl`, avoiding 67-arm `OpCode.isDoitSafe` matcher
synthesis), bomb-free `t_ct_unfold`, loop trace combinators (`iterLeak`, `doWhileLeak`, `forLeak`),
structural `wpGen` / `ObsSem.ct` group rules, and `region` slice / 8-word load-store helpers.
-/

set_option autoImplicit false

public section
namespace LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open scoped LeanQbe.T.FC

/-! ## 1. Per-Opcode `OpCode.isDoitSafe` Equations (Zero 67-Arm Matcher Synthesis) -/

theorem isDoitSafe_copy (t : Ty) : OpCode.isDoitSafe (.copy t) = !t.hasFloat := rfl
theorem isDoitSafe_add (t : Ty) : OpCode.isDoitSafe (.add t) = !t.hasFloat := rfl
theorem isDoitSafe_sub (t : Ty) : OpCode.isDoitSafe (.sub t) = !t.hasFloat := rfl
theorem isDoitSafe_mul (t : Ty) : OpCode.isDoitSafe (.mul t) = !t.hasFloat := rfl
theorem isDoitSafe_umulw (n : Nat) : OpCode.isDoitSafe (.umulw n) = true := rfl
theorem isDoitSafe_addc (n : Nat) : OpCode.isDoitSafe (.addc n) = true := rfl
theorem isDoitSafe_subb (n : Nat) : OpCode.isDoitSafe (.subb n) = true := rfl
theorem isDoitSafe_and (t : Ty) : OpCode.isDoitSafe (.and t) = !t.hasFloat := rfl
theorem isDoitSafe_or (t : Ty) : OpCode.isDoitSafe (.or t) = !t.hasFloat := rfl
theorem isDoitSafe_xor (t : Ty) : OpCode.isDoitSafe (.xor t) = !t.hasFloat := rfl
theorem isDoitSafe_not (t : Ty) : OpCode.isDoitSafe (.not t) = !t.hasFloat := rfl
theorem isDoitSafe_shl (t : Ty) : OpCode.isDoitSafe (.shl t) = !t.hasFloat := rfl
theorem isDoitSafe_lshr (t : Ty) : OpCode.isDoitSafe (.lshr t) = !t.hasFloat := rfl
theorem isDoitSafe_rotl (t : Ty) : OpCode.isDoitSafe (.rotl t) = !t.hasFloat := rfl
theorem isDoitSafe_rotr (t : Ty) : OpCode.isDoitSafe (.rotr t) = !t.hasFloat := rfl
theorem isDoitSafe_bswap (t : Ty) : OpCode.isDoitSafe (.bswap t) = !t.hasFloat := rfl
theorem isDoitSafe_cmp (o : CmpOp) (t : Ty) {m : Ty} (h : m = t.mask) :
    OpCode.isDoitSafe (.cmp o t m h) = !t.hasFloat := rfl
theorem isDoitSafe_select (t : Ty) : OpCode.isDoitSafe (.select t) = !t.hasFloat := rfl
theorem isDoitSafe_zext (m n : Nat) : OpCode.isDoitSafe (.zext m n) = true := rfl
theorem isDoitSafe_trunc (m n : Nat) : OpCode.isDoitSafe (.trunc m n) = true := rfl
theorem le_8_64_iff : (8 : Nat) ≤ 64 ↔ True := by decide
theorem le_32_64_iff : (32 : Nat) ≤ 64 ↔ True := by decide
theorem not_bswap32_bad : (!32 % 8 == 0) = false := rfl
theorem not_bswap64_bad : (!64 % 8 == 0) = false := rfl

/-! ## 2. `ObsSem.ct` `wpGen` Step Equations & Bomb-Free `t_ct_unfold` -/

theorem wpGen_ct_ret {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {vs : Tup (Arg Val) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.ret vs) m tr = Q (vals vs) m tr := rfl
theorem wpGen_ct_let {Γ : WpEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr =
      op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧ wpGen ObsSem.ct Γ Q X (k vs) m tr) := rfl
theorem wpGen_ct_load {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {a : Arg Val i64}
    {k : Val t → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.load t a k) m tr = (∃ v, loadVal m t a.val = some v ∧
      wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) := rfl
theorem wpGen_ct_store {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr = (storeOk m t a.val ∧
      wpGen ObsSem.ct Γ Q X k (storeMem m t a.val v.val) (tr ++ [.store t a.val])) := rfl
theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {c : Arg Val .bool} {t e : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr =
      ((c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧
       (c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch c.val]))) := rfl
theorem wpGen_ct_jump {Γ : WpEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {J : ContG LeakTrace ts} {args : Tup (Arg Val) ts}
    {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jump J args) m tr = J (vals args) m tr := rfl
theorem wpGen_ct_call_has {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (P : PostG LeakTrace bs)
    (hp : Γ.call f as bs (vals args) m (tr ++ [.call f]) P (fun _ _ _ _ _ => False))
    (hk : ∀ r m' tr', P r m' tr' → wpGen ObsSem.ct Γ Q X (k r) m' tr') :
    wpGen ObsSem.ct Γ Q X (.call f args k) m tr :=
  ⟨P, fun _ _ _ _ _ => False, hp, hk, fun _ _ _ _ _ hf => False.elim hf⟩

macro "t_ct_unfold_with" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_ret,
    LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_let, LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_load,
    LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_store, LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_jnz,
    LeanQbe.T.Examples.Crypto.CtKit.wpGen_ct_jump, LeanQbe.T.Op.wp, LeanQbe.T.op1, LeanQbe.T.op2,
    LeanQbe.T.op3, LeanQbe.T.vals, LeanQbe.T.Arg.val, LeanQbe.T.Blocks.get_here,
    LeanQbe.T.Blocks.get_there, LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_copy,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_add, LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_sub,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_mul,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_umulw,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_addc,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_subb,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_and, LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_or,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_xor, LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_not,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_shl, LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_lshr,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_rotl,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_rotr,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_bswap,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_cmp,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_select,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_zext,
    LeanQbe.T.Examples.Crypto.CtKit.isDoitSafe_trunc, LeanQbe.T.Ty.hasFloat, LeanQbe.T.Ty.bswapOk,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, LeanQbe.T.OpCode.wp_copy,
    LeanQbe.T.OpCode.wp_add, LeanQbe.T.OpCode.wp_sub, LeanQbe.T.OpCode.wp_mul,
    LeanQbe.T.OpCode.wp_umulw, LeanQbe.T.OpCode.wp_addc, LeanQbe.T.OpCode.wp_subb,
    LeanQbe.T.OpCode.wp_and,
    LeanQbe.T.OpCode.wp_or, LeanQbe.T.OpCode.wp_xor, LeanQbe.T.OpCode.wp_not,
    LeanQbe.T.OpCode.wp_shl, LeanQbe.T.OpCode.wp_lshr, LeanQbe.T.OpCode.wp_rotl,
    LeanQbe.T.OpCode.wp_rotr,
    LeanQbe.T.OpCode.wp_bswap, LeanQbe.T.OpCode.wp_cmp, LeanQbe.T.OpCode.wp_select,
    LeanQbe.T.OpCode.wp_zext, LeanQbe.T.OpCode.wp_trunc,
    LeanQbe.T.Examples.Crypto.CtKit.le_8_64_iff, LeanQbe.T.Examples.Crypto.CtKit.le_32_64_iff,
    LeanQbe.T.Examples.Crypto.CtKit.not_bswap32_bad,
    LeanQbe.T.Examples.Crypto.CtKit.not_bswap64_bad, LeanQbe.T.lift1, LeanQbe.T.lift2,
    LeanQbe.T.lift3, LeanQbe.T.liftCmp, cast_eq, eq_self, true_and, and_true, $extra,*])

macro "t_ct_unfold" : tactic => `(tactic| t_ct_unfold_with [BitVec.ofNat_eq_ofNat])
macro "t_ct_unfold_raw" : tactic => `(tactic| t_ct_unfold_with [])

/-! ## 3. Loop Leakage Combinators & Structural `wpGen` Group Rules -/

@[expose] def iterLeak : Nat → Nat → (Nat → LeakTrace) → LeakTrace
  | _, 0, _ => [] | i, n + 1, f => f i ++ iterLeak (i + 1) n f
@[expose] def doWhileLeak (start count : Nat) (body : Nat → LeakTrace) : LeakTrace :=
  iterLeak start count fun i => body i ++ [.branch (decide (i + 1 < start + count))]
@[expose] def forLeak (n : Nat) (f : Nat → LeakTrace) : LeakTrace :=
  iterLeak 0 n (fun i => [.branch true] ++ f i) ++ [.branch false]

theorem iterLeak_append_one (i n : Nat) (f : Nat → LeakTrace) :
    iterLeak i n f ++ f (i + n) = iterLeak i (n + 1) f := by
  induction n generalizing i with
  | zero => simp [iterLeak]
  | succ k ih =>
    simpa [iterLeak, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 k] using ih (i + 1)
theorem doWhileLeak_step (tr0 : LeakTrace) (start k count : Nat) (body : Nat → LeakTrace)
    (hk : k + 1 < count) :
    (tr0 ++ iterLeak start k fun j => body j ++ [.branch (decide (j + 1 < start + count))]) ++
      body (start + k) ++ [.branch true] =
      tr0 ++ iterLeak start (k + 1) fun j =>
        body j ++ [.branch (decide (j + 1 < start + count))] := by
  have h := iterLeak_append_one start k
    (fun j => body j ++ [.branch (decide (j + 1 < start + count))])
  have ht : decide (start + k + 1 < start + count) = true := decide_eq_true (by omega)
  rw [List.append_assoc tr0, List.append_assoc tr0, ← h, ht]; simp [List.append_assoc]
theorem doWhileLeak_last (tr0 : LeakTrace) (start k count : Nat) (body : Nat → LeakTrace)
    (hk : k + 1 = count) :
    (tr0 ++ iterLeak start k fun j => body j ++ [.branch (decide (j + 1 < start + count))]) ++
      body (start + k) ++ [.branch false] = tr0 ++ doWhileLeak start count body := by
  subst hk; have h := iterLeak_append_one start k
    (fun j => body j ++ [.branch (decide (j + 1 < start + (k + 1)))])
  have hf : decide (start + k + 1 < start + (k + 1)) = false := decide_eq_false (by omega)
  dsimp only [doWhileLeak]; rw [← h, hf]; simp [List.append_assoc]
theorem forLeak_step (tr : LeakTrace) (i : Nat) (body : Nat → LeakTrace) :
    (tr ++ iterLeak 0 i fun j => [.branch true] ++ body j) ++ [.branch true] ++ body i =
      tr ++ iterLeak 0 (i + 1) fun j => [.branch true] ++ body j := by
  rw [List.append_assoc, List.append_assoc]; congr 1
  simpa only [Nat.zero_add] using iterLeak_append_one 0 i (fun j => [.branch true] ++ body j)

theorem wpGen_ct_join_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (P : Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) xs m' tr', P xs m' tr' →
      wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs) m' tr')
    (he : ∀ (J : ContG LeakTrace ts), (∀ xs m' tr', P xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun xs m' tr' hp => hcl' ts .here xs m' tr' (hb J xs m' tr' hp)
theorem wpGen_ct_loop_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hb : ∀ (J : ContG LeakTrace ts) n xs m' tr',
      (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr'' → J ys m'' tr'') →
      Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((bodies (J, ())).get .here xs) m' tr')
    (he : ∀ (J : ContG LeakTrace ts), (∀ n xs m' tr', Inv n xs m' tr' → J xs m' tr') →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group bodies entry) m tr := by
  rintro ⟨J, ⟨⟩⟩ hcl; have hcl' := (closedG_iff ObsSem.ct Γ Q X (bodies (J, ())) (J, ())).mp hcl
  exact he J fun n => Nat.strongRecOn n fun k ih xs m' tr' hinv => hcl' ts .here xs m' tr'
    (hb J k xs m' tr' (fun n' ys m'' tr'' hlt h => ih n' hlt ys m'' tr'' h) hinv)
theorem wpGen_ct_loop_break_group {Γ : WpEnvG LeakTrace} {rs brkTs lpTs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {outerBodies : Tup (ContG LeakTrace) [brkTs] → Blocks Val (ContG LeakTrace) rs [brkTs]}
    {innerBodies : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Blocks Val (ContG LeakTrace) rs [lpTs]}
    {innerEntry : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Expr Val (ContG LeakTrace) rs}
    (Pexit : Tup Val brkTs → Mem 64 → LeakTrace → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → LeakTrace → Prop)
    (hexit : ∀ B xs m' tr', Pexit xs m' tr' →
      wpGen ObsSem.ct Γ Q X ((outerBodies (B, ())).get .here xs) m' tr')
    (hloop : ∀ B L n xs m' tr', (∀ ys m'' tr'', Pexit ys m'' tr'' → B ys m'' tr'') →
      (∀ n' ys m'' tr'', n' < n → Inv n' ys m'' tr'' → L ys m'' tr'') →
      Inv n xs m' tr' → wpGen ObsSem.ct Γ Q X ((innerBodies (B, ()) (L, ())).get .here xs) m' tr')
    (hentry : ∀ B L, (∀ ys m'' tr'', Pexit ys m'' tr'' → B ys m'' tr'') →
      (∀ n ys m'' tr'', Inv n ys m'' tr'' → L ys m'' tr'') →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [brkTs]) outerBodies
      fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs)) m tr :=
  wpGen_ct_join_group Pexit hexit fun B hB =>
    wpGen_ct_loop_group Inv (fun L n xs m' tr' hL hinv => hloop B L n xs m' tr' hB hL hinv)
      fun L hL => hentry B L hB hL

/-! ## 4. Shared `BitVec 64` Counter & `region` Slice / 8-Word Load-Store Helpers -/

theorem bv64_add1_ult {i : Nat} (hi : i + 1 < 2 ^ 64) (c : BitVec 64) :
    CmpOp.ult.evalBits (BitVec.ofNat 64 i + 1#64) c = decide (i + 1 < c.toNat) := by
  simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]

theorem wpGen_ct_doWhile8_step {Γ : WpEnvG LeakTrace} {wt : Ty}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {Jloop : ContG LeakTrace [i64, wt, wt, wt, wt, wt, wt, wt, wt]}
    {Jdone : ContG LeakTrace [wt, wt, wt, wt, wt, wt, wt, wt]}
    {body : Nat → LeakTrace} {Inv : Mem 64 → Prop} {start count n : Nat}
    {idx : BitVec 64} {a b c d e f g h : Val wt} {m : Mem 64} {tr0 tr' : LeakTrace}
    (hn1 : 1 ≤ n) (hnc : n ≤ count) (hbnd : start + count < 2 ^ 64)
    (hidx : idx = BitVec.ofNat 64 (start + count - n)) (hm : Inv m)
    (htr : tr' = tr0 ++ iterLeak start (count - n) (fun j => body j ++
        [.branch (decide (j + 1 < start + count))]) ++ body (start + count - n))
    (ih : ∀ n' ys m' tr'', n' < n → 1 ≤ n' ∧ n' ≤ count ∧
      ys.1 = BitVec.ofNat 64 (start + count - n') ∧ Inv m' ∧ tr'' = tr0 ++ iterLeak start
        (count - n') (fun j => body j ++ [.branch (decide (j + 1 < start + count))]) →
      Jloop ys m' tr'')
    (hdone : ∀ ys m' tr'', Inv m' ∧ tr'' = tr0 ++ doWhileLeak start count body → Jdone ys m' tr'') :
    wpGen ObsSem.ct Γ Q X (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .let_ (op2 (.cmp .ult i64 .bool rfl) (.var nx) (.imm (BitVec.ofNat 64 (start + count))))
        fun (more, _) => .jnz (.var more) (.jump Jloop (.var nx, .var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ())) (.jump Jdone (.var a, .var b, .var c, .var d,
          .var e, .var f, .var g, .var h, ()))) m tr' := by
  let i := start + count - n; t_ct_unfold; subst hidx
  rw [bv64_add1_ult (i := i) (by omega) (BitVec.ofNat 64 (start + count)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbnd,
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · rw [hlt]; have hi1 : (count - n) + 1 < count := by have := of_decide_eq_true hlt; omega
    have hsub : count - (start + count - (i + 1)) = count - n + 1 := by omega
    refine ih (start + count - (i + 1)) _ _ _ (by omega) ⟨by omega, by omega,
      by rw [show start + count - (start + count - (i + 1)) = i + 1 by omega], hm, ?_⟩
    rw [hsub, htr]
    simpa [List.append_assoc, show start + (count - n) = i by omega] using
      doWhileLeak_step tr0 start (count - n) count body hi1
  · rw [hge]; have heq : (count - n) + 1 = count := by have := of_decide_eq_false hge; omega
    refine hdone _ _ _ ⟨hm, ?_⟩
    rw [htr]
    simpa [List.append_assoc, show start + (count - n) = i by omega] using
      doWhileLeak_last tr0 start (count - n) count body heq

theorem wpGen_ct_doWhile_u64 {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr0 : LeakTrace}
    {outerBodies : Tup (ContG LeakTrace) [[]] → Blocks Val (ContG LeakTrace) rs [[]]}
    {innerBodies : Tup (ContG LeakTrace) [[]] → Tup (ContG LeakTrace) [i64 :: ts] →
      Blocks Val (ContG LeakTrace) rs [i64 :: ts]}
    {innerEntry : Tup (ContG LeakTrace) [[]] → Tup (ContG LeakTrace) [i64 :: ts] →
      Expr Val (ContG LeakTrace) rs}
    (Inv : Mem 64 → Prop) (len : BitVec 64) (stAt : Nat → Tup Val ts) (body : Nat → LeakTrace)
    (h0 : len ≠ 0#64) (hm : Inv m)
    (hexit : ∀ B mEnd, Inv mEnd → wpGen ObsSem.ct Γ Q X ((outerBodies (B, ())).get .here ()) mEnd
      (tr0 ++ doWhileLeak 0 len.toNat body))
    (hentry : ∀ B L, L (0#64, stAt 0) m tr0 →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr0)
    (hstep : ∀ B L (i : Nat) mL (trL : LeakTrace), i < len.toNat → Inv mL →
      (∀ m' tr', Inv m' → tr' = trL ++ body i →
        let c := CmpOp.ult.evalBits (BitVec.ofNat 64 i + (1 : BitVec 64)) len
        (c = true → L (BitVec.ofNat 64 i + (1 : BitVec 64), stAt (i + 1)) m'
          (tr' ++ [.branch c])) ∧
        (c = false → B () m' (tr' ++ [.branch c]))) →
      wpGen ObsSem.ct Γ Q X ((innerBodies (B, ()) (L, ())).get .here (BitVec.ofNat 64 i, stAt i))
        mL trL) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [[]]) outerBodies
      fun oJs => .group (sig := [i64 :: ts]) (innerBodies oJs) (innerEntry oJs)) m tr0 := by
  have hpos : 0 < len.toNat := by
    have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
  refine wpGen_ct_loop_break_group
    (fun () mEnd trEnd => Inv mEnd ∧ trEnd = tr0 ++ doWhileLeak 0 len.toNat body)
    (fun n (iv, rest) mL trL => 1 ≤ n ∧ n ≤ len.toNat ∧
      iv = BitVec.ofNat 64 (len.toNat - n) ∧ rest = stAt (len.toNat - n) ∧
      Inv mL ∧ trL = tr0 ++ iterLeak 0 (len.toNat - n) fun j =>
        body j ++ [.branch (decide (j + 1 < len.toNat))])
    (fun B () mEnd trEnd ⟨hmE, htrE⟩ => htrE ▸ hexit B mEnd hmE)
    ?_ (fun B L _ hL => hentry B L (hL len.toNat (0#64, stAt 0) m tr0
      ⟨hpos, Nat.le_refl _, by simp, by simp, hm, by simp [iterLeak]⟩))
  rintro B L n ⟨iv, rest⟩ mL trL hB hL ⟨hn1, hnLe, rfl, rfl, hmL, htrL⟩
  let i := len.toNat - n
  have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) len.isLt
  refine hstep B L i mL trL (by omega) hmL fun m' tr' hm' htr' => ?_
  dsimp only; rw [show (1 : BitVec 64) = 1#64 from rfl, bv64_add1_ult hi1Lt64 len,
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · rw [hlt]; have hi1 : i + 1 < len.toNat := of_decide_eq_true hlt
    have hsub : len.toNat - (len.toNat - (i + 1)) = i + 1 := by omega
    refine hL (len.toNat - (i + 1)) _ _ _ (by omega)
      ⟨by omega, by omega, by rw [hsub], by rw [hsub], hm', ?_⟩
    rw [hsub, htr', htrL]
    simpa [List.append_assoc] using doWhileLeak_step tr0 0 i len.toNat body hi1
  · rw [hge]; have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
    refine hB () _ _ ⟨hm', ?_⟩
    rw [htr', htrL]; simpa [List.append_assoc] using doWhileLeak_last tr0 0 i len.toNat body heq

theorem region_slice (a : BitVec 64) {off slice len : Nat}
    (h1 : off + slice ≤ len) (h2 : len ≤ 2 ^ 64) :
    region a len = (region a off ⋆ region (a + BitVec.ofNat 64 off) slice ⋆
      region (a + BitVec.ofNat 64 (off + slice)) (len - off - slice)) := by
  have hs1 : region a (off + (len - off)) =
      region a off ⋆ region (a + BitVec.ofNat 64 off) (len - off) := region_split (by omega)
  have hs2 : region (a + BitVec.ofNat 64 off) (slice + (len - off - slice)) =
      region (a + BitVec.ofNat 64 off) slice ⋆
        region (a + BitVec.ofNat 64 (off + slice)) (len - off - slice) := by
    rw [region_split (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show off + (len - off) = len by omega] at hs1
  rw [show slice + (len - off - slice) = len - off by omega] at hs2; rw [hs1, hs2]; sep_perm

theorem load_region_bits {b : Nat} {base : BitVec 64} {len off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m) :
    ∃ v : BitVec (8 * b), loadVal m (.bits (8 * b)) (base + BitVec.ofNat 64 off) = some v := by
  rw [region_slice base hoff hlen] at hm
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := b) hf)
    (by fperm hm : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R)) m)
  rw [sep_ex_l] at hmC; obtain ⟨v, hv⟩ := hmC; exact ⟨v, loadVal_cell (t := .bits (8 * b)) hb hv⟩
theorem store_region_bits {b : Nat} {base : BitVec 64} {len off : Nat}
    (v : BitVec (8 * b)) {R : Mem 64 → Prop} {m : Mem 64} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m) :
    storeOk m (.bits (8 * b)) (base + BitVec.ofNat 64 off) ∧
      (region base len ⋆ R) (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) := by
  have hsp := region_slice base hoff hlen; have hmS := hm; rw [hsp] at hmS
  have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := b) hf)
    (by fperm hmS : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R)) m)
  rw [sep_ex_l] at hmC; obtain ⟨_, hv0⟩ := hmC
  obtain ⟨hok, hm1⟩ := store_cell (t := .bits (8 * b)) v hb hv0
  have hmR : (region (base + BitVec.ofNat 64 off) b ⋆
      (region base off ⋆ region (base + BitVec.ofNat 64 (off + b)) (len - off - b) ⋆ R))
      (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) :=
    sep_mono (fun _ hf => cell_to_region (b := b) hf) hm1
  have hmM : ((region base off ⋆ region (base + BitVec.ofNat 64 off) b ⋆
      region (base + BitVec.ofNat 64 (off + b)) (len - off - b)) ⋆ R)
      (storeMem m (.bits (8 * b)) (base + BitVec.ofNat 64 off) v) := by fperm hmR
  rw [← hsp] at hmM; exact ⟨hok, hmM⟩
theorem wpGen_ct_store_at {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {b : Nat} {base : BitVec 64}
    {len off : Nat} {v : Arg Val (.bits (8 * b))} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64) (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + b ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region base len ⋆ R) m)
    (hk : ∀ m', (region base len ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ [.store (.bits (8 * b)) a.val])) :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr := by
  obtain ⟨hok, hm'⟩ := store_region_bits v.val hb hoff hlen hm; exact ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

theorem load4_region_bits {b : Nat} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hlen : 4 * b ≤ 2 ^ 64) (a : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (4 * b) ⋆ R) m) :
    let t := Ty.bits (8 * b)
    ∃ v0 v1 v2 v3 : BitVec (8 * b),
      loadVal m t a = some v0 ∧ loadVal m t (a + BitVec.ofNat 64 (1 * b)) = some v1 ∧
      loadVal m t (a + BitVec.ofNat 64 (2 * b)) = some v2 ∧
      loadVal m t (a + BitVec.ofNat 64 (3 * b)) = some v3 := by
  have ld (k : Nat) (hk : k < 4) := load_region_bits hb (off := k * b)
    (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b hk) hlen hm
  have l0 := ld 0 (by decide)
  rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  obtain ⟨v0, h0⟩ := l0; obtain ⟨v1, h1⟩ := ld 1 (by decide)
  obtain ⟨v2, h2⟩ := ld 2 (by decide); obtain ⟨v3, h3⟩ := ld 3 (by decide)
  exact ⟨v0, v1, v2, v3, h0, h1, h2, h3⟩
theorem load8_region_bits {b : Nat} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hlen : 8 * b ≤ 2 ^ 64) (a : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (8 * b) ⋆ R) m) :
    let t := Ty.bits (8 * b)
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 : BitVec (8 * b),
      loadVal m t a = some v0 ∧ loadVal m t (a + BitVec.ofNat 64 (1 * b)) = some v1 ∧
      loadVal m t (a + BitVec.ofNat 64 (2 * b)) = some v2 ∧
      loadVal m t (a + BitVec.ofNat 64 (3 * b)) = some v3 ∧
      loadVal m t (a + BitVec.ofNat 64 (4 * b)) = some v4 ∧
      loadVal m t (a + BitVec.ofNat 64 (5 * b)) = some v5 ∧
      loadVal m t (a + BitVec.ofNat 64 (6 * b)) = some v6 ∧
      loadVal m t (a + BitVec.ofNat 64 (7 * b)) = some v7 := by
  have ld (k : Nat) (hk : k < 8) := load_region_bits hb (off := k * b)
    (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b hk) hlen hm
  have l0 := ld 0 (by decide)
  rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  obtain ⟨v0, h0⟩ := l0; obtain ⟨v1, h1⟩ := ld 1 (by decide)
  obtain ⟨v2, h2⟩ := ld 2 (by decide); obtain ⟨v3, h3⟩ := ld 3 (by decide)
  obtain ⟨v4, h4⟩ := ld 4 (by decide); obtain ⟨v5, h5⟩ := ld 5 (by decide)
  obtain ⟨v6, h6⟩ := ld 6 (by decide); obtain ⟨v7, h7⟩ := ld 7 (by decide)
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, h0, h1, h2, h3, h4, h5, h6, h7⟩
theorem store8_region_bits {b : Nat} (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64)
    (hlen : 8 * b ≤ 2 ^ 64) (a : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec (8 * b))
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * b) ⋆ R) m) :
    let t := Ty.bits (8 * b)
    let m1 := storeMem m t a v0; let m2 := storeMem m1 t (a + BitVec.ofNat 64 (1 * b)) v1
    let m3 := storeMem m2 t (a + BitVec.ofNat 64 (2 * b)) v2
    let m4 := storeMem m3 t (a + BitVec.ofNat 64 (3 * b)) v3
    let m5 := storeMem m4 t (a + BitVec.ofNat 64 (4 * b)) v4
    let m6 := storeMem m5 t (a + BitVec.ofNat 64 (5 * b)) v5
    let m7 := storeMem m6 t (a + BitVec.ofNat 64 (6 * b)) v6
    storeOk m t a ∧ storeOk m1 t (a + BitVec.ofNat 64 (1 * b)) ∧
    storeOk m2 t (a + BitVec.ofNat 64 (2 * b)) ∧ storeOk m3 t (a + BitVec.ofNat 64 (3 * b)) ∧
    storeOk m4 t (a + BitVec.ofNat 64 (4 * b)) ∧ storeOk m5 t (a + BitVec.ofNat 64 (5 * b)) ∧
    storeOk m6 t (a + BitVec.ofNat 64 (6 * b)) ∧ storeOk m7 t (a + BitVec.ofNat 64 (7 * b)) ∧
    (region a (8 * b) ⋆ R) (storeMem m7 t (a + BitVec.ofNat 64 (7 * b)) v7) := by
  have st (v : BitVec (8 * b)) (k : Nat) {m' : Mem 64} (hk : k < 8)
      (h : (region a (8 * b) ⋆ R) m') :=
    store_region_bits v hb (off := k * b)
      (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b hk) hlen h
  have s0 := st v0 0 (by decide) hm
  rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at s0
  have s1 := st v1 1 (by decide) s0.2; have s2 := st v2 2 (by decide) s1.2
  have s3 := st v3 3 (by decide) s2.2; have s4 := st v4 4 (by decide) s3.2
  have s5 := st v5 5 (by decide) s4.2; have s6 := st v6 6 (by decide) s5.2
  have s7 := st v7 7 (by decide) s6.2
  exact ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s7.2⟩

theorem wp_and_ct_conj_false {Γ_fn : Env} {Γ_ct : WpEnvG LeakTrace}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace} {Q : Post rs} {Q_ct : PostG LeakTrace rs}
    (hwp : f.wp Γ_fn args m Q (fun _ _ _ _ => False))
    (hct : f.wpGen ObsSem.ct Γ_ct args m tr₀ Q_ct (fun _ _ _ _ _ => False)) :
    f.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      args m ((), tr₀) (fun vs m' w => Q vs m' ∧ Q_ct vs m' w.2) (fun _ _ _ _ _ => False) :=
  Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) hf (fun _ _ _ h => h) (fun _ _ _ _ _ h => h.1)
    (Func.wp_and_ct_conj hf hwp hct)

/-! ## 5. Shared Bit-Swap, Arena Bound, & Prefix Read-Back Helpers -/

protected theorem pow40_lt_pow64 : 2 ^ 40 < 2 ^ 64 := by decide

protected theorem loadBytes_sep_append_At {m' : Mem 64} {p : BitVec 64}
    {outBs tailBs : List UInt8} {R : Mem 64 → Prop}
    (hlen : outBs.length + tailBs.length ≤ 2 ^ 64)
    (hm' : (Eq ((outBs ++ tailBs).At p) ⋆ R) m') :
    m'.loadBytes p outBs.length = some outBs := by
  rw [eq_append_At p outBs tailBs hlen] at hm'
  exact loadBytes_sep_At (by omega : outBs.length ≤ 2 ^ 64)
    (by fperm hm' : (Eq (outBs.At p) ⋆ (Eq (tailBs.At (p + BitVec.ofNat 64 outBs.length)) ⋆ R)) m')

protected theorem list_sum2_le {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at h ⊢

protected theorem list_sum3_le {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length + (xs[2]'(by omega)).length ≤
      (xs.map List.length).sum := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at h ⊢; omega

protected theorem bswapBits_go_getLsbD {w : Nat} (x : BitVec w) (n : Nat) :
    ∀ (j : Nat), j < 8 * n →
      (bswapBits.go x n).getLsbD j = x.getLsbD (8 * (n - 1 - j / 8) + j % 8) := by
  induction n with
  | zero => intro _ hj; exact absurd hj (by omega)
  | succ n ih =>
    intro j hj
    simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · simp only [h8, ↓reduceIte, ih (j - 8) (by omega)]
      congr 1; omega

end LeanQbe.T.Examples.Crypto.CtKit
end

@[expose] public section
namespace LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt

/-! ## 6. Shared `ModuleOkG`, Conjoined `wp_and_ct_of`, & `WpEnvG` Helpers -/

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
protected structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W)
    (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

/-- Construct `CtKit.ModuleOkG S Γ M` from `M.checkAcyclic = true` plus per-function
well-formedness and `Func.wpGen S Γ` soundness. -/
protected theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true) (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    CtKit.ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit

/-- Lift an existing `ModuleOk Γ₀ M` certificate to `CtKit.ModuleOkG S Γ M`. -/
protected theorem moduleOkG_of_moduleOk {W : Type} {S : ObsSem W} {Γ₀ : Env} {Γ : WpEnvG W}
    {M : Module} (hM : ModuleOk Γ₀ M)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    CtKit.ModuleOkG S Γ M where
  nodup := hM.nodup
  fnsOk pre fn post hsplit :=
    have hok := hM.fnsOk pre fn post hsplit
    ⟨hok.1, hok.2.1, hwp fn (hsplit ▸ List.mem_append_right _ (List.Mem.head _))⟩

protected theorem wp_and_ct_of {as rs : List Ty} {Γ : Env} {Γ_ct : WpEnvG LeakTrace}
    {f : Func as rs} (hwf : f.Wf) {args : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : Post rs} {L : LeakTrace}
    (hwp : f.wp Γ args m Q (fun _ _ _ _ => False))
    (hct : f.wpGen ObsSem.ct Γ_ct args m tr₀ (fun _ _ tr => tr = tr₀ ++ L)
      (fun _ _ _ _ _ => False)) :
    f.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct) args m ((), tr₀)
      (fun v m' wt => Q v m' ∧ wt.2 = tr₀ ++ L) (fun _ _ _ _ _ => False) :=
  wp_and_ct_conj_false hwf hwp hct

protected def ctEnvEntry (targetAs targetRs : List Ty)
    (spec : SpecG LeakTrace targetAs targetRs) (as rs : List Ty) : SpecG LeakTrace as rs :=
  if h : as = targetAs ∧ rs = targetRs then h.1 ▸ h.2 ▸ spec else fun _ _ _ _ _ => False

protected theorem ct_call_inv {Γ : WpEnvG LeakTrace} {rs as bs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (Inv : Mem 64 → Prop) (L : LeakTrace)
    (hp : Γ.call f as bs (vals args) m (tr ++ [.call f])
      (fun _ m' tr' => Inv m' ∧ tr' = (tr ++ [.call f]) ++ L) (fun _ _ _ _ _ => False))
    (hk : ∀ r m', Inv m' → wpGen ObsSem.ct Γ Q X (k r) m' ((tr ++ [.call f]) ++ L)) :
    wpGen ObsSem.ct Γ Q X (.call f args k) m tr :=
  wpGen_ct_call_has (fun _ m' tr' => Inv m' ∧ tr' = (tr ++ [.call f]) ++ L) hp
    fun r m' _ ⟨hm', htr'⟩ => htr' ▸ hk r m' hm'

end LeanQbe.T.Examples.Crypto.CtKit
end
