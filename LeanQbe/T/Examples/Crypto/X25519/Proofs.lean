module

public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.X25519.Proofs2
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas

/-!
# RFC 7748 X25519 Full Functional + DOIT Constant-Time Proofs (`Proofs`)

Re-exports all RFC 7748 functional correctness theorems and `x25519Mod_ok` from `Proofs1` and
`Proofs2`, and proves full DOIT constant-time noninterference (`<= std3`, `0` `sorry`):
- `x25519Mod_doitSafe`: static syntactic verification that all 11 functions in `x25519Mod` execute
  zero variable-latency division/modulo or floating-point instructions.
- `x25519CtEnv` and `x25519Mod_ct_ok`: proved `ObsSem.ct` leakage contracts for every helper in
  `x25519Mod` (`fe_reduce5`, `fe_sqr`, `fe_sqr_n`, `fe_mul_pt`, `fe_mul_a24`, `fe_add_pt`,
  `fe_sub_pt`, `fe_cswap2`, `fe_inv`).
- `x25519Scalarmult_isCT`: unary SmoothCT contract (`Func.IsCT`) proving `x25519_scalarmult`
  deterministically emits `x25519PubLeak pub`, which depends **only** on the public buffer pointers
  `(out, pscalar, pu)` and is 100% independent of the secret 32-byte scalar and `u`-coordinate!
- `x25519Scalarmult_ct_noninterference`: 2-run constant-time trace equality
  (`Func.ct_noninterference`).
- `x25519Scalarmult_wp_and_ct`: unified product `(ObsSem.plain.prod ObsSem.ct)` theorem proving
  both RFC 7748 functional correctness and constant-time trace determinism simultaneously.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.Examples.Bignum

/-! ## 1. Public Leakage Trace Model & `x25519CtEnv` -/

@[expose] public section

/-- Leakage trace of `load4K(p)`: 4 sequential 64-bit loads at fixed offsets `0, 8, 16, 24`. -/
def load4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8), .load i64 (p + 16), .load i64 (p + 24)]

/-- Leakage trace of `store4K(p, ...)`: 4 sequential 64-bit stores at offsets `0, 8, 16, 24`. -/
def store4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8), .store i64 (p + 16), .store i64 (p + 24)]

def feSqrBodyLeak : LeakTrace := [.call "fe_reduce5"]
def feSqrCallLeak : LeakTrace := .call "fe_sqr" :: feSqrBodyLeak

def feSqrNBodyLeak : Nat → LeakTrace
  | 0 => []
  | 1 => feSqrCallLeak ++ [.branch false]
  | k + 2 => feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak (k + 1)

def feSqrNCallLeak (n : Nat) : LeakTrace :=
  .call "fe_sqr_n" :: feSqrNBodyLeak n

def feMulPtBodyLeak (pa : BitVec 64) : LeakTrace :=
  load4Leak pa ++ [.call "fe_reduce5"]

def feBinCallLeak (callee : Sym) (tmp : BitVec 64) (bodyLeak : BitVec 64 → LeakTrace) : LeakTrace :=
  store4Leak tmp ++ [.call callee] ++ bodyLeak tmp

def callFeMulLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_mul_pt" tmp feMulPtBodyLeak

def callFeAddLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_add_pt" tmp load4Leak

def callFeSubLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_sub_pt" tmp load4Leak

def callCswap4Leak : LeakTrace :=
  [.call "fe_cswap2", .call "fe_cswap2"]

def feMulA24BodyLeak : LeakTrace := [.call "fe_reduce5"]
def feMulA24CallLeak : LeakTrace := .call "fe_mul_a24" :: feMulA24BodyLeak

/-- Public leakage trace of `fe_inv(tmp, z0..z3)` (fixed 254-squaring + 11-mul schedule). -/
def feInvBodyLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ feSqrNCallLeak 2 ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++
  feSqrCallLeak ++ callFeMulLeak tmp ++ feSqrNCallLeak 5 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 20 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 100 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 5 ++ callFeMulLeak tmp

def feInvCallLeak (tmp : BitVec 64) : LeakTrace :=
  .call "fe_inv" :: feInvBodyLeak tmp

/-- Public leakage trace of one `ladderArithK(tmp, ...)` step. -/
def ladderArithLeak (tmp : BitVec 64) : LeakTrace :=
  callFeAddLeak tmp ++ feSqrCallLeak ++ callFeSubLeak tmp ++ feSqrCallLeak ++
  callFeSubLeak tmp ++ callFeAddLeak tmp ++ callFeSubLeak tmp ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++
  callFeAddLeak tmp ++ feSqrCallLeak ++ callFeSubLeak tmp ++ feSqrCallLeak ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++
  feMulA24CallLeak ++ callFeAddLeak tmp ++ callFeMulLeak tmp

/-- Public leakage trace of `n` remaining iterations of the Montgomery ladder (`n = 255`..`1`). -/
def ladderLoopLeak (out : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 => callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch false]
  | k + 2 =>
    callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch true] ++
      ladderLoopLeak out (k + 1)

/-- Public inputs `(out, pscalar, pu)` for `x25519_scalarmult`. -/
structure X25519Pub where
  out : BitVec 64
  pscalar : BitVec 64
  pu : BitVec 64

/-- Secret witness state for `x25519_scalarmult`: arbitrary secret scalar limbs `ss`, input `us`,
initial `out0`, frame predicate `R`, and heap `m`. -/
structure X25519Sec where
  ss : List (BitVec 64)
  us : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Complete public leakage trace of `x25519_scalarmult(out, pscalar, pu)` — depends ONLY on
the public buffer addresses `(pub.out, pub.pscalar, pub.pu)`! -/
def x25519PubLeak (pub : X25519Pub) : LeakTrace :=
  load4Leak pub.pscalar ++ load4Leak pub.pu ++
  ladderLoopLeak pub.out 255 ++
  callCswap4Leak ++ callCswap4Leak ++
  feInvCallLeak pub.out ++ callFeMulLeak pub.out ++ store4Leak pub.out

def fePure4CtSpec (leak : LeakTrace) : SpecG LeakTrace [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def fePure5CtSpec (leak : LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def feSqrNCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (_, _, _, _, n, ()) m tr Q _ =>
    1 ≤ n.toNat ∧ ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ feSqrNBodyLeak n.toNat)

def feReadPtCtSpec (leak : BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (pa, _, _, _, _, ()) m tr Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak pa)

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (tmp, _, _, _, _, ()) m tr Q _ =>
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m' (tr ++ feInvBodyLeak tmp)

/-- DOIT constant-time procedure environment `WpEnvG LeakTrace` for `x25519Mod`. -/
def x25519CtEnv : WpEnvG LeakTrace where
  call
    | "fe_reduce5", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => fePure5CtSpec []
    | "fe_sqr", [.bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => fePure4CtSpec feSqrBodyLeak
    | "fe_sqr_n", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => feSqrNCtSpec
    | "fe_mul_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => feReadPtCtSpec feMulPtBodyLeak
    | "fe_mul_a24", [.bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => fePure4CtSpec feMulA24BodyLeak
    | "fe_add_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => feReadPtCtSpec load4Leak
    | "fe_sub_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => feReadPtCtSpec load4Leak
    | "fe_cswap2", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => fePure5CtSpec []
    | "fe_inv", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] => feInvCtSpec
    | _, _, _ => fun _ _ _ _ _ => False

end

/-! ## 2. Static `fnIsDoitSafe` Audit & `ObsSem.ct` Stepping Lemmas -/

public section

/-- Static syntactic audit: all 11 functions in `x25519Mod` contain zero variable-latency
divisions/modulos or floating-point operations. -/
theorem x25519Mod_doitSafe : x25519Mod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

theorem x25519Scalarmult_doitSafe : funcIsDoitSafe x25519Scalarmult = true := by
  t_kernel_rfl

theorem feSqrNBodyLeak_one : feSqrNBodyLeak 1 = feSqrCallLeak ++ [.branch false] := rfl

theorem feSqrNBodyLeak_add2 (k : Nat) :
    feSqrNBodyLeak (k + 2) = feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak (k + 1) := rfl

theorem ladderLoopLeak_one (out : BitVec 64) :
    ladderLoopLeak out 1 =
      callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch false] := rfl

theorem ladderLoopLeak_add2 (out : BitVec 64) (k : Nat) :
    ladderLoopLeak out (k + 2) =
      callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch true] ++
        ladderLoopLeak out (k + 1) := rfl

attribute [local irreducible] feSqrNBodyLeak ladderLoopLeak

private theorem ct_onLet {sig rs : List Ty} (c : OpCode sig rs) (xs : Tup Val sig)
    (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onLet c xs tr k = (OpCode.isDoitSafe c = true ∧ k tr) := rfl
private theorem ct_onLoad (t : Ty) (a : BitVec 64) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onLoad t a tr k = k (tr ++ [.load t a]) := rfl
private theorem ct_onStore {t : Ty} (a : BitVec 64) (v : Val t) (tr : LeakTrace)
    (k : LeakTrace → Prop) :
    ObsSem.ct.onStore a v tr k = k (tr ++ [.store t a]) := rfl
private theorem ct_onCall (f : Sym) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onCall f tr k = k (tr ++ [.call f]) := rfl
private theorem ct_onJnz (b : Bool) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onJnz b tr k = k (tr ++ [.branch b]) := rfl
private theorem ct_onJump (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onJump tr k = k tr := rfl

private theorem wpGen_loop_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) n xs m w,
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts),
      (∀ n xs m w, Inv n xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w := by
  simp only [wpGen]
  intro Js hc
  rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs m w, wpGen S Γ Q X (b xs) m w → J xs m w := by
      rw [hcons] at hc; exact hc.1
    apply hentry J
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs m' w' hinv
      refine hc' xs m' w' ?_
      have hb := hbody J n xs m' w' (fun n' ys m'' w'' h => ih n' h ys m'' w'') hinv
      simpa [hcons] using hb

private theorem wpGen_join_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (P : Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) xs m w, P xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts), (∀ xs m w, P xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w :=
  wpGen_loop_group (fun _ => P) (fun J _ xs m w _ h => hbody J xs m w h)
    fun J hJ => hentry J (hJ 0)

private theorem wpGen_loop_break_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W}
    {rs brkTs lpTs : List Ty} {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {outerBodies : Tup (ContG W) [brkTs] → Blocks Val (ContG W) rs [brkTs]}
    {innerBodies : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Blocks Val (ContG W) rs [lpTs]}
    {innerEntry : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Expr Val (ContG W) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → W → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → W → Prop)
    (hafter : ∀ (B : ContG W brkTs) xs m w, BrkPost xs m w →
      wpGen S Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m w)
    (hbody : ∀ (B : ContG W brkTs) (L : ContG W lpTs) n xs m w,
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → L ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m w)
    (hentry : ∀ (B : ContG W brkTs) (L : ContG W lpTs),
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n xs m' w', Inv n xs m' w' → L xs m' w') →
      wpGen S Γ Q X (innerEntry (B, ()) (L, ())) m w) :
    wpGen S Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m w :=
  wpGen_join_group BrkPost hafter fun B hB =>
    wpGen_loop_group Inv (fun L n xs m w hL hinv => hbody B L n xs m w hB hL hinv)
      fun L hL => hentry B L hB hL

private theorem wpGen_ct_umulw {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (k : (BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ lo hi : BitVec 64, wpGen ObsSem.ct Γ Q X (k (lo, hi, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.umulw 64, (a, b, ())⟩ k) m tr :=
  ⟨rfl, hk _ _⟩

private theorem wpGen_ct_addc {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s : BitVec 64, ∀ cout : Bool, wpGen ObsSem.ct Γ Q X (k (s, cout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.addc 64, (a, b, c, ())⟩ k) m tr :=
  ⟨rfl, hk _ _⟩

private theorem wpGen_ct_subb {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ d : BitVec 64, ∀ bout : Bool, wpGen ObsSem.ct Γ Q X (k (d, bout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.subb 64, (a, b, c, ())⟩ k) m tr :=
  ⟨rfl, hk _ _⟩

private theorem wpGen_ct_let1 {Γ : WpEnvG LeakTrace} {rs : List Ty} {t : Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (op : Op Val [t]) (k : (Val t × Unit) → Expr Val (ContG LeakTrace) rs)
    (hdoit : OpCode.isDoitSafe op.code = true)
    (hop : ∀ (K : Val t × Unit → Prop),
      (∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr → K (v, ())) →
      op.code.wp (vals op.args) K) :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr :=
  Op.wp_mono (op := op) (fun _ h => ⟨hdoit, h⟩)
    (hop (fun r => wpGen ObsSem.ct Γ Q X (k r) m tr) fun _ h => h)

private theorem elim_no_float {P : Prop} (h : P) : (if false = true then False else P) := h

private theorem wpGen_load_eq {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val (ContG W) rs) (m : Mem 64) (w : W) :
    wpGen S Γ Q X (.load t a k) m w =
      (∃ v, loadVal m t a.val = some v ∧ S.onLoad t a.val w fun w' => wpGen S Γ Q X (k v) m w') :=
  rfl

private theorem wpGen_store_eq {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty} {t : Ty}
    (Q : PostG W rs) (X : XPostG W) (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val (ContG W) rs) (m : Mem 64) (w : W) :
    wpGen S Γ Q X (.store v a k) m w =
      (storeOk m t a.val ∧
        S.onStore a.val v.val w fun w' => wpGen S Γ Q X k (storeMem m t a.val v.val) w') :=
  rfl

local macro "step_one_let1" : tactic => `(tactic| (
  refine wpGen_ct_let1 _ _ ?_ ?_
  · rfl
  intro _ hK
  dsimp only [op1, op2, op3]
  dsimp only [OpCode.wp, Ty.hasFloat, vals, Arg.val,
    lift1, lift2, lift3, liftCmp, CmpOp.evalBits]
  try refine elim_no_float ?_
  refine hK _ ?_))

local macro "step_limbs_ct" : tactic => `(tactic|
  repeat (first
    | refine wpGen_ct_umulw _ _ _ fun _ _ => ?_
    | refine wpGen_ct_addc _ _ _ _ fun _ _ => ?_
    | refine wpGen_ct_subb _ _ _ _ fun _ _ => ?_))

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 4) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold load4K
  rw [wpGen_load_eq]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, ?_⟩; rw [ct_onLoad]
  step_one_let1
  rw [wpGen_load_eq]
  refine ⟨x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, ?_⟩; rw [ct_onLoad]
  step_one_let1
  rw [wpGen_load_eq]
  refine ⟨x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, ?_⟩; rw [ct_onLoad]
  step_one_let1
  rw [wpGen_load_eq]
  refine ⟨x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩; rw [ct_onLoad]
  simpa only [load4Leak, Arg.val, List.append_assoc, List.cons_append, List.nil_append]
    using hk x0 x1 x2 x3

private theorem store4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {old : List (BitVec 64)} {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0, x1, x2, x3] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4K
  obtain ⟨h0, hm⟩ := store_array64 x0 (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1 (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2 (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3 (i := 3) (by simp) hm
  rw [wpGen_store_eq]
  refine ⟨h0, ?_⟩; rw [ct_onStore]
  step_one_let1
  rw [wpGen_store_eq]
  refine ⟨h1, ?_⟩; rw [ct_onStore]
  step_one_let1
  rw [wpGen_store_eq]
  refine ⟨h2, ?_⟩; rw [ct_onStore]
  step_one_let1
  rw [wpGen_store_eq]
  refine ⟨h3, ?_⟩; rw [ct_onStore]
  simpa only [store4Leak, Arg.val, List.append_assoc, List.cons_append, List.nil_append]
    using hk _ (by simpa using hm)

attribute [local irreducible] load4Leak store4Leak

/-! ## 3. Helper Function `ObsSem.ct` Soundness Proofs -/

private theorem select4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold select4K
  step_one_let1; step_one_let1; step_one_let1; step_one_let1
  exact hk _ _ _ _

private theorem condSubPK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubPK x0 x1 x2 x3 k) m tr := by
  unfold condSubPK; step_limbs_ct; exact select4K_ct _ _ _ _ _ _ _ _ _ _ hk

private theorem canon256K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (canon256K x0 x1 x2 x3 k) m tr := by
  unfold canon256K
  refine condSubPK_ct x0 x1 x2 x3 _ fun y0 y1 y2 y3 => condSubPK_ct y0 y1 y2 y3 _ hk

private theorem add4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (add4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold add4K; step_limbs_ct; exact hk _ _ _ _ _

private theorem sub4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ d0 d1 d2 d3 w3, wpGen ObsSem.ct Γ Q X (k d0 d1 d2 d3 w3) m tr) :
    wpGen ObsSem.ct Γ Q X (sub4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold sub4K; step_limbs_ct; exact hk _ _ _ _ _

private theorem addImm4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (d0 d1 d2 d3 q0 q1 q2 q3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (addImm4K d0 d1 d2 d3 q0 q1 q2 q3 k) m tr := by
  unfold addImm4K; step_limbs_ct; exact hk _ _ _ _ _

private theorem mulRow0K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 r4, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRow0K a0 a1 a2 a3 b0 k) m tr := by
  unfold mulRow0K; step_limbs_ct; exact hk _ _ _ _ _

private theorem mulRowAccK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ o0 o1 o2 o3 o4, wpGen ObsSem.ct Γ Q X (k o0 o1 o2 o3 o4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRowAccK a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 k) m tr := by
  unfold mulRowAccK; step_limbs_ct; exact hk _ _ _ _ _

private theorem sqr4x4RegK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (sqr4x4RegK a0 a1 a2 a3 k) m tr := by
  unfold sqr4x4RegK; step_limbs_ct; exact hk _ _ _ _ _ _ _ _

private theorem mul4x4RegK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (mul4x4RegK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold mul4x4RegK
  refine mulRow0K_ct a0 a1 a2 a3 b0 _ fun r0 t1 t2 t3 t4 => ?_
  refine mulRowAccK_ct a0 a1 a2 a3 b1 t1 t2 t3 t4 _ fun r1 u2 u3 u4 u5 => ?_
  refine mulRowAccK_ct a0 a1 a2 a3 b2 u2 u3 u4 u5 _ fun r2 v3 v4 v5 v6 => ?_
  refine mulRowAccK_ct a0 a1 a2 a3 b3 v3 v4 v5 v6 _ fun r3 r4 r5 r6 r7 =>
    hk r0 r1 r2 r3 r4 r5 r6 r7

private theorem clampScalar4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (s0 s1 s2 s3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ k0 k1 k2 k3, wpGen ObsSem.ct Γ Q X (k k0 k1 k2 k3) m tr) :
    wpGen ObsSem.ct Γ Q X (clampScalar4K s0 s1 s2 s3 k) m tr := by
  unfold clampScalar4K
  step_one_let1; step_one_let1; step_one_let1
  exact hk _ _ _ _

private theorem decodeU4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (u0 u1 u2 u3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m tr) :
    wpGen ObsSem.ct Γ Q X (decodeU4K u0 u1 u2 u3 k) m tr := by
  unfold decodeU4K
  step_one_let1
  exact condSubPK_ct _ _ _ _ _ hk

private theorem extractBit4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (k0 k1 k2 k3 bitIdx : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ kt, wpGen ObsSem.ct Γ Q X (k kt) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K
  step_one_let1; step_one_let1; step_one_let1; step_one_let1; step_one_let1
  step_one_let1; step_one_let1; step_one_let1; step_one_let1; step_one_let1
  exact hk _

theorem feReduce5_ct :
    ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      feReduce5Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨u0, u1, u2, u3, u4, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feReduce5Prog]
  step_one_let1; step_one_let1
  refine add4K_ct u0 u1 u2 u3 _ _ _ _ _ fun v0 v1 v2 v3 _ => ?_
  step_one_let1
  refine add4K_ct v0 v1 v2 v3 _ _ _ _ _ fun w0 w1 w2 w3 _ => ?_
  refine canon256K_ct w0 w1 w2 w3 _ fun r0 r1 r2 r3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa using hQ r0 r1 r2 r3

private theorem callPure4_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} (callee : Sym) (bodyLeak : LeakTrace)
    (hEnv : ∀ args m tr Q X, fePure4CtSpec bodyLeak args m tr Q X →
      x25519CtEnv.call callee [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct x25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
        (tr ++ (.call callee :: bodyLeak))) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (a0, a1, a2, a3, ()) m (tr ++ [.call callee]) P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2, List.append_assoc]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callPure5_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} (callee : Sym)
    (hEnv : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      x25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (x0 x1 x2 x3 x4 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct x25519CtEnv Q X (k (r0, r1, r2, r3, ())) m (tr ++ [.call callee])) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var x0, Arg.var x1, Arg.var x2, Arg.var x3, Arg.var x4, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ []
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (x0, x1, x2, x3, x4, ()) m (tr ++ [.call callee]) P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2, List.append_nil]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callReduce512K_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3,
      wpGen ObsSem.ct x25519CtEnv Q X (k z0 z1 z2 z3) m (tr ++ [.call "fe_reduce5"])) :
    wpGen ObsSem.ct x25519CtEnv Q X (callReduce512K r0 r1 r2 r3 r4 r5 r6 r7 k) m tr := by
  unfold callReduce512K
  step_one_let1
  refine mulRowAccK_ct r4 r5 r6 r7 _ r0 r1 r2 r3 _ fun u0 u1 u2 u3 u4 => ?_
  exact callPure5_ct "fe_reduce5" (fun _ _ _ _ _ h => h) u0 u1 u2 u3 u4 _ hk

theorem feSqr_ct :
    ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      feSqrProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feSqrProg]
  refine sqr4x4RegK_ct a0 a1 a2 a3 _ fun p0 p1 p2 p3 p4 p5 p6 p7 => ?_
  refine callReduce512K_ct p0 p1 p2 p3 p4 p5 p6 p7 _ fun r0 r1 r2 r3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  exact hQ r0 r1 r2 r3

theorem feSqrN_ct :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      feSqrNProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, n, ⟨⟩⟩ m tr₀ Q X ⟨hn1, hQ⟩
  dsimp only [Func.wpGen, feSqrNProg]
  let targetTr := tr₀ ++ feSqrNBodyLeak n.toNat
  refine wpGen_loop_break_group
    (fun _ m' tr' => m' = m ∧ tr' = targetTr)
    (fun k (_, _, _, _, cnt, ()) m' tr' =>
      m' = m ∧ 1 ≤ k ∧ k < 2 ^ 64 ∧ cnt = BitVec.ofNat 64 k ∧
      tr' ++ feSqrNBodyLeak k = targetTr)
    ?_ ?_ ?_
  · intro _ ⟨r0, r1, r2, r3, ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst hm' htr'
    dsimp only [Blocks.get_here, wpGen, vals, Arg.val]
    exact hQ r0 r1 r2 r3
  · intro B L k ⟨x0, x1, x2, x3, cnt, ⟨⟩⟩ m' tr' hB hL ⟨hm', hk1, hk64, hcnt, htr⟩
    subst hcnt
    dsimp only [Blocks.get_here]
    refine callPure4_ct "fe_sqr" feSqrBodyLeak (fun _ _ _ _ _ h => h) x0 x1 x2 x3 _
      fun y0 y1 y2 y3 => ?_
    step_one_let1; step_one_let1
    have hsub : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.succ_sub_one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [hsub]
    dsimp only [wpGen, Arg.val]; rw [ct_onJnz]
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      have hfalse : decide (¬ BitVec.ofNat 64 (1 - 1) = (0 : BitVec 64)) = false := by decide
      rw [hfalse]
      refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hB _ m' _ ⟨hm', ?_⟩
      rw [feSqrNBodyLeak_one] at htr
      simpa only [feSqrCallLeak, List.append_assoc, List.cons_append, List.nil_append] using htr
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have htrue : decide (¬ BitVec.ofNat 64 (k' + 1) = (0 : BitVec 64)) = true := by
        rw [decide_eq_true_eq]
        intro heq
        have h := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at h
      rw [show k' + 2 - 1 = k' + 1 by omega, htrue]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hL (k' + 1) _ m' _ (by omega) ⟨hm', by omega, by omega, rfl, ?_⟩
      rw [feSqrNBodyLeak_add2] at htr
      simpa only [feSqrCallLeak, List.append_assoc, List.cons_append, List.nil_append] using htr
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
    refine hL n.toNat _ m tr₀ ⟨rfl, hn1, n.isLt, ?_, rfl⟩
    exact (BitVec.eq_of_toNat_eq (by simp)).symm

theorem feMulPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
      feMulPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feMulPtProg]
  refine load4K_ct has hm fun a0 a1 a2 a3 => ?_
  refine mul4x4RegK_ct a0 a1 a2 a3 b0 b1 b2 b3 _ fun r0 r1 r2 r3 r4 r5 r6 r7 => ?_
  refine callReduce512K_ct r0 r1 r2 r3 r4 r5 r6 r7 _ fun z0 z1 z2 z3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [feMulPtBodyLeak, List.append_assoc] using hQ z0 z1 z2 z3

attribute [local irreducible] feMulPtBodyLeak

theorem feMulA24_ct :
    ∀ args m tr Q X, fePure4CtSpec feMulA24BodyLeak args m tr Q X →
      feMulA24Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feMulA24Prog]
  step_one_let1
  refine mulRow0K_ct a0 a1 a2 a3 _ _ fun u0 u1 u2 u3 u4 => ?_
  refine callPure5_ct "fe_reduce5" (fun _ _ _ _ _ h => h) u0 u1 u2 u3 u4 _ fun r0 r1 r2 r3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  exact hQ r0 r1 r2 r3

theorem feAddPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feAddPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feAddPtProg]
  refine load4K_ct has hm fun a0 a1 a2 a3 => ?_
  refine add4K_ct a0 a1 a2 a3 b0 b1 b2 b3 _ fun s0 s1 s2 s3 _ => ?_
  refine condSubPK_ct s0 s1 s2 s3 _ fun r0 r1 r2 r3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  exact hQ r0 r1 r2 r3

theorem feSubPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feSubPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feSubPtProg]
  refine load4K_ct has hm fun a0 a1 a2 a3 => ?_
  refine sub4K_ct a0 a1 a2 a3 b0 b1 b2 b3 _ fun d0 d1 d2 d3 w3 => ?_
  refine addImm4K_ct d0 d1 d2 d3 p0 p1 p2 p3 _ fun s0 s1 s2 s3 _ => ?_
  refine select4K_ct w3 s0 s1 s2 s3 d0 d1 d2 d3 _ fun r0 r1 r2 r3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  exact hQ r0 r1 r2 r3

theorem feCswap2_ct :
    ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      feCswap2Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨swapBit, a0, a1, b0, b1, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feCswap2Prog]
  step_one_let1; step_one_let1; step_one_let1; step_one_let1; step_one_let1
  step_one_let1; step_one_let1; step_one_let1; step_one_let1
  dsimp only [wpGen, vals, Arg.val]
  simpa using hQ _ _ _ _

private theorem callFeBinPtK_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    (hEnv : ∀ args m tr Q X, feReadPtCtSpec bodyLeak args m tr Q X →
      x25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct x25519CtEnv Q X (k r0 r1 r2 r3) m'
        (tr ++ feBinCallLeak callee tmp bodyLeak)) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (callFeBinPtK callee tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeBinPtK
  refine store4K_ct htmp0 hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m'' tr' =>
    m'' = m' ∧ tr' = ((tr ++ store4Leak tmp) ++ [.call callee]) ++ bodyLeak tmp
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (tmp, b0, b1, b2, b3, ()) m' _ P _ ⟨[a0, a1, a2, a3], R, rfl, hm',
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [feBinCallLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hk r0 r1 r2 r3 m' hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeSqrN_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 : BitVec 64) (n : BitVec 64) (hn : 1 ≤ n.toNat)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct x25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
        (tr ++ feSqrNCallLeak n.toNat)) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm n, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call "fe_sqr_n"]) ++ feSqrNBodyLeak n.toNat
  exact ⟨P, fun _ _ _ _ _ => False,
    ⟨hn, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [feSqrNCallLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

attribute [local irreducible] feBinCallLeak feSqrNCallLeak feSqrBodyLeak feMulA24BodyLeak

theorem feInv_ct :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      feInvProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨tmp, z0, z1, z2, z3, ⟨⟩⟩ m tr Q X ⟨tmp0, R, htmp0, hm0, hQ⟩
  dsimp only [Func.wpGen, feInvProg]
  let hSqrE : ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      x25519CtEnv.call "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
    fun _ _ _ _ _ h => h
  let hMulE : ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
      x25519CtEnv.call "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
    fun _ _ _ _ _ h => h
  refine callPure4_ct "fe_sqr" feSqrBodyLeak hSqrE z0 z1 z2 z3 _ fun v1_0 v1_1 v1_2 v1_3 => ?_
  refine callFeSqrN_ct v1_0 v1_1 v1_2 v1_3 2#64 (by decide) _ fun v2_0 v2_1 v2_2 v2_3 => ?_
  unfold callFeMulK
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE htmp0 hm0
    v2_0 v2_1 v2_2 v2_3 z0 z1 z2 z3 _ fun v3_0 v3_1 v3_2 v3_3 m3 hm3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm3
    v1_0 v1_1 v1_2 v1_3 v3_0 v3_1 v3_2 v3_3 _ fun v4_0 v4_1 v4_2 v4_3 m4 hm4 => ?_
  refine callPure4_ct "fe_sqr" feSqrBodyLeak hSqrE v4_0 v4_1 v4_2 v4_3 _
    fun v5_0 v5_1 v5_2 v5_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm4
    v3_0 v3_1 v3_2 v3_3 v5_0 v5_1 v5_2 v5_3 _ fun v6_0 v6_1 v6_2 v6_3 m6 hm6 => ?_
  refine callFeSqrN_ct v6_0 v6_1 v6_2 v6_3 5#64 (by decide) _ fun v7_0 v7_1 v7_2 v7_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm6
    v7_0 v7_1 v7_2 v7_3 v6_0 v6_1 v6_2 v6_3 _ fun v8_0 v8_1 v8_2 v8_3 m8 hm8 => ?_
  refine callFeSqrN_ct v8_0 v8_1 v8_2 v8_3 10#64 (by decide) _ fun v9_0 v9_1 v9_2 v9_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm8
    v9_0 v9_1 v9_2 v9_3 v8_0 v8_1 v8_2 v8_3 _ fun v10_0 v10_1 v10_2 v10_3 m10 hm10 => ?_
  refine callFeSqrN_ct v10_0 v10_1 v10_2 v10_3 20#64 (by decide) _
    fun v11_0 v11_1 v11_2 v11_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm10
    v11_0 v11_1 v11_2 v11_3 v10_0 v10_1 v10_2 v10_3 _
    fun v12_0 v12_1 v12_2 v12_3 m12 hm12 => ?_
  refine callFeSqrN_ct v12_0 v12_1 v12_2 v12_3 10#64 (by decide) _
    fun v13_0 v13_1 v13_2 v13_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm12
    v13_0 v13_1 v13_2 v13_3 v8_0 v8_1 v8_2 v8_3 _
    fun v14_0 v14_1 v14_2 v14_3 m14 hm14 => ?_
  refine callFeSqrN_ct v14_0 v14_1 v14_2 v14_3 50#64 (by decide) _
    fun v15_0 v15_1 v15_2 v15_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm14
    v15_0 v15_1 v15_2 v15_3 v14_0 v14_1 v14_2 v14_3 _
    fun v16_0 v16_1 v16_2 v16_3 m16 hm16 => ?_
  refine callFeSqrN_ct v16_0 v16_1 v16_2 v16_3 100#64 (by decide) _
    fun v17_0 v17_1 v17_2 v17_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm16
    v17_0 v17_1 v17_2 v17_3 v16_0 v16_1 v16_2 v16_3 _
    fun v18_0 v18_1 v18_2 v18_3 m18 hm18 => ?_
  refine callFeSqrN_ct v18_0 v18_1 v18_2 v18_3 50#64 (by decide) _
    fun v19_0 v19_1 v19_2 v19_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm18
    v19_0 v19_1 v19_2 v19_3 v14_0 v14_1 v14_2 v14_3 _
    fun v20_0 v20_1 v20_2 v20_3 m20 hm20 => ?_
  refine callFeSqrN_ct v20_0 v20_1 v20_2 v20_3 5#64 (by decide) _
    fun v21_0 v21_1 v21_2 v21_3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hMulE rfl hm20
    v21_0 v21_1 v21_2 v21_3 v4_0 v4_1 v4_2 v4_3 _
    fun r0 r1 r2 r3 mF hmF => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hgoal := hQ r0 r1 r2 r3 [v21_0, v21_1, v21_2, v21_3] mF rfl hmF
  dsimp only [feInvBodyLeak, callFeMulLeak] at hgoal
  simpa only [feSqrCallLeak, show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (5#64 : BitVec 64).toNat = 5 from rfl, show (10#64 : BitVec 64).toNat = 10 from rfl,
    show (20#64 : BitVec 64).toNat = 20 from rfl, show (50#64 : BitVec 64).toNat = 50 from rfl,
    show (100#64 : BitVec 64).toNat = 100 from rfl,
    List.append_assoc, List.cons_append, List.nil_append] using hgoal

attribute [local irreducible] feInvBodyLeak

/-! ## 4. Top-Level `Func.IsCT`, Two-Run Noninterference, & Conjoined `wp_and_ct` -/

private theorem callCswap4K_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (swapBit a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ na0 na1 na2 na3 nb0 nb1 nb2 nb3,
      wpGen ObsSem.ct x25519CtEnv Q X (k na0 na1 na2 na3 nb0 nb1 nb2 nb3) m
        (tr ++ callCswap4Leak)) :
    wpGen ObsSem.ct x25519CtEnv Q X (callCswap4K swapBit a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callCswap4K
  refine callPure5_ct "fe_cswap2" (fun _ _ _ _ _ h => h) swapBit a0 a1 b0 b1 _
    fun na0 na1 nb0 nb1 => ?_
  refine callPure5_ct "fe_cswap2" (fun _ _ _ _ _ h => h) swapBit a2 a3 b2 b3 _
    fun na2 na3 nb2 nb3 => ?_
  simpa only [callCswap4Leak, List.append_assoc, List.cons_append, List.nil_append]
    using hk na0 na1 na2 na3 nb0 nb1 nb2 nb3

attribute [local irreducible] callCswap4Leak

private theorem ladderArithK_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm0 : (array64 tmp tmp0 ⋆ R) m)
    (x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3
      x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
             nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 : BitVec 64)
            (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct x25519CtEnv Q X
        (k nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
           nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3) m'
        (tr ++ ladderArithLeak tmp)) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (ladderArithK tmp x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3
        z2_0 z2_1 z2_2 z2_3 x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 k) m tr := by
  unfold ladderArithK callFeAddK callFeSubK callFeMulK
  refine callFeBinPtK_ct "fe_add_pt" load4Leak (fun _ _ _ _ _ h => h) htmp0 hm0
    x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3 _ fun a0 a1 a2 a3 m1 hm1 => ?_
  refine callPure4_ct "fe_sqr" feSqrBodyLeak (fun _ _ _ _ _ h => h) a0 a1 a2 a3 _
    fun aa0 aa1 aa2 aa3 => ?_
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm1
    x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3 _ fun b0 b1 b2 b3 m2 hm2 => ?_
  refine callPure4_ct "fe_sqr" feSqrBodyLeak (fun _ _ _ _ _ h => h) b0 b1 b2 b3 _
    fun bb0 bb1 bb2 bb3 => ?_
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm2
    aa0 aa1 aa2 aa3 bb0 bb1 bb2 bb3 _ fun e0 e1 e2 e3 m3 hm3 => ?_
  refine callFeBinPtK_ct "fe_add_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm3
    x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 _ fun c0 c1 c2 c3 m4 hm4 => ?_
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm4
    x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 _ fun d0 d1 d2 d3 m5 hm5 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) rfl hm5
    d0 d1 d2 d3 a0 a1 a2 a3 _ fun da0 da1 da2 da3 m6 hm6 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) rfl hm6
    c0 c1 c2 c3 b0 b1 b2 b3 _ fun cb0 cb1 cb2 cb3 m7 hm7 => ?_
  refine callFeBinPtK_ct "fe_add_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm7
    da0 da1 da2 da3 cb0 cb1 cb2 cb3 _ fun s0 s1 s2 s3 m8 hm8 => ?_
  refine callPure4_ct "fe_sqr" feSqrBodyLeak (fun _ _ _ _ _ h => h) s0 s1 s2 s3 _
    fun nx3_0 nx3_1 nx3_2 nx3_3 => ?_
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm8
    da0 da1 da2 da3 cb0 cb1 cb2 cb3 _ fun df0 df1 df2 df3 m9 hm9 => ?_
  refine callPure4_ct "fe_sqr" feSqrBodyLeak (fun _ _ _ _ _ h => h) df0 df1 df2 df3 _
    fun sq0 sq1 sq2 sq3 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) rfl hm9
    x1_0 x1_1 x1_2 x1_3 sq0 sq1 sq2 sq3 _ fun nz3_0 nz3_1 nz3_2 nz3_3 m10 hm10 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) rfl hm10
    aa0 aa1 aa2 aa3 bb0 bb1 bb2 bb3 _ fun nx2_0 nx2_1 nx2_2 nx2_3 m11 hm11 => ?_
  refine callPure4_ct "fe_mul_a24" feMulA24BodyLeak (fun _ _ _ _ _ h => h) e0 e1 e2 e3 _
    fun ae0 ae1 ae2 ae3 => ?_
  refine callFeBinPtK_ct "fe_add_pt" load4Leak (fun _ _ _ _ _ h => h) rfl hm11
    aa0 aa1 aa2 aa3 ae0 ae1 ae2 ae3 _ fun aae0 aae1 aae2 aae3 m12 hm12 => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) rfl hm12
    e0 e1 e2 e3 aae0 aae1 aae2 aae3 _ fun nz2_0 nz2_1 nz2_2 nz2_3 m13 hm13 => ?_
  have hgoal := hk nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
    nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 [e0, e1, e2, e3] m13 rfl hm13
  dsimp only [ladderArithLeak, callFeAddLeak, callFeSubLeak, callFeMulLeak] at hgoal
  simpa only [feSqrCallLeak, feMulA24CallLeak,
    List.append_assoc, List.cons_append, List.nil_append] using hgoal

attribute [local irreducible] ladderArithLeak feSqrCallLeak feMulA24CallLeak

private theorem callFeInv_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (z0 z1 z2 z3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct x25519CtEnv Q X (k (r0, r1, r2, r3, ())) m'
        (tr ++ feInvCallLeak tmp)) :
    wpGen ObsSem.ct x25519CtEnv Q X
      (.call "fe_inv" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    (∃ tmp1 : List (BitVec 64), tmp1.length = 4 ∧ (array64 tmp tmp1 ⋆ R) m') ∧
    tr' = (tr ++ [.call "fe_inv"]) ++ feInvBodyLeak tmp
  exact ⟨P, fun _ _ _ _ _ => False,
    ⟨tmp0, R, htmp0, hm, fun _ _ _ _ tmp1 m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ m' _ ⟨⟨tmp1, hl, hm'⟩, htr⟩ => by
      rw [htr]
      simpa only [feInvCallLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hk r0 r1 r2 r3 tmp1 m' hl hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

attribute [local irreducible] feInvCallLeak

/-- Valid heap predicate for `x25519_scalarmult` constant-time contract. -/
def x25519Valid (pub : X25519Pub) (sec : X25519Sec) : Prop :=
  sec.ss.length = 4 ∧ sec.us.length = 4 ∧ sec.out0.length = 4 ∧
  (array64 pub.out sec.out0 ⋆ array64 pub.pscalar sec.ss ⋆ array64 pub.pu sec.us ⋆ sec.R) sec.m

/-- Full DOIT constant-time contract (`Func.IsCT`) for `x25519_scalarmult`:
for ALL 32-byte secret scalars `sec.ss` and `u`-coordinates `sec.us`, executing `x25519_scalarmult`
performs only DOIT-safe opcodes and emits the exact public leakage trace `x25519PubLeak pub`
(zero secret-dependent branches, zero secret-dependent memory addresses). -/
theorem x25519Scalarmult_isCT :
    Func.IsCT x25519CtEnv x25519Scalarmult
      (fun pub _ => (pub.out, pub.pscalar, pub.pu, ()))
      (fun _ sec => sec.m)
      x25519Valid
      x25519PubLeak := by
  rintro ⟨out, pscalar, pu⟩ ⟨ss, us, out0, R, m⟩ tr₀ ⟨hss, hus, hout0, hm⟩
  dsimp only [] at hss hus hout0 hm
  let R_rest : Mem 64 → Prop := array64 pscalar ss ⋆ array64 pu us ⋆ R
  dsimp only [Func.wpGen, x25519Scalarmult]
  refine load4K_ct hss (R := array64 out out0 ⋆ array64 pu us ⋆ R) (sep_ac hm)
    fun s0 s1 s2 s3 => ?_
  refine load4K_ct hus (R := array64 out out0 ⋆ array64 pscalar ss ⋆ R) (sep_ac hm)
    fun u0 u1 u2 u3 => ?_
  refine clampScalar4K_ct s0 s1 s2 s3 _ fun k0 k1 k2 k3 => ?_
  refine decodeU4K_ct u0 u1 u2 u3 _ fun x1_0 x1_1 x1_2 x1_3 => ?_
  let trInit := (tr₀ ++ load4Leak pscalar) ++ load4Leak pu
  let targetLoopTr := trInit ++ ladderLoopLeak out 255
  refine wpGen_loop_break_group
    (fun _ m1 tr1 =>
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      tr1 = targetLoopTr)
    (fun n (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rem, ()) m1 tr1 =>
      1 ≤ n ∧ n ≤ 255 ∧ rem = BitVec.ofNat 64 n ∧
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      tr1 ++ ladderLoopLeak out n = targetLoopTr)
    ?_ ?_ ?_
  · intro _ ⟨fx2_0, fx2_1, fx2_2, fx2_3, fz2_0, fz2_1, fz2_2, fz2_3,
             fx3_0, fx3_1, fx3_2, fx3_3, fz3_0, fz3_1, fz3_2, fz3_3, fswap, ⟨⟩⟩ m1 tr1
      ⟨⟨tmp1, htmp1, hm1⟩, htr1⟩
    subst htr1
    dsimp only [Blocks.get_here]
    refine callCswap4K_ct fswap fx2_0 fx2_1 fx2_2 fx2_3 fx3_0 fx3_1 fx3_2 fx3_3 _
      fun rx2_0 rx2_1 rx2_2 rx2_3 _ _ _ _ => ?_
    refine callCswap4K_ct fswap fz2_0 fz2_1 fz2_2 fz2_3 fz3_0 fz3_1 fz3_2 fz3_3 _
      fun rz2_0 rz2_1 rz2_2 rz2_3 _ _ _ _ => ?_
    refine callFeInv_ct htmp1 hm1 rz2_0 rz2_1 rz2_2 rz2_3 _
      fun zi0 zi1 zi2 zi3 tmp2 m2 htmp2 hm2 => ?_
    unfold callFeMulK
    refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ h => h) htmp2 hm2
      rx2_0 rx2_1 rx2_2 rx2_3 zi0 zi1 zi2 zi3 _ fun o0 o1 o2 o3 m3 hm3 => ?_
    refine store4K_ct (old := [rx2_0, rx2_1, rx2_2, rx2_3]) rfl hm3 fun m4 _ => ?_
    dsimp only [wpGen, targetLoopTr, trInit, x25519PubLeak, callFeMulLeak]
    simp only [List.append_assoc]
  · intro B L n ⟨x2_0, x2_1, x2_2, x2_3, z2_0, z2_1, z2_2, z2_3,
                 x3_0, x3_1, x3_2, x3_3, z3_0, z3_1, z3_2, z3_3, swap, rem, ⟨⟩⟩ m1 tr1 hB hL
      ⟨hn1, hn255, hrem, ⟨tmp1, htmp1, hm1⟩, htr1⟩
    subst hrem
    dsimp only [Blocks.get_here]
    step_one_let1
    refine extractBit4K_ct k0 k1 k2 k3 (BitVec.ofNat 64 n - 1) _ fun kt => ?_
    step_one_let1
    refine callCswap4K_ct _ x2_0 x2_1 x2_2 x2_3 x3_0 x3_1 x3_2 x3_3 _
      fun cx2_0 cx2_1 cx2_2 cx2_3 cx3_0 cx3_1 cx3_2 cx3_3 => ?_
    refine callCswap4K_ct _ z2_0 z2_1 z2_2 z2_3 z3_0 z3_1 z3_2 z3_3 _
      fun cz2_0 cz2_1 cz2_2 cz2_3 cz3_0 cz3_1 cz3_2 cz3_3 => ?_
    refine ladderArithK_ct htmp1 hm1
      x1_0 x1_1 x1_2 x1_3 cx2_0 cx2_1 cx2_2 cx2_3 cz2_0 cz2_1 cz2_2 cz2_3
      cx3_0 cx3_1 cx3_2 cx3_3 cz3_0 cz3_1 cz3_2 cz3_3 _
      fun nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
          nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 tmp2 m2 htmp2 hm2 => ?_
    step_one_let1
    have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => rw [Nat.succ_sub_one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [hsub]
    dsimp only [wpGen, Arg.val]; rw [ct_onJnz]
    by_cases hn1_eq : n = 1
    · subst hn1_eq
      have hfalse : decide (¬ BitVec.ofNat 64 (1 - 1) = (0 : BitVec 64)) = false := by decide
      rw [hfalse]
      refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hB _ m2 _ ⟨⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_one] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · obtain ⟨k', rfl⟩ : ∃ k', n = k' + 2 := ⟨n - 2, by omega⟩
      have htrue : decide (¬ BitVec.ofNat 64 (k' + 1) = (0 : BitVec 64)) = true := by
        rw [decide_eq_true_eq]
        intro heq
        have h := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at h
      rw [show k' + 2 - 1 = k' + 1 by omega, htrue]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hL (k' + 1) _ m2 _ (by omega) ⟨by omega, by omega, rfl, ⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_add2] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
    exact hL 255 _ m trInit
      ⟨by decide, by decide, rfl, ⟨out0, hout0, by dsimp only [R_rest]; exact sep_ac hm⟩, rfl⟩

/-- Two-run constant-time noninterference for `x25519_scalarmult`: any two valid secret states
`sec₁, sec₂` at the same public pointers `pub` emit the exact same chronological `LeakTrace`. -/
theorem x25519Scalarmult_ct_noninterference
    (pub : X25519Pub) (sec₁ sec₂ : X25519Sec)
    (hv₁ : x25519Valid pub sec₁) (hv₂ : x25519Valid pub sec₂) :
    ∃ L : LeakTrace,
      x25519Scalarmult.wpGen ObsSem.ct x25519CtEnv (pub.out, pub.pscalar, pub.pu, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      x25519Scalarmult.wpGen ObsSem.ct x25519CtEnv (pub.out, pub.pscalar, pub.pu, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference x25519Scalarmult_isCT hv₁ hv₂

/-- Unified conjoined `(ObsSem.plain.prod ObsSem.ct)` specification proving BOTH RFC 7748
functional correctness (`limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us)`) AND DOIT
constant-time trace determinism (`tr = tr₀ ++ x25519PubLeak pub`) in a single derivation. -/
theorem x25519Scalarmult_wp_and_ct
    (pub : X25519Pub) (sec : X25519Sec) (tr₀ : LeakTrace)
    (hv : x25519Valid pub sec) :
    x25519Scalarmult.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv x25519Env).Prod x25519CtEnv)
      (pub.out, pub.pscalar, pub.pu, ()) sec.m ((), tr₀)
      (fun _ m' w =>
        (∃ rs : List (BitVec 64),
          rs.length = 4 ∧
          limbsVal rs = x25519Nat (limbsVal sec.ss) (limbsVal sec.us) ∧
          limbsVal rs < p25519 ∧
          (array64 pub.out rs ⋆ array64 pub.pscalar sec.ss ⋆
            array64 pub.pu sec.us ⋆ sec.R) m') ∧
        w.2 = tr₀ ++ x25519PubLeak pub)
      (fun _ _ _ _ _ => False) := by
  rcases hv with ⟨hss, hus, hout0, hm⟩
  have hwp := x25519Scalarmult_correct x25519Env
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
    (pub.out, pub.pscalar, pub.pu, ()) sec.m
    (fun _ m' => ∃ rs : List (BitVec 64),
      rs.length = 4 ∧
      limbsVal rs = x25519Nat (limbsVal sec.ss) (limbsVal sec.us) ∧
      limbsVal rs < p25519 ∧
      (array64 pub.out rs ⋆ array64 pub.pscalar sec.ss ⋆ array64 pub.pu sec.us ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.ss, sec.us, sec.out0, sec.R, hss, hus, hout0, hm,
      fun rs m' hrs hval hlt hm' => ⟨rs, hrs, hval, hlt, hm'⟩⟩
  have hct := x25519Scalarmult_isCT pub sec tr₀ ⟨hss, hus, hout0, hm⟩
  have hconj := Func.wp_and_ct_conj x25519Scalarmult_wf hwp hct
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) x25519Scalarmult_wf
    (fun _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hx, _⟩ => hx)
    hconj

end

end LeanQbe.T.Examples.Crypto.X25519
