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

export LeanQbe.T.Examples.Crypto.Curve25519 (
  load4Leak store4Leak feSqrBodyLeak feSqrCallLeak feSqrNBodyLeak feSqrNCallLeak
  feMulPtBodyLeak feBinCallLeak callFeMulLeak callFeAddLeak callFeSubLeak
  feInvBodyLeak feInvCallLeak
  fePure4CtSpec fePure5CtSpec feSqrNCtSpec feReadPtCtSpec feInvCtSpec
)

def callCswap4Leak : LeakTrace :=
  [.call "fe_cswap2", .call "fe_cswap2"]

def feMulA24BodyLeak : LeakTrace := [.call "fe_reduce5"]
def feMulA24CallLeak : LeakTrace := .call "fe_mul_a24" :: feMulA24BodyLeak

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

/-! ## 2. Static `fnIsDoitSafe` Audit & `ObsSem.ct` Helper Proofs -/

public section

open LeanQbe.T.Examples.Crypto.Curve25519 (CtPureStep load4K_ct mulRow0K_ct callPure4_ct
  callPure5_ct callFeBinPtK_ct callFeInv_ct clampScalar4K_ct decodeU4K_ct extractBit4K_ct
  ct_countdown_jnz)
open LeanQbe.T.Examples.FiatCrypto.Kit (store4K_ct)

/-- Static syntactic audit: all 11 functions in `x25519Mod` contain zero variable-latency
divisions/modulos or floating-point operations. -/
theorem x25519Mod_doitSafe : x25519Mod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

theorem x25519Scalarmult_doitSafe : funcIsDoitSafe x25519Scalarmult = true := by
  t_kernel_rfl

theorem feSqrNBodyLeak_one : feSqrNBodyLeak 1 = feSqrCallLeak ++ [.branch false] :=
  Curve25519.feSqrNBodyLeak_one

theorem feSqrNBodyLeak_add2 (k : Nat) :
    feSqrNBodyLeak (k + 2) = feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak (k + 1) :=
  Curve25519.feSqrNBodyLeak_add2 k

theorem ladderLoopLeak_one (out : BitVec 64) :
    ladderLoopLeak out 1 =
      callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch false] := rfl

theorem ladderLoopLeak_add2 (out : BitVec 64) (k : Nat) :
    ladderLoopLeak out (k + 2) =
      callCswap4Leak ++ callCswap4Leak ++ ladderArithLeak out ++ [.branch true] ++
        ladderLoopLeak out (k + 1) := rfl

attribute [local irreducible] ladderLoopLeak

private theorem x25519FieldCtEnv : Curve25519.FieldCtEnv x25519CtEnv :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h,
   fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

/-! ## 3. Helper Function `ObsSem.ct` Soundness Proofs -/

theorem feReduce5_ct :
    ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      feReduce5Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feReduce5_ct_gen x25519CtEnv

theorem feSqr_ct :
    ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      feSqrProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feSqr_ct_gen x25519FieldCtEnv.reduce5

theorem feSqrN_ct :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      feSqrNProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feSqrN_ct_gen x25519FieldCtEnv.sqr

theorem feMulPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
      feMulPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feMulPt_ct_gen x25519FieldCtEnv.reduce5

theorem feMulA24_ct :
    ∀ args m tr Q X, fePure4CtSpec feMulA24BodyLeak args m tr Q X →
      feMulA24Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feMulA24Prog]; refine CtPureStep.step ?_
  exact mulRow0K_ct a0 a1 a2 a3 _ fun u0 u1 u2 u3 u4 =>
    callPure5_ct "fe_reduce5" x25519FieldCtEnv.reduce5 u0 u1 u2 u3 u4 _
      fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

theorem feAddPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feAddPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feAddPt_ct_gen x25519CtEnv

theorem feSubPt_ct :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feSubPtProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feSubPt_ct_gen x25519CtEnv

theorem feCswap2_ct :
    ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      feCswap2Prog.wpGen ObsSem.ct x25519CtEnv args m tr Q X := by
  rintro ⟨swapBit, a0, a1, b0, b1, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feCswap2Prog]; repeat refine CtPureStep.step ?_
  dsimp only [wpGen, vals, Arg.val]; simpa using hQ _ _ _ _

theorem feInv_ct :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      feInvProg.wpGen ObsSem.ct x25519CtEnv args m tr Q X :=
  Curve25519.feInv_ct_gen x25519FieldCtEnv

attribute [local irreducible] feBinCallLeak feMulA24BodyLeak

local macro "step_sqr_ct" : tactic => `(tactic|
  refine callPure4_ct "fe_sqr" feSqrBodyLeak x25519FieldCtEnv.sqr _ _ _ _ _ fun _ _ _ _ => ?_)
local macro "step_mul_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak x25519FieldCtEnv.mulPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)
local macro "step_add_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_add_pt" load4Leak x25519FieldCtEnv.addPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)
local macro "step_sub_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak x25519FieldCtEnv.subPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)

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
  refine callFeBinPtK_ct "fe_add_pt" load4Leak x25519FieldCtEnv.addPt
    htmp0 hm0 _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  step_sqr_ct; step_sub_ct; step_sqr_ct; step_sub_ct; step_add_ct; step_sub_ct
  step_mul_ct; step_mul_ct; step_add_ct; step_sqr_ct; step_sub_ct; step_sqr_ct
  step_mul_ct; step_mul_ct
  refine callPure4_ct "fe_mul_a24" feMulA24BodyLeak (fun _ _ _ _ _ h => h) _ _ _ _ _
    fun _ _ _ _ => ?_
  step_add_ct; step_mul_ct
  rename_i hmF
  have hk' := fun a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 =>
    hk a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 _ _ rfl hmF
  dsimp only [ladderArithLeak, callFeAddLeak, callFeSubLeak, callFeMulLeak,
    feSqrCallLeak, feMulA24CallLeak] at hk' ⊢
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    hk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

attribute [local irreducible] ladderArithLeak feSqrCallLeak feMulA24CallLeak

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
  refine clampScalar4K_ct s0 s1 s2 s3 fun k0 k1 k2 k3 => ?_
  refine decodeU4K_ct u0 u1 u2 u3 fun x1_0 x1_1 x1_2 x1_3 => ?_
  let trInit := (tr₀ ++ load4Leak pscalar) ++ load4Leak pu
  let targetLoopTr := trInit ++ ladderLoopLeak out 255
  refine CtKit.wpGen_ct_loop_break_group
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
    refine callFeInv_ct (fun _ _ _ _ _ h => h) htmp1 hm1 rz2_0 rz2_1 rz2_2 rz2_3 _
      fun zi0 zi1 zi2 zi3 tmp2 m2 htmp2 hm2 => ?_
    unfold callFeMulK
    refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak x25519FieldCtEnv.mulPt htmp2 hm2
      rx2_0 rx2_1 rx2_2 rx2_3 zi0 zi1 zi2 zi3 _ fun o0 o1 o2 o3 m3 hm3 => ?_
    refine store4K_ct (old := [rx2_0, rx2_1, rx2_2, rx2_3]) rfl hm3 fun m4 _ => ?_
    dsimp only [wpGen, targetLoopTr, trInit, x25519PubLeak, callFeMulLeak]
    simp only [List.append_assoc]
  · intro B L n ⟨x2_0, x2_1, x2_2, x2_3, z2_0, z2_1, z2_2, z2_3,
                 x3_0, x3_1, x3_2, x3_3, z3_0, z3_1, z3_2, z3_3, swap, rem, ⟨⟩⟩ m1 tr1 hB hL
      ⟨hn1, hn255, hrem, ⟨tmp1, htmp1, hm1⟩, htr1⟩
    subst hrem
    dsimp only [Blocks.get_here]
    refine CtPureStep.step ?_
    refine extractBit4K_ct k0 k1 k2 k3 (BitVec.ofNat 64 n - 1) fun kt => ?_
    refine CtPureStep.step ?_
    refine callCswap4K_ct _ x2_0 x2_1 x2_2 x2_3 x3_0 x3_1 x3_2 x3_3 _
      fun cx2_0 cx2_1 cx2_2 cx2_3 cx3_0 cx3_1 cx3_2 cx3_3 => ?_
    refine callCswap4K_ct _ z2_0 z2_1 z2_2 z2_3 z3_0 z3_1 z3_2 z3_3 _
      fun cz2_0 cz2_1 cz2_2 cz2_3 cz3_0 cz3_1 cz3_2 cz3_3 => ?_
    refine ladderArithK_ct htmp1 hm1
      x1_0 x1_1 x1_2 x1_3 cx2_0 cx2_1 cx2_2 cx2_3 cz2_0 cz2_1 cz2_2 cz2_3
      cx3_0 cx3_1 cx3_2 cx3_3 cz3_0 cz3_1 cz3_2 cz3_3 _
      fun nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
          nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 tmp2 m2 htmp2 hm2 => ?_
    refine CtPureStep.step ?_
    dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hn1 (by omega) (fun hn => ?_) (fun k' hn => ?_)
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m2 _ ⟨⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_one] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m2 _ (by omega) ⟨by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_add2] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]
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
