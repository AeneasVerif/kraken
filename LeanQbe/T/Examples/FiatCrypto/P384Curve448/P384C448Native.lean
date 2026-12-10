module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for P-384 & Curve448 (`P384C448Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for both wide-limb curves via `FiatCrypto.Kit.LimbNative`:
- P-384 `6×64` (`p384_{mul,add,sub}_limbs`): validate `48`-byte lengths and `< p384` bounds via
  `SatK.subBorrowK` before invoking branch-free `p384_{mul,add,sub}`.
- Curve448 `8×56` (`c448_{mul,add,sub}_limbs`): validate `64`-byte lengths and `< 2^57` per-limb
  bounds via `Kit.checkLimbsLeK` before invoking branch-free `c448_{mul,add,sub}`.
- `p384C448Unit : QbeUnit`, 6 `NativeProc`s, and `DualArchP384C448Cert` extending
  `Kit.DualArchCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P384Curve448

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.WideMath

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p384_*_limbs`, `c448_*_limbs`) & Native Contracts -/

def c448Hi57BV : BitVec 64 := 0x1ffffffffffffff#64

def ltP384K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xs : List (V i64)) (k : Arg V .bool → Expr V L rs) : Expr V L rs :=
  subBorrowK (xs.map Arg.var) p384Limbs6BV (.imm false) fun _ w => k w

def mkP384LimbsFn (name callee : Sym) : Fn :=
  ⟨name, [i64, i64, i64, i64, i64], [i64],
    fiatBinGuardLimbsBody 6 callee fun p k => loadNK 6 p fun xs => ltP384K xs k⟩

def mkC448LimbsFn (name callee : Sym) : Fn :=
  ⟨name, [i64, i64, i64, i64, i64], [i64], fiatBinLeLimbsBody 8 callee c448Hi57BV⟩

def p384MulLimbsFn : Fn := mkP384LimbsFn "p384_mul_limbs" "p384_mul"
def p384AddLimbsFn : Fn := mkP384LimbsFn "p384_add_limbs" "p384_add"
def p384SubLimbsFn : Fn := mkP384LimbsFn "p384_sub_limbs" "p384_sub"
def c448MulLimbsFn : Fn := mkC448LimbsFn "c448_mul_limbs" "c448_mul"
def c448AddLimbsFn : Fn := mkC448LimbsFn "c448_add_limbs" "c448_add"
def c448SubLimbsFn : Fn := mkC448LimbsFn "c448_sub_limbs" "c448_sub"

def p384C448NativeMod : Module :=
  ⟨[p384MulFn, p384AddFn, p384SubFn, c448MulFn, c448AddFn, c448SubFn,
    p384MulLimbsFn, p384AddLimbsFn, p384SubLimbsFn,
    c448MulLimbsFn, c448AddLimbsFn, c448SubLimbsFn], [], [], []⟩

def p384Abi : NativeAbi := fiatBinAbi 48
def c448Abi : NativeAbi := fiatBinAbi 64
def p384Dom : NativeDom := fiatBinDom 48
def c448Dom : NativeDom := fiatBinDom 64

def p384BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost :=
  fiatBinPost 6 (fun xs => limbsVal xs < P384Curve448Math.p384) Rel

def c448BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost :=
  fiatBinPost 8 C448BoundBV Rel

def p384MulPost : NativePost := p384BinPost p384MulRel
def p384AddPost : NativePost := p384BinPost p384AddRel
def p384SubPost : NativePost := p384BinPost p384SubRel
def c448MulPost : NativePost := c448BinPost c448MulRel
def c448AddPost : NativePost := c448BinPost c448AddRel
def c448SubPost : NativePost := c448BinPost c448SubRel

def p384BinEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 6 (fun xs => limbsVal xs < P384Curve448Math.p384) Rel

def c448BinEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLimbsEnvSpec 8 C448BoundBV Rel

def p384C448NativeEnv : Env :=
  fiatNativeEnv
    [("p384_mul", p384MulSpec), ("p384_add", p384AddSpec), ("p384_sub", p384SubSpec),
     ("c448_mul", c448MulSpec), ("c448_add", c448AddSpec), ("c448_sub", c448SubSpec)]
    []
    [("p384_mul_limbs", p384BinEnvSpec p384MulRel),
     ("p384_add_limbs", p384BinEnvSpec p384AddRel),
     ("p384_sub_limbs", p384BinEnvSpec p384SubRel),
     ("c448_mul_limbs", c448BinEnvSpec c448MulRel),
     ("c448_add_limbs", c448BinEnvSpec c448AddRel),
     ("c448_sub_limbs", c448BinEnvSpec c448SubRel)]
    []

end

/-! ## 2. Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem evalSat_bvVals' (xs : List (BitVec 64)) :
    P384Curve448Math.evalSat (bvVals xs) = limbsVal xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change x.toNat + 2 ^ 64 * P384Curve448Math.evalSat (bvVals rest) =
      x.toNat + 2 ^ 64 * limbsVal rest
    rw [ih]

private theorem wsSubBorrow_eq_subChain64' :
    ∀ (bin : Bool) (as bs : List Nat),
      as.length = bs.length →
      let (ds, bw) := WS.subBorrow WS.bound64 bin as bs
      (ds, bw.toNat) = P384Curve448Math.subChain64 bin.toNat as bs
  | _, [], [], _ => rfl
  | _, [], _ :: _, hl | _, _ :: _, [], hl => by simp at hl
  | bin, a :: as, b :: bs, hl => by
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    let bo := decide (a < b + bin.toNat)
    have ih := wsSubBorrow_eq_subChain64' bo as bs (Nat.succ.inj hl)
    rcases hsb : P384Curve448Math.subBorrow64 bin.toNat a b with ⟨d0, w0⟩
    have hstep : ((a + bo.toNat * 2 ^ 64) - (b + bin.toNat), bo.toNat) = (d0, w0) := by
      rw [← hsb]; dsimp only [bo, P384Curve448Math.subBorrow64]
      by_cases h : b + bin.toNat ≤ a <;>
        simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]
    obtain ⟨hd, hw⟩ := Prod.mk.inj hstep
    dsimp only at ih ⊢
    rcases hws : WS.subBorrow WS.bound64 bo as bs with ⟨ds, bout⟩
    rw [hws] at ih
    simp only [WS.subBorrow, WS.tl_bound64, List.headD, List.tail, hB,
      P384Curve448Math.subChain64, hsb]
    change (((a + bo.toNat * 2 ^ 64) - (b + bin.toNat)) :: (WS.subBorrow WS.bound64 bo as bs).1,
      (WS.subBorrow WS.bound64 bo as bs).2.toNat) = _
    rw [hws, hd, ← hw]; dsimp only; rw [← ih]

private theorem ltP384K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (xs : List (BitVec 64)) (hxs : xs.length = 6)
    (k : Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ w : Arg Val .bool, (w.val = true ↔ limbsVal xs < P384Curve448Math.p384) →
      wp Γ Q X (k w) m) :
    wp Γ Q X (ltP384K xs k) m := by
  unfold ltP384K
  refine subBorrowK_spec (xs.map Arg.var) p384Limbs6BV (.imm false) _ fun ds w _ hsub => ?_
  refine hk w ?_
  have hmap : argVals (xs.map Arg.var) = bvVals xs := by
    induction xs with | nil => rfl | cons x r _ => simp [argVals, bvVals]
  have hp6 : argVals (p384Limbs6BV (V := Val)) = P384Curve448Math.p384Limbs := by decide
  have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
  rw [hf, hmap, hp6] at hsub
  have hchain := wsSubBorrow_eq_subChain64' false (bvVals xs) P384Curve448Math.p384Limbs
    (by simp [bvVals, hxs, P384Curve448Math.p384Limbs])
  rw [hsub] at hchain
  dsimp only [Bool.toNat_false] at hchain
  have hiff := P384Curve448Math.subChain64_borrow_iff
    (by have hw := limbs64_bvVals hxs; exact ⟨hw.1, hw.2⟩)
    P384Curve448Math.limbs64_p384Limbs
  rw [show (P384Curve448Math.subChain64 0 (bvVals xs) P384Curve448Math.p384Limbs).2 = w.val.toNat
      by rw [← hchain], P384Curve448Math.evalSat_p384Limbs, evalSat_bvVals'] at hiff
  cases hw : w.val
  · have hge := hiff.mp (by simp [hw])
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by omega⟩
  · have hlt : limbsVal xs < P384Curve448Math.p384 := by
      rcases Nat.lt_or_ge (limbsVal xs) P384Curve448Math.p384 with h | h
      · exact h
      · have h0 := hiff.mpr h; simp [hw] at h0
    exact ⟨fun _ => hlt, fun _ => rfl⟩

private theorem p384BinLimbs_wp (Γ : Env) (name callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCore : ∀ args m Q,
      binDisjointSpec 6
        (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
        Rel args m Q (fun _ _ _ _ => False) →
      Γ callee [i64, i64, i64] [] args m Q (fun _ _ _ _ => False)) :
    ∀ args m Q X, p384BinEnvSpec Rel args m Q X →
      Func.wp Γ (mkP384LimbsFn name callee).body args m Q X :=
  fiatBinGuardLimbs_wp Γ 6 (by decide) callee
    (fun p k => loadNK 6 p fun xs => ltP384K xs k)
    (fun xs => limbsVal xs < P384Curve448Math.p384)
    (fun _ hlen hm hk => loadNK_spec hlen hm <| ltP384K_spec _ hlen _ hk)
    Rel hCore

private theorem c448BoundBV_iff_le {xs : List (BitVec 64)} (hxs : xs.length = 8) :
    (∀ x ∈ xs, x.toNat ≤ c448Hi57BV.toNat) ↔ C448BoundBV xs := by
  have hhi : c448Hi57BV.toNat = 2 ^ 57 - 1 := by decide
  refine ⟨fun hle => ⟨by simp [bvVals, hxs], fun v hv => ?_⟩, fun ⟨_, hb⟩ x hx => ?_⟩
  · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := hle x hx; omega
  · have := hb x.toNat (List.mem_map.mpr ⟨x, hx, rfl⟩); omega

private theorem p384MulLimbs_wf : Fn.Wf p384MulLimbsFn := by t_wf_reify
private theorem p384AddLimbs_wf : Fn.Wf p384AddLimbsFn := by t_wf_reify
private theorem p384SubLimbs_wf : Fn.Wf p384SubLimbsFn := by t_wf_reify
private theorem c448MulLimbs_wf : Fn.Wf c448MulLimbsFn := by t_wf_reify
private theorem c448AddLimbs_wf : Fn.Wf c448AddLimbsFn := by t_wf_reify
private theorem c448SubLimbs_wf : Fn.Wf c448SubLimbsFn := by t_wf_reify
private theorem p384C448NativeMod_acyclic : p384C448NativeMod.checkAcyclic = true := by
  t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 12-function `p384C448NativeMod` unit (`<= std3`). -/
theorem p384C448NativeMod_ok : ModuleOk p384C448NativeEnv p384C448NativeMod :=
  Module.moduleOk_of_checkAcyclic p384C448NativeMod_acyclic
    (fun _ h => by
      simp only [p384C448NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p384Mul_wf
      · exact p384Add_wf
      · exact p384Sub_wf
      · exact c448Mul_wf
      · exact c448Add_wf
      · exact c448Sub_wf
      · exact p384MulLimbs_wf
      · exact p384AddLimbs_wf
      · exact p384SubLimbs_wf
      · exact c448MulLimbs_wf
      · exact c448AddLimbs_wf
      · exact c448SubLimbs_wf)
    (fun _ h xs m Q X hc => by
      simp only [p384C448NativeMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p384_mul_correct p384C448NativeEnv xs m Q X hc
      · exact p384_add_correct p384C448NativeEnv xs m Q X hc
      · exact p384_sub_correct p384C448NativeEnv xs m Q X hc
      · exact c448_mul_correct p384C448NativeEnv xs m Q X hc
      · exact c448_add_correct p384C448NativeEnv xs m Q X hc
      · exact c448_sub_correct p384C448NativeEnv xs m Q X hc
      · exact p384BinLimbs_wp p384C448NativeEnv "p384_mul_limbs" "p384_mul" p384MulRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact p384BinLimbs_wp p384C448NativeEnv "p384_add_limbs" "p384_add" p384AddRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact p384BinLimbs_wp p384C448NativeEnv "p384_sub_limbs" "p384_sub" p384SubRel
          (fun _ _ _ h => Or.inl h) xs m Q X hc
      · exact fiatBinLeLimbs_envWp p384C448NativeEnv 8 (by decide) "c448_mul" c448Hi57BV
          C448BoundBV (fun _ => c448BoundBV_iff_le) c448MulRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinLeLimbs_envWp p384C448NativeEnv 8 (by decide) "c448_add" c448Hi57BV
          C448BoundBV (fun _ => c448BoundBV_iff_le) c448AddRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc
      · exact fiatBinLeLimbs_envWp p384C448NativeEnv 8 (by decide) "c448_sub" c448Hi57BV
          C448BoundBV (fun _ => c448BoundBV_iff_le) c448SubRel (fun _ _ _ h => Or.inl h)
          xs m Q X hc)

end

@[expose] public section

def p384C448Unit : QbeUnit :=
  ⟨p384C448NativeMod, p384C448NativeEnv, p384C448NativeMod_ok⟩

end

public section

theorem p384Mul_callSpec : QbeCallSpec p384C448Unit "p384_mul_limbs" p384Abi p384Dom p384MulPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384MulRel) 6 p384MulLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, p384MulLimbsFn, mkP384LimbsFn]) (fun _ _ _ _ h => h)

theorem p384Add_callSpec : QbeCallSpec p384C448Unit "p384_add_limbs" p384Abi p384Dom p384AddPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384AddRel) 6 p384AddLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, p384AddLimbsFn, mkP384LimbsFn]) (fun _ _ _ _ h => h)

theorem p384Sub_callSpec : QbeCallSpec p384C448Unit "p384_sub_limbs" p384Abi p384Dom p384SubPost :=
  fiatBinLimbs_callSpec_of_unit (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384SubRel) 6 p384SubLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, p384SubLimbsFn, mkP384LimbsFn]) (fun _ _ _ _ h => h)

theorem c448Mul_callSpec : QbeCallSpec p384C448Unit "c448_mul_limbs" c448Abi c448Dom c448MulPost :=
  fiatBinLimbs_callSpec_of_unit 8 c448MulLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, c448MulLimbsFn, mkC448LimbsFn]) (fun _ _ _ _ h => h)

theorem c448Add_callSpec : QbeCallSpec p384C448Unit "c448_add_limbs" c448Abi c448Dom c448AddPost :=
  fiatBinLimbs_callSpec_of_unit 8 c448AddLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, c448AddLimbsFn, mkC448LimbsFn]) (fun _ _ _ _ h => h)

theorem c448Sub_callSpec : QbeCallSpec p384C448Unit "c448_sub_limbs" c448Abi c448Dom c448SubPost :=
  fiatBinLimbs_callSpec_of_unit 8 c448SubLimbsFn.body
    (by simp [p384C448Unit, p384C448NativeMod, c448SubLimbsFn, mkC448LimbsFn]) (fun _ _ _ _ h => h)

end

@[expose] public section

def p384MulProc : NativeProc :=
  ⟨p384C448Unit, "p384_mul_limbs", p384Abi, p384Dom, p384MulPost, p384Mul_callSpec⟩
def p384AddProc : NativeProc :=
  ⟨p384C448Unit, "p384_add_limbs", p384Abi, p384Dom, p384AddPost, p384Add_callSpec⟩
def p384SubProc : NativeProc :=
  ⟨p384C448Unit, "p384_sub_limbs", p384Abi, p384Dom, p384SubPost, p384Sub_callSpec⟩
def c448MulProc : NativeProc :=
  ⟨p384C448Unit, "c448_mul_limbs", c448Abi, c448Dom, c448MulPost, c448Mul_callSpec⟩
def c448AddProc : NativeProc :=
  ⟨p384C448Unit, "c448_add_limbs", c448Abi, c448Dom, c448AddPost, c448Add_callSpec⟩
def c448SubProc : NativeProc :=
  ⟨p384C448Unit, "c448_sub_limbs", c448Abi, c448Dom, c448SubPost, c448Sub_callSpec⟩

/-- Arch-parametric dual-ISA (`x86-64` & `AArch64`) `Realization byteSem` certificate bundle for
`p384C448Unit`, extending `Kit.DualArchCert`. -/
structure DualArchP384C448Cert (x64Sem arm64Sem : NativeSem) extends
    DualArchCert x64Sem arm64Sem p384C448Unit where
  hx64P384Mul : "p384_mul_limbs" ∈ x64Real.exports
  hx64P384Add : "p384_add_limbs" ∈ x64Real.exports
  hx64P384Sub : "p384_sub_limbs" ∈ x64Real.exports
  hx64C448Mul : "c448_mul_limbs" ∈ x64Real.exports
  hx64C448Add : "c448_add_limbs" ∈ x64Real.exports
  hx64C448Sub : "c448_sub_limbs" ∈ x64Real.exports
  harmP384Mul : "p384_mul_limbs" ∈ arm64Real.exports
  harmP384Add : "p384_add_limbs" ∈ arm64Real.exports
  harmP384Sub : "p384_sub_limbs" ∈ arm64Real.exports
  harmC448Mul : "c448_mul_limbs" ∈ arm64Real.exports
  harmC448Add : "c448_add_limbs" ∈ arm64Real.exports
  harmC448Sub : "c448_sub_limbs" ∈ arm64Real.exports

end

public section

theorem p384Dom_sized48 (a b : Nat) :
    p384Dom (sizedInputs #[SizedBytes.ofNat 48 a, SizedBytes.ofNat 48 b]) = true :=
  fiatBinDom_sized 48 48 (SizedBytes.ofNat 48 a) (SizedBytes.ofNat 48 b) rfl rfl (by decide)

theorem c448Dom_sized64 (a b : Nat) :
    c448Dom (sizedInputs #[SizedBytes.ofNat 64 a, SizedBytes.ofNat 64 b]) = true :=
  fiatBinDom_sized 64 64 (SizedBytes.ofNat 64 a) (SizedBytes.ofNat 64 b) rfl rfl (by decide)

theorem DualArchP384C448Cert.p384_mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384Dom "p384_mul_limbs" p384Abi p384MulPost ∧
    c.arm64Real.image.Spec arm64Sem p384Dom "p384_mul_limbs" p384Abi p384MulPost :=
  c.dual_spec c.hx64P384Mul c.harmP384Mul p384Mul_callSpec

theorem DualArchP384C448Cert.p384_add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384Dom "p384_add_limbs" p384Abi p384AddPost ∧
    c.arm64Real.image.Spec arm64Sem p384Dom "p384_add_limbs" p384Abi p384AddPost :=
  c.dual_spec c.hx64P384Add c.harmP384Add p384Add_callSpec

theorem DualArchP384C448Cert.p384_sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384Dom "p384_sub_limbs" p384Abi p384SubPost ∧
    c.arm64Real.image.Spec arm64Sem p384Dom "p384_sub_limbs" p384Abi p384SubPost :=
  c.dual_spec c.hx64P384Sub c.harmP384Sub p384Sub_callSpec

theorem DualArchP384C448Cert.c448_mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_mul_limbs" c448Abi c448MulPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_mul_limbs" c448Abi c448MulPost :=
  c.dual_spec c.hx64C448Mul c.harmC448Mul c448Mul_callSpec

theorem DualArchP384C448Cert.c448_add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_add_limbs" c448Abi c448AddPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_add_limbs" c448Abi c448AddPost :=
  c.dual_spec c.hx64C448Add c.harmC448Add c448Add_callSpec

theorem DualArchP384C448Cert.c448_sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_sub_limbs" c448Abi c448SubPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_sub_limbs" c448Abi c448SubPost :=
  c.dual_spec c.hx64C448Sub c.harmC448Sub c448Sub_callSpec

theorem DualArchP384C448Cert.p384_mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_mul_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_mul_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384MulPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384MulRel) 6 c.p384_mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

theorem DualArchP384C448Cert.p384_add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_add_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_add_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384AddPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384AddRel) 6 c.p384_add_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

theorem DualArchP384C448Cert.p384_sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_sub_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_sub_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384SubPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq (InPred := fun xs => limbsVal xs < P384Curve448Math.p384)
    (Rel := p384SubRel) 6 c.p384_sub_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

theorem DualArchP384C448Cert.c448_mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_mul_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_mul_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448MulPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq 8 c.c448_mul_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

theorem DualArchP384C448Cert.c448_add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_add_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_add_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448AddPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq 8 c.c448_add_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

theorem DualArchP384C448Cert.c448_sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_sub_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_sub_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448SubPost ins obsX :=
  DualArchCert.fiatBin_cross_arch_eq 8 c.c448_sub_dual_spec hdom hrX hrA
    (fun _ _ _ _ _ _ h1 h2 _ _ => limbs_eq_of_map_toNat (h1.1.trans h2.1.symm))

end

end LeanQbe.T.Examples.FiatCrypto.P384Curve448
