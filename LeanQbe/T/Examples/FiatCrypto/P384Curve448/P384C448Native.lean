module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448Spec
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Dual-Arch Bundle for P-384 & Curve448 (`P384C448Native`)

Portable, ISA-free (`0` Amd64/Arm64 imports, `<= std3`) byte-buffer wrappers and `QbeUnit`
packaging for both wide-limb curves:
- P-384 `6×64` (`p384_{mul,add,sub}_limbs`): validate `48`-byte lengths and `< p384` bounds via
  `SatK.subBorrowK` before invoking branch-free `p384_{mul,add,sub}`.
- Curve448 `8×56` (`c448_{mul,add,sub}_limbs`): validate `64`-byte lengths and `< 2^57` per-limb
  bounds via `Kit.checkLimbsLeK` before invoking branch-free `c448_{mul,add,sub}`.
- `p384C448Unit : QbeUnit`, 6 `NativeProc`s, and `DualArchP384C448Cert` proving dual-arch
  `CodeImage.Spec` and byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P384Curve448

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.WideMath

@[expose] public section

/-! ## 1. Byte-Buffer Wrappers (`p384_*_limbs`, `c448_*_limbs`) & Native Contracts -/

/-- Upper bound `2^57 - 1` as a 64-bit word for `checkLimbsLeK`. -/
def c448Hi57BV : BitVec 64 := 0x1ffffffffffffff#64

/-- Constant-time 6-limb `< p384` comparison via `SatK.subBorrowK`. -/
def ltP384K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xs : List (V i64)) (k : Arg V .bool → Expr V L rs) : Expr V L rs :=
  subBorrowK (xs.map Arg.var) p384Limbs6BV (.imm false) fun _ w => k w

/-- Generic 48-byte `< p384`-checked wrapper around a binary `p384_*` core kernel. -/
def mkP384LimbsFn (name callee : Sym) : Fn :=
  ⟨name, [i64, i64, i64, i64, i64], [i64], fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (.eq i64) (.var alen, .imm 48#64, ())) fun (oka, ()) =>
      .jnz (.var oka)
        (.let_ (Op.mk (.eq i64) (.var blen, .imm 48#64, ())) fun (okb, ()) =>
          .jnz (.var okb)
            (loadNK 6 pa fun as =>
              ltP384K as fun lta =>
                .jnz lta
                  (loadNK 6 pb fun bs =>
                    ltP384K bs fun ltb =>
                      .jnz ltb
                        (.call (as := [i64, i64, i64]) (bs := []) callee
                          (.var out, .var pa, .var pb, ()) fun _ => .ret (.imm 1#64, ()))
                        (.ret (.imm 0#64, ())))
                  (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
        (.ret (.imm 0#64, ()))⟩

/-- Generic 64-byte `< 2^57`-checked wrapper around a binary `c448_*` core kernel. -/
def mkC448LimbsFn (name callee : Sym) : Fn :=
  ⟨name, [i64, i64, i64, i64, i64], [i64], fun {_ _} (out, pa, alen, pb, blen, ()) =>
    .let_ (Op.mk (.eq i64) (.var alen, .imm 64#64, ())) fun (oka, ()) =>
      .jnz (.var oka)
        (.let_ (Op.mk (.eq i64) (.var blen, .imm 64#64, ())) fun (okb, ()) =>
          .jnz (.var okb)
            (loadNK 8 pa fun as =>
              checkLimbsLeK c448Hi57BV as fun ba =>
                .jnz (.var ba)
                  (loadNK 8 pb fun bs =>
                    checkLimbsLeK c448Hi57BV bs fun bb =>
                      .jnz (.var bb)
                        (.call (as := [i64, i64, i64]) (bs := []) callee
                          (.var out, .var pa, .var pb, ()) fun _ => .ret (.imm 1#64, ()))
                        (.ret (.imm 0#64, ())))
                  (.ret (.imm 0#64, ())))
            (.ret (.imm 0#64, ())))
        (.ret (.imm 0#64, ()))⟩

def p384MulLimbsFn : Fn := mkP384LimbsFn "p384_mul_limbs" "p384_mul"
def p384AddLimbsFn : Fn := mkP384LimbsFn "p384_add_limbs" "p384_add"
def p384SubLimbsFn : Fn := mkP384LimbsFn "p384_sub_limbs" "p384_sub"
def c448MulLimbsFn : Fn := mkC448LimbsFn "c448_mul_limbs" "c448_mul"
def c448AddLimbsFn : Fn := mkC448LimbsFn "c448_add_limbs" "c448_add"
def c448SubLimbsFn : Fn := mkC448LimbsFn "c448_sub_limbs" "c448_sub"

/-- 12-function module bundling the 6 core wide-limb kernels and their 6 `NativeProc` wrappers. -/
def p384C448NativeMod : Module :=
  ⟨[p384MulFn, p384AddFn, p384SubFn, c448MulFn, c448AddFn, c448SubFn,
    p384MulLimbsFn, p384AddLimbsFn, p384SubLimbsFn,
    c448MulLimbsFn, c448AddLimbsFn, c448SubLimbsFn], [], []⟩

/-- Binary 48-byte C ABI `(out, pa, alen, pb, blen) -> rc` for P-384 `6×64`. -/
def p384Abi : NativeAbi := fiatBinAbi 48

/-- Binary 64-byte C ABI `(out, pa, alen, pb, blen) -> rc` for Curve448 `8×56`. -/
def c448Abi : NativeAbi := fiatBinAbi 64

/-- Arena domain for P-384 `6×64` wrappers. -/
def p384Dom : NativeDom := fiatBinDom 48

/-- Arena domain for Curve448 `8×56` wrappers. -/
def c448Dom : NativeDom := fiatBinDom 64

/-- Parameterized byte-level postcondition for P-384 `6×64` binary wrappers. -/
def p384BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 48 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 48 0) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 48 ∧ ins[1].length = 48 ∧
      littleEndian ins[0] < P384Curve448Math.p384 ∧
      littleEndian ins[1] < P384Curve448Math.p384)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 48 ∧ ins[1].length = 48 ∧
    littleEndian ins[0] < P384Curve448Math.p384 ∧
    littleEndian ins[1] < P384Curve448Math.p384 ∧
    Rel (decodeLimbs64 6 ins[0]) (decodeLimbs64 6 ins[1]) (decodeLimbs64 6 obs.outs[0]!))

/-- Parameterized byte-level postcondition for Curve448 `8×56` binary wrappers. -/
def c448BinPost (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 64 0) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 64 ∧ ins[1].length = 64 ∧
      C448BoundBV (decodeLimbs64 8 ins[0]) ∧ C448BoundBV (decodeLimbs64 8 ins[1]))) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 64 ∧ ins[1].length = 64 ∧
    C448BoundBV (decodeLimbs64 8 ins[0]) ∧ C448BoundBV (decodeLimbs64 8 ins[1]) ∧
    Rel (decodeLimbs64 8 ins[0]) (decodeLimbs64 8 ins[1]) (decodeLimbs64 8 obs.outs[0]!))

def p384MulPost : NativePost := p384BinPost p384MulRel
def p384AddPost : NativePost := p384BinPost p384AddRel
def p384SubPost : NativePost := p384BinPost p384SubRel
def c448MulPost : NativePost := c448BinPost c448MulRel
def c448AddPost : NativePost := c448BinPost c448AddRel
def c448SubPost : NativePost := c448BinPost c448SubRel

/-- Parameterized environment specification for P-384 `6×64` binary wrappers. -/
def p384BinEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 48 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 48 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 48 0) →
        (rc = 1#64 ↔
          in0.length = 48 ∧ in1.length = 48 ∧
          littleEndian in0 < P384Curve448Math.p384 ∧
          littleEndian in1 < P384Curve448Math.p384) →
        (rc = 1#64 → Rel (decodeLimbs64 6 in0) (decodeLimbs64 6 in1) (decodeLimbs64 6 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

/-- Parameterized environment specification for Curve448 `8×56` binary wrappers. -/
def c448BinEnvSpec (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 64 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 64 → (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 64 0) →
        (rc = 1#64 ↔
          in0.length = 64 ∧ in1.length = 64 ∧
          C448BoundBV (decodeLimbs64 8 in0) ∧ C448BoundBV (decodeLimbs64 8 in1)) →
        (rc = 1#64 → Rel (decodeLimbs64 8 in0) (decodeLimbs64 8 in1) (decodeLimbs64 8 outBs)) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' → Q (rc, ()) m'

/-- Contract environment for `p384C448NativeMod`. -/
def p384C448NativeEnv : Env
  | "p384_mul",       [.bits 64, .bits 64, .bits 64], [] => p384MulSpec
  | "p384_add",       [.bits 64, .bits 64, .bits 64], [] => p384AddSpec
  | "p384_sub",       [.bits 64, .bits 64, .bits 64], [] => p384SubSpec
  | "c448_mul",       [.bits 64, .bits 64, .bits 64], [] => c448MulSpec
  | "c448_add",       [.bits 64, .bits 64, .bits 64], [] => c448AddSpec
  | "c448_sub",       [.bits 64, .bits 64, .bits 64], [] => c448SubSpec
  | "p384_mul_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384BinEnvSpec p384MulRel
  | "p384_add_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384BinEnvSpec p384AddRel
  | "p384_sub_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      p384BinEnvSpec p384SubRel
  | "c448_mul_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      c448BinEnvSpec c448MulRel
  | "c448_add_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      c448BinEnvSpec c448AddRel
  | "c448_sub_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      c448BinEnvSpec c448SubRel
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Generic Wrapper WP Proofs, `ModuleOk`, `QbeUnit`, & `NativeProc`s -/

public section

private theorem limbsVal_decodeLimbs64_48 {bs : List UInt8} (hlen : bs.length = 48) :
    limbsVal (decodeLimbs64 6 bs) = littleEndian bs := by
  have hb := bytes64_decodeLimbs64 6 bs hlen
  have hl := littleEndian_bytes64 (decodeLimbs64 6 bs)
  rw [hb] at hl; exact hl.symm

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
  | _, [], _ :: _, hl => by simp at hl
  | _, _ :: _, [], hl => by simp at hl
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
    induction xs with
    | nil => rfl
    | cons x r _ => simp [argVals, bvVals]
  have hp6 : argVals (p384Limbs6BV (V := Val)) = P384Curve448Math.p384Limbs := by decide
  have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
  rw [hf, hmap, hp6] at hsub
  have hchain := wsSubBorrow_eq_subChain64' false (bvVals xs) P384Curve448Math.p384Limbs
    (by simp [bvVals, hxs, P384Curve448Math.p384Limbs])
  rw [hsub] at hchain
  dsimp only [Bool.toNat_false] at hchain
  have hbw : (P384Curve448Math.subChain64 0 (bvVals xs) P384Curve448Math.p384Limbs).2 =
      w.val.toNat := by rw [← hchain]
  have hiff := P384Curve448Math.subChain64_borrow_iff
    (by have hw := limbs64_bvVals hxs; exact ⟨hw.1, hw.2⟩)
    P384Curve448Math.limbs64_p384Limbs
  rw [hbw, P384Curve448Math.evalSat_p384Limbs, evalSat_bvVals'] at hiff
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
    (hCore : ∀ args m Q X,
      binAllLayoutsSpec 6
        (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
        Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, p384BinEnvSpec Rel args m Q X →
      Func.wp Γ (mkP384LimbsFn name callee).body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, mkP384LimbsFn]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 48 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 48 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 6 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 6 (by decide) hlen1
      have hvalA := limbsVal_decodeLimbs64_48 hlen0
      have hvalB := limbsVal_decodeLimbs64_48 hlen1
      let as := decodeLimbs64 6 in0
      let bs := decodeLimbs64 6 in1
      have has : as.length = 6 := decodeLimbs64_length 6 in0
      have hbs : bs.length = 6 := decodeLimbs64_length 6 in1
      let out0 : List (BitVec 64) := List.replicate 6 0#64
      have hout0 : out0.length = 6 := List.length_replicate
      have hAtOut : Eq ((List.replicate 48 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      refine loadNK_spec has (R := array64 out out0 ⋆ array64 pb bs ⋆ R) (sep_ac hm') ?_
      refine ltP384K_spec as has _ fun wA hwA => ?_
      dsimp only [wp]
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haLt : limbsVal as < P384Curve448Math.p384 := hwA.mp hta
        refine loadNK_spec hbs (R := array64 out out0 ⋆ array64 pa as ⋆ R) (sep_ac hm') ?_
        refine ltP384K_spec bs hbs _ fun wB hwB => ?_
        dsimp only [wp]
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbLt : limbsVal bs < P384Curve448Math.p384 := hwB.mp htb
          dsimp only [wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCore (out, pa, pb, ()) m _ _
            (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, ⟨haLt, hbLt⟩, hm',
              fun rs m' hrs hrel hm'' => ?_⟩),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 6 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, hvalA ▸ haLt, hvalB ▸ hbLt⟩, fun _ => rfl⟩
            (fun _ => by rw [hdecRs]; exact hrel) hmOut
        · have hbGe : ¬ littleEndian in1 < P384Curve448Math.p384 := by
            rw [← hvalB]; intro h; have h1 := hwB.mpr h; rw [htb] at h1
            exact Bool.false_ne_true h1
          exact hQ 0#64 (List.replicate 48 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbGe⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haGe : ¬ littleEndian in0 < P384Curve448Math.p384 := by
          rw [← hvalA]; intro h; have h1 := hwA.mpr h; rw [hta] at h1
          exact Bool.false_ne_true h1
        exact hQ 0#64 (List.replicate 48 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h haGe⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 48 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 48 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 48 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 48 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

private theorem c448BoundBV_iff_le {xs : List (BitVec 64)} (hxs : xs.length = 8) :
    C448BoundBV xs ↔ ∀ x ∈ xs, x.toNat ≤ c448Hi57BV.toNat := by
  have hhi : c448Hi57BV.toNat = 2 ^ 57 - 1 := by decide
  constructor
  · intro ⟨_, hb⟩ x hx
    have hlt := hb x.toNat (List.mem_map.mpr ⟨x, hx, rfl⟩)
    omega
  · intro hle
    refine ⟨by simp [bvVals, hxs], fun v hv => ?_⟩
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    have := hle x hx
    omega

private theorem c448BinLimbs_wp (Γ : Env) (name callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hCore : ∀ args m Q X,
      binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) Rel args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, c448BinEnvSpec Rel args m Q X →
      Func.wp Γ (mkC448LimbsFn name callee).body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, mkC448LimbsFn]; t_wp_unfold
  refine ⟨fun hoka => ?_, fun hoka => ?_⟩
  · have hlen0 : in0.length = 64 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
    refine ⟨fun hokb => ?_, fun hokb => ?_⟩
    · have hlen1 : in1.length = 64 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hokb
      have hAtA := eq_At_to_array64_n (p := pa) 8 (by decide) hlen0
      have hAtB := eq_At_to_array64_n (p := pb) 8 (by decide) hlen1
      let as := decodeLimbs64 8 in0
      let bs := decodeLimbs64 8 in1
      have has : as.length = 8 := decodeLimbs64_length 8 in0
      have hbs : bs.length = 8 := decodeLimbs64_length 8 in1
      let out0 : List (BitVec 64) := List.replicate 8 0#64
      have hout0 : out0.length = 8 := List.length_replicate
      have hAtOut : Eq ((List.replicate 64 0).At out) = array64 out out0 := by
        rw [array64_eq_bytes64_At out out0 (by simp [out0]), bytes64_replicate_zero]
      have hm' : (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
        rw [← hAtA, ← hAtB, ← hAtOut]; exact sep_ac hm
      refine loadNK_spec has (R := array64 out out0 ⋆ array64 pb bs ⋆ R) (sep_ac hm') ?_
      refine checkLimbsLeK_spec c448Hi57BV as _ fun bA hbA => ?_
      dsimp only [wp]
      refine ⟨fun hta => ?_, fun hta => ?_⟩
      · have haBnd : C448BoundBV as := (c448BoundBV_iff_le has).mpr (hbA.mp hta)
        refine loadNK_spec hbs (R := array64 out out0 ⋆ array64 pa as ⋆ R) (sep_ac hm') ?_
        refine checkLimbsLeK_spec c448Hi57BV bs _ fun bB hbB => ?_
        dsimp only [wp]
        refine ⟨fun htb => ?_, fun htb => ?_⟩
        · have hbBnd : C448BoundBV bs := (c448BoundBV_iff_le hbs).mpr (hbB.mp htb)
          dsimp only [wp, vals, Arg.val]
          refine ⟨_, fun _ _ _ _ => False, hCore (out, pa, pb, ()) m _ _
            (Or.inl ⟨as, bs, out0, R, has, hbs, hout0, ⟨haBnd, hbBnd⟩, hm',
              fun rs m' hrs hrel hm'' => ?_⟩),
            fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
          have hAtRs : array64 out rs = Eq ((bytes64 rs).At out) :=
            array64_eq_bytes64_At out rs (by omega)
          have hmOut : (Eq ((bytes64 rs).At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' := by
            rw [hAtRs, ← hAtA, ← hAtB] at hm''; exact hm''
          have hdecRs : decodeLimbs64 8 (bytes64 rs) = rs := by
            simpa [hrs] using decodeLimbs64_bytes64 rs
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
            (fun h => absurd h (by decide))
            ⟨fun _ => ⟨hlen0, hlen1, haBnd, hbBnd⟩, fun _ => rfl⟩
            (fun _ => by rw [hdecRs]; exact hrel) hmOut
        · have hbNot : ¬ C448BoundBV bs := fun h => by
            have h1 := hbB.mpr ((c448BoundBV_iff_le hbs).mp h)
            exact Bool.false_ne_true (htb.symm.trans h1)
          exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
            ⟨fun h => absurd h (by decide), fun ⟨_, _, _, h⟩ => absurd h hbNot⟩
            (fun h => absurd h (by decide)) (sep_ac hm)
      · have haNot : ¬ C448BoundBV as := fun h => by
          have h1 := hbA.mpr ((c448BoundBV_iff_le has).mp h)
          exact Bool.false_ne_true (hta.symm.trans h1)
        exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h haNot⟩
          (fun h => absurd h (by decide)) (sep_ac hm)
    · have hne1 : in1.length ≠ 64 := fun h => hokb ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
      exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h hne1⟩
        (fun h => absurd h (by decide)) (sep_ac hm)
  · have hne0 : in0.length ≠ 64 := fun h => hoka ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
    exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl) (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
      (fun h => absurd h (by decide)) (sep_ac hm)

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
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact p384BinLimbs_wp p384C448NativeEnv "p384_add_limbs" "p384_add" p384AddRel
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact p384BinLimbs_wp p384C448NativeEnv "p384_sub_limbs" "p384_sub" p384SubRel
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact c448BinLimbs_wp p384C448NativeEnv "c448_mul_limbs" "c448_mul" c448MulRel
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact c448BinLimbs_wp p384C448NativeEnv "c448_add_limbs" "c448_add" c448AddRel
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact c448BinLimbs_wp p384C448NativeEnv "c448_sub_limbs" "c448_sub" c448SubRel
          (fun _ _ _ _ h => h) xs m Q X hc)

end

@[expose] public section

/-- Verified arch-free `QbeUnit` exporting all 6 core wide-limb kernels and 6 wrappers. -/
def p384C448Unit : QbeUnit :=
  ⟨p384C448NativeMod, p384C448NativeEnv, p384C448NativeMod_ok⟩

end

public section

private theorem p384Bin_callSpec (name callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : mkP384LimbsFn name callee ∈ p384C448Unit.mod.fns)
    (hCore : ∀ args m Q X,
      binAllLayoutsSpec 6
        (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
        Rel args m Q X →
      p384C448Unit.env callee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec p384C448Unit name p384Abi p384Dom (p384BinPost Rel) := by
  refine ⟨(mkP384LimbsFn name callee).body, hmem,
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine p384BinLimbs_wp p384C448Unit.env name callee Rel hCore _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 48)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [p384Abi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]; exact ⟨h1, h2, h3, h4, hrel hrc⟩⟩

private theorem c448Bin_callSpec (name callee : Sym)
    (Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop)
    (hmem : mkC448LimbsFn name callee ∈ p384C448Unit.mod.fns)
    (hCore : ∀ args m Q X,
      binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) Rel args m Q X →
      p384C448Unit.env callee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec p384C448Unit name c448Abi c448Dom (c448BinPost Rel) := by
  refine ⟨(mkC448LimbsFn name callee).body, hmem,
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  obtain ⟨p0, b0, p1, b1, inRest, p2, b2, rfl, rfl, hlen0, hlen1, ⟨_, hb0, hb1⟩, _, hm'⟩ :=
    arena_unpack_2_1 hdom hin hscr hm
  refine c448BinLimbs_wp p384C448Unit.env name callee Rel hCore _ m _ _
    ⟨b0, b1, arenaMem inRest, hlen0, hlen1, hm', rfl, rfl,
      fun rc outBs m' hlen h01 h0eq hiff hrel hmOut => ?_⟩
  have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 64)] #[outBs] := by
    simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmOut
    have hr := arenaReadsOuts_single_at (b := b2) (by rw [hlen]; decide)
      (sep_ac hmOut : (Eq (outBs.At p2) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m')
    rwa [hlen] at hr
  refine ⟨#[outBs], by simpa [c448Abi, fiatBinAbi, NativeAbi.ofArgs] using hro,
    rfl, hlen, h01, h0eq, fun _ => by rw [← hb0, ← hb1]; exact hiff,
    fun hrc _ => by
      have ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
      rw [← hb0, ← hb1]; exact ⟨h1, h2, h3, h4, hrel hrc⟩⟩

theorem p384Mul_callSpec :
    QbeCallSpec p384C448Unit "p384_mul_limbs" p384Abi p384Dom p384MulPost :=
  p384Bin_callSpec "p384_mul_limbs" "p384_mul" p384MulRel
    (by simp [p384C448Unit, p384C448NativeMod, p384MulLimbsFn]) (fun _ _ _ _ h => h)

theorem p384Add_callSpec :
    QbeCallSpec p384C448Unit "p384_add_limbs" p384Abi p384Dom p384AddPost :=
  p384Bin_callSpec "p384_add_limbs" "p384_add" p384AddRel
    (by simp [p384C448Unit, p384C448NativeMod, p384AddLimbsFn]) (fun _ _ _ _ h => h)

theorem p384Sub_callSpec :
    QbeCallSpec p384C448Unit "p384_sub_limbs" p384Abi p384Dom p384SubPost :=
  p384Bin_callSpec "p384_sub_limbs" "p384_sub" p384SubRel
    (by simp [p384C448Unit, p384C448NativeMod, p384SubLimbsFn]) (fun _ _ _ _ h => h)

theorem c448Mul_callSpec :
    QbeCallSpec p384C448Unit "c448_mul_limbs" c448Abi c448Dom c448MulPost :=
  c448Bin_callSpec "c448_mul_limbs" "c448_mul" c448MulRel
    (by simp [p384C448Unit, p384C448NativeMod, c448MulLimbsFn]) (fun _ _ _ _ h => h)

theorem c448Add_callSpec :
    QbeCallSpec p384C448Unit "c448_add_limbs" c448Abi c448Dom c448AddPost :=
  c448Bin_callSpec "c448_add_limbs" "c448_add" c448AddRel
    (by simp [p384C448Unit, p384C448NativeMod, c448AddLimbsFn]) (fun _ _ _ _ h => h)

theorem c448Sub_callSpec :
    QbeCallSpec p384C448Unit "c448_sub_limbs" c448Abi c448Dom c448SubPost :=
  c448Bin_callSpec "c448_sub_limbs" "c448_sub" c448SubRel
    (by simp [p384C448Unit, p384C448NativeMod, c448SubLimbsFn]) (fun _ _ _ _ h => h)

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
`p384C448Unit` (all 6 wide-limb P-384 and Curve448 operations). -/
structure DualArchP384C448Cert (x64Sem arm64Sem : NativeSem) where
  hx64Arch : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real : Realization x64Sem p384C448Unit
  arm64Real : Realization arm64Sem p384C448Unit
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
  ⟨c.x64Real.lift c.hx64P384Mul p384Mul_callSpec, c.arm64Real.lift c.harmP384Mul p384Mul_callSpec⟩

theorem DualArchP384C448Cert.p384_add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384Dom "p384_add_limbs" p384Abi p384AddPost ∧
    c.arm64Real.image.Spec arm64Sem p384Dom "p384_add_limbs" p384Abi p384AddPost :=
  ⟨c.x64Real.lift c.hx64P384Add p384Add_callSpec, c.arm64Real.lift c.harmP384Add p384Add_callSpec⟩

theorem DualArchP384C448Cert.p384_sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem p384Dom "p384_sub_limbs" p384Abi p384SubPost ∧
    c.arm64Real.image.Spec arm64Sem p384Dom "p384_sub_limbs" p384Abi p384SubPost :=
  ⟨c.x64Real.lift c.hx64P384Sub p384Sub_callSpec, c.arm64Real.lift c.harmP384Sub p384Sub_callSpec⟩

theorem DualArchP384C448Cert.c448_mul_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_mul_limbs" c448Abi c448MulPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_mul_limbs" c448Abi c448MulPost :=
  ⟨c.x64Real.lift c.hx64C448Mul c448Mul_callSpec, c.arm64Real.lift c.harmC448Mul c448Mul_callSpec⟩

theorem DualArchP384C448Cert.c448_add_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_add_limbs" c448Abi c448AddPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_add_limbs" c448Abi c448AddPost :=
  ⟨c.x64Real.lift c.hx64C448Add c448Add_callSpec, c.arm64Real.lift c.harmC448Add c448Add_callSpec⟩

theorem DualArchP384C448Cert.c448_sub_dual_spec {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) :
    c.x64Real.image.Spec x64Sem c448Dom "c448_sub_limbs" c448Abi c448SubPost ∧
    c.arm64Real.image.Spec arm64Sem c448Dom "c448_sub_limbs" c448Abi c448SubPost :=
  ⟨c.x64Real.lift c.hx64C448Sub c448Sub_callSpec, c.arm64Real.lift c.harmC448Sub c448Sub_callSpec⟩

private theorem array_size1_eq {α : Type} [Inhabited α] {a b : Array α}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

private theorem out_bytes_unique_n (n : Nat) {b1 b2 : List UInt8}
    (h1 : b1.length = 8 * n) (h2 : b2.length = 8 * n)
    (hv : bvVals (decodeLimbs64 n b1) = bvVals (decodeLimbs64 n b2)) : b1 = b2 := by
  have hdec := bvVals_inj hv
  rw [← bytes64_decodeLimbs64 n b1 h1, ← bytes64_decodeLimbs64 n b2 h2, hdec]

private theorem obs_eq_of_parts_n (n : Nat) {obsX obsA : NativeObs} {P : Prop}
    (hszX : obsX.outs.size = 1) (hszA : obsA.outs.size = 1)
    (hlenX : obsX.outs[0]!.length = 8 * n) (hlenA : obsA.outs[0]!.length = 8 * n)
    (hrcX : obsX.rc = 0#64 ∨ obsX.rc = 1#64) (hrcA : obsA.rc = 0#64 ∨ obsA.rc = 1#64)
    (h0X : obsX.rc = 0#64 → obsX.outs[0]! = List.replicate (8 * n) 0)
    (h0A : obsA.rc = 0#64 → obsA.outs[0]! = List.replicate (8 * n) 0)
    (hiffX : obsX.rc = 1#64 ↔ P) (hiffA : obsA.rc = 1#64 ↔ P)
    (h1eq : obsX.rc = 1#64 → obsA.rc = 1#64 →
      bvVals (decodeLimbs64 n obsX.outs[0]!) = bvVals (decodeLimbs64 n obsA.outs[0]!)) :
    obsX = obsA := by
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hrcX with hx0 | hx1 <;> rcases hrcA with ha0 | ha1
    · rw [hx0, ha0]
    · exfalso; have := hiffX.mpr (hiffA.mp ha1); rw [hx0] at this; exact absurd this (by decide)
    · exfalso; have := hiffA.mpr (hiffX.mp hx1); rw [ha0] at this; exact absurd this (by decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hrcX with hx0 | hx1
    · rw [h0X hx0, h0A (hrc_eq ▸ hx0)]
    · exact out_bytes_unique_n n hlenX hlenA (h1eq hx1 (hrc_eq ▸ hx1))
  rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
  dsimp only at hrc_eq hszX hszA hout0_eq
  rw [hrc_eq, array_size1_eq hszX hszA hout0_eq]

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p384_mul_limbs`. -/
theorem DualArchP384C448Cert.p384_mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_mul_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_mul_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384MulPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.p384_mul_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.p384_mul_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p384Mul_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p384Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 6 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p384_add_limbs`. -/
theorem DualArchP384C448Cert.p384_add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_add_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_add_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384AddPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.p384_add_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.p384_add_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p384Add_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p384Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 6 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `p384_sub_limbs`. -/
theorem DualArchP384C448Cert.p384_sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : p384Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "p384_sub_limbs" p384Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "p384_sub_limbs" p384Abi ins obsA) :
    obsX = obsA ∧ p384SubPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.p384_sub_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.p384_sub_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := p384Sub_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, p384Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 6 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `c448_mul_limbs`. -/
theorem DualArchP384C448Cert.c448_mul_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_mul_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_mul_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448MulPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.c448_mul_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.c448_mul_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := c448Mul_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, c448Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 8 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `c448_add_limbs`. -/
theorem DualArchP384C448Cert.c448_add_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_add_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_add_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448AddPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.c448_add_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.c448_add_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := c448Add_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, c448Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 8 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

/-- Byte-for-byte cross-architecture agreement (`x86-64 ≡ AArch64`) for `c448_sub_limbs`. -/
theorem DualArchP384C448Cert.c448_sub_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (c : DualArchP384C448Cert x64Sem arm64Sem) {ins : NativeInputs}
    (hdom : c448Dom ins = true) {obsX obsA : NativeObs}
    (hrX : c.x64Real.image.Returns x64Sem "c448_sub_limbs" c448Abi ins obsX)
    (hrA : c.arm64Real.image.Returns arm64Sem "c448_sub_limbs" c448Abi ins obsA) :
    obsX = obsA ∧ c448SubPost ins obsX := by
  have hpX := CodeImage.post_of_returns c.c448_sub_dual_spec.1 hdom hrX
  have hpA := CodeImage.post_of_returns c.c448_sub_dual_spec.2 hdom hrA
  have hins2 : 1 < ins.size := by
    have hwf := c448Sub_callSpec.abi_wellFormed_of_dom hdom
    simp [NativeAbi.wellFormed, c448Abi, fiatBinAbi, NativeAbi.ofArgs] at hwf; omega
  exact ⟨obs_eq_of_parts_n 8 hpX.1 hpA.1 hpX.2.1 hpA.2.1 hpX.2.2.1 hpA.2.2.1
    hpX.2.2.2.1 hpA.2.2.2.1 (hpX.2.2.2.2.1 hins2) (hpA.2.2.2.2.1 hins2) fun hx ha =>
      (hpX.2.2.2.2.2 hx hins2).2.2.2.2.1.trans (hpA.2.2.2.2.2 ha hins2).2.2.2.2.1.symm, hpX⟩

end

end LeanQbe.T.Examples.FiatCrypto.P384Curve448
