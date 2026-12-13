module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.HeadOpRules
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-! # Arch-Free Verified Curve25519 Limb Kernels (`LeanQbe.T.Examples.Native.Curve25519Limbs`)
Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) QBE-IR Curve25519 limb arithmetic
kernels (`mul4x4`, `addMod25519`, `subMod25519`) packaged as `curve25519Unit` and
`{mul4x4,addMod25519,subMod25519}Proc`. -/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Native.Curve25519Limbs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.FiatCrypto.Kit
open scoped LeanQbe.T.FC

/-! ## 1. Little-Endian `u64` Limb Marshaling Bridge & QBE Wrapper Module -/

/-- Pure `Nat` bridge: little-endian value of `bytes64 xs` equals `limbsVal xs`. -/
public theorem littleEndian_bytes64 (xs : List (BitVec 64)) :
    littleEndian (bytes64 xs) = limbsVal xs :=
  LeanQbe.T.Examples.FiatCrypto.Kit.littleEndian_bytes64 xs

/-- Constant-time 4-limb comparison `limbsVal [x0, x1, x2, x3] < p25519`. -/
@[expose] public def ltP25519K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  ltLimbs4K p0 p1 p2 p3 x0 x1 x2 x3 k

@[expose] public def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  fiatCallVoid3K callee a b c k

/-- Wrapper around `mul4x4(out, pa, pb)` verifying input slice lengths `= 32` (`4` `u64` limbs). -/
@[expose] public def mul4x4LimbsFn : Fn :=
  tqbe $mul4x4_limbs(%out:l, %pa:l, %alen:l, %pb:l, %blen:l) -> l {
    %oka =b ceql %alen, 32
    jnz %oka, {
      %okb =b ceql %blen, 32
      jnz %okb, {
        call $mul4x4(%out, %pa, %pb)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Shared wrapper body around `addMod25519` / `subMod25519` checking input lengths `= 32` and
canonical field range `< 2^255 - 19` before calling `callee(out, pa, pb)`. -/
@[expose] public def mod25519LimbsBody (callee : Sym) :
    Func [i64, i64, i64, i64, i64] [i64] :=
  fiatBinLt4LimbsBody p0 p1 p2 p3 callee

@[expose] public def addMod25519LimbsFn : Fn :=
  ⟨"addMod25519_limbs", [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody "addMod25519"⟩

@[expose] public def subMod25519LimbsFn : Fn :=
  ⟨"subMod25519_limbs", [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody "subMod25519"⟩

@[expose] public def curve25519Mod : Module :=
  ⟨[mul4x4Fn, addMod25519Fn, subMod25519Fn,
    mul4x4LimbsFn, addMod25519LimbsFn, subMod25519LimbsFn], [], [], []⟩

/-! ## 2. Byte-Buffer ABI, Domain, and `Nat`-Level Postconditions -/

/-- Shared C ABI for `(out, pa, alen, pb, blen) -> rc` with `outBytes` zeroed scratch and
output readback `#[(0, outBytes)]`, rebased onto `FiatCrypto.Kit.fiatBinAbi`. -/
@[expose] public def curve25519Abi (outBytes : Nat) : NativeAbi :=
  fiatBinAbi outBytes

/-- Length-only arena domain for Curve25519 limb kernels. -/
@[expose] public def curve25519Dom (outBytes : Nat) : NativeDom :=
  fiatBinDom outBytes

/-- Postcondition for `mul4x4_limbs`: reads back `64` bytes (`8` limbs); `rc = 1#64` iff both
inputs are `32` bytes, and certifies `littleEndian outs[0] = littleEndian ins[0] *
littleEndian ins[1]`. -/
@[expose] public def mul4x4Post : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 64 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) → (obs.rc = 1#64 ↔ ins[0].length = 32 ∧ ins[1].length = 32)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian obs.outs[0]! = littleEndian ins[0] * littleEndian ins[1])

/-- Shared postcondition shape for modular `addMod25519_limbs` / `subMod25519_limbs`. -/
@[expose] public def mod25519Post (op : Nat → Nat → Nat) : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ((h : 1 < ins.size) →
    (obs.rc = 1#64 ↔
      ins[0].length = 32 ∧ ins[1].length = 32 ∧
      littleEndian ins[0] < p25519 ∧ littleEndian ins[1] < p25519)) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ins[0].length = 32 ∧ ins[1].length = 32 ∧
    littleEndian ins[0] < p25519 ∧ littleEndian ins[1] < p25519 ∧
    littleEndian obs.outs[0]! = op (littleEndian ins[0]) (littleEndian ins[1]) ∧
    littleEndian obs.outs[0]! < p25519)

/-- Pure mathematical reference for `(a + b) mod (2^255 - 19)`. -/
@[expose] public def addMod25519Op (a b : Nat) : Nat := (a + b) % p25519

/-- Pure mathematical reference for `(a - b) mod (2^255 - 19)` when `a, b < 2^255 - 19`. -/
@[expose] public def subMod25519Op (a b : Nat) : Nat :=
  if b ≤ a then a - b else a + p25519 - b

@[expose] public def addMod25519Post : NativePost := mod25519Post addMod25519Op
@[expose] public def subMod25519Post : NativePost := mod25519Post subMod25519Op

/-! ## 3. QBE Module Contract Environment & `ModuleOk` Proof -/

@[expose] public def mul4x4LimbsEnvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 64 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 64 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ in0.length = 32 ∧ in1.length = 32) →
        (rc = 1#64 → littleEndian outBs = littleEndian in0 * littleEndian in1) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def mod25519LimbsEnvSpec (op : Nat → Nat → Nat) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pa, alen, pb, blen, ()) m Q _ =>
    ∃ (in0 in1 : List UInt8) (R : Mem 64 → Prop),
      in0.length ≤ maxNativeArenaBytes ∧ in1.length ≤ maxNativeArenaBytes ∧
      (Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ Eq ((List.replicate 32 0).At out) ⋆ R) m ∧
      alen = BitVec.ofNat 64 in0.length ∧ blen = BitVec.ofNat 64 in1.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = 32 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔
          in0.length = 32 ∧ in1.length = 32 ∧
          littleEndian in0 < p25519 ∧ littleEndian in1 < p25519) →
        (rc = 1#64 →
          littleEndian outBs = op (littleEndian in0) (littleEndian in1) ∧
          littleEndian outBs < p25519) →
        (Eq (outBs.At out) ⋆ Eq (in0.At pa) ⋆ Eq (in1.At pb) ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def curve25519Env : Env
  | "mul4x4", [.bits 64, .bits 64, .bits 64], [] => mul4x4Spec
  | "addMod25519", [.bits 64, .bits 64, .bits 64], [] => addMod25519Spec
  | "subMod25519", [.bits 64, .bits 64, .bits 64], [] => subMod25519Spec
  | "mul4x4_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mul4x4LimbsEnvSpec
  | "addMod25519_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mod25519LimbsEnvSpec addMod25519Op
  | "subMod25519_limbs", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mod25519LimbsEnvSpec subMod25519Op
  | _, _, _ => fun _ _ _ _ => False

private theorem mul4x4Limbs_wp (Γ : Env)
    (hMul : ∀ args m Q X, mul4x4Spec args m Q X → Γ "mul4x4" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, mul4x4LimbsEnvSpec args m Q X → Func.wp Γ mul4x4LimbsFn.body args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wp, mul4x4LimbsFn]
  sym =>
    fsteps
    · tactic =>
        rename_i hoka
        have hlen0 : in0.length = 32 := (bv64_ofNat_eq_iff hle0 (by decide)).mp hoka
        have hlen1 : in1.length = 32 := (bv64_ofNat_eq_iff hle1 (by decide)).mp hc
        obtain ⟨as, has, hvalA, hAtA⟩ := eq_At_to_array64 (p := pa) 4 (by decide) hlen0
        obtain ⟨bs, hbs, hvalB, hAtB⟩ := eq_At_to_array64 (p := pb) 4 (by decide) hlen1
        let out0 : List (BitVec 64) := List.replicate 8 0#64
        have hAtOut : Eq ((List.replicate 64 0).At out) = array64 out out0 := by
          rw [array64_eq_bytes64_At out out0 (by decide), bytes64_replicate_zero]
        have hm' : (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m := by
          rw [← hAtA, ← hAtB, ← hAtOut]; fperm hm
        dsimp only [wp, vals, Arg.val]
        refine ⟨_, fun _ _ _ _ => False, hMul (out, pa, pb, ()) m _ _
          ⟨as, bs, out0, R, has, hbs, List.length_replicate, hm',
            fun rs m' hrs hmul hm'' => ?_⟩, fun _ m' hp => hp, fun _ _ _ _ hx => nomatch hx⟩
        rw [array64_eq_bytes64_At out rs (by omega), ← hAtA, ← hAtB] at hm''
        exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs]) (Or.inr rfl)
          ⟨fun _ => ⟨hlen0, hlen1⟩, fun _ => rfl⟩
          (fun _ => by rw [littleEndian_bytes64, hmul, hvalA, hvalB]) (by fperm hm'')
    · tactic =>
        have hne1 : in1.length ≠ 32 := fun h => hc ((bv64_ofNat_eq_iff hle1 (by decide)).mpr h)
        exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hne1⟩
          (fun h => absurd h (by decide)) (by fperm hm)
    · tactic =>
        have hne0 : in0.length ≠ 32 := fun h => hc ((bv64_ofNat_eq_iff hle0 (by decide)).mpr h)
        exact hQ 0#64 (List.replicate 64 0) m List.length_replicate (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne0⟩
          (fun h => absurd h (by decide)) (by fperm hm)

private theorem mod25519Limbs_wp (Γ : Env) (callee : Sym) (op : Nat → Nat → Nat)
    (hCallee : ∀ args m Q X,
      (fun (out, pa, pb, ()) m Q _ =>
        ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
          as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
          limbsVal as < p25519 ∧ limbsVal bs < p25519 ∧
          (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
          ∀ (rs : List (BitVec 64)) m', rs.length = 4 →
            limbsVal rs = op (limbsVal as) (limbsVal bs) →
            limbsVal rs < p25519 →
            (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m')
        args m Q X →
      Γ callee [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, mod25519LimbsEnvSpec op args m Q X →
      Func.wp Γ (mod25519LimbsBody callee) args m Q X := by
  rintro ⟨out, pa, alen, pb, blen, ⟨⟩⟩ m Q X ⟨in0, in1, R, hle0, hle1, hm, halen, hblen, hQ⟩
  refine fiatBinLt4Limbs_wp Γ limbsVal_p25519 callee
    (fun as bs rs => limbsVal rs = op (limbsVal as) (limbsVal bs) ∧ limbsVal rs < p25519)
    (fun as bs out0 R out pa pb m Q has hbs hout0 haLt hbLt hm' hk =>
      hCallee (out, pa, pb, ()) m Q (fun _ _ _ _ => False)
        ⟨as, bs, out0, R, has, hbs, hout0, haLt, hbLt, hm',
          fun rs m' hrs hop hlt hm'' => hk rs m' hrs ⟨hop, hlt⟩ hm''⟩)
    hle0 hle1 hm halen hblen fun rc outBs m' hlen h01 _ hiff hrel hmOut =>
      hQ rc outBs m' hlen h01 hiff (fun hrc => by
        have ⟨hl0, hl1, _, _⟩ := hiff.mp hrc
        have ⟨hop, hlt⟩ := hrel hrc
        rw [limbsVal_decodeLimbs64 (n := 4) hlen] at hop hlt
        rw [limbsVal_decodeLimbs64 (n := 4) hl0, limbsVal_decodeLimbs64 (n := 4) hl1] at hop
        exact ⟨hop, hlt⟩) hmOut

private theorem mul4x4Limbs_wf : Fn.Wf mul4x4LimbsFn := by t_wf_reify
private theorem addMod25519Limbs_wf : Fn.Wf addMod25519LimbsFn := by t_wf_reify
private theorem subMod25519Limbs_wf : Fn.Wf subMod25519LimbsFn := by t_wf_reify
private theorem curve25519Mod_acyclic : curve25519Mod.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` certificate for the 6-function `curve25519Mod` unit (`<= std3`). -/
public theorem curve25519Mod_ok : ModuleOk curve25519Env curve25519Mod :=
  Module.moduleOk_of_checkAcyclic curve25519Mod_acyclic
    (fun _ h => by
      dsimp only [curve25519Mod] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mul4x4_wf
      · exact addMod25519_wf
      · exact subMod25519_wf
      · exact mul4x4Limbs_wf
      · exact addMod25519Limbs_wf
      · exact subMod25519Limbs_wf)
    (fun _ h xs m Q X hc => by
      dsimp only [curve25519Mod] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mul4x4_correct curve25519Env xs m Q X hc
      · exact addMod25519_correct curve25519Env xs m Q X hc
      · exact subMod25519_correct curve25519Env xs m Q X hc
      · exact mul4x4Limbs_wp curve25519Env (fun _ _ _ _ h => h) xs m Q X hc
      · exact mod25519Limbs_wp curve25519Env "addMod25519" addMod25519Op (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact mod25519Limbs_wp curve25519Env "subMod25519" subMod25519Op (fun _ _ _ _ h => h)
          xs m Q X hc)

/-- Verified QBE unit containing all three Curve25519 limb kernels (`mul4x4`, `addMod25519`,
`subMod25519`) and their byte-buffer `NativeProc` wrappers. -/
@[expose] public def curve25519Unit : QbeUnit :=
  ⟨curve25519Mod, curve25519Env, curve25519Mod_ok⟩

/-! ## 4. `QbeCallSpec` Proofs & Exported `NativeProc`s -/

/-- Arch-free `QbeCallSpec` proof for `mul4x4_limbs`. -/
public theorem mul4x4_callSpec :
    QbeCallSpec curve25519Unit "mul4x4_limbs" (curve25519Abi 64) (curve25519Dom 64) mul4x4Post :=
  fiatBinCallSpec (body := mul4x4LimbsFn.body)
    (by dsimp only [curve25519Unit, curve25519Mod]
        repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_))
    fun _ _ _ _ R m hle0 hle1 hm =>
      mul4x4Limbs_wp curve25519Env (fun _ _ _ _ h => h) _ m _ _
        ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, fun _ => hiff,
            fun hrc _ => ⟨(hiff.mp hrc).1, (hiff.mp hrc).2, hval hrc⟩⟩⟩

private theorem mod25519_callSpec (callee innerCallee : Sym) (fn : Fn) (op : Nat → Nat → Nat)
    (hsig : fn = ⟨callee, [i64, i64, i64, i64, i64], [i64], mod25519LimbsBody innerCallee⟩)
    (hmem : fn ∈ curve25519Mod.fns)
    (hCallee : ∀ args m Q X,
      (fun (out, pa, pb, ()) m Q _ =>
        ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
          as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
          limbsVal as < p25519 ∧ limbsVal bs < p25519 ∧
          (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
          ∀ (rs : List (BitVec 64)) m', rs.length = 4 →
            limbsVal rs = op (limbsVal as) (limbsVal bs) →
            limbsVal rs < p25519 →
            (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m')
        args m Q X →
      curve25519Env innerCallee [i64, i64, i64] [] args m Q X) :
    QbeCallSpec curve25519Unit callee (curve25519Abi 32) (curve25519Dom 32) (mod25519Post op) :=
  fiatBinCallSpec (body := mod25519LimbsBody innerCallee) (hsig ▸ hmem)
    fun _ _ _ _ R m hle0 hle1 hm =>
      mod25519Limbs_wp curve25519Env innerCallee op hCallee _ m _ _
        ⟨_, _, R, hle0, hle1, hm, rfl, rfl, fun _ outBs _ hlen h01 hiff hval hmOut =>
          ⟨outBs, hlen, hmOut, rfl, hlen, h01, fun _ => hiff, fun hrc _ =>
            let ⟨h1, h2, h3, h4⟩ := hiff.mp hrc
            let ⟨h5, h6⟩ := hval hrc
            ⟨h1, h2, h3, h4, h5, h6⟩⟩⟩

/-- Arch-free `QbeCallSpec` proof for `addMod25519_limbs`. -/
public theorem addMod25519_callSpec :
    QbeCallSpec curve25519Unit "addMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
      addMod25519Post :=
  mod25519_callSpec "addMod25519_limbs" "addMod25519" addMod25519LimbsFn addMod25519Op rfl
    (by dsimp only [curve25519Mod]
        repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)) (fun _ _ _ _ h => h)

/-- Arch-free `QbeCallSpec` proof for `subMod25519_limbs`. -/
public theorem subMod25519_callSpec :
    QbeCallSpec curve25519Unit "subMod25519_limbs" (curve25519Abi 32) (curve25519Dom 32)
      subMod25519Post :=
  mod25519_callSpec "subMod25519_limbs" "subMod25519" subMod25519LimbsFn subMod25519Op rfl
    (by dsimp only [curve25519Mod]
        repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)) (fun _ _ _ _ h => h)

/-- Arch-free `NativeProc` for exact `4×4 -> 8` Curve25519 limb multiply (`64`-byte `outs[0]`). -/
@[expose] public def mul4x4Proc : NativeProc where
  unit := curve25519Unit
  fn := "mul4x4_limbs"
  abi := curve25519Abi 64
  dom := curve25519Dom 64
  post := mul4x4Post
  spec := mul4x4_callSpec

/-- Arch-free `NativeProc` for Curve25519 modular addition `(a + b) mod (2^255 - 19)`. -/
@[expose] public def addMod25519Proc : NativeProc where
  unit := curve25519Unit
  fn := "addMod25519_limbs"
  abi := curve25519Abi 32
  dom := curve25519Dom 32
  post := addMod25519Post
  spec := addMod25519_callSpec

/-- Arch-free `NativeProc` for Curve25519 modular subtraction `(a - b) mod (2^255 - 19)`. -/
@[expose] public def subMod25519Proc : NativeProc where
  unit := curve25519Unit
  fn := "subMod25519_limbs"
  abi := curve25519Abi 32
  dom := curve25519Dom 32
  post := subMod25519Post
  spec := subMod25519_callSpec

/-! ## 5. Pure `Nat` `SizedBytes` Helper Theorems (`<= std3`) -/

private theorem sizedInputs2_lt (x y : SizedBytes) : 1 < (sizedInputs #[x, y]).size := by
  dsimp only [sizedInputs]; rw [Array.size_map]; exact Nat.lt_succ_self 1
private theorem sizedInputs2_get0 (x y : SizedBytes) :
    (sizedInputs #[x, y])[0]'(Nat.lt_trans Nat.zero_lt_one (sizedInputs2_lt x y)) = x.toList :=
  Array.getElem_map ..
private theorem sizedInputs2_get1 (x y : SizedBytes) :
    (sizedInputs #[x, y])[1]'(sizedInputs2_lt x y) = y.toList :=
  Array.getElem_map ..
private theorem sizedOutputs1_get0 (x : SizedBytes) : (sizedOutputs #[x])[0]! = x.toList := by
  dsimp only [sizedOutputs]
  rw [getElem!_pos _ 0 (by rw [Array.size_map]; exact Nat.zero_lt_one), Array.getElem_map]; rfl

/-- Domain admission for any two `32`-byte `SizedBytes` inputs (`curve25519Dom outBytes`). -/
public theorem curve25519Dom_sized32 (outBytes : Nat) (a b : Nat) (hw : outBytes ≤ 1024) :
    curve25519Dom outBytes (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]) = true :=
  fiatBinDom_sized outBytes 32 (SizedBytes.ofNat 32 a) (SizedBytes.ofNat 32 b) rfl rfl
    (by dsimp only [maxNativeArenaBytes]; omega)

/-- Extract exact `Nat` multiplication identity from `mul4x4Post` over `SizedBytes` wire terms. -/
public theorem mul4x4_of_post {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    {outSb : SizedBytes} (hpost : mul4x4Post
      (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b])
      { rc := 1#64, outs := sizedOutputs #[outSb] }) :
    outSb.toNat = a * b := by
  have hval := (hpost.2.2.2.2 rfl (sizedInputs2_lt _ _)).2.2
  dsimp only [] at hval
  rw [sizedOutputs1_get0, sizedInputs2_get0, sizedInputs2_get1,
    SizedBytes.littleEndian_toList, SizedBytes.littleEndian_toList,
    SizedBytes.littleEndian_toList, SizedBytes.toNat_ofNat, SizedBytes.toNat_ofNat] at hval
  rwa [show 8 * 32 = 256 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval

/-- Extract exact `Nat` modular identity from `mod25519Post op` over `SizedBytes` wire terms. -/
public theorem mod25519_of_post {op : Nat → Nat → Nat} {a b : Nat}
    (ha : a < p25519) (hb : b < p25519) {outSb : SizedBytes}
    (hpost : mod25519Post op
      (sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b])
      { rc := 1#64, outs := sizedOutputs #[outSb] }) :
    outSb.toNat = op a b ∧ outSb.toNat < p25519 := by
  have ha256 : a < 2 ^ 256 := by have := two_p25519_lt; omega
  have hb256 : b < 2 ^ 256 := by have := two_p25519_lt; omega
  have ⟨hval, hlt⟩ := (hpost.2.2.2.2 rfl (sizedInputs2_lt _ _)).2.2.2.2
  dsimp only [] at hval hlt
  rw [sizedOutputs1_get0, SizedBytes.littleEndian_toList] at hlt
  rw [sizedOutputs1_get0, sizedInputs2_get0, sizedInputs2_get1,
    SizedBytes.littleEndian_toList, SizedBytes.littleEndian_toList,
    SizedBytes.littleEndian_toList, SizedBytes.toNat_ofNat, SizedBytes.toNat_ofNat] at hval
  rw [show 8 * 32 = 256 from rfl, Nat.mod_eq_of_lt ha256, Nat.mod_eq_of_lt hb256] at hval
  exact ⟨hval, hlt⟩

end LeanQbe.T.Examples.Native.Curve25519Limbs
