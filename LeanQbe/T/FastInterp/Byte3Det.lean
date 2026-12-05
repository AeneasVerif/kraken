module

public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Logic.MemLemmas

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open Kraken
open Std Std.ExtHashMap

/-! ## Section 1: 3-Array Specification (`Byte3Spec`, `Byte3Safe`, `Spec6At` Bridge) -/

/-- Canonical 6-argument `Tup Val` bundle `(p1, len1, p2, len2, po, outLen)` for 3-array
QBE functions. -/
@[expose] public def byte3ArgsTuple (p1 : BitVec 64) (len1 : Nat)
    (p2 : BitVec 64) (len2 : Nat) (po : BitVec 64) (outLen : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] :=
  (p1, BitVec.ofNat 64 len1, p2, BitVec.ofNat 64 len2, po, BitVec.ofNat 64 outLen, ())

/-- Canonical single-`i64` return tuple for 3-array QBE functions. -/
@[expose] public def byte3RetTuple (rc : UInt64) : Tup Val [i64] :=
  (rc.toBitVec, ())

/-- Separating-conjunction footprint of two input byte arrays `b1`, `b2` and an output
buffer `out` placed at pointers `(p1, p2, po)`. -/
@[expose] public def byte3Heap (p1 : BitVec 64) (b1 : List UInt8)
    (p2 : BitVec 64) (b2 : List UInt8) (po : BitVec 64) (out : List UInt8) :
    Mem 64 → Prop :=
  bytes p1 b1 ⋆ bytes p2 b2 ⋆ bytes po out

/-- Non-wrapping address-range invariant for a 3-array placement `(p1, p2, po)`. Disjointness
of the three regions is enforced by `⋆` in `byte3Heap`. -/
@[expose] public def Byte3PlacementOk (p1 p2 po : BitVec 64)
    (b1 b2 : ByteArray) (outLen : Nat) : Prop :=
  p1.toNat + b1.size < 2 ^ 64 ∧
  p2.toNat + b2.size < 2 ^ 64 ∧
  po.toNat + outLen < 2 ^ 64

/-- Clean 3-array QBE specification over the 6-arg `(p1, len1, p2, len2, po, outLen) -> rc`
ABI (`fn.as = [i64, i64, i64, i64, i64, i64]`, `fn.rs = [i64]`), quantified over all
disjoint non-wrapping placements `(p1, p2, po)` and arbitrary output length `outLen`. -/
public structure Byte3Spec (Γ : Env) (M : Module) (fn : Fn)
    (Pre : ByteArray → ByteArray → Nat → Prop)
    (Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop) : Prop where
  sig : fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64]
  wp : ∀ (b1 b2 : ByteArray) (outLen : Nat),
    Pre b1 b2 outLen →
    ∀ (p1 p2 po : BitVec 64) (m : Mem 64),
      Byte3PlacementOk p1 p2 po b1 b2 outLen →
      byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m →
      Func.wp Γ fn.body
        (sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) m
        (fun r m' => ∃ out : ByteArray, out.size = outLen ∧
          byte3Heap p1 b1.data.toList p2 b2.data.toList po out.data.toList m' ∧
          Post b1 b2 outLen (UInt64.ofBitVec (sig.2 ▸ r).1) out)
        (fun _ _ _ _ => False)

/-- Safety-only specialization of `Byte3Spec` with trivial postcondition (`Byte3Interp.run`
domain precondition). -/
@[expose] public def Byte3Safe (Γ : Env) (M : Module) (fn : Fn)
    (Pre : ByteArray → ByteArray → Nat → Prop) : Prop :=
  Byte3Spec Γ M fn Pre (fun _ _ _ _ _ => True)

/-- Forget the postcondition of any `Byte3Spec` to obtain `Byte3Safe`. -/
public theorem Byte3Spec.toSafe {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (h : Byte3Spec Γ M fn Pre Post) : Byte3Safe Γ M fn Pre where
  sig := h.sig
  wp b1 b2 n hp p1 p2 po m hOk hm := by
    refine wp_mono ?_ (fun _ _ _ _ x => x) _ _ (h.wp b1 b2 n hp p1 p2 po m hOk hm)
    rintro r m' ⟨out, hsz, hm', _⟩; exact ⟨out, hsz, hm', trivial⟩

/-- Monotonicity of `Byte3Spec` in its postcondition. -/
public theorem Byte3Spec.weaken {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {P Q : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (himp : ∀ b1 b2 outLen rc out,
      Pre b1 b2 outLen → out.size = outLen → P b1 b2 outLen rc out → Q b1 b2 outLen rc out)
    (h : Byte3Spec Γ M fn Pre P) : Byte3Spec Γ M fn Pre Q where
  sig := h.sig
  wp b1 b2 n hp p1 p2 po m hOk hm := by
    refine wp_mono ?_ (fun _ _ _ _ x => x) _ _ (h.wp b1 b2 n hp p1 p2 po m hOk hm)
    rintro r m' ⟨out, hsz, hm', hP⟩; exact ⟨out, hsz, hm', himp b1 b2 n _ out hp hsz hP⟩

/-- Construct `Byte3Spec` directly from a `Func.wp` specification. -/
public theorem Byte3Spec.ofWp {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (has_as : fn.as = [i64, i64, i64, i64, i64, i64]) (has_rs : fn.rs = [i64])
    (hwp : ∀ (b1 b2 : ByteArray) (outLen : Nat), Pre b1 b2 outLen →
      ∀ (p1 p2 po : BitVec 64) (m : Mem 64), Byte3PlacementOk p1 p2 po b1 b2 outLen →
        byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m →
        Func.wp Γ fn.body (has_as ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) m
          (fun r m' => ∃ out : ByteArray, out.size = outLen ∧
            byte3Heap p1 b1.data.toList p2 b2.data.toList po out.data.toList m' ∧
            Post b1 b2 outLen (UInt64.ofBitVec (has_rs ▸ r).1) out)
          (fun _ _ _ _ => False)) : Byte3Spec Γ M fn Pre Post :=
  ⟨⟨has_as, has_rs⟩, hwp⟩

private theorem wp_to_ofModule {Γ : Env} {M : Module} {fn : Fn}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (h : Func.wp Γ fn.body xs m Q X) :
    Func.wp (Env.ofModule M Γ) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
  obtain ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  have hsub : ∀ f as bs,
      (f, as, bs) ∈ List.map Fn.sig pre ++ List.map Extern.sig M.externs →
      ∀ xs m P E, Γ f as bs xs m P E → Env.ofModule M Γ f as bs xs m P E := by
    intro f as bs hmem xs' m' P' E' hΓ; refine ⟨?_, hΓ⟩
    simp only [Module.sigs, List.mem_append] at hmem ⊢
    rcases hmem with hpre | hext
    · left; rw [hsplit, List.map_append]; exact List.mem_append.mpr (Or.inl hpre)
    · exact Or.inr hext
  exact wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls hsub m h

private theorem byteArray_len (b : ByteArray) : b.data.toList.length = b.size := by cases b; rfl

private theorem byteArray_mk_toList (b : ByteArray) :
    (⟨b.data.toList.toArray⟩ : ByteArray) = b := by cases b; simp

private theorem canonPlacement_ok (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Byte3PlacementOk p1 (p2 bs1.length) (po bs1.length bs2.length)
      ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ n := by
  dsimp [Byte3PlacementOk, p1, p2, po]
  have h1 : bs1.length < 2 ^ 64 := by omega
  have h2 : (bs1.length + bs2.length) % 2 ^ 64 = bs1.length + bs2.length :=
    Nat.mod_eq_of_lt (by omega)
  simp only [ByteArray.size, List.size_toArray, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h1, h2]
  omega

private theorem canon_at_to_byte3Heap (bs1 bs2 out : List UInt8)
    (hfit : bs1.length + bs2.length + out.length < 2 ^ 64) {m : Mem 64}
    (hm : m = (bs1 ++ bs2 ++ out).At 0#64) :
    byte3Heap p1 bs1 (p2 bs1.length) bs2 (po bs1.length bs2.length) out m := by
  subst hm
  unfold byte3Heap bytes
  have hp1 : p1 = 0#64 := rfl
  rw [hp1, sep_assoc]
  have h23 : p2 bs1.length + BitVec.ofNat 64 bs2.length = po bs1.length bs2.length := by
    simp [p2, po, ← BitVec.ofNat_add]
  rw [← h23, ← Mem.At_append_sep bs2 out (p2 bs1.length) (by omega)]
  have h01 : (0#64 : BitVec 64) + BitVec.ofNat 64 bs1.length = p2 bs1.length := by simp [p2]
  rw [← h01, ← Mem.At_append_sep bs1 (bs2 ++ out) 0#64 (by simp; omega)]
  simp [List.append_assoc]

private theorem byte3Heap_loadBytes_out {p1 p2 po : BitVec 64}
    {b1 b2 : List UInt8} {out : ByteArray} {m : Mem 64}
    (hout : out.size ≤ 2 ^ 64)
    (hm : byte3Heap p1 b1 p2 b2 po out.data.toList m) :
    m.loadBytes po out.size = some out.data.toList := by
  unfold byte3Heap bytes at hm
  rw [sep_comm] at hm
  rw [← byteArray_len out]
  exact loadBytes_sep_At (a := po) (bs := out.data.toList) (by rw [byteArray_len]; exact hout) hm

/-- Any `Byte3Spec` immediately yields a `FastInterp.Spec6At` at canonical `base = 0`
(`p1 = 0`, `p2 = len1`, `po = len1 + len2`). -/
public theorem Byte3Spec.toSpec6At {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns)
    (h : Byte3Spec Γ M fn Pre Post) :
    Spec6At Γ M fn
      (fun bs1 bs2 outlen => Pre ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ outlen)
      (fun bs1 bs2 outlen rc m' => ∃ out : ByteArray, out.size = outlen ∧
        byte3Heap p1 bs1 (p2 bs1.length) bs2 (po bs1.length bs2.length) out.data.toList m' ∧
        Post ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ outlen (UInt64.ofBitVec rc) out) where
  sig := h.sig
  wp bs1 bs2 outlen hPre hfit := by
    have hOk := canonPlacement_ok bs1 bs2 outlen hfit
    have hm' := canon_at_to_byte3Heap bs1 bs2 (List.replicate outlen 0)
      (by simpa [List.length_replicate] using hfit) rfl
    have hwp0 := h.wp ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ outlen hPre
      p1 (p2 bs1.length) (po bs1.length bs2.length) _ hOk hm'
    have hargsEq : byte3ArgsTuple p1 (⟨bs1.toArray⟩ : ByteArray).size
        (p2 bs1.length) (⟨bs2.toArray⟩ : ByteArray).size (po bs1.length bs2.length) outlen =
        canonArgs bs1.length bs2.length outlen := rfl
    have hwp : Func.wp Γ fn.body (h.sig.1 ▸ canonArgs bs1.length bs2.length outlen)
        ((bs1 ++ bs2 ++ List.replicate outlen 0).At 0#64)
        (fun r m' => ∃ out : ByteArray, out.size = outlen ∧
          byte3Heap p1 bs1 (p2 bs1.length) bs2 (po bs1.length bs2.length) out.data.toList m' ∧
          Post ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ outlen (UInt64.ofBitVec (h.sig.2 ▸ r).1) out)
        (fun _ _ _ _ => False) := by
      simpa only [hargsEq] using hwp0
    exact wp_to_ofModule hM hfn hwp

/-! ## Section 2: `DetByte3` & `DetByte3Out` Determinism Predicates -/

/-- Determinism of a 3-array QBE function: there exists a pure mathematical function
`F : ByteArray → ByteArray → Nat → UInt64 × ByteArray` realized by `fn` across all
valid disjoint placements. -/
@[expose] public def DetByte3 (Γ : Env) (M : Module) (fn : Fn)
    (Pre : ByteArray → ByteArray → Nat → Prop) : Prop :=
  ∃ F : ByteArray → ByteArray → Nat → UInt64 × ByteArray,
    Byte3Spec Γ M fn Pre (fun b1 b2 outLen rc out => (rc, out) = F b1 b2 outLen)

/-- Pure `ByteArray → ByteArray → ByteArray` determinism when output length is
determined by `outLenFn : Nat → Nat → Nat` from `(b1.size, b2.size)`. -/
@[expose] public def DetByte3Out (Γ : Env) (M : Module) (fn : Fn)
    (outLenFn : Nat → Nat → Nat) (Pre : ByteArray → ByteArray → Prop) : Prop :=
  ∃ F : ByteArray → ByteArray → ByteArray,
    Byte3Spec Γ M fn
      (fun b1 b2 outLen => Pre b1 b2 ∧ outLen = outLenFn b1.size b2.size)
      (fun b1 b2 _ _ out => out = F b1 b2)

/-- Extract the 6-arg QBE signature bundled in `DetByte3`. -/
public theorem DetByte3.sig {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop} (h : DetByte3 Γ M fn Pre) :
    fn.as = [i64, i64, i64, i64, i64, i64] ∧ fn.rs = [i64] := h.choose_spec.sig

/-- Any `DetByte3` witnesses safety `Byte3Safe`. -/
public theorem DetByte3.toSafe {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop} (h : DetByte3 Γ M fn Pre) :
    Byte3Safe Γ M fn Pre := h.choose_spec.toSafe

/-- Any `DetByte3` specializes to `DetByte3Out` for any output-size function `outLenFn`. -/
public theorem DetByte3.toDetByte3Out {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Prop} (outLenFn : Nat → Nat → Nat)
    (h : DetByte3 Γ M fn (fun b1 b2 outLen => Pre b1 b2 ∧ outLen = outLenFn b1.size b2.size)) :
    DetByte3Out Γ M fn outLenFn Pre := by
  rcases h with ⟨F, hspec⟩
  refine ⟨fun b1 b2 => (F b1 b2 (outLenFn b1.size b2.size)).2, hspec.weaken ?_⟩
  rintro b1 b2 outLen rc out ⟨_, rfl⟩ _ hEq; exact congrArg Prod.snd hEq

/-- Construct `DetByte3` directly from a functional `Byte3Spec`. -/
public theorem DetByte3.ofFn {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    (F : ByteArray → ByteArray → Nat → UInt64 × ByteArray)
    (h : Byte3Spec Γ M fn Pre (fun b1 b2 outLen rc out => (rc, out) = F b1 b2 outLen)) :
    DetByte3 Γ M fn Pre := ⟨F, h⟩

/-- Construct `DetByte3` from separate return-code and output-array pure functions. -/
public theorem DetByte3.ofPureOut {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    (rcFn : ByteArray → ByteArray → Nat → UInt64) (outFn : ByteArray → ByteArray → Nat → ByteArray)
    (h : Byte3Spec Γ M fn Pre (fun b1 b2 outLen rc out =>
      rc = rcFn b1 b2 outLen ∧ out = outFn b1 b2 outLen)) : DetByte3 Γ M fn Pre :=
  ⟨fun b1 b2 n => (rcFn b1 b2 n, outFn b1 b2 n), h.weaken fun _ _ _ _ _ _ _ ⟨h1, h2⟩ =>
    Prod.ext h1 h2⟩

/-- Derive `DetByte3` from any `Byte3Spec` whose `Post` fixes `(rc, out)` uniquely per
`(b1, b2, outLen)`. -/
public theorem DetByte3.ofSubsingleton {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (huniq : ∀ b1 b2 outLen rc₁ out₁ rc₂ out₂, Pre b1 b2 outLen →
      Post b1 b2 outLen rc₁ out₁ → Post b1 b2 outLen rc₂ out₂ → rc₁ = rc₂ ∧ out₁ = out₂)
    (h : Byte3Spec Γ M fn Pre Post) : DetByte3 Γ M fn Pre := by
  classical
  let F : ByteArray → ByteArray → Nat → UInt64 × ByteArray := fun b1 b2 n =>
    if hex : ∃ p : UInt64 × ByteArray, Post b1 b2 n p.1 p.2 then Classical.choose hex
    else (0, .empty)
  refine ⟨F, h.weaken ?_⟩
  intro b1 b2 outLen rc out hPre _ hPost
  have hex : ∃ p : UInt64 × ByteArray, Post b1 b2 outLen p.1 p.2 := ⟨(rc, out), hPost⟩
  have hc := Classical.choose_spec hex
  have ⟨hrc, hout⟩ := huniq b1 b2 outLen rc out _ _ hPre hPost hc
  dsimp [F]; rw [dite_eq_left hex]; exact Prod.ext hrc hout

/-! ## Section 3: `Byte3Interp` Interface & Agreement Theorems -/

/-- Staged 3-array interpreter interface: compiles a `Module` and safely executes verified
3-array functions, proving soundness against ANY `Byte3Spec`. -/
public structure Byte3Interp where
  Compiled : Module → Type
  run : ∀ {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop},
    ModuleOk Γ M → M.externs = [] → fn ∈ M.fns →
    Byte3Safe Γ M fn Pre →
    Compiled M → (b1 b2 : ByteArray) → (outLen : Nat) →
    Pre b1 b2 outLen → b1.size + b2.size + outLen < USize.size →
    UInt64 × ByteArray
  sound : ∀ {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Byte3Spec Γ M fn Pre Post)
    (c : Compiled M) (b1 b2 : ByteArray) (outLen : Nat)
    (hPre : Pre b1 b2 outLen) (hFit : b1.size + b2.size + outLen < USize.size),
    let res := run hM hext hfn hspec.toSafe c b1 b2 outLen hPre hFit
    res.2.size = outLen ∧ Post b1 b2 outLen res.1 res.2

/-- Any two `Byte3Interp`s return the exact same `(rc, out)` on every valid 3-array input
for a deterministic `DetByte3` function. -/
public theorem byte3Interp_agree (I₁ I₂ : Byte3Interp) {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop} (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hfn : fn ∈ M.fns) (hDet : DetByte3 Γ M fn Pre) (c₁ : I₁.Compiled M) (c₂ : I₂.Compiled M)
    (b1 b2 : ByteArray) (outLen : Nat) (hPre : Pre b1 b2 outLen)
    (hFit : b1.size + b2.size + outLen < USize.size) :
    I₁.run hM hext hfn hDet.toSafe c₁ b1 b2 outLen hPre hFit =
    I₂.run hM hext hfn hDet.toSafe c₂ b1 b2 outLen hPre hFit := by
  obtain ⟨F, hF⟩ := hDet
  exact (I₁.sound hM hext hfn hF c₁ b1 b2 outLen hPre hFit).2.trans
    (I₂.sound hM hext hfn hF c₂ b1 b2 outLen hPre hFit).2.symm

/-- Output-buffer specialization of `byte3Interp_agree`. -/
public theorem byte3Interp_agree_out (I₁ I₂ : Byte3Interp) {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop} (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hfn : fn ∈ M.fns) (hDet : DetByte3 Γ M fn Pre) (c₁ : I₁.Compiled M) (c₂ : I₂.Compiled M)
    (b1 b2 : ByteArray) (outLen : Nat) (hPre : Pre b1 b2 outLen)
    (hFit : b1.size + b2.size + outLen < USize.size) :
    (I₁.run hM hext hfn hDet.toSafe c₁ b1 b2 outLen hPre hFit).2 =
    (I₂.run hM hext hfn hDet.toSafe c₂ b1 b2 outLen hPre hFit).2 :=
  congrArg Prod.snd (byte3Interp_agree I₁ I₂ hM hext hfn hDet c₁ c₂ b1 b2 outLen hPre hFit)

/-- Pure `ByteArray → ByteArray → ByteArray` agreement theorem under `DetByte3Out`. -/
public theorem byte3Interp_agree_detOut (I₁ I₂ : Byte3Interp) {Γ : Env} {M : Module} {fn : Fn}
    {outLenFn : Nat → Nat → Nat} {Pre : ByteArray → ByteArray → Prop} (hM : ModuleOk Γ M)
    (hext : M.externs = []) (hfn : fn ∈ M.fns) (hDet : DetByte3Out Γ M fn outLenFn Pre)
    (c₁ : I₁.Compiled M) (c₂ : I₂.Compiled M) (b1 b2 : ByteArray) (hPre : Pre b1 b2)
    (hFit : b1.size + b2.size + outLenFn b1.size b2.size < USize.size) :
    (I₁.run hM hext hfn (let ⟨_, hs⟩ := hDet; hs.toSafe)
      c₁ b1 b2 (outLenFn b1.size b2.size) ⟨hPre, rfl⟩ hFit).2 =
    (I₂.run hM hext hfn (let ⟨_, hs⟩ := hDet; hs.toSafe)
      c₂ b1 b2 (outLenFn b1.size b2.size) ⟨hPre, rfl⟩ hFit).2 := by
  rcases hDet with ⟨F, hF⟩
  exact (I₁.sound hM hext hfn hF c₁ b1 b2 (outLenFn b1.size b2.size) ⟨hPre, rfl⟩ hFit).2.trans
    (I₂.sound hM hext hfn hF c₂ b1 b2 (outLenFn b1.size b2.size) ⟨hPre, rfl⟩ hFit).2.symm

/-! ## Section 4: `FastInterp` Instantiations (Compile, SlotAlloc, Fuse, SlotAlloc+Fuse) -/

public theorem fastInterp_sound_of_verified6
    {Γ : Env} {M : Module} {fn : Fn} {Pre : ByteArray → ByteArray → Nat → Prop}
    {Post : ByteArray → ByteArray → Nat → UInt64 → ByteArray → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Byte3Spec Γ M fn Pre Post) (V : Verified6) (hVM : V.M = M) (hVfn : V.fn = fn)
    (hVPre : V.Pre = fun bs1 bs2 n => Pre ⟨bs1.toArray⟩ ⟨bs2.toArray⟩ n)
    (b1 b2 : ByteArray) (outLen : Nat) (hPre : Pre b1 b2 outLen)
    (hFit : b1.size + b2.size + outLen < USize.size) :
    let hPreV : V.Pre b1.data.toList b2.data.toList outLen := by
      rw [hVPre]; dsimp only; rw [byteArray_mk_toList, byteArray_mk_toList]; exact hPre
    let res := runFastInterp V b1 b2 outLen hPreV hFit
    res.2.size = outLen ∧ Post b1 b2 outLen res.1 res.2 := by
  subst hVM hVfn
  have hsz1 : b1.data.toList.length = b1.size := byteArray_len b1
  have hsz2 : b2.data.toList.length = b2.size := byteArray_len b2
  have hfit64 : b1.data.toList.length + b2.data.toList.length + outLen < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) USize.size_le
  have hPreL : Pre ⟨b1.data.toList.toArray⟩ ⟨b2.data.toList.toArray⟩ outLen := by
    rw [byteArray_mk_toList, byteArray_mk_toList]; exact hPre
  have hwp := (hspec.toSpec6At hM hfn).wp b1.data.toList b2.data.toList outLen hPreL hfit64
  have hwp' : Func.wp (Env.ofModule V.M Γ) V.fn.body
      (V.hSig.1 ▸ canonArgs b1.size b2.size outLen)
      ((b1.data.toList ++ b2.data.toList ++ List.replicate outLen 0).At 0#64)
      (fun r m' => ∃ out : ByteArray, out.size = outLen ∧
        byte3Heap p1 b1.data.toList (p2 b1.size) b2.data.toList
          (po b1.size b2.size) out.data.toList m' ∧
        Post b1 b2 outLen (UInt64.ofBitVec (V.hSig.2 ▸ r).1) out)
      (fun _ _ _ _ => False) := by
    rw [byteArray_mk_toList, byteArray_mk_toList] at hwp; simpa only [hsz1, hsz2] using hwp
  have hPreV : V.Pre b1.data.toList b2.data.toList outLen := by
    rw [hVPre]; dsimp only; rw [byteArray_mk_toList, byteArray_mk_toList]; exact hPre
  rcases runFastInterpWith_wp_unique V hM hext b1 b2 outLen hPreV hFit
      (fun rc mem' => (rc, extractOut b1.size b2.size outLen mem')) hwp' with
    ⟨rc, mem', m', r, heq, hsz, href, hrc, out, houtsz, hm', hPost⟩
  have hout264 : out.size ≤ 2 ^ 64 := by
    rw [houtsz]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_lt_of_le hFit USize.size_le))
  have hload : m'.loadBytes (po b1.size b2.size) outLen = some out.data.toList := by
    simpa only [houtsz, hsz1, hsz2] using byte3Heap_loadBytes_out hout264 hm'
  have hextr : extractOut b1.size b2.size outLen mem' = out := by
    rw [extractOut_of_loadBytes href (hsz ▸ hFit) (by omega) hload, byteArray_mk_toList]
  have hrcEq : UInt64.ofBitVec (V.hSig.2 ▸ r).1 = rc := by rw [hrc]
  dsimp [runFastInterp]; rw [heq, hextr]; exact ⟨houtsz, hrcEq ▸ hPost⟩

/-- Shared constructor lifting a `Verified6` transform into a `Byte3Interp`. -/
@[expose] public def mkFastInterpByte3 (transform : Verified6 → Verified6)
    (hM_pres : ∀ V, (transform V).M = V.M) (hfn_pres : ∀ V, (transform V).fn = V.fn)
    (hPre_pres : ∀ V, (transform V).Pre = V.Pre) : Byte3Interp where
  Compiled M := { P : Prog // compile M = .ok P }
  run {_ M _ Pre} hM hext hfn hSafe c b1 b2 outLen hPre hFit :=
    let V0 := Verified6.ofSpec hM hext hfn (hSafe.toSpec6At hM hfn) c.2
    let hPreV : (transform V0).Pre b1.data.toList b2.data.toList outLen := by
      rw [hPre_pres V0]; change Pre ⟨b1.data.toList.toArray⟩ ⟨b2.data.toList.toArray⟩ outLen
      rw [byteArray_mk_toList, byteArray_mk_toList]; exact hPre
    runFastInterp (transform V0) b1 b2 outLen hPreV hFit
  sound hM hext hfn hspec c b1 b2 outLen hPre hFit := by
    let V0 := Verified6.ofSpec hM hext hfn (hspec.toSafe.toSpec6At hM hfn) c.2
    exact fastInterp_sound_of_verified6 hM hext hfn hspec (transform V0)
      (hM_pres V0) (hfn_pres V0) (hPre_pres V0) b1 b2 outLen hPre hFit

/-- Fuel-free `FastInterp` instantiation of `Byte3Interp` via `compile`. -/
@[expose] public def fastInterpByte3 : Byte3Interp :=
  mkFastInterpByte3 id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Fuel-free `FastInterp` instantiation of `Byte3Interp` with `slotAlloc`. -/
@[expose] public def fastInterpSlotAllocByte3 : Byte3Interp :=
  mkFastInterpByte3 Verified6.slotAlloc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Fuel-free `FastInterp` instantiation of `Byte3Interp` with `fuse`. -/
@[expose] public def fastInterpFuseByte3 : Byte3Interp :=
  mkFastInterpByte3 Verified6.fuse (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Fuel-free `FastInterp` instantiation of `Byte3Interp` with `slotAlloc` and `fuse`. -/
@[expose] public def fastInterpSlotAllocFuseByte3 : Byte3Interp :=
  mkFastInterpByte3 (fun V => V.slotAlloc.fuse) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## Section 5: `FlatInterp` Instantiations (Arbitrary Valid Placement & Base 0) -/

/-- Valid placement strategy generating disjoint non-wrapping addresses `(p1, p2, po)` and
their initial heap `initMem` for any `(b1, b2, outLen)` fitting in `USize`. -/
public structure ValidByte3Placer where
  p1 : ByteArray → ByteArray → Nat → BitVec 64
  p2 : ByteArray → ByteArray → Nat → BitVec 64
  po : ByteArray → ByteArray → Nat → BitVec 64
  initMem : ByteArray → ByteArray → Nat → Mem 64
  ok : ∀ b1 b2 outLen, b1.size + b2.size + outLen < USize.size →
    Byte3PlacementOk (p1 b1 b2 outLen) (p2 b1 b2 outLen) (po b1 b2 outLen) b1 b2 outLen ∧
    byte3Heap (p1 b1 b2 outLen) b1.data.toList (p2 b1 b2 outLen) b2.data.toList
      (po b1 b2 outLen) (List.replicate outLen 0) (initMem b1 b2 outLen)

/-- Canonical `base = 0` placement `(0, len1, len1 + len2)`. -/
@[expose] public def ValidByte3Placer.base0 : ValidByte3Placer where
  p1 _ _ _ := FastInterp.p1
  p2 b1 _ _ := FastInterp.p2 b1.size
  po b1 b2 _ := FastInterp.po b1.size b2.size
  initMem b1 b2 n := (b1.data.toList ++ b2.data.toList ++ List.replicate n 0).At 0#64
  ok b1 b2 n hfit := by
    have hsz1 : b1.data.toList.length = b1.size := byteArray_len b1
    have hsz2 : b2.data.toList.length = b2.size := byteArray_len b2
    have h64 : b1.data.toList.length + b2.data.toList.length + n < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (by omega) USize.size_le
    refine ⟨?_, ?_⟩
    · have hc := canonPlacement_ok b1.data.toList b2.data.toList n h64
      simpa only [hsz1, hsz2, byteArray_mk_toList] using hc
    · have hm := canon_at_to_byte3Heap b1.data.toList b2.data.toList (List.replicate n 0)
        (by simpa [List.length_replicate] using h64) rfl
      simpa only [hsz1, hsz2] using hm

/-- Construct a `ValidByte3Placer` for any arbitrary disjoint non-wrapping placement
`(p1, p2, po)`. -/
@[expose] public def ValidByte3Placer.ofDisjoint
    (p1 p2 po : ByteArray → ByteArray → Nat → BitVec 64)
    (hok : ∀ b1 b2 n, b1.size + b2.size + n < USize.size →
      Byte3PlacementOk (p1 b1 b2 n) (p2 b1 b2 n) (po b1 b2 n) b1 b2 n)
    (hmem : ∀ b1 b2 n, b1.size + b2.size + n < USize.size →
      ∃ m : Mem 64, byte3Heap (p1 b1 b2 n) b1.data.toList (p2 b1 b2 n) b2.data.toList
        (po b1 b2 n) (List.replicate n 0) m) : ValidByte3Placer where
  p1 := p1; p2 := p2; po := po
  initMem b1 b2 n := b1.data.toList.At (p1 b1 b2 n) ∪
    (b2.data.toList.At (p2 b1 b2 n) ∪ (List.replicate n 0).At (po b1 b2 n))
  ok b1 b2 n hfit := by
    refine ⟨hok b1 b2 n hfit, ?_⟩
    rcases hmem b1 b2 n hfit with ⟨m, hm⟩
    unfold byte3Heap bytes at hm ⊢; rw [sep_assoc] at hm ⊢
    rcases sep_iff.mp hm with ⟨m1, m23, rfl, hd1, rfl, hm23⟩
    rcases sep_iff.mp hm23 with ⟨m2, m3, rfl, hd2, rfl, rfl⟩
    exact sep_iff.mpr ⟨_, _, union_eq, hd1, rfl, sep_iff.mpr ⟨_, _, union_eq, hd2, rfl, rfl⟩⟩

/-- Noncomputable mathematical reference `Byte3Interp` via `FlatInterp` (`detOutcome`) at
ANY valid disjoint non-wrapping placement `(p1, p2, po)`. -/
@[expose] public noncomputable def flatInterpAtByte3 : Byte3Interp where
  Compiled _ := ValidByte3Placer
  run {_ M fn _} _ _ _ hSafe placer b1 b2 outLen _ _ :=
    let p1 := placer.p1 b1 b2 outLen; let p2 := placer.p2 b1 b2 outLen
    let po := placer.po b1 b2 outLen
    let args := hSafe.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen
    let (res, m') := detOutcome M fn args (placer.initMem b1 b2 outLen)
    let out := match m'.loadBytes po outLen with
      | some bs => ⟨bs.toArray⟩ | none => ⟨Array.replicate outLen 0⟩
    (UInt64.ofBitVec (hSafe.sig.2 ▸ res).1, out)
  sound hM hext hfn hspec placer b1 b2 outLen hPre hFit := by
    obtain ⟨hOk, hm0⟩ := placer.ok b1 b2 outLen hFit
    have hwp := wp_to_ofModule hM hfn (hspec.wp b1 b2 outLen hPre _ _ _ _ hOk hm0)
    obtain ⟨fuel, res, m', hrun, ⟨out, houtsz, hm', hPost⟩⟩ :=
      interpFn_terminates_of_wp hM hext hfn hwp
    have hout264 : out.size ≤ 2 ^ 64 := by
      rw [houtsz]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
        (Nat.lt_of_lt_of_le hFit USize.size_le))
    have hload := byte3Heap_loadBytes_out hout264 hm'
    rw [houtsz] at hload
    dsimp only; rw [detOutcome_eq_of_interpFn hrun]; dsimp only
    rw [hload, byteArray_mk_toList]; exact ⟨houtsz, hPost⟩

/-- Noncomputable mathematical reference `Byte3Interp` via `FlatInterp` (`detOutcome`) at
canonical `base = 0` placement. -/
@[expose] public noncomputable def flatInterpByte3 : Byte3Interp where
  Compiled _ := Unit
  run hM hext hfn hSafe _ := flatInterpAtByte3.run hM hext hfn hSafe ValidByte3Placer.base0
  sound hM hext hfn hspec _ := flatInterpAtByte3.sound hM hext hfn hspec ValidByte3Placer.base0

/-! ## Section 6: Arch-Free Native `LinkedCert` Bridge -/

private theorem runEnv_of_interpFn {M : Module} {fn : Fn}
    (hM_nodup : M.namesNodup) (hfn : fn ∈ M.fns)
    {args : Tup Val fn.as} {m : Mem 64} {fuel : Nat}
    {res : Tup Val fn.rs} {m' : Mem 64}
    (hrun : interpFn M fuel fn args m = .ok res m')
    {Q : Post fn.rs} {X : XPost} (hQ : Q res m') :
    runEnv M fn.name fn.as fn.rs args m Q X :=
  ⟨fn.body, fuel, .ok res m', lookupFn_of_mem hM_nodup hfn, hrun, by simp, hQ⟩

private theorem eventually_mono {State : Type} {trans : State → (State → Prop) → Prop}
    {P Q : State → Prop} (himp : ∀ st, P st → Q st) {s₀ : State}
    (h : Eventually trans P s₀) : Eventually trans Q s₀ := by
  induction h with
  | done st hp => exact .done st (himp st hp)
  | step st mid ht _ ih => exact .step st mid ht ih

private theorem retCast_eq {fn : Fn} (hrs : fn.rs = [i64]) (r : Tup Val fn.rs)
    (rc : UInt64) (hrcBv : rc.toBitVec = (hrs ▸ r).1) :
    (hrs ▸ byte3RetTuple rc) = r := by
  rcases fn with ⟨nm, as, rs, body⟩
  dsimp at hrs
  subst hrs
  cases r with
  | mk v u =>
    cases u
    dsimp [byte3RetTuple] at hrcBv ⊢
    rw [hrcBv]

/-- Arch-free native execution bridge for ANY `Byte3Interp` (including `fastInterpByte3`
at `base = 0`) against ANY verified native machine-code `Target` (`x86-64` or `Arm64`) at ANY
disjoint non-wrapping native pointers `(p1, p2, po)`. -/
public theorem byte3_interp_eq_native (I : Byte3Interp)
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl M [] [] nX maxBound)
    (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hexits : M.exits = [])
    (hdet : M.opsDet = true) (hleg : LegalSigAll lt M.fns) (hfn : fn ∈ M.fns)
    (hDet : DetByte3 Γ M fn Pre) (c : I.Compiled M)
    (b1 b2 : ByteArray) (outLen : Nat)
    (hPre : Pre b1 b2 outLen) (hFit : b1.size + b2.size + outLen < USize.size)
    (p1 p2 po : BitVec 64) (m₀ : Mem 64)
    (hOk : Byte3PlacementOk p1 p2 po b1 b2 outLen)
    (hm₀ : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m₀)
    (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : T.ArgsIn (hDet.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) s)
    (hra : T.frameSpec.raReg s ra) (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (Eq m₀ ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound fn.name) ⋆ R)
      (T.mach.mem s)) :
    let res := I.run hM hext hfn hDet.toSafe c b1 b2 outLen hPre hFit
    res.2.size = outLen ∧ Eventually (T.mach.step h) (fun st =>
      T.mach.pc st = ra ∧ ∃ m' : Mem 64,
        byte3Heap p1 b1.data.toList p2 b2.data.toList po res.2.data.toList m' ∧
        T.RetsIn (hDet.sig.2 ▸ byte3RetTuple res.1) (T.mach.data st) ∧
        T.Restored s (T.mach.data st) ∧
        (Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound fn.name) ⋆ R)
          (T.mach.mem (T.mach.data st)))
      (T.mach.mkState s (T.mach.labelAddr h fn.name)) := by
  have ⟨hacyc, hwf, _⟩ := moduleOk_parts hM
  have hwp_run : ∀ f ∈ M.fns, ∀ xs m Q X,
      runEnv M f.name f.as f.rs xs m Q X → Func.wp (runEnv M) f.body xs m Q X :=
    fun f hf xs m Q X hr =>
      runEnv_wp_of_mem hM.nodup hdet (fun _ _ _ _ _ _ _ hp => hp) hf (hwf f hf) xs m Q X hr
  have hnoex_run : ∀ args m Q X X',
      runEnv M fn.name fn.as fn.rs args m Q X → runEnv M fn.name fn.as fn.rs args m Q X' :=
    runEnv_noExit (ModuleOk.fns_noExit hM hexits) hfn hM.nodup
  have ⟨_, hFnSpec⟩ := LinkedCert.fnSpec_noExit_of_legalSigAll cert h (runEnv M) k₀ hc hu
    hacyc hwf hleg hwp_run hfn hnoex_run
  obtain ⟨F, hF⟩ := id hDet
  let args := hF.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen
  let Q₀ : Post fn.rs := fun r m' => ∃ out : ByteArray, out.size = outLen ∧
    byte3Heap p1 b1.data.toList p2 b2.data.toList po out.data.toList m' ∧
    (UInt64.ofBitVec (hF.sig.2 ▸ r).1, out) = F b1 b2 outLen
  have hwp₀ := hF.wp b1 b2 outLen hPre p1 p2 po m₀ hOk hm₀
  have hspec₀ : ∀ args' m' Q', Func.wp Γ fn.body args' m' Q' (fun _ _ _ _ => False) →
      runEnv M fn.name fn.as fn.rs args' m' (fun r m'' => Q' r m'' ∧
        r = (detOutcome M fn args' m').1 ∧ m'' = (detOutcome M fn args' m').2)
        (fun _ _ _ _ => False) := by
    intro args' m' Q' hwp'
    obtain ⟨fuel, res', m'', hrun', hQ'⟩ :=
      interpFn_terminates_of_wp hM hext hfn (wp_to_ofModule hM hfn hwp')
    have hd := detOutcome_eq_of_interpFn hrun'
    exact runEnv_of_interpFn hM.nodup hfn hrun' ⟨hQ', congrArg Prod.fst hd.symm,
      congrArg Prod.snd hd.symm⟩
  have hev := Target.FnSpec.det_eventually hFnSpec (detOutcome M fn) hspec₀ args m₀ Q₀ hwp₀
    s ra R hargs hra hsp hmem
  have hI := I.sound hM hext hfn hF c b1 b2 outLen hPre hFit
  refine ⟨hI.1, eventually_mono ?_ hev⟩
  rintro st ⟨hpc, ⟨out, _, hm', hFout⟩, hret, hrest, hmem'⟩
  have hEq : I.run hM hext hfn hDet.toSafe c b1 b2 outLen hPre hFit =
      (UInt64.ofBitVec (hF.sig.2 ▸ (detOutcome M fn args m₀).1).1, out) := hI.2.trans hFout.symm
  refine ⟨hpc, (detOutcome M fn args m₀).2, ?_, ?_, hrest, hmem'⟩
  · simpa [congrArg Prod.snd hEq] using hm'
  · have hrcBv : (I.run hM hext hfn hDet.toSafe c b1 b2 outLen hPre hFit).1.toBitVec =
        (hF.sig.2 ▸ (detOutcome M fn args m₀).1).1 := by rw [congrArg Prod.fst hEq]
    rw [retCast_eq hDet.sig.2 (detOutcome M fn args m₀).1 _ hrcBv]; exact hret

/-- Arch-free native bridge for fuel-free `fastInterpByte3`: `base = 0` execution agrees with
compiled `x86-64` or `Arm64` native execution at ANY valid `(p1, p2, po)`. -/
public theorem byte3_fastInterp_eq_native
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl M [] [] nX maxBound) (h : T.mach.Host)
    (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hexits : M.exits = [])
    (hdet : M.opsDet = true) (hleg : LegalSigAll lt M.fns) (hfn : fn ∈ M.fns)
    (hDet : DetByte3 Γ M fn Pre) (c : { P : Prog // compile M = .ok P })
    (b1 b2 : ByteArray) (outLen : Nat) (hPre : Pre b1 b2 outLen)
    (hFit : b1.size + b2.size + outLen < USize.size) (p1 p2 po : BitVec 64) (m₀ : Mem 64)
    (hOk : Byte3PlacementOk p1 p2 po b1 b2 outLen)
    (hm₀ : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m₀)
    (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : T.ArgsIn (hDet.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) s)
    (hra : T.frameSpec.raReg s ra) (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (Eq m₀ ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound fn.name) ⋆ R)
      (T.mach.mem s)) :
    let res := fastInterpByte3.run hM hext hfn hDet.toSafe c b1 b2 outLen hPre hFit
    res.2.size = outLen ∧ Eventually (T.mach.step h) (fun st =>
      T.mach.pc st = ra ∧ ∃ m' : Mem 64,
        byte3Heap p1 b1.data.toList p2 b2.data.toList po res.2.data.toList m' ∧
        T.RetsIn (hDet.sig.2 ▸ byte3RetTuple res.1) (T.mach.data st) ∧
        T.Restored s (T.mach.data st) ∧
        (Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound fn.name) ⋆ R)
          (T.mach.mem (T.mach.data st)))
      (T.mach.mkState s (T.mach.labelAddr h fn.name)) :=
  byte3_interp_eq_native fastInterpByte3 cert h k₀ hc hu hM hext hexits hdet hleg hfn
    hDet c b1 b2 outLen hPre hFit p1 p2 po m₀ hOk hm₀ s ra R hargs hra hsp hmem

/-! ## Section 7: `RelocCheck` Determinism Helpers -/

/-- Canonical 3-region `RelocCfg` for 3-array functions (`b1`, `b2`, `out` byte buffers). -/
@[expose] public def byte3RelocCfg : RelocCfg := ⟨[{}, {}, {}]⟩

/-- Canonical `RelocSig` for 3-array functions `(p1, len1, p2, len2, po, outLen) -> rc`
using unbounded pointers and scalar return code. -/
@[expose] public def byte3RelocSig : RelocSig :=
  ⟨[.ptr 0, .scal, .ptr 1, .scal, .ptr 2, .scal], [.scal]⟩

/-- Construct a `Placement` for `byte3RelocCfg` from `(p1, p2, po)` and buffer lengths. -/
@[expose] public def byte3Placement (p1 p2 po : BitVec 64)
    (b1 b2 : ByteArray) (outLen : Nat) : Placement where
  base r := match r with | 0 => p1 | 1 => p2 | _ => po
  size r := match r with | 0 => b1.size | 1 => b2.size | _ => outLen

private theorem not_mem_of_inter_empty {a b : Mem 64} (hd : a.inter b = ∅) {k : BitVec 64}
    (hk : k ∈ a) : b[k]? = none := by
  apply ExtHashMap.getElem?_eq_none
  intro hb
  have hmem : k ∈ a.inter b := by simp [inter_eq, mem_inter_iff, hk, hb]
  rw [hd] at hmem
  exact (Std.ExtHashMap.not_mem_empty hmem).elim

private theorem get?_union_disj3_mem {m1 m2 m3 : Mem 64} {k : BitVec 64} :
    k ∈ (m1.union m2).union m3 ↔ k ∈ m1 ∨ k ∈ m2 ∨ k ∈ m3 := by
  simp only [union_eq, mem_union_iff, or_assoc]

private theorem sep_byte3Heap_parts {p1 p2 po : BitVec 64} {bs1 bs2 bs3 : List UInt8}
    {m : Mem 64} (hm : byte3Heap p1 bs1 p2 bs2 po bs3 m) :
    m = ((bs1.At p1).union (bs2.At p2)).union (bs3.At po) ∧
    (bs1.At p1).inter (bs2.At p2) = ∅ ∧
    (bs1.At p1).inter (bs3.At po) = ∅ ∧
    (bs2.At p2).inter (bs3.At po) = ∅ := by
  rcases sep_iff.mp hm with ⟨m12, m3, hU, hD, hm12, rfl⟩
  rcases sep_iff.mp hm12 with ⟨m1, m2, hm12U, hd12, rfl, rfl⟩
  subst hm12U
  have hparts : (bs1.At p1).inter (bs3.At po) = ∅ ∧ (bs2.At p2).inter (bs3.At po) = ∅ := by
    simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff] at hD ⊢
    simp only [union_eq, mem_union_iff] at hD
    exact ⟨fun k ⟨hk1, hk3⟩ => hD k ⟨Or.inl hk1, hk3⟩,
           fun k ⟨hk2, hk3⟩ => hD k ⟨Or.inr hk2, hk3⟩⟩
  exact ⟨hU.symm, hd12, hparts.1, hparts.2⟩

private theorem byte3Heap_mem_dom {p1 p2 po : BitVec 64} {b1 b2 : ByteArray} {outLen : Nat}
    {m : Mem 64} (hm : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m)
    (k : BitVec 64) :
    (m.get? k).isSome = true → inDom byte3RelocCfg (byte3Placement p1 p2 po b1 b2 outLen) k := by
  intro hk
  obtain ⟨rfl, _, _, _⟩ := sep_byte3Heap_parts hm
  have hkMem : k ∈ ((b1.data.toList.At p1).union (b2.data.toList.At p2)).union
      ((List.replicate outLen (0 : UInt8)).At po) := by
    rw [mem_iff_isSome_getElem?]; simpa [get?_eq_getElem?] using hk
  rcases get?_union_disj3_mem.mp hkMem with h1 | h2 | h3
  · rcases (mem_At_iff _ _ _).mp h1 with ⟨off, hoff, rfl⟩
    exact ⟨0, by decide, ⟨off, by dsimp [byte3Placement]; rw [← byteArray_len b1]; exact hoff, rfl⟩⟩
  · rcases (mem_At_iff _ _ _).mp h2 with ⟨off, hoff, rfl⟩
    exact ⟨1, by decide, ⟨off, by dsimp [byte3Placement]; rw [← byteArray_len b2]; exact hoff, rfl⟩⟩
  · rcases (mem_At_iff _ _ _).mp h3 with ⟨off, hoff, rfl⟩
    exact ⟨2, by decide, ⟨off, by simpa [byte3Placement] using hoff, rfl⟩⟩

private theorem at_get_idx (p : BitVec 64) (bs : List UInt8) {off : Nat}
    (hlt : off < bs.length) (hb : bs.length ≤ 2 ^ 64) :
    (bs.At p)[p + BitVec.ofNat 64 off]? = some bs[off] := by
  rw [← get?_eq_getElem?, get?_At_idx _ _ _ (Nat.lt_of_lt_of_le hlt hb) hb]
  simp [List.getElem?_eq_getElem hlt]

private theorem byte3Heap_get_region {p1 p2 po : BitVec 64} {b1 b2 : ByteArray} {outLen : Nat}
    {m : Mem 64} (hOk : Byte3PlacementOk p1 p2 po b1 b2 outLen)
    (hm : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m)
    {r : Nat} (hr : r < 3) {off : Nat}
    (hoff : off < (byte3Placement p1 p2 po b1 b2 outLen).size r) :
    m.get? ((byte3Placement p1 p2 po b1 b2 outLen).base r + BitVec.ofNat 64 off) =
      some (if r = 0 then b1.data.toList[off]!
        else if r = 1 then b2.data.toList[off]! else (0 : UInt8)) := by
  obtain ⟨hmEq, d12, d13, d23⟩ := sep_byte3Heap_parts hm
  rw [hmEq, get?_eq_getElem?, union_eq, union_eq, getElem?_union, getElem?_union]
  have hb1 : b1.data.toList.length ≤ 2 ^ 64 := by
    rw [byteArray_len b1]; exact Nat.le_of_lt (by have := hOk.1; omega)
  have hb2 : b2.data.toList.length ≤ 2 ^ 64 := by
    rw [byteArray_len b2]; exact Nat.le_of_lt (by have := hOk.2.1; omega)
  have hb3 : (List.replicate outLen (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [List.length_replicate]; exact Nat.le_of_lt (by have := hOk.2.2; omega)
  match r with
  | 0 =>
    simp only [byte3Placement] at hoff ⊢
    have hlt : off < b1.data.toList.length := by rw [byteArray_len b1]; exact hoff
    have hk : p1 + BitVec.ofNat 64 off ∈ b1.data.toList.At p1 :=
      (mem_At_iff _ _ _).mpr ⟨off, hlt, rfl⟩
    rw [not_mem_of_inter_empty d13 hk, not_mem_of_inter_empty d12 hk, Option.none_or,
      Option.none_or, at_get_idx p1 _ hlt hb1]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  | 1 =>
    simp only [byte3Placement] at hoff ⊢
    have hlt : off < b2.data.toList.length := by rw [byteArray_len b2]; exact hoff
    have hk : p2 + BitVec.ofNat 64 off ∈ b2.data.toList.At p2 :=
      (mem_At_iff _ _ _).mpr ⟨off, hlt, rfl⟩
    rw [not_mem_of_inter_empty d23 hk, not_mem_of_inter_empty (disjoint_symm d12) hk,
      Option.none_or, Option.or_none, at_get_idx p2 _ hlt hb2]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  | 2 =>
    simp only [byte3Placement] at hoff ⊢
    have hlt : off < (List.replicate outLen (0 : UInt8)).length := by
      rw [List.length_replicate]; exact hoff
    have hk : po + BitVec.ofNat 64 off ∈ (List.replicate outLen (0 : UInt8)).At po :=
      (mem_At_iff _ _ _).mpr ⟨off, hlt, rfl⟩
    rw [not_mem_of_inter_empty (disjoint_symm d13) hk,
      not_mem_of_inter_empty (disjoint_symm d23) hk, Option.or_none, Option.or_none,
      at_get_idx po _ hlt hb3]; simp [List.getElem_replicate]
  | n + 3 => omega

private theorem byte3RelocCfg_isScalar (r off : Nat) :
    byte3RelocCfg.isScalarByte r off = true := by
  match r with | 0 | 1 | 2 | _ + 3 => rfl

private theorem byte3Placement_size_eq (p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64)
    (b1 b2 : ByteArray) (outLen : Nat) {r : Nat} (hr : r < byte3RelocCfg.numRegions) :
    (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen).size r =
      (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r := by
  have hr3 : r < 3 := hr; match r with | 0 | 1 | 2 => rfl | _ + 3 => omega

private theorem byte3_memRel_get {p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64}
    {b1 b2 : ByteArray} {outLen : Nat} {m₁ m₂ : Mem 64}
    (h1 : Byte3PlacementOk p1₁ p2₁ po₁ b1 b2 outLen)
    (h2 : Byte3PlacementOk p1₂ p2₂ po₂ b1 b2 outLen)
    (hm1 : byte3Heap p1₁ b1.data.toList p2₁ b2.data.toList po₁ (List.replicate outLen 0) m₁)
    (hm2 : byte3Heap p1₂ b1.data.toList p2₂ b2.data.toList po₂ (List.replicate outLen 0) m₂)
    {r : Nat} (hr : r < 3) {off : Nat}
    (hoff : off < (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r) :
    m₁.get? ((byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).base r + BitVec.ofNat 64 off) =
      m₂.get? ((byte3Placement p1₂ p2₂ po₂ b1 b2 outLen).base r + BitVec.ofNat 64 off) := by
  have hsz := byte3Placement_size_eq p1₁ p2₁ po₁ p1₂ p2₂ po₂ b1 b2 outLen hr
  rw [byte3Heap_get_region h1 hm1 hr hoff, byte3Heap_get_region h2 hm2 hr (hsz ▸ hoff)]

private theorem byte3_memRel {p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64}
    {b1 b2 : ByteArray} {outLen : Nat} {m₁ m₂ : Mem 64}
    (h1 : Byte3PlacementOk p1₁ p2₁ po₁ b1 b2 outLen)
    (h2 : Byte3PlacementOk p1₂ p2₂ po₂ b1 b2 outLen)
    (hm1 : byte3Heap p1₁ b1.data.toList p2₁ b2.data.toList po₁ (List.replicate outLen 0) m₁)
    (hm2 : byte3Heap p1₂ b1.data.toList p2₂ b2.data.toList po₂ (List.replicate outLen 0) m₂) :
    MemRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)
      (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen) m₁ m₂ where
  dom₁ := byte3Heap_mem_dom hm1
  dom₂ := byte3Heap_mem_dom hm2
  mappedEq r hr off hoff := by rw [byte3_memRel_get h1 h2 hm1 hm2 hr hoff]
  scalarBytes r hr off hoff _ := byte3_memRel_get h1 h2 hm1 hm2 hr hoff
  ptrSlots r _ _ hsd := by match r with | 0 | 1 | 2 => cases hsd | _ + 3 => contradiction
  fieldRanges₁ r _ _ hsd := by match r with | 0 | 1 | 2 => cases hsd | _ + 3 => contradiction
  fieldRanges₂ r _ _ hsd := by match r with | 0 | 1 | 2 => cases hsd | _ + 3 => contradiction

private theorem byte3_tupValRel {p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64}
    {b1 b2 : ByteArray} {outLen : Nat} {fn : Fn}
    (has : fn.as = [i64, i64, i64, i64, i64, i64]) :
    TupValRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)
      (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen) byte3RelocSig.argKinds fn.as
      (has ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen)
      (has ▸ byte3ArgsTuple p1₂ b1.size p2₂ b2.size po₂ outLen) := by
  rcases fn with ⟨nm, as, rs, body⟩; dsimp at has; subst has
  refine ⟨⟨by decide, ?_⟩, ⟨rfl, trivial⟩, ⟨by decide, ?_⟩, ⟨rfl, trivial⟩,
    ⟨by decide, ?_⟩, ⟨rfl, trivial⟩, trivial⟩
  all_goals dsimp [byte3Placement, Placement.delta]; bv_omega

private theorem at_disj_of_validPlacement {ρ : Placement}
    (hvp : ValidPlacement byte3RelocCfg ρ) {r₁ r₂ : Nat} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (hne : r₁ ≠ r₂) {bs₁ bs₂ : List UInt8} (hs₁ : bs₁.length ≤ ρ.size r₁)
    (hs₂ : bs₂.length ≤ ρ.size r₂) :
    (bs₁.At (ρ.base r₁)).inter (bs₂.At (ρ.base r₂)) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k hk; rw [inter_eq, mem_inter_iff] at hk
  rcases (mem_At_iff _ _ _).mp hk.1 with ⟨i, hi, rfl⟩
  rcases (mem_At_iff _ _ _).mp hk.2 with ⟨j, hj, heq⟩
  exact hvp.disjoint r₁ hr₁ r₂ hr₂ hne (ρ.base r₁ + BitVec.ofNat 64 i)
    ⟨i, Nat.lt_of_lt_of_le hi hs₁, rfl⟩ ⟨j, Nat.lt_of_lt_of_le hj hs₂, heq⟩

private theorem byte3Heap_of_memRel {p1₁ p2₁ po₁ : BitVec 64}
    {b1 b2 : ByteArray} {outLen : Nat} {m₁ m : Mem 64} {ρ : Placement}
    (hOk1 : Byte3PlacementOk p1₁ p2₁ po₁ b1 b2 outLen)
    (hm1 : byte3Heap p1₁ b1.data.toList p2₁ b2.data.toList po₁ (List.replicate outLen 0) m₁)
    (hvp : ValidPlacement byte3RelocCfg ρ)
    (hsz : ∀ r, r < byte3RelocCfg.numRegions →
      (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r = ρ.size r)
    (hm : MemRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen) ρ m₁ m) :
    Byte3PlacementOk (ρ.base 0) (ρ.base 1) (ρ.base 2) b1 b2 outLen ∧
    byte3Heap (ρ.base 0) b1.data.toList (ρ.base 1) b2.data.toList (ρ.base 2)
      (List.replicate outLen 0) m := by
  have hsz0 : ρ.size 0 = b1.size := (hsz 0 (by decide)).symm
  have hsz1 : ρ.size 1 = b2.size := (hsz 1 (by decide)).symm
  have hsz2 : ρ.size 2 = outLen := (hsz 2 (by decide)).symm
  have hOk : Byte3PlacementOk (ρ.base 0) (ρ.base 1) (ρ.base 2) b1 b2 outLen := by
    have f0 := hvp.fits 0 (by decide); have f1 := hvp.fits 1 (by decide)
    have f2 := hvp.fits 2 (by decide)
    rw [hsz0] at f0; rw [hsz1] at f1; rw [hsz2] at f2
    exact ⟨by omega, by omega, by omega⟩
  have len1 : b1.data.toList.length ≤ ρ.size 0 := by
    rw [hsz0, byteArray_len b1]; exact Nat.le_refl _
  have len2 : b2.data.toList.length ≤ ρ.size 1 := by
    rw [hsz1, byteArray_len b2]; exact Nat.le_refl _
  have len3 : (List.replicate outLen (0 : UInt8)).length ≤ ρ.size 2 := by
    rw [hsz2, List.length_replicate]; exact Nat.le_refl _
  let a1 := b1.data.toList.At (ρ.base 0); let a2 := b2.data.toList.At (ρ.base 1)
  let a3 := (List.replicate outLen (0 : UInt8)).At (ρ.base 2)
  have d12 := at_disj_of_validPlacement hvp (r₁ := 0) (r₂ := 1) (by decide) (by decide)
    (by decide) len1 len2
  have d13 := at_disj_of_validPlacement hvp (r₁ := 0) (r₂ := 2) (by decide) (by decide)
    (by decide) len1 len3
  have d23 := at_disj_of_validPlacement hvp (r₁ := 1) (r₂ := 2) (by decide) (by decide)
    (by decide) len2 len3
  have d123 : (a1.union a2).inter a3 = ∅ := by
    simp only [eq_empty_iff_forall_not_mem, inter_eq, mem_inter_iff, union_eq, mem_union_iff]
    rintro k ⟨h1 | h2, h3⟩
    · have hc : k ∈ a1.inter a3 := by simp [inter_eq, mem_inter_iff, h1, h3]
      rw [d13] at hc; exact Std.ExtHashMap.not_mem_empty hc
    · have hc : k ∈ a2.inter a3 := by simp [inter_eq, mem_inter_iff, h2, h3]
      rw [d23] at hc; exact Std.ExtHashMap.not_mem_empty hc
  have hheap : byte3Heap (ρ.base 0) b1.data.toList (ρ.base 1) b2.data.toList (ρ.base 2)
      (List.replicate outLen 0) ((a1.union a2).union a3) := by
    dsimp only [byte3Heap, bytes]
    exact sep_iff.mpr ⟨a1.union a2, a3, rfl, d123, sep_iff.mpr ⟨a1, a2, rfl, d12, rfl, rfl⟩, rfl⟩
  have hstep : ∀ (r : Nat) (hr : r < 3) (off : Nat)
      (ho1 : off < (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r)
      (ho2 : off < (byte3Placement (ρ.base 0) (ρ.base 1) (ρ.base 2) b1 b2 outLen).size r),
      m[ρ.base r + BitVec.ofNat 64 off]? =
        ((a1.union a2).union a3)[ρ.base r + BitVec.ofNat 64 off]? := by
    intro r hr off ho1 ho2
    have hsb := hm.scalarBytes r hr off ho1 (byte3RelocCfg_isScalar r off)
    have hbase : (byte3Placement (ρ.base 0) (ρ.base 1) (ρ.base 2) b1 b2 outLen).base r =
        ρ.base r := by match r with | 0 | 1 | 2 => rfl | _ + 3 => omega
    rw [← get?_eq_getElem?, ← hsb, byte3Heap_get_region hOk1 hm1 hr ho1]
    have hg := byte3Heap_get_region hOk hheap hr ho2
    rw [hbase, get?_eq_getElem?] at hg; exact hg.symm
  have hmEq : m = (a1.union a2).union a3 := by
    apply ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ (a1.union a2).union a3
    · rcases get?_union_disj3_mem.mp hk with hk1 | hk2 | hk3
      · rcases (mem_At_iff _ _ _).mp hk1 with ⟨off, hoff, rfl⟩
        have hl : off < b1.size := by rw [← byteArray_len b1]; exact hoff
        exact hstep 0 (by decide) off hl hl
      · rcases (mem_At_iff _ _ _).mp hk2 with ⟨off, hoff, rfl⟩
        have hl : off < b2.size := by rw [← byteArray_len b2]; exact hoff
        exact hstep 1 (by decide) off hl hl
      · rcases (mem_At_iff _ _ _).mp hk3 with ⟨off, hoff, rfl⟩
        have hl : off < outLen := by
          rw [← List.length_replicate (n := outLen) (a := (0 : UInt8))]; exact hoff
        exact hstep 2 (by decide) off hl hl
    · rw [ExtHashMap.getElem?_eq_none hk, ExtHashMap.getElem?_eq_none]; intro hmem
      have hsome : (m.get? k).isSome = true := by
        rw [get?_eq_getElem?]; exact mem_iff_isSome_getElem?.mp hmem
      rcases hm.dom₂ k hsome with ⟨r, hr, off, hoff, rfl⟩
      have hr3 : r < 3 := hr; apply hk; apply get?_union_disj3_mem.mpr
      match r with
      | 0 => exact Or.inl ((mem_At_iff _ _ _).mpr
          ⟨off, by rw [byteArray_len b1, ← hsz0]; exact hoff, rfl⟩)
      | 1 => exact Or.inr (Or.inl ((mem_At_iff _ _ _).mpr
          ⟨off, by rw [byteArray_len b2, ← hsz1]; exact hoff, rfl⟩))
      | 2 => exact Or.inr (Or.inr ((mem_At_iff _ _ _).mpr
          ⟨off, by rw [List.length_replicate, ← hsz2]; exact hoff, rfl⟩))
      | n + 3 => omega
  rw [hmEq]; exact ⟨hOk, hheap⟩

private theorem tupValRel_byte3_eq {p1₁ p2₁ po₁ : BitVec 64}
    {b1 b2 : ByteArray} {outLen : Nat} {ρ : Placement}
    {fn_as : List Ty} (has : fn_as = [i64, i64, i64, i64, i64, i64]) {args : Tup Val fn_as}
    (htup : TupValRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen) ρ
      byte3RelocSig.argKinds fn_as (has ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen) args) :
    args = has ▸ byte3ArgsTuple (ρ.base 0) b1.size (ρ.base 1) b2.size (ρ.base 2) outLen := by
  subst has
  rcases htup with ⟨⟨_, hp1⟩, ⟨hl1, _⟩, ⟨_, hp2⟩, ⟨hl2, _⟩, ⟨_, hpo⟩, ⟨ho, _⟩, _⟩
  rcases args with ⟨a0, a1, a2, a3, a4, a5, u⟩; cases u
  dsimp [byte3ArgsTuple, byte3Placement, Placement.delta] at hp1 hl1 hp2 hl2 hpo ho ⊢
  rw [hp1, hp2, hpo, ← hl1, ← hl2, ← ho]; simp only [Prod.mk.injEq, and_true, true_and]
  exact ⟨by rw [BitVec.add_comm p1₁, BitVec.sub_add_cancel],
    by rw [BitVec.add_comm p2₁, BitVec.sub_add_cancel],
    by rw [BitVec.add_comm po₁, BitVec.sub_add_cancel]⟩

private theorem moduleOk_runEnv {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hdet : M.opsDet = true) : ModuleOk (runEnv M) M := by
  refine ⟨hM.nodup, fun pre f post hsp => ?_⟩
  obtain ⟨hwf_f, hc_f, _⟩ := hM.fnsOk pre f post hsp
  have hf : f ∈ M.fns := by rw [hsp]; simp
  exact ⟨hwf_f, hc_f, fun xs m Q X hr =>
    runEnv_wp_of_mem hM.nodup hdet (fun _ _ _ _ _ _ _ hp => hp) hf hwf_f xs m Q X hr⟩

/-- Construct `DetByte3` for `(runEnv M)` from `Byte3Safe` + `M.opsDet = true` whenever a pure
function `F` matches `detOutcome` across all valid 3-array placements. -/
public theorem DetByte3.ofOpsDet_detOutcome {Γ : Env} {M : Module} {fn : Fn}
    {Pre : ByteArray → ByteArray → Nat → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hdet : M.opsDet = true) (hfn : fn ∈ M.fns)
    (hSafe : Byte3Safe (runEnv M) M fn Pre)
    (F : ByteArray → ByteArray → Nat → UInt64 × ByteArray)
    (hEq : ∀ (b1 b2 : ByteArray) (outLen : Nat), Pre b1 b2 outLen →
      ∀ (p1 p2 po : BitVec 64) (m : Mem 64),
      Byte3PlacementOk p1 p2 po b1 b2 outLen →
      byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m →
      let out := detOutcome M fn (hSafe.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) m
      UInt64.ofBitVec (hSafe.sig.2 ▸ out.1).1 = (F b1 b2 outLen).1 ∧
      out.2.loadBytes po outLen = some (F b1 b2 outLen).2.data.toList ∧
      byte3Heap p1 b1.data.toList p2 b2.data.toList po (F b1 b2 outLen).2.data.toList out.2 ∧
      (F b1 b2 outLen).2.size = outLen) :
    DetByte3 (runEnv M) M fn Pre := by
  have hMr := moduleOk_runEnv hM hdet
  refine ⟨F, ⟨hSafe.sig, fun b1 b2 outLen hPre p1 p2 po m hOk hm => ?_⟩⟩
  let args := hSafe.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen
  have hwp := wp_to_ofModule hMr hfn (hSafe.wp b1 b2 outLen hPre p1 p2 po m hOk hm)
  obtain ⟨fuel, res, m', hrun, _⟩ := interpFn_terminates_of_wp hMr hext hfn hwp
  have hd := detOutcome_eq_of_interpFn hrun
  obtain ⟨hrc, _, hmF, hszF⟩ := hEq b1 b2 outLen hPre p1 p2 po m hOk hm
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hfn
  obtain ⟨_, _, hfn_wp⟩ := hMr.fnsOk pre fn post hsp
  have hrun_env : runEnv M fn.name fn.as fn.rs args m
      (fun r m'' => r = res ∧ m'' = m') (fun _ _ _ _ => False) :=
    runEnv_of_interpFn hM.nodup hfn hrun ⟨rfl, rfl⟩
  refine wp_mono ?_ (fun _ _ _ _ x => x) _ _ (hfn_wp args m _ _ hrun_env)
  rintro r m'' ⟨rfl, rfl⟩
  rw [hd] at hrc
  refine ⟨(F b1 b2 outLen).2, hszF, by simpa [hd] using hmF, Prod.ext hrc rfl⟩

/-- For any module passing `Module.relocCheck` with `M.opsDet = true` and `Byte3Safe`, any two
`ValidPlacement`s for `byte3RelocCfg` yield identical `rc` and logical output bytes under
`detOutcome`. -/
public theorem byte3_reloc_valid_det {tbl : SigTable} {hintsOf : Sym → BlockHints}
    {Γ : Env} {M : Module} {fn : Fn} {Pre : ByteArray → ByteArray → Nat → Prop}
    (hrel : Module.relocCheck byte3RelocCfg tbl hintsOf M = true)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hdet : M.opsDet = true) (hfn : fn ∈ M.fns)
    (hlook : tbl.lookup fn.name = some byte3RelocSig)
    (hSafe : Byte3Safe Γ M fn Pre) {b1 b2 : ByteArray} {outLen : Nat} (hPre : Pre b1 b2 outLen)
    {p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64} {m₁ m₂ : Mem 64}
    (hOk1 : Byte3PlacementOk p1₁ p2₁ po₁ b1 b2 outLen)
    (hOk2 : Byte3PlacementOk p1₂ p2₂ po₂ b1 b2 outLen)
    (hm1 : byte3Heap p1₁ b1.data.toList p2₁ b2.data.toList po₁ (List.replicate outLen 0) m₁)
    (hm2 : byte3Heap p1₂ b1.data.toList p2₂ b2.data.toList po₂ (List.replicate outLen 0) m₂)
    (hvp1 : ValidPlacement byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen))
    (hvp2 : ValidPlacement byte3RelocCfg (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen))
    (hmid : RelocMidFit byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)) :
    let args₁ := hSafe.sig.1 ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen
    let args₂ := hSafe.sig.1 ▸ byte3ArgsTuple p1₂ b1.size p2₂ b2.size po₂ outLen
    (detOutcome M fn args₁ m₁).1 = (detOutcome M fn args₂ m₂).1 ∧
    (∀ off, off < outLen →
      logicalByte (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)
        (detOutcome M fn args₁ m₁).2 2 off =
      logicalByte (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen)
        (detOutcome M fn args₂ m₂).2 2 off) := by
  have hM_run := moduleOk_runEnv hM hdet
  have h1_wp := wp_to_ofModule hM hfn (hSafe.wp b1 b2 outLen hPre p1₁ p2₁ po₁ m₁ hOk1 hm1)
  obtain ⟨fuel₁, _, _, hrun₁, _⟩ := interpFn_terminates_of_wp hM hext hfn h1_wp
  have hrun₁_env : ∃ Q₁, runEnv M fn.name fn.as fn.rs
      (hSafe.sig.1 ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen) m₁ Q₁
      (fun _ _ _ _ => False) :=
    ⟨fun _ _ => True, runEnv_of_interpFn hM.nodup hfn hrun₁ trivial⟩
  have hsz_eq : ∀ r, r < byte3RelocCfg.numRegions →
      (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r =
      (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen).size r :=
    fun r hr => (byte3Placement_size_eq p1₁ p2₁ po₁ p1₂ p2₂ po₂ b1 b2 outLen hr).symm
  have hall : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ValidPlacement byte3RelocCfg ρ →
      (∀ r, r < byte3RelocCfg.numRegions →
        (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen).size r = ρ.size r) →
      TupValRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen) ρ
        byte3RelocSig.argKinds fn.as
        (hSafe.sig.1 ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen) args →
      MemRel byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen) ρ m₁ m →
      ∃ Q, runEnv M fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False) := by
    intro ρ args m hvp hsz_r htup hm_r
    obtain ⟨hOk_ρ, hm_ρ⟩ := byte3Heap_of_memRel hOk1 hm1 hvp hsz_r hm_r
    have hwp_ρ := wp_to_ofModule hM hfn
      (hSafe.wp b1 b2 outLen hPre (ρ.base 0) (ρ.base 1) (ρ.base 2) m hOk_ρ hm_ρ)
    rw [← tupValRel_byte3_eq hSafe.sig.1 htup] at hwp_ρ
    obtain ⟨fuel, _, _, hrun, _⟩ := interpFn_terminates_of_wp hM hext hfn hwp_ρ
    exact ⟨fun _ _ => True, runEnv_of_interpFn hM.nodup hfn hrun trivial⟩
  have resRel := Module.detOutcome_reloc_moduleOk hrel hM_run hext hfn hlook hvp1 hvp2 hsz_eq hmid
    rfl (by decide) (by decide) (byte3_tupValRel hSafe.sig.1) (byte3_memRel hOk1 hOk2 hm1 hm2)
    hrun₁_env hall
  refine ⟨resRel.2.2.1 (by decide), fun off hoff => resRel.2.2.2 2 (by decide) off hoff rfl⟩

end LeanQbe.T.FastInterp
