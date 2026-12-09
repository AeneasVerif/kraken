/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.HareCrypto.CryptoBridge
public import LeanQbe.T.Examples.HareCrypto.Ed25519Bridge
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
public import LeanQbe.T.Examples.Crypto.X25519.Proofs2
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-! # HARE-STD-3 End-to-End Composed Hare + Verified Crypto Certificates (`Cert.lean`)
Establishes CT-free `ModuleOk` certificates for ChaCha20-Poly1305 and Ed25519, verified
HARE-COMPILER crypto wrappers/composition (`hareSha256Mod`, `hareChaChaMod`, `hareEd25519Mod`,
`hareCryptoSuiteMod`), and `ModuleOk.linkExits` certificates (`<= std3`, `0` ISA, `0` `sorry`). -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.HareCrypto
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.Hare LeanQbe.T.Native LeanQbe.T.ProofUtil
open scoped LeanQbe.T.Frontend.Hare LeanQbe.T.C0Grind
local notation "b64" => BitVec.ofNat 64
local notation "B64" => BitVec 64
local notation "Bytes" => List UInt8
local notation "MPred" => Mem 64 → Prop
local macro "EA(" bs:term ", " p:term ")" : term => `(Eq (($bs).At ($p)))
/-! ## 3. HARE-STD-3 Composed Hare + Verified Crypto Bridge & `ModuleOk.linkExits` Suite -/
open LeanQbe.T.Examples.Crypto.Sha256 (H0 compressBytes padMessage chunkBlocks u64ToBEBytes
  sha256 sha256Digest wordToLEBytes)
open LeanQbe.T.Examples.Crypto.ChaChaPoly (poly1305_mac poly1305_mac_length aeadMaxPtLen
  aeadSealCombined aeadSealCombined_length aeadOpenCT aeadOpenCT_spec)
open LeanQbe.T.Examples.Crypto.Ed25519 (edDerivePubkeySpec edScalarReduceBytes)
local notation "nptr" => nullablePtrAddr
local notation "HWp" => Frontend.Hare.Expr.Wp
local macro "HWp(" r:term ")" : term => `(Frontend.Hare.Expr.Wp (retTy := $r))
local notation "HWf" => Frontend.Hare.Expr.Wf
local notation "sha256ReqTy" => slicesReqTy "sha256_req" ["out", "msg", "work"]
local notation "rfl2" => (fun _ _ => rfl)

@[expose] public def retOkVal : HVal hareCryptoRes := Sum.inl ()
@[expose] public def retErrVal (c : BitVec 8) : HVal hareCryptoRes := Sum.inr (Sum.inl c)
public abbrev errOr (Q : HPost hareCryptoRes) (m : Mem 64) (ok : Prop) :
    Option (BitVec 8) → Prop
  | some e => Q (retErrVal e) m | none => ok
private theorem retOk_wf {V₁ V₂ L₁ L₂ F₁ F₂ Gv Gl Gf} :
    Frontend.Hare.Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂)
      Gv Gl Gf retOk retOk := .ret (.cast _ (.const (t := HareTy.void) ()))
private theorem retErr_wf {V₁ V₂ L₁ L₂ F₁ F₂ Gv Gl Gf} (c : BitVec 8) :
    Frontend.Hare.Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂)
      Gv Gl Gf (retErr c) (retErr c) := .ret (.cast _ (.cast _ (.const (t := HareTy.u8) c)))
private theorem retOk_wp {ds Q PR A m} (h : unwind ds.length ds (fun m' => PR retOkVal m') m) :
    HWp ds Q PR A retOk m := h
private theorem retErr_wp {ds Q PR A m} {c : BitVec 8}
    (h : unwind ds.length ds (fun m' => PR (retErrVal c) m') m) : HWp ds Q PR A (retErr c) m := h
private theorem nat_pos32 : 0 < 32 := Nat.zero_lt_succ 31
private theorem nat_pos44 : 0 < 44 := Nat.zero_lt_succ 43
private theorem nat_pos56 : 0 < 56 := Nat.zero_lt_succ 55
private theorem nat_pos64 : 0 < 64 := Nat.zero_lt_succ 63
private theorem nat_le_32_44 : 32 ≤ 44 := Nat.le_add_right 32 12
private theorem nat_lt64_12 : 12 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_16 : 16 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_32 : 32 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_44 : 44 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_56 : 56 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_64 : 64 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_88 : 88 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_128 : 128 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_192 : 192 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_236 : 236 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem u64ToBEBytes_len (n : Nat) : (u64ToBEBytes n).length = 8 := rfl
private theorem maxMsgLen_lt64 : 2305843009213693951 < 2 ^ 64 := by decide
private theorem unwind_nil_len {K : Mem 64 → Prop} {m : Mem 64} :
    unwind ([] : List DeferWp).length [] K m = K m := rfl
@[expose] public def cryptoResPart : ErrPartition [HareTy.void, hareErrTy] [HareTy.void]
    hareCryptoRes :=
  .ok rfl (.err rfl (.union Member.here.there) .nil)
private def sha256CompressHSpec : FnSpec sha256CompressDecl.as sha256CompressDecl.r :=
  fun (out?, st?, blk?, wrk?, ()) m Q _ => ∃ (init : Crypto.Sha256.State)
    (out0 blk work0 : Bytes) (R : MPred), out0.length = 32 ∧ blk.length = 64 ∧ work0.length = 64 ∧
    (EA(out0, nptr out?) ⋆ EA(init.toLEBytes, nptr st?) ⋆ EA(blk, nptr blk?) ⋆
      EA(work0, nptr wrk?) ⋆ R) m ∧ ∀ (work' : Bytes) (m' : Mem 64), work'.length = 64 →
    (EA((compressBytes init blk).toLEBytes, nptr out?) ⋆ EA(init.toLEBytes, nptr st?) ⋆
      EA(blk, nptr blk?) ⋆ EA(work', nptr wrk?) ⋆ R) m' → Q 0#64 m'
private def poly1305HSpec : FnSpec poly1305Decl.as poly1305Decl.r :=
  fun (tw?, k?, kl, msg?, ml, ()) m Q _ => ∃ (ws0 keyBs msgBs : Bytes) (R : MPred),
    ws0.length = 56 ∧ keyBs.length < 2 ^ 64 ∧ msgBs.length < 2 ^ 64 ∧ kl = b64 keyBs.length ∧
    ml = b64 msgBs.length ∧ (EA(ws0, nptr tw?) ⋆ EA(keyBs, nptr k?) ⋆ EA(msgBs, nptr msg?) ⋆ R) m
    ∧ ∀ (rc : B64) (tagOut wsTail : Bytes) (m' : Mem 64), tagOut.length = 16 → wsTail.length = 40
    → (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ keyBs.length = 32) → (rc = 1#64 → tagOut =
      poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) → (EA(tagOut ++ wsTail, nptr tw?) ⋆
      EA(keyBs, nptr k?) ⋆ EA(msgBs, nptr msg?) ⋆ R) m' → Q rc m'
private def aeadSealHSpec : FnSpec aeadSealDecl.as aeadSealDecl.r :=
  fun (ows?, kn?, aad?, al, pt?, pl, ()) m Q _ => aeadMaxPtLen < pl.toNat ∧ Q 0#64 m ∨
    ∃ (ws0 knBs aadBs ptBs : Bytes) (R : MPred), ws0.length = ptBs.length + 88 ∧ knBs.length = 44 ∧
      aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ aeadMaxPtLen ∧ ptBs.length + 88 ≤ 2 ^ 64 ∧
      al = b64 aadBs.length ∧ pl = b64 ptBs.length ∧ (EA(ws0, nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆
        EA(aadBs, nptr aad?) ⋆ EA(ptBs, nptr pt?) ⋆ R) m ∧ ∀ m',
      (EA(aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs ++ List.replicate 72 0,
        nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆ EA(ptBs, nptr pt?) ⋆ R) m' →
      Q 1#64 m'
private def aeadOpenHSpec : FnSpec aeadOpenDecl.as aeadOpenDecl.r :=
  fun (ows?, kn?, aad?, al, ct?, ctl, ()) m Q _ =>
    (ctl.toNat < 16 ∨ 16 + aeadMaxPtLen < ctl.toNat) ∧ Q 0#64 m ∨
    ∃ (ws0 knBs aadBs ctTagBs : Bytes) (ctLen : Nat) (R : MPred), ctTagBs.length = ctLen + 16 ∧
      ws0.length = ctLen + 88 ∧ knBs.length = 44 ∧ aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧
      ctLen + 88 ≤ 2 ^ 64 ∧ al = b64 aadBs.length ∧ ctl = b64 ctTagBs.length ∧ (EA(ws0, nptr ows?)
        ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆ EA(ctTagBs, nptr ct?) ⋆ R) m ∧ ∀ m',
      let res := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen);
      (EA(res.2 ++ List.replicate 88 0, nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆
        EA(ctTagBs, nptr ct?) ⋆ R) m' → Q (if res.1 then 1#64 else 0#64) m'
private def edBytesHSpec (req0 reqOut : Nat) (outFn : Bytes → Bytes → Bytes) : FnSpec
    [HareTy.u8.nullablePtr, HareTy.size, HareTy.size, HareTy.size, HareTy.u8.nullablePtr,
    HareTy.size] HareTy.size := fun (p0?, l0, p1v, l1v, pout?, lout, ()) m Q _ => ∃ (in0Bs in1Bs
    out0Bs : Bytes) (R : MPred), in0Bs.length ≤ maxNativeArenaBytes ∧ in1Bs.length ≤
    maxNativeArenaBytes ∧ out0Bs.length ≤ maxNativeArenaBytes ∧ (EA(in0Bs, nptr p0?) ⋆
      EA(in1Bs, p1v) ⋆ EA(out0Bs, nptr pout?) ⋆ R) m ∧ l0 = b64 in0Bs.length ∧
    l1v = b64 in1Bs.length ∧ lout = b64 out0Bs.length ∧ ∀ (rc : B64) (outBs : Bytes) (m' : Mem 64),
    outBs.length = out0Bs.length → (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ in0Bs.length = req0 ∧
      out0Bs.length = reqOut) → (rc = 1#64 → outBs = outFn in0Bs in1Bs) → (rc = 0#64 → outBs =
      out0Bs) → (EA(outBs, nptr pout?) ⋆ EA(in0Bs, nptr p0?) ⋆ EA(in1Bs, p1v) ⋆ R) m' → Q rc m'
private abbrev edDerivePubkeyHSpec : FnSpec edDerivePubkeyDecl.as edDerivePubkeyDecl.r :=
  edBytesHSpec 32 32 (fun h _ => edDerivePubkeySpec h)
private abbrev edScalarReduceHSpec : FnSpec edScalarReduceDecl.as edScalarReduceDecl.r :=
  edBytesHSpec 64 32 (fun bs64 _ => edScalarReduceBytes bs64)
private theorem sha256CompressHSpec_ok : FnOk cryptoCEnv sha256CompressDecl.as sha256CompressDecl.r
    sha256CompressHSpec sha256CompressDecl.name := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, ⟨⟩⟩ ⟨i, o, b, w, R, h1, h2,
    h3, hm, hQ⟩
  exact Env.linkUnion_inl (by decide) (Env.linkUnion_inl (by decide)
    ⟨i, o, b, w, R, h1, h2, h3, hm, fun w' m' hw hm' => ⟨0#64, rfl, hQ w' m' hw hm'⟩⟩)
private theorem poly1305HSpec_ok :
    FnOk cryptoCEnv poly1305Decl.as poly1305Decl.r poly1305HSpec poly1305Decl.name := by
  rintro ⟨_, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ ⟨w, k, msg, R,
    h1, h2, h3, h4, h5, hm, hQ⟩
  exact Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ⟨w, k, msg, R, h1, h2, h3, h4,
    h5, hm, fun rc tag wt m' hA hB hC hD hE hm' => ⟨rc, rfl, hQ rc tag wt m' hA hB hC hD hE hm'⟩⟩)
private theorem aeadSealHSpec_ok :
    FnOk cryptoCEnv aeadSealDecl.as aeadSealDecl.r aeadSealHSpec aeadSealDecl.name := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ hS
  refine Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ?_)
  rcases hS with ⟨h, hq⟩ | ⟨w, kn, aad, pt, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩
  · exact Or.inl ⟨h, ⟨0#64, rfl, hq⟩⟩
  · exact Or.inr ⟨w, kn, aad, pt, R, h1, h2, h3, h4, h5, h6, h7, hm,
      fun m' h' => ⟨1#64, rfl, hQ m' h'⟩⟩
private theorem aeadOpenHSpec_ok :
    FnOk cryptoCEnv aeadOpenDecl.as aeadOpenDecl.r aeadOpenHSpec aeadOpenDecl.name := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ hS
  refine Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ?_)
  rcases hS with ⟨h, hq⟩ | ⟨w, kn, aad, ct, cL, R, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩
  · exact Or.inl ⟨h, ⟨0#64, rfl, hq⟩⟩
  · exact Or.inr ⟨w, kn, aad, ct, cL, R, h1, h2, h3, h4, h5, h6, h7, h8, hm, fun m' hm' =>
      ⟨if (aeadOpenCT (kn.take 32) (kn.drop 32) aad (ct.take cL) (ct.drop cL)).1
        then 1#64 else 0#64, rfl, hQ m' hm'⟩⟩
private theorem edBytesHSpec_ok (req0 reqOut : Nat) (outFn : Bytes → Bytes → Bytes) (d : ExtDecl)
    (hdecl : d.as = [.nullablePtr .u8, .size, .size, .size, .nullablePtr .u8, .size] ∧ d.r =
      .size) (hspec : ∀ args m Q X, Ed25519Bridge.bytes6EnvSpec req0 reqOut none (fun _ _ => True)
      outFn args m Q X → cryptoCEnv d.name [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    FnOk cryptoCEnv d.as d.r (hdecl.1 ▸ hdecl.2 ▸ edBytesHSpec req0 reqOut outFn) d.name := by
  rcases d with ⟨nm, as, r⟩; dsimp only at hdecl; rcases hdecl with ⟨rfl, rfl⟩
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ E ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩
    ⟨i0, i1, o0, R, h1, h2, h3, hm, h4, h5, h6, hQ⟩
  exact hspec _ m _ (abortToXPost E) ⟨i0, i1, o0, R, h1, h2, h3, trivial, hm, h4, h5, h6,
    fun rc oB m' ho hrc hiff hok hnok hm' => ⟨rc, rfl, hQ rc oB m' ho hrc
      ⟨fun h => ⟨(hiff.mp h).1, (hiff.mp h).2.1⟩, fun h => hiff.mpr ⟨h.1, h.2, trivial⟩⟩
      hok hnok hm'⟩⟩
private theorem edDerivePubkeyHSpec_ok : FnOk cryptoCEnv edDerivePubkeyDecl.as edDerivePubkeyDecl.r
    edDerivePubkeyHSpec edDerivePubkeyDecl.name :=
  edBytesHSpec_ok 32 32 (fun h _ => edDerivePubkeySpec h) edDerivePubkeyDecl ⟨rfl, rfl⟩
    fun _ _ _ _ h => Env.linkUnion_inr (by decide) (Env.linkUnion_inr (by decide) h)
private theorem edScalarReduceHSpec_ok : FnOk cryptoCEnv edScalarReduceDecl.as edScalarReduceDecl.r
    edScalarReduceHSpec edScalarReduceDecl.name :=
  edBytesHSpec_ok 64 32 (fun bs _ => edScalarReduceBytes bs) edScalarReduceDecl ⟨rfl, rfl⟩
    fun _ _ _ _ h => Env.linkUnion_inr (by decide) (Env.linkUnion_inr (by decide) h)
public abbrev SliceCont (V L : HareTy → Type) (F : List HareTy → HareTy → Type)
    (ret t : HareTy) : List String → Type
  | [] => HExpr V L F ret t | _ :: rest => V HareTy.u8.slice → SliceCont V L F ret t rest
@[expose, reducible] public def sliceMems : (names : List String) →
    List (Sigma fun nm : String => Member (nm, HareTy.u8.slice) (sliceFieldsNames names))
  | [] => [] | nm :: r => ⟨nm, .here⟩ :: (sliceMems r).map fun ⟨s, m⟩ => ⟨s, m.there⟩
@[expose] public def bindSlices {V L F ret t nm fs} (req : V (.struct nm false fs)) :
    (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs)) →
    SliceCont V L F ret t (ms.map Sigma.fst) → HExpr V L F ret t
  | [], k => k
  | ⟨_, m⟩ :: r, k => .let_ (.projStruct m (.var req)) fun v => bindSlices req r (k v)
@[reducible] private def SliceContWf {V₁ V₂ L₁ L₂ F₁ F₂ ret t} (Gv : VarCtx V₁ V₂)
    (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂) : (ns : List String) →
    SliceCont V₁ L₁ F₁ ret t ns → SliceCont V₂ L₂ F₂ ret t ns → Prop
  | [], e₁, e₂ => HWf Gv Gl Gf e₁ e₂
  | _ :: r, f₁, f₂ => ∀ v₁ v₂, SliceContWf (⟨.slice .u8, (v₁, v₂)⟩ :: Gv) Gl Gf r (f₁ v₁) (f₂ v₂)
private theorem bindSlices_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    (ret t : HareTy) {nm : String} {fs : StructFields} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {r₁ : V₁ (.struct nm false fs)} {r₂ : V₂ (.struct nm false fs)} (hr : ⟨_,
    (r₁, r₂)⟩ ∈ Gv) : ∀ (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs))
    (k₁ : SliceCont V₁ L₁ F₁ ret t (ms.map Sigma.fst)) (k₂ : SliceCont V₂ L₂ F₂ ret t (ms.map
    Sigma.fst)), SliceContWf Gv Gl Gf _ k₁ k₂ → HWf Gv Gl Gf (bindSlices r₁ ms k₁) (bindSlices r₂
    ms k₂)
  | [], _, _, hk => hk
  | ⟨_, _⟩ :: r, k₁, k₂, hk => .let_ (.projStruct _ (.var hr)) fun v₁ v₂ =>
      bindSlices_wf ret t (List.mem_cons_of_mem _ hr) r (k₁ v₁) (k₂ v₂) (hk v₁ v₂)
private def applySlices {ret t nm fs} (vs : HVal (.struct nm false fs)) :
    (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs)) →
    SliceCont HVal Label FnSpec ret t (ms.map Sigma.fst) → HExpr HVal Label FnSpec ret t
  | [], k => k | ⟨_, mem⟩ :: rest, k => applySlices vs rest (k (ValStruct.get vs mem))
private theorem bindSlices_wp (ret t : HareTy) {nm fs ds} {Q : HPost t} {PR : HPost ret} {A m}
    (vs : HVal (.struct nm false fs)) : ∀ (ms : List (Sigma fun s : String => Member (s,
    HareTy.u8.slice) fs)) (k : SliceCont HVal Label FnSpec ret t (ms.map Sigma.fst)), HWp(ret) ds Q
    PR A (applySlices vs ms k) m → HWp(ret) ds Q PR A (bindSlices (V := HVal) vs ms k) m
  | [], _, h => h
  | ⟨_, _⟩ :: r, _, h => by
      dsimp only [bindSlices, Frontend.Hare.Expr.Wp]; exact bindSlices_wp ret t vs r _ h
@[expose] public def withReqSlices {V L F ret t} (nm : String) (ns : List String)
    (p : V (slicesReqTy nm ns).ptr)
    (k : SliceCont V L F ret t ((sliceMems ns).map Sigma.fst)) : HExpr V L F ret t :=
  .let_ (.deref (.var p)) fun req => bindSlices req (sliceMems ns) k
private theorem withReqSlices_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    (ret t : HareTy) {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} (nm : String)
    (ns : List String) {p₁ : V₁ (slicesReqTy nm ns).ptr} {p₂ : V₂ (slicesReqTy nm ns).ptr}
    (hp : ⟨_, (p₁, p₂)⟩ ∈ Gv) (k₁ : SliceCont V₁ L₁ F₁ ret t ((sliceMems ns).map Sigma.fst))
    (k₂ : SliceCont V₂ L₂ F₂ ret t ((sliceMems ns).map Sigma.fst)) (hk : ∀ r₁ r₂, SliceContWf
    (⟨slicesReqTy nm ns, (r₁, r₂)⟩ :: Gv) Gl Gf _ k₁ k₂) : HWf Gv Gl Gf (withReqSlices nm ns p₁
    k₁) (withReqSlices nm ns p₂ k₂) :=
  .let_ (.deref (.var hp)) fun r₁ r₂ =>
    bindSlices_wf ret t (List.mem_cons_self ..) (sliceMems ns) k₁ k₂ (hk r₁ r₂)
private theorem withReqSlices_wp (ret t : HareTy) {ds Q PR A m} (nm : String) (ns : List String)
    {p : HVal (slicesReqTy nm ns).ptr} {vs : HVal (slicesReqTy nm ns)} {R : MPred} (hm :
    (sliceStructAt p.addr ns vs ⋆ R) m) (k : SliceCont HVal Label FnSpec ret t ((sliceMems ns).map
    Sigma.fst)) (hk : HWp(ret) ds Q PR A (applySlices vs (sliceMems ns) k) m) : HWp(ret) ds Q PR
    A (withReqSlices nm ns p k) m :=
  ⟨vs, loadHare_slicesReq hm, bindSlices_wp ret t vs (sliceMems ns) k hk⟩
private theorem vg0 {s a fs} {vs : Frontend.Hare.ValStruct ((s, a) :: fs)} :
    ValStruct.get vs Member.here = vs.1 := rfl
private theorem vgS {x s t fs} {vs : Frontend.Hare.ValStruct ((s, t) :: fs)}
    (m : Member x fs) : ValStruct.get vs (Member.there m) = ValStruct.get vs.2 m := rfl
local macro "unslice" : tactic =>
  `(tactic| (dsimp only [sliceMems, List.map, applySlices]; repeat (first | erw [vgS] | erw [vg0])))
private theorem sha256_pad_1blk (msg : Bytes) (hrem : msg.length % 64 ≤ 55) : padMessage msg =
    msg.take (64 * (msg.length / 64)) ++ (msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)) := by
  have hlt := Nat.mod_lt msg.length nat_pos64; rw [padMessage]; dsimp only
  simp only [show (msg.length + 1) % 64 = msg.length % 64 + 1 by omega, show msg.length % 64 + 1 ≤
    56 by omega, ↓reduceIte, show 56 - (msg.length % 64 + 1) = 55 - msg.length % 64 by omega,
    List.append_assoc]
  rw [← List.append_assoc (msg.take _), List.take_append_drop]
private theorem sha256_pad_2blk (msg : Bytes) (hrem : 56 ≤ msg.length % 64) : padMessage msg =
    msg.take (64 * (msg.length / 64)) ++ ((msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (63 - msg.length % 64) 0) ++ (List.replicate 56 0 ++
    u64ToBEBytes (msg.length * 8))) := by
  have hlt := Nat.mod_lt msg.length nat_pos64
  have hz : (if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else
      120 - (msg.length + 1) % 64) = (63 - msg.length % 64) + 56 := by
    by_cases h63 : msg.length % 64 = 63
    · simp only [show (msg.length + 1) % 64 = 0 by omega, h63, Nat.zero_le, ↓reduceIte,
        Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    · simp only [show (msg.length + 1) % 64 = msg.length % 64 + 1 by omega,
        show ¬ msg.length % 64 + 1 ≤ 56 by omega, ↓reduceIte]; omega
  rw [padMessage]; dsimp only; rw [hz, rep_add]; simp only [List.append_assoc]
  rw [← List.append_assoc (msg.take _), List.take_append_drop]
private theorem chunkBlocks_append64 : ∀ k (pre tail : Bytes), pre.length = 64 * k → chunkBlocks
    (k + tail.length / 64) (pre ++ tail) = chunkBlocks k pre ++ chunkBlocks (tail.length / 64) tail
  | 0, pre, tail, hp => by
      have hn : pre = [] := List.eq_nil_of_length_eq_zero (by rw [hp, Nat.mul_zero])
      subst hn
      simp only [Nat.zero_add, List.nil_append, chunkBlocks]
  | k + 1, pre, tail, hp => by
      have hge : 64 ≤ pre.length := (by omega); rw [Nat.add_right_comm, chunkBlocks]
      simp only [show ¬ (pre ++ tail).length < 64 by rw [List.length_append]; omega, ↓reduceIte]
      rw [chunkBlocks]; simp only [show ¬ pre.length < 64 by omega, ↓reduceIte,
        List.take_append_of_le_length hge, List.drop_append_of_le_length hge, List.cons_append,
        chunkBlocks_append64 k (pre.drop 64) tail (by rw [List.length_drop, hp]; omega)]
private theorem chunkBlocks_exact1 (b : Bytes) (hb : b.length = 64) : chunkBlocks 1 b = [b] := by
  rw [chunkBlocks]
  simp only [hb, show ¬ (64 : Nat) < 64 by omega, ↓reduceIte,
    List.take_of_length_le (Nat.le_of_eq hb), chunkBlocks]
private theorem zero64_copy_set128 (tail : Bytes) (ht : tail.length < 64) :
    ((tail ++ List.replicate (64 - tail.length) 0).set tail.length 128) =
      tail ++ [128] ++ List.replicate (63 - tail.length) 0 := by
  rw [show 64 - tail.length = 1 + (63 - tail.length) by omega, rep_add]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.replicate_succ,
    List.cons_append, List.set_cons_zero]
  simp only [List.replicate_zero, List.nil_append, List.append_assoc, List.singleton_append]
private theorem sha256_fold_tail (msg blks : Bytes)
    (hpad : padMessage msg = msg.take (64 * (msg.length / 64)) ++ blks) :
    (chunkBlocks (msg.length / 64) (msg.take (64 * (msg.length / 64))) ++
      chunkBlocks (blks.length / 64) blks).foldl compressBytes H0 = sha256 msg := by
  let n := msg.length / 64; let pre := msg.take (64 * n)
  have hpL : pre.length = 64 * n := List.length_take_of_le (Nat.mul_div_le _ _)
  unfold sha256; rw [hpad]; symm; change (chunkBlocks ((pre ++ blks).length / 64) _).foldl _ _ = _
  rw [List.length_append, hpL, Nat.mul_add_div nat_pos64, chunkBlocks_append64 n pre blks hpL]
private theorem sha256_1blk_eq (msg : Bytes) (hrem : msg.length % 64 ≤ 55) :
    compressBytes ((chunkBlocks (msg.length / 64) (msg.take (64 * (msg.length / 64)))).foldl
      compressBytes H0) (msg.drop (64 * (msg.length / 64)) ++ [128] ++
      List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)) =
      sha256 msg := by
  have := Nat.div_add_mod msg.length 64; let blk := msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)
  have htL : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by
    rw [List.length_drop]; omega
  have hbL : blk.length = 64 := by
    dsimp only [blk]
    rw [List.length_append, List.length_append, List.length_append, htL, List.length_singleton,
      List.length_replicate, u64ToBEBytes_len]; omega
  have hfold := sha256_fold_tail msg blk (sha256_pad_1blk msg hrem)
  rw [hbL, show (64 / 64 : Nat) = 1 from rfl, chunkBlocks_exact1 blk hbL, List.foldl_append]
    at hfold; exact hfold
private theorem sha256_2blk_eq (msg : Bytes) (hrem : 56 ≤ msg.length % 64) :
    compressBytes (compressBytes ((chunkBlocks (msg.length / 64)
      (msg.take (64 * (msg.length / 64)))).foldl compressBytes H0)
      (msg.drop (64 * (msg.length / 64)) ++ [128] ++ List.replicate (63 - msg.length % 64) 0))
      (List.replicate 56 0 ++ u64ToBEBytes (msg.length * 8)) = sha256 msg := by
  have hlt := Nat.mod_lt msg.length nat_pos64; have := Nat.div_add_mod msg.length 64
  let blk1 := msg.drop (64 * (msg.length / 64)) ++ [128] ++ List.replicate (63 - msg.length % 64) 0
  let blk2 := List.replicate 56 0 ++ u64ToBEBytes (msg.length * 8)
  have htL : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by
    rw [List.length_drop]; omega
  have hb1L : blk1.length = 64 := by
    dsimp only [blk1]
    rw [List.length_append, List.length_append, htL, List.length_singleton,
      List.length_replicate]; omega
  have hb2L : blk2.length = 64 := by
    dsimp only [blk2]; rw [List.length_append, List.length_replicate, u64ToBEBytes_len]
  have hcb2 : chunkBlocks ((blk1 ++ blk2).length / 64) (blk1 ++ blk2) = [blk1, blk2] := by
    have hca := chunkBlocks_append64 1 blk1 blk2 hb1L
    rw [List.length_append, hb1L, hb2L, show (64 + 64) / 64 = 1 + 64 / 64 by rfl]
    rwa [hb2L, show (64 / 64 : Nat) = 1 from rfl, chunkBlocks_exact1 blk1 hb1L,
      chunkBlocks_exact1 blk2 hb2L, List.singleton_append] at hca
  have hfold := sha256_fold_tail msg (blk1 ++ blk2) (sha256_pad_2blk msg hrem)
  rw [hcb2, List.foldl_append] at hfold; exact hfold
/-! ### 2B. Verified Hare SHA-256 Core & Wrappers -/
private theorem subslice_wp {ret ds PR A m} {Q : HPost (.slice .u8)} {s : SliceVal} {eLo eHi}
    {lo hi : B64} {n : Nat} (hloE : ∀ K m', HWp ds K PR A eLo m' = K lo m') (hhiE : ∀ K m', HWp ds
    K PR A eHi m' = K hi m') (hv : SliceValid s n) (hnw : SliceNoWrap s n) (hlo : lo.toNat ≤
    hi.toNat) (hhi : hi.toNat ≤ n) (hQ : ∀ sub, SliceValid sub (hi.toNat - lo.toNat) → SliceNoWrap
    sub (hi.toNat - lo.toNat) → (0 < hi.toNat - lo.toNat → sub.dataAddr = s.dataAddr + b64
    lo.toNat) → Q sub m) : HWp(ret) ds Q PR A (.subslice (.var s) eLo eHi) m := by
  dsimp only [Frontend.Hare.Expr.Wp]; rw [hloE, hhiE]
  simp only [hlo, Nat.le_trans hhi (Nat.le_of_eq hv.1), and_self, ↓reduceIte]
  have hsv := subslice_valid hv hnw hlo hhi; dsimp only at hsv; cases hd : s.data
  · simp only [hd] at hsv
    have h0 : n = 0 := Classical.byContradiction fun hn => by
      have := hv.2.2.2 hn; rw [hd] at this; exact Bool.noConfusion this
    exact ⟨BitVec.eq_of_toNat_eq (by show lo.toNat = 0; omega),
      BitVec.eq_of_toNat_eq (by show hi.toNat = 0; omega),
      hQ _ hsv.1 hsv.2.1 (fun h => absurd h (by omega))⟩
  · rename_i p; simp only [hd, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsv
    have hstr : HareTy.u8.stride = 1 := rfl
    simp only [hstr, Nat.mul_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hQ _ hsv.1 hsv.2.1 (fun h => (hsv.2.2 h).trans (by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
private theorem hare_wp_const {ret a ds K PR A m} (v : HVal a) :
    HWp(ret) ds K PR A (.const v) m ↔ K v m := Iff.rfl
private theorem hare_wp_let {ret a b ds Q PR A m} (e : HExpr HVal Label FnSpec ret a)
    (k : HVal a → HExpr HVal Label FnSpec ret b) :
    HWp ds Q PR A (.let_ e k) m ↔ HWp ds (fun x m' => HWp ds Q PR A (k x) m') PR A e m := Iff.rfl
private theorem hare_wp_let_pure {ret a b ds Q PR A m} {v : HVal a} (e)
    (h : ∀ K m', HWp ds K PR A e m' = K v m') (k : HVal a → HExpr HVal Label FnSpec ret b) :
    HWp ds Q PR A (.let_ e k) m ↔ HWp ds Q PR A (k v) m := by
  change HWp ds (fun x m' => HWp ds Q PR A (k x) m') PR A e m ↔ _; rw [h]
private theorem hare_wp_if_cmp_size {o : HareCmp} {ret outTy ds Q PR A m} {x y : B64} (ea eb)
    (thn els : HExpr HVal Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m')
    (hb : ∀ K m', HWp ds K PR A eb m' = K y m') : HWp ds Q PR A (.if_ (.binop (.intCmp o .size) ea
    eb) thn els) m ↔ ((o.evalBits false x y = true → HWp ds Q PR A thn m) ∧
    (o.evalBits false x y = false → HWp ds Q PR A els m)) := by
  change HWp ds (fun a m₁ => HWp ds (fun b m₂ => _) PR A eb m₁) PR A ea m ↔ _; rw [ha, hb]; rfl
private theorem hare_guard_lt_wp {ret outTy ds Q PR A m} {x y : B64} (ea eb) (thn els : HExpr HVal
    Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR A
    eb m' = K y m') (ht : x.toNat < y.toNat → HWp ds Q PR A thn m) (he : y.toNat ≤ x.toNat → HWp ds
    Q PR A els m) : HWp ds Q PR A (.if_ (.binop (.intCmp .lt .size) ea eb) thn els) m := by
  rw [hare_wp_if_cmp_size _ _ _ _ ha hb]; simp only [HareCmp.evalBits, BitVec.ult]
  exact ⟨fun h => ht (decide_eq_true_eq.mp h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩
private theorem hare_guard_ne_wp {ret outTy ds Q PR A m} {x y : B64} (ea eb) (thn els : HExpr HVal
    Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR
    A eb m' = K y m') (ht : x.toNat ≠ y.toNat → HWp ds Q PR A thn m) (he : x.toNat = y.toNat → HWp
    ds Q PR A els m) : HWp ds Q PR A (.if_ (.binop (.intCmp .ne .size) ea eb) thn els) m := by
  rw [hare_wp_if_cmp_size _ _ _ _ ha hb]; simp only [HareCmp.evalBits, bne_iff_ne, ne_eq]
  exact ⟨fun h => ht fun h' => h (BitVec.eq_of_toNat_eq h'),
    fun h => he (congrArg BitVec.toNat (bne_eq_false_iff_eq.mp h))⟩
private theorem hare_slice_lt_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hLt : n < k → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hGe : k ≤ n → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .lt .size) (.sliceLen (.var (t := .slice .u8) s)) (.const (b64 k))) (retErr c) els) m :=
  hare_guard_lt_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hLt (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hGe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_slice_gt_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hGt : k < n → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hLe : n ≤ k → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .lt .size) (.const (b64 k)) (.sliceLen (.var (t := .slice .u8) s))) (retErr c) els) m :=
  hare_guard_lt_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hGt (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hLe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_slice_ne_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hNe : n ≠ k → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hEq : n = k → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .ne .size) (.sliceLen (.var (t := .slice .u8) s)) (.const (b64 k))) (retErr c) els) m :=
  hare_guard_ne_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hNe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hEq (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_wp_let_div_size {ret b ds Q PR A m} (x y : B64) (ea eb) (k : B64 → HExpr HVal
    Label FnSpec ret b) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR A eb
    m' = K y m') (hy : y ≠ 0) (hk : HWp ds Q PR A (k (x / y)) m) :
    HWp ds Q PR A (.let_ (.binop (.div .size) ea eb) k) m := by
  change HWp ds (fun a m₁ => HWp ds (fun b m₂ => divWp .size a b
    (fun r => HWp ds Q PR A (k r) m₂)) PR A eb m₁) PR A ea m; rw [ha, hb]; exact ⟨hy, hk⟩
private theorem hare_wp_let_sliceStore_u8 {ret outTy ds Q PR A m} (s : SliceVal) (idx : B64)
    (v : BitVec 8) (k : PUnit → HExpr HVal Label FnSpec ret outTy) (hlt : idx.toNat < s.len.toNat)
    (p : NonNullPtr) (hp : s.data = some p) (hs : storeOkHare m .u8 (p.addr + b64 (idx.toNat *
      HareTy.u8.stride)) v ∧ HWp ds Q PR A (k ()) (storeMemHare m .u8 (p.addr + b64 (idx.toNat *
      HareTy.u8.stride)) v)) :
    HWp ds Q PR A (.let_ (.sliceStore (.var s) (.var idx) (.const (t := .u8) v)) k) m := by
  change if idx.toNat < s.len.toNat then ∃ p, s.data = some p ∧ _ else A .indexOob m
  simp only [hlt, ↓reduceIte]; exact ⟨p, hp, hs⟩
private theorem sha256State_le_len (s : Crypto.Sha256.State) : s.toLEBytes.length = 32 := rfl
private theorem sha256State_be_len (s : Crypto.Sha256.State) : s.toBEBytes.length = 32 := rfl
private theorem sha256Digest_length (bs : Bytes) : (sha256Digest bs).length = 32 :=
  sha256State_be_len _
private theorem subslice_prefix_wp {ret ds PR A m} {Q : HPost (.slice .u8)} {s : SliceVal}
    {eLo eHi} {bs : Bytes} (R : MPred) (k : Nat) (hLo : ∀ K m', HWp ds K PR A eLo m' = K 0#64 m')
    (hHi : ∀ K m', HWp ds K PR A eHi m' = K (b64 k) m') (hv : SliceValid s bs.length)
    (hnw : SliceNoWrap s bs.length) (hk : k ≤ bs.length) (hk0 : 0 < k)
    (hm : (EA(bs, s.dataAddr) ⋆ R) m) (hQ : ∀ sub, SliceValid sub k → SliceNoWrap sub k →
      sub.dataAddr = s.dataAddr → (EA(bs.take k, sub.dataAddr) ⋆ EA(bs.drop k, s.dataAddr + b64 k)
      ⋆ R) m → Q sub m) : HWp(ret) ds Q PR A (.subslice (.var s) eLo eHi) m := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk hv.2.2.1
  refine subslice_wp hLo hHi hv hnw (Nat.zero_le _) (by rw [bv64_ofNat_toNat hk64]; exact hk)
    fun sub hsv hsnw hsA => ?_
  rw [show (0#64 : B64).toNat = 0 from rfl, bv64_ofNat_toNat hk64, Nat.sub_zero] at hsv hsnw hsA
  have hA := hsA hk0; simp only [BitVec.add_zero] at hA
  have hsp := eq_At_split2 (p := s.dataAddr) k hk (Nat.le_of_lt hv.2.2.1)
  rw [hsp, show EA(bs.take k, s.dataAddr) = EA(bs.take k, sub.dataAddr) from hA ▸ rfl] at hm
  exact hQ sub hsv hsnw hA hm
private theorem hareCopy0_wp {ret : HareTy} {ds PR A m} {Q : HPost .void} {dst src : SliceVal}
    {dstBs srcBs : Bytes} {R : MPred} (dOff n : Nat) (hdv : SliceValid dst dstBs.length)
    (hsv : SliceValid src srcBs.length) (hd : dOff + n ≤ dstBs.length) (hs : n ≤ srcBs.length)
    (hm : (EA(dstBs, dst.dataAddr) ⋆ EA(srcBs, src.dataAddr) ⋆ R) m) (hQ : ∀ m', (EA(dstBs.take dOff
    ++ srcBs.take n ++ dstBs.drop (dOff + n), dst.dataAddr) ⋆ EA(srcBs, src.dataAddr) ⋆ R) m' →
    Q () m') : HWp(ret) ds Q PR A (hareCopyExpr dst src (b64 dOff) 0#64 (b64 n)) m := by
  have hd64 := Nat.lt_of_le_of_lt hd hdv.2.2.1; have hn64 := Nat.lt_of_le_of_lt hs hsv.2.2.1
  have hdB : (b64 dOff).toNat = dOff := bv64_ofNat_toNat (by omega)
  have hnB : (b64 n).toNat = n := bv64_ofNat_toNat hn64
  refine hareCopyExpr_wp hdv hsv (by rw [hdB, hnB]; exact hd) (by
    rw [show (0#64 : B64).toNat = 0 from rfl, hnB]; omega) hm fun m' hm' => ?_
  rw [show (0#64 : B64).toNat = 0 from rfl, hdB, hnB, List.drop_zero] at hm'; exact hQ m' hm'
private theorem hareZeroExact_wp {ret : HareTy} {ds PR A m} {Q : HPost .void} {z : SliceVal}
    {bs : Bytes} {R : MPred} (n : Nat) (hz : SliceValid z bs.length) (hb : bs.length = n)
    (hn64 : n < 2 ^ 64) (hm : (EA(bs, z.dataAddr) ⋆ R) m)
    (hQ : ∀ m', (EA(List.replicate n 0, z.dataAddr) ⋆ R) m' → Q () m') :
    HWp(ret) ds Q PR A (hareZeroExpr z (b64 n)) m := by
  refine hareZeroExpr_wp hz (by rw [bv64_ofNat_toNat hn64, hb]; exact Nat.le_refl _)
    hm fun m' hm' => ?_
  rw [bv64_ofNat_toNat hn64, List.drop_of_length_le (by rw [hb]; exact Nat.le_refl _),
    List.append_nil] at hm'
  exact hQ m' hm'
private theorem eq_At_split5 {p : B64} {a b c d e : Bytes} (ha : a.length = 32)
    (hb : b.length = 32) (hc : c.length = 64) (hd : d.length = 64) (hle : 192 + e.length ≤ 2 ^ 64) :
    EA(a ++ b ++ c ++ d ++ e, p) = (EA(a, p) ⋆ EA(b, p + 32#64) ⋆
      EA(c, p + 64#64) ⋆ EA(d, p + 128#64) ⋆ EA(e, p + 192#64)) := by
  simp only [List.append_assoc]
  rw [eq_append_At p a _ (by
      rw [List.length_append, List.length_append, List.length_append, ha, hb, hc, hd]; omega),
    ha, show b64 32 = 32#64 from rfl,
    eq_append_At (p + 32#64) b _ (by
      rw [List.length_append, List.length_append, hb, hc, hd]; omega),
    hb, show p + 32#64 + 32#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
    eq_append_At (p + 64#64) c _ (by rw [List.length_append, hc, hd]; omega),
    hc, show b64 64 = 64#64 from rfl,
    show p + 64#64 + 64#64 = p + 128#64 by rw [BitVec.add_assoc]; rfl,
    eq_append_At (p + 128#64) d e (by rw [hd]; omega),
    hd, show p + 128#64 + 64#64 = p + 192#64 by rw [BitVec.add_assoc]; rfl]
  simp only [sep_assoc]
private theorem sha256_work192_split (p : B64) (bs : Bytes) (hw : 192 ≤ bs.length)
    (h64 : bs.length ≤ 2 ^ 64) : (bs.take 32).length = 32 ∧ ((bs.drop 32).take 32).length = 32 ∧
      ((bs.drop 64).take 64).length = 64 ∧ ((bs.drop 128).take 64).length = 64 ∧ EA(bs, p) =
      (EA(bs.take 32, p) ⋆ EA((bs.drop 32).take 32, p + 32#64) ⋆ EA((bs.drop 64).take 64, p +
      64#64) ⋆ EA((bs.drop 128).take 64, p + 128#64) ⋆ EA(bs.drop 192, p + 192#64)) := by
  have h0 : (bs.take 32).length = 32 := List.length_take_of_le (by omega)
  have h1 : ((bs.drop 32).take 32).length = 32 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h2 : ((bs.drop 64).take 64).length = 64 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h3 : ((bs.drop 128).take 64).length = 64 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hsp := eq_At_split5 (p := p) h0 h1 h2 h3
    (by rw [List.length_drop]; omega : 192 + (bs.drop 192).length ≤ _)
  have hwFull : bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 64 ++ (bs.drop
      128).take 64 ++ bs.drop 192 = bs := by
    simp only [List.append_assoc]; rw [show bs.drop 192 = (bs.drop 128).drop 64 by
        rw [List.drop_drop], List.take_append_drop,
      show bs.drop 128 = (bs.drop 64).drop 64 by rw [List.drop_drop], List.take_append_drop,
      show bs.drop 64 = (bs.drop 32).drop 32 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [hwFull] at hsp; exact ⟨h0, h1, h2, h3, hsp⟩
@[expose] public def sha256CompressBlockExpr {V L F ret} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (dstSt curSt blk wrk : V (.slice .u8)) : HExpr V L F ret .void := .let_
    (.call compress (.cons (.sliceData (.var dstSt)) (.cons (.sliceData (.var curSt)) (.cons
    (.sliceData (.var blk)) (.cons (.sliceData (.var wrk)) .nil))))) fun _ => .const ()
private theorem sha256CompressBlockExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂ ret} {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {c₁ : F₁ sha256CompressDecl.as sha256CompressDecl.r} {c₂ :
    F₂ sha256CompressDecl.as sha256CompressDecl.r} {d₁ cur₁ b₁ w₁ d₂ cur₂ b₂ w₂ : _}
    (hc : ⟨(sha256CompressDecl.as, sha256CompressDecl.r), c₁, c₂⟩ ∈ Gf) (hd : ⟨.slice .u8, (d₁,
    d₂)⟩ ∈ Gv) (hcur : ⟨.slice .u8, (cur₁, cur₂)⟩ ∈ Gv) (hb : ⟨.slice .u8, (b₁, b₂)⟩ ∈ Gv)
    (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) : HWf Gv Gl Gf (sha256CompressBlockExpr (ret := ret) c₁ d₁
    cur₁ b₁ w₁) (sha256CompressBlockExpr (ret := ret) c₂ d₂ cur₂ b₂ w₂) :=
  .let_ (.call hc (.cons (.sliceData (.var hd)) (.cons (.sliceData (.var hcur)) (.cons (.sliceData
    (.var hb)) (.cons (.sliceData (.var hw)) .nil))))) fun _ _ => .const (t := .void) ()
private theorem sha256CompressBlockExpr_wp {ret ds Q PR A m} {dst cur blk wrk : SliceVal} {out0
    blkBs wrk0 : Bytes} {init : Crypto.Sha256.State} {R : MPred} (hoL : out0.length = 32)
    (hbL : blkBs.length = 64) (hwL : wrk0.length = 64) (hm : (EA(out0, dst.dataAddr) ⋆
    EA(init.toLEBytes, cur.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrk0, wrk.dataAddr) ⋆ R) m)
    (hQ : ∀ (wrk' : Bytes) m', wrk'.length = 64 → (EA((compressBytes init blkBs).toLEBytes,
    dst.dataAddr) ⋆ EA(init.toLEBytes, cur.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrk',
    wrk.dataAddr) ⋆ R) m' → Q () m') :
    HWp(ret) ds Q PR A (sha256CompressBlockExpr sha256CompressHSpec dst cur blk wrk) m :=
  ⟨_, A, ⟨init, out0, blkBs, wrk0, R, hoL, hbL, hwL, hm, fun w m' hw hm' => hQ w m' hw hm'⟩,
    fun _ _ h => h, fun _ _ h => h⟩
private theorem sha256StepBlock_wp {ret ds PR A m} {Q : HPost .void} {stA stB blk wrk : SliceVal}
    {curSt : Crypto.Sha256.State} {stBk blkBs wrkK : Bytes} {R : MPred} (hstAv : SliceValid stA 32)
    (hstBv : SliceValid stB 32) (hsbL : stBk.length = 32) (hblkL : blkBs.length = 64)
    (hwkL : wrkK.length = 64) (hm : (EA(stBk, stB.dataAddr) ⋆ EA(curSt.toLEBytes, stA.dataAddr) ⋆
    EA(blkBs, blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ R) m) (hQ : ∀ (wrk' : Bytes) m', wrk'.length
    = 64 → let ns := compressBytes curSt blkBs
      (EA(ns.toLEBytes, stA.dataAddr) ⋆ EA(ns.toLEBytes, stB.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆
      EA(wrk', wrk.dataAddr) ⋆ R) m' → Q () m') : HWp(ret) ds Q PR A (.let_
    (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => hareCopyExpr stA stB
    0#64 0#64 32#64) m := by
  rw [hare_wp_let]; refine sha256CompressBlockExpr_wp (out0 := stBk) (init := curSt)
    (blkBs := blkBs) (wrk0 := wrkK) (R := R) hsbL hblkL hwkL hm fun wrk' m1 hwk' hm1 => ?_
  have hcurL := sha256State_le_len curSt
  have hnextL := sha256State_le_len (compressBytes curSt blkBs)
  refine hareCopy0_wp 0 32 (dstBs := curSt.toLEBytes)
    (srcBs := (compressBytes curSt blkBs).toLEBytes)
    (R := EA(blkBs, blk.dataAddr) ⋆ EA(wrk', wrk.dataAddr) ⋆ R)
    (sliceValid_congr hstAv hcurL.symm) (sliceValid_congr hstBv hnextL.symm)
    (by omega) (by omega) (sep_ac hm1) fun m2 hm2 => ?_
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.take_of_length_le
    (Nat.le_of_eq hnextL), List.drop_of_length_le (Nat.le_of_eq hcurL), List.append_nil] at hm2
  exact hQ wrk' m2 hwk' (sep_ac hm2)
private theorem sha256StepBlockLet_wp {ret b ds} {Q : HPost b} {PR A m} {stA stB blk wrk :
    SliceVal} {curSt : Crypto.Sha256.State} {stBk blkBs wrkK : Bytes} {R : MPred} {k : HExpr HVal
    Label FnSpec ret b} (hstAv : SliceValid stA 32) (hstBv : SliceValid stB 32) (hsbL : stBk.length
    = 32) (hblkL : blkBs.length = 64) (hwkL : wrkK.length = 64) (hm : (EA(stBk, stB.dataAddr) ⋆
    EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ R) m)
    (hQ : ∀ (wrk' : Bytes) m', wrk'.length = 64 → let ns := compressBytes curSt blkBs
      (EA(ns.toLEBytes, stA.dataAddr) ⋆ EA(ns.toLEBytes, stB.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆
      EA(wrk', wrk.dataAddr) ⋆ R) m' → HWp(ret) ds Q PR A k m') : HWp(ret) ds Q PR A (.let_
    (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => .let_ (hareCopyExpr stA
    stB 0#64 0#64 32#64) fun _ => k) m := by
  change HWp(ret) ds (fun _ m' => HWp(ret) ds Q PR A k m') PR A (.let_ (sha256CompressBlockExpr
    sha256CompressHSpec stB stA blk wrk) fun _ => hareCopyExpr stA stB 0#64 0#64 32#64) m
  exact sha256StepBlock_wp hstAv hstBv hsbL hblkL hwkL hm hQ
@[expose] public def sha256TailExpr {V L F} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (stA stB blk wrk out msg work : V (.slice .u8))
    (c0 c32 c56 c64 nblks : V .size) : HExpr V L F hareCryptoRes hareCryptoRes :=
  .let_ (.binop (.mul .size) (.var nblks) (.var c64)) fun preLen =>
  .let_ (.binop (.sub .size) (.sliceLen (.var msg)) (.var preLen)) fun rem => .let_
  (hareZeroExpr blk c64) fun _ => .let_ (hareCopyExpr blk msg c0 preLen rem) fun _ => .let_
  (.sliceStore (.var blk) (.var rem) (.const (t := .u8) 128#8)) fun _ => .let_ (.if_ (.binop
  (.intCmp .lt .size) (.const 55#64) (.var rem)) (.let_ (sha256CompressBlockExpr compress stB stA
  blk wrk) fun _ => .let_ (hareCopyExpr stA stB c0 c0 c32) fun _ => hareZeroExpr blk c64) (.const
  ())) fun _ => .let_ (.binop (.mul .size) (.sliceLen (.var msg)) (.const 8#64)) fun bitLen =>
  .let_ (hareWriteU64BEExpr blk c56 bitLen) fun _ => .let_ (sha256CompressBlockExpr compress stB
  stA blk wrk) fun _ => .let_ (hareLe32ToBe4Expr out stB) fun _ => .let_ (.const (t := .size)
  192#64) fun c192 => .let_ (hareZeroExpr work c192) fun _ => retOk
@[expose] public def sha256CoreExpr {V L F} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (out msg work : V (.slice .u8)) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const 192#64)) (retErr errSmallBuf)
  <| .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var out)) (.const 32#64)) (retErr errSmallBuf)
  <| .if_ (.binop (.intCmp .lt .size) (.const 2305843009213693951#64) (.sliceLen (.var msg)))
    (retErr errMsgTooLong)
  <| .let_ (.subslice (.var work) (.const 0#64) (.const 32#64)) fun stA => .let_ (.subslice (.var
  work) (.const 32#64) (.const 64#64)) fun stB => .let_ (.subslice (.var work) (.const 64#64)
  (.const 128#64)) fun blk => .let_ (.subslice (.var work) (.const 128#64) (.const 192#64)) fun wrk
  => .let_ (.const (t := .size) 0#64) fun c0 => .let_ (.const (t := .size) 32#64) fun c32 => .let_
  (.const (t := .size) 56#64) fun c56 => .let_ (.const (t := .size) 64#64) fun c64 => .let_
  (hareStoreConstExpr stA 0 H0.toLEBytes) fun _ => .let_ (.binop (.div .size) (.sliceLen (.var msg))
  (.var c64)) fun nblks => .let_ (hareForLoop nblks fun iv => .let_ (.binop (.mul .size) (.var iv)
  (.var c64)) fun off => .let_ (.binop (.add .size) (.var off) (.var c64)) fun offEnd => .let_
  (.subslice (.var msg) (.var off) (.var offEnd)) fun mblk => .let_ (sha256CompressBlockExpr
  compress stB stA mblk wrk) fun _ => hareCopyExpr stA stB c0 c0 c32) fun _ => sha256TailExpr
  compress stA stB blk wrk out msg work c0 c32 c56 c64 nblks
public abbrev shaCoreSig : List HareTy := [.slice .u8, .slice .u8, .slice .u8]
@[expose] public def sha256CoreSpec : FnSpec shaCoreSig hareCryptoRes :=
  fun (out, msg, work, ()) m Q _ => ∃ (out0 msgBs workBs : Bytes) (R : MPred), SliceValid out
    out0.length ∧ SliceValid msg msgBs.length ∧ SliceNoWrap msg msgBs.length ∧ SliceValid work
    workBs.length ∧ SliceNoWrap work workBs.length ∧ (EA(out0, out.dataAddr) ⋆ EA(msgBs,
      msg.dataAddr) ⋆ EA(workBs, work.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (out' = sha256Digest msgBs ++ out0.drop 32 → work' = List.replicate 192 0 ++
          workBs.drop 192 → (EA(out', out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆
          EA(work', work.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if workBs.length < 192 then some errSmallBuf else if out0.length < 32 then some
          errSmallBuf else if 2305843009213693951 < msgBs.length then some errMsgTooLong else none)
local macro "hvmem" : tactic => `(tactic| repeat (first
  | exact List.Mem.head _ | refine List.Mem.tail _ ?_ | assumption))
local macro "hwf" : tactic => `(tactic| (repeat (first
  | exact .const (t := .void) () | exact .const _ | exact .var (by hvmem)
  | refine withReqSlices_wf _ _ _ _ (by hvmem) _ _ (fun _ _ => ?_)
  | refine hareForLoop_wf (by hvmem) _ _ (fun _ _ _ _ _ _ => ?_)
  | exact hareZeroExpr_wf (by hvmem) (by hvmem)
  | exact hareCopyExpr_wf (by hvmem) (by hvmem) (by hvmem) (by hvmem) (by hvmem)
  | exact hareLe32ToBe4Expr_wf (by hvmem) (by hvmem)
  | exact hareWriteU64BEExpr_wf (by hvmem) (by hvmem) (by hvmem)
  | exact hareStoreConstExpr_wf (by hvmem) _ _
  | exact sha256CompressBlockExpr_wf (by hvmem) (by hvmem) (by hvmem) (by hvmem) (by hvmem)
  | exact retOk_wf | exact retErr_wf _ | refine .let_ ?_ (fun _ _ => ?_) | refine .if_ ?_ ?_ ?_
  | refine .sliceLen ?_ | refine .sliceData ?_ | refine .sliceIndex ?_ ?_
  | refine .sliceStore ?_ ?_ ?_ | refine .subslice ?_ ?_ ?_ | refine .deref ?_ | refine .ret ?_
  | refine .binop _ ?_ ?_ | refine .cast _ ?_ | refine Frontend.Hare.Expr.tryProp_wf _ ?_
  | refine .cons ?_ ?_ | exact .nil | intro _ | refine .call (by hvmem) ?_
  | refine .defer_ (by exact hareZeroExpr_noRet _ _) (by exact hareZeroExpr_noRet _ _) ?_ ?_)))
private theorem sha256CoreExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {c₁ : F₁ sha256CompressDecl.as sha256CompressDecl.r} {c₂ : F₂
    sha256CompressDecl.as sha256CompressDecl.r} {o₁ m₁ w₁ : V₁ (.slice .u8)} {o₂ m₂ w₂ : V₂ (.slice
    .u8)} (hc : ⟨(sha256CompressDecl.as, sha256CompressDecl.r), c₁, c₂⟩ ∈ Gf) (ho : ⟨.slice .u8,
    (o₁, o₂)⟩ ∈ Gv) (hm : ⟨.slice .u8, (m₁, m₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) : HWf
    Gv Gl Gf (sha256CoreExpr c₁ o₁ m₁ w₁) (sha256CoreExpr c₂ o₂ m₂ w₂) := by
  dsimp only [sha256CoreExpr, sha256TailExpr]; hwf
private theorem mul64_bv64 (k : Nat) (hk : 64 * k + 64 < 2 ^ 64) :
    (b64 k * 64#64).toNat = 64 * k ∧ (b64 k * 64#64 + 64#64).toNat = 64 * k + 64 :=
  have h1 : (b64 k * 64#64).toNat = 64 * k := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat nat_lt64_64,
      Nat.mod_eq_of_lt (by omega)]; omega
  ⟨h1, by rw [BitVec.toNat_add, h1, bv64_ofNat_toNat nat_lt64_64, Nat.mod_eq_of_lt hk]⟩
private theorem sha256_tail_wp {Q : HPost hareCryptoRes} {A : HAbortPost} {stA stB blk wrk out msg
    work : HVal (.slice .u8)} {nblks : Nat} {baseSt : Crypto.Sha256.State} {w2 stB2 wrk2 out0 msgBs
    workBs : Bytes} {R : MPred} {m2 : Mem 64} (hov : SliceValid out out0.length) (hmv : SliceValid
    msg msgBs.length) (hwv : SliceValid work workBs.length) (hstAv : SliceValid stA 32) (hstBv :
    SliceValid stB 32) (hblkv : SliceValid blk 64) (hoGe : 32 ≤ out0.length) (hwGe : 192 ≤
    workBs.length) (hmL : msg.len.toNat = msgBs.length) (hmLeMax : msgBs.length ≤
    2305843009213693951) (hstAA' : stA.dataAddr = work.dataAddr) (hstBA' : stB.dataAddr =
    work.dataAddr + 32#64) (hblkA' : blk.dataAddr = work.dataAddr + 64#64) (hwrkA' : wrk.dataAddr =
    work.dataAddr + 128#64) (hw2L : w2.length = 64) (hstB2L : stB2.length = 32) (hwrk2L :
    wrk2.length = 64) (hnblks : nblks = msgBs.length / 64) (hbaseEq : baseSt = (chunkBlocks nblks
    (msgBs.take (64 * nblks))).foldl compressBytes H0) (hm2 : (EA(baseSt.toLEBytes, stA.dataAddr) ⋆
    EA(stB2, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ EA(msgBs,
    msg.dataAddr) ⋆ EA(workBs.drop 192, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R) m2)
    (hQok : ∀ (m' : Mem 64) (out' work' : Bytes), out' = sha256Digest msgBs ++ out0.drop 32 →
      work' = List.replicate 192 0 ++ workBs.drop 192 → (EA(out', out.dataAddr) ⋆ EA(msgBs,
      msg.dataAddr) ⋆ EA(work', work.dataAddr) ⋆ R) m' → Q retOkVal m') :
    HWp(hareCryptoRes) [] Q Q A (sha256TailExpr sha256CompressHSpec stA stB blk wrk out msg work
      0#64 32#64 56#64 64#64 (b64 nblks)) m2 := by
  have hPreLe : 64 * nblks ≤ msgBs.length := by rw [hnblks]; exact Nat.mul_div_le msgBs.length 64
  have hpreNat := (mul64_bv64 nblks (by omega)).1
  have hpreEq : 64 * nblks = 64 * (msgBs.length / 64) := by rw [hnblks]
  have hremNat : (msg.len - b64 nblks * 64#64).toNat = msgBs.length % 64 := by
    have := Nat.div_add_mod msgBs.length 64; rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, hpreNat, hmL]; exact hPreLe), hpreNat, hmL, hnblks]; omega
  let tail := msgBs.drop (64 * (msgBs.length / 64))
  have htailL : tail.length = msgBs.length % 64 := by
    have := Nat.div_add_mod msgBs.length 64; dsimp only [tail]; rw [List.length_drop]; omega
  dsimp only [sha256TailExpr]; repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
  let Rtail : MPred := EA(workBs.drop 192, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆
    EA(msgBs, msg.dataAddr) ⋆ R
  apply hareZeroExact_wp 64 (bs := w2) (R := EA(baseSt.toLEBytes, stA.dataAddr) ⋆ EA(stB2,
      stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ Rtail)
    (sliceValid_congr hblkv hw2L.symm) hw2L nat_lt64_64 (by dsimp only [Rtail]; exact sep_ac hm2)
  intro m3 hm3; rw [hare_wp_let]
  apply hareCopyExpr_wp (dstBs := List.replicate 64 0) (srcBs := msgBs) (R := EA(baseSt.toLEBytes,
      stA.dataAddr) ⋆ EA(stB2, stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ EA(workBs.drop 192,
      work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R)
    (sliceValid_congr hblkv (List.length_replicate ..).symm) hmv
    (by rw [List.length_replicate, show (0#64 : B64).toNat = 0 from rfl]; omega)
    (by rw [hpreNat, hremNat]; omega) (by dsimp only [Rtail] at hm3; exact sep_ac hm3)
  intro m4 hm4
  rw [show (0#64 : B64).toNat = 0 from rfl, List.take_zero, List.nil_append, hpreNat, hremNat,
    List.drop_replicate, show 64 - (0 + msgBs.length % 64) = 64 - tail.length by rw [htailL]; omega,
    show List.take (msgBs.length % 64) (List.drop (64 * nblks) msgBs) = tail by
      dsimp only [tail]; rw [← hpreEq]
      exact List.take_of_length_le (Nat.le_of_eq (by rw [hpreEq, htailL]))] at hm4
  have hm4s : (EA(tail ++ List.replicate (64 - tail.length) 0, blk.dataAddr) ⋆ (EA(baseSt.toLEBytes,
      stA.dataAddr) ⋆ EA(stB2, stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ Rtail)) m4 :=
    by dsimp only [Rtail]; exact sep_ac hm4
  have hblkPadL : (tail ++ List.replicate (64 - tail.length) 0).length = 64 := by
    rw [List.length_append, List.length_replicate]; omega
  obtain ⟨pb, hpb, hpbAddr⟩ := slice_dataAddr_of_pos hblkv nat_pos64; rw [hpbAddr] at hm4s
  obtain ⟨hokS, hm5⟩ := storeHare_At_u8 (a := pb.addr) (i := msgBs.length % 64) 128 (by omega)
    (by omega) hm4s; have hstr : HareTy.u8.stride = 1 := rfl
  refine hare_wp_let_sliceStore_u8 blk (msg.len - b64 nblks * 64#64) 128 _ (by
    rw [hremNat, ← hblkv.1]; omega) pb hpb ⟨by rw [hremNat, hstr, Nat.mul_one]; exact hokS, ?_⟩
  rw [hremNat, hstr, Nat.mul_one, ← hpbAddr, ← htailL]
  rw [← hpbAddr, ← htailL, zero64_copy_set128 tail (by omega)] at hm5
  have finishWp : ∀ (curSt : Crypto.Sha256.State) (padPre stBk wrkK : Bytes) (m6 : Mem 64),
      padPre.length = 56 → stBk.length = 32 → wrkK.length = 64 →
      compressBytes curSt (padPre ++ u64ToBEBytes (msgBs.length * 8)) = sha256 msgBs →
      (EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(padPre ++ List.replicate 8 0,
        blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ Rtail) m6 →
      HWp(hareCryptoRes) [] Q Q A (.let_ (.binop (.mul .size) (.sliceLen (.var msg)) (.const 8#64))
        fun bitLen => .let_ (hareWriteU64BEExpr blk 56#64 bitLen) fun _ => .let_
        (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => .let_
        (hareLe32ToBe4Expr out stB) fun _ => .let_ (.const (t := .size) 192#64) fun c192 =>
        .let_ (hareZeroExpr work c192) fun _ => retOk) m6 := by
    intro curSt padPre stBk wrkK m6 hpL hsbL hwkL hshaEq hm6
    repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
    refine hareWriteU64BEExpr_wp (dstBs := padPre ++ List.replicate 8 0) (R := EA(curSt.toLEBytes,
        stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ Rtail)
      (sliceValid_congr hblkv (by rw [List.length_append, List.length_replicate, hpL]))
      (by rw [show (56#64 : B64).toNat = 56 from rfl, List.length_append, List.length_replicate,
        hpL]; omega)
      (by dsimp only [Rtail] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
    rw [show (56#64 : B64).toNat = 56 from rfl, show (msg.len * 8#64).toNat = msgBs.length * 8 by
        have h8 : (8#64 : B64).toNat = 8 := rfl
        rw [BitVec.toNat_mul, hmL, h8, Nat.mod_eq_of_lt (by omega)],
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      show 56 + 8 = (padPre ++ List.replicate 8 (0 : UInt8)).length by
        rw [List.length_append, List.length_replicate, hpL],
      List.drop_of_length_le (Nat.le_refl _), List.append_nil] at hm7
    have hbeL : (padPre ++ u64ToBEBytes (msgBs.length * 8)).length = 64 := by
      rw [List.length_append, hpL, u64ToBEBytes_len]
    rw [hare_wp_let]; refine sha256CompressBlockExpr_wp (out0 := stBk) (init := curSt)
      (blkBs := padPre ++ u64ToBEBytes (msgBs.length * 8)) (wrk0 := wrkK) (R := Rtail) hsbL hbeL
      hwkL (by dsimp only [Rtail] at hm7 ⊢; exact sep_ac hm7) fun wrkK' m8 hwk'L hm8 => ?_
    rw [hshaEq] at hm8; rw [hare_wp_let]; refine hareLe32ToBe4Expr_wp (dstBs := out0)
      (srcTail := []) (st := sha256 msgBs) (R := EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(padPre ++
        u64ToBEBytes (msgBs.length * 8), blk.dataAddr) ⋆ EA(wrkK', wrk.dataAddr) ⋆ EA(workBs.drop
        192, work.dataAddr + 192#64) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) hov hstBv hoGe
      (by dsimp only [Rtail] at hm8; exact sep_ac hm8) fun m9 hm9 => ?_
    have hcurL := sha256State_le_len curSt; have hshaL := sha256State_le_len (sha256 msgBs)
    let w192 := curSt.toLEBytes ++ (sha256 msgBs).toLEBytes ++ (padPre ++ u64ToBEBytes
      (msgBs.length * 8)) ++ wrkK'
    have hw192L : w192.length = 192 := by
      simp only [w192, List.length_append, hcurL, hshaL, hbeL, hwk'L]
    have hm9m : (EA(w192 ++ workBs.drop 192, work.dataAddr) ⋆ EA(sha256Digest msgBs ++ out0.drop
        32, out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) m9 := by
      have hsp := eq_At_split5 (p := work.dataAddr) (e := workBs.drop 192) hcurL hshaL hbeL hwk'L
        (by have := hwv.2.2.1; rw [List.length_drop]; omega)
      dsimp only [w192]; simp only [List.append_assoc] at hsp ⊢; rw [hsp]
      rw [hstAA', hstBA', hblkA', hwrkA'] at hm9; exact sep_ac hm9
    have h192F : (w192 ++ workBs.drop 192).length = workBs.length := by
      rw [List.length_append, hw192L, List.length_drop]; omega
    repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
    refine hareZeroExpr_wp (bs := w192 ++ workBs.drop 192) (R := EA(sha256Digest msgBs ++
        out0.drop 32, out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) (h192F ▸ hwv)
      (by rw [List.length_append, hw192L]; show 192 ≤ _; omega) (by sep_ac hm9m)
      fun m10 hm10 => retOk_wp ?_
    rw [show (192#64 : B64).toNat = 192 from rfl, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (Nat.le_of_eq hw192L), List.nil_append] at hm10
    exact hQok m10 _ _ rfl rfl (sep_ac hm10)
  let blk1 := tail ++ [128] ++ List.replicate (63 - tail.length) 0
  have hblk1L : blk1.length = 64 := by
    dsimp only [blk1]; rw [List.length_append, List.length_append, List.length_singleton,
      List.length_replicate]; omega
  rw [hare_wp_let]; refine hare_guard_lt_wp _ _ _ _ rfl2 rfl2 (fun h56 => ?_) (fun hle55 => ?_)
  · rw [show (55#64 : B64).toNat = 55 from rfl, hremNat] at h56
    apply sha256StepBlockLet_wp (k := _) (stA := stA) (stB := stB) (blk := blk) (wrk := wrk)
      (curSt := baseSt) (stBk := stB2) (blkBs := blk1) (wrkK := wrk2) (R := Rtail)
      hstAv hstBv hstB2L hblk1L hwrk2L
      (by dsimp only [blk1, Rtail] at hm5 ⊢; exact sep_ac hm5)
    intro wrk3 m7 hwrk3L st0 hm7
    obtain ⟨st3, hst3⟩ : ∃ st3, st3 = compressBytes baseSt blk1 := ⟨_, rfl⟩
    rw [show st0 = st3 from hst3.symm] at hm7
    refine hareZeroExact_wp 64 (bs := blk1) (R := EA(st3.toLEBytes, stA.dataAddr) ⋆
        EA(st3.toLEBytes, stB.dataAddr) ⋆ EA(wrk3, wrk.dataAddr) ⋆ Rtail)
      (sliceValid_congr hblkv hblk1L.symm) hblk1L nat_lt64_64
      (by dsimp only [Rtail] at hm7 ⊢; exact sep_ac hm7) fun m8 hm8 => ?_
    rw [show List.replicate 64 (0 : UInt8) = List.replicate 56 0 ++ List.replicate 8 0 from by
      rw [show (64 : Nat) = 56 + 8 from rfl, rep_add]] at hm8
    exact finishWp st3 (List.replicate 56 0) st3.toLEBytes wrk3 m8 List.length_replicate
      (sha256State_le_len _) hwrk3L (by
        rw [hst3, hbaseEq, hnblks]; dsimp only [blk1, tail]; rw [htailL]
        exact sha256_2blk_eq msgBs (by omega))
      (by dsimp only [Rtail] at hm8 ⊢; exact sep_ac hm8)
  · rw [show (55#64 : B64).toNat = 55 from rfl, hremNat] at hle55; rw [hare_wp_const]
    have hsplit : tail ++ [128] ++ List.replicate (63 - tail.length) 0 = (tail ++ [128] ++
        List.replicate (55 - msgBs.length % 64) 0) ++ List.replicate 8 0 := by
      rw [htailL, show 63 - msgBs.length % 64 = (55 - msgBs.length % 64) + 8 by omega, rep_add]
      simp only [List.append_assoc]
    exact finishWp baseSt (tail ++ [128] ++ List.replicate (55 - msgBs.length % 64) 0) stB2 wrk2 _
      (by rw [List.length_append, List.length_append, htailL, List.length_singleton,
        List.length_replicate]; omega) hstB2L hwrk2L
      (by rw [hbaseEq, hnblks]; dsimp only [tail]; exact sha256_1blk_eq msgBs hle55)
      (by rw [hsplit] at hm5; exact sep_ac hm5)
private theorem sha256Core_wp : ∀ args m Q A, sha256CoreSpec args m Q A → HWp(hareCryptoRes) [] Q Q
    A (sha256CoreExpr sha256CompressHSpec args.1 args.2.1 args.2.2.1) m := by
  rintro ⟨out, msg, work, ⟨⟩⟩ m Q A ⟨out0, msgBs, workBs, R, hov, hmv, hmnw, hwv, hwnw, hm, hQ⟩
  unfold sha256CoreExpr; have hw64 := hwv.2.2.1; have hm64 := hmv.2.2.1; have hmL := hmv.1.symm
  refine hare_slice_lt_err errSmallBuf _ hwv nat_lt64_192 (fun h => by
    have hq := hQ m out0 workBs; rw [unwind_nil_len]
    simp only [errOr, h, ↓reduceIte] at hq; exact hq) fun hwGe => ?_
  refine hare_slice_lt_err errSmallBuf _ hov nat_lt64_32 (fun h => by
    have hq := hQ m out0 workBs; rw [unwind_nil_len]
    simp only [errOr, show ¬ workBs.length < 192 by omega, h, ↓reduceIte] at hq; exact hq)
    fun hoGe => ?_
  refine hare_slice_gt_err errMsgTooLong _ hmv maxMsgLen_lt64 (fun h => by
    have hq := hQ m out0 workBs; rw [unwind_nil_len]
    simp only [errOr, show ¬ workBs.length < 192 by omega, show ¬ out0.length < 32 by omega, h,
      ↓reduceIte] at hq; exact hq) fun hmLeMax => ?_
  have hQok := hQ; simp only [errOr, show ¬ workBs.length < 192 by omega, ↓reduceIte, show ¬
    out0.length < 32 by omega, show ¬ 2305843009213693951 < msgBs.length by omega] at hQok
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 0#64) (hi := 32#64)
    (show (0#64 : B64).toNat ≤ (32#64 : B64).toNat from Nat.zero_le _)
    (by show 32 ≤ workBs.length; omega) fun stA hstAv _ hstAA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 32#64) (hi := 64#64)
    (show 32 ≤ 64 by omega) (by show 64 ≤ workBs.length; omega) fun stB hstBv _ hstBA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 64#64) (hi := 128#64)
    (show 64 ≤ 128 by omega) (by show 128 ≤ workBs.length; omega) fun blk hblkv _ hblkA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 128#64) (hi := 192#64)
    (show 128 ≤ 192 by omega) (by show 192 ≤ workBs.length; omega) fun wrk hwrkv _ hwrkA => ?_
  repeat rw [hare_wp_let_pure _ rfl2]
  have hstAA' : stA.dataAddr = work.dataAddr := by
    have h := hstAA (by simp only [show (32#64 : B64).toNat = 32 from rfl,
      show (0#64 : B64).toNat = 0 from rfl]; exact nat_pos32)
    rwa [show b64 (0#64 : B64).toNat = 0#64 from rfl, BitVec.add_zero] at h
  have hstBA' := hstBA (by simp only [show (64#64 : B64).toNat = 64 from rfl,
    show (32#64 : B64).toNat = 32 from rfl]; exact nat_pos32)
  have hblkA' := hblkA (by simp only [show (128#64 : B64).toNat = 128 from rfl,
    show (64#64 : B64).toNat = 64 from rfl]; exact nat_pos64)
  have hwrkA' := hwrkA (by simp only [show (192#64 : B64).toNat = 192 from rfl,
    show (128#64 : B64).toNat = 128 from rfl]; exact nat_pos64)
  let w0 := workBs.take 32; let w1 := (workBs.drop 32).take 32; let w2 := (workBs.drop 64).take 64
  let w3 := (workBs.drop 128).take 64; let wTail := workBs.drop 192
  let Rw := EA(wTail, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R
  obtain ⟨hw0L : w0.length = 32, hw1L : w1.length = 32, hw2L : w2.length = 64,
    hw3L : w3.length = 64, hsp⟩ := sha256_work192_split work.dataAddr workBs (by omega)
      (Nat.le_of_lt hw64)
  have hm1 : (EA(w0, stA.dataAddr) ⋆ EA(w1, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆ EA(w3,
      wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw) m := by
    rw [hsp] at hm; rw [hstAA', hstBA', hblkA', hwrkA']
    dsimp only [Rw, w0, w1, w2, w3, wTail] at hm ⊢; exact sep_ac hm
  have hH0L : H0.toLEBytes.length = 32 := sha256State_le_len H0; rw [hare_wp_let]
  refine hareStoreConstExpr_wp (dstBs := w0) (ys := H0.toLEBytes) (R := EA(w1, stB.dataAddr) ⋆
      EA(w2, blk.dataAddr) ⋆ EA(w3, wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw)
    (sliceValid_congr hstAv hw0L.symm) (by rw [hw0L, hH0L]; exact Nat.le_refl _) (by sep_ac hm1)
    fun m1 hm1' => ?_
  rw [show w0.take 0 ++ H0.toLEBytes ++ w0.drop (0 + H0.toLEBytes.length) = H0.toLEBytes by
    rw [List.take_zero, List.nil_append, Nat.zero_add, hH0L,
      List.drop_eq_nil_of_le (Nat.le_of_eq hw0L), List.append_nil]] at hm1'
  refine hare_wp_let_div_size msg.len 64#64 _ _ _ rfl2 rfl2 (by decide) ?_
  let nblks := (msg.len / 64#64).toNat; have hnblks : nblks = msgBs.length / 64 := by
    dsimp only [nblks]; rw [BitVec.toNat_udiv, hmL, bv64_ofNat_toNat nat_lt64_64]
  have hPreLe : 64 * nblks ≤ msgBs.length := by rw [hnblks]; exact Nat.mul_div_le msgBs.length 64
  rw [hare_wp_let]; refine hareForLoop_wp (Inv := fun k mk => k ≤ nblks ∧ ∃ stBk wrkK : Bytes,
      stBk.length = 32 ∧ wrkK.length = 64 ∧
      let curSt := (chunkBlocks k (msgBs.take (64 * k))).foldl compressBytes H0
      (EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆
        EA(wrkK, wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw) mk)
    ⟨Nat.zero_le _, w1, w3, hw1L, hw3L, by
      dsimp only; rw [Nat.mul_zero, List.take_zero, chunkBlocks, List.foldl_nil]
      exact sep_ac hm1'⟩ ?_ fun m2 ⟨_, stB2, wrk2, hstB2L, hwrk2L, hm2⟩ => ?_
  · intro k hk mK P ⟨_, stBk, wrkK, hstBkL, hwrkKL, hmK⟩ hP
    have hkm : 64 * k + 64 ≤ msgBs.length := by
      have : k + 1 ≤ msgBs.length / 64 := (by omega); omega
    obtain ⟨hoffNat, hendNat⟩ := mul64_bv64 k (by omega); repeat rw [hare_wp_let_pure _ rfl2]
    rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hmv hmnw (by omega) (by omega)
      fun mblk hmblkV _ hmblkA => ?_
    rw [hendNat, hoffNat, show 64 * k + 64 - 64 * k = 64 by omega] at hmblkV hmblkA
    have hmblkA' := hmblkA nat_pos64; let mPre := msgBs.take (64 * k)
    let mBlk := (msgBs.drop (64 * k)).take 64; let mPost := msgBs.drop (64 * k + 64)
    have hmBlkL : mBlk.length = 64 := by
      dsimp only [mBlk]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hmSplit : EA(msgBs, msg.dataAddr) = (EA(mPre, msg.dataAddr) ⋆ EA(mBlk, mblk.dataAddr) ⋆
        EA(mPost, msg.dataAddr + b64 (64 * k + 64))) := by
      rw [eq_At_split3 (64 * k) 64 hkm (Nat.le_of_lt hm64), List.drop_drop, ← hmblkA']
    let curSt := (chunkBlocks k mPre).foldl compressBytes H0
    refine sha256StepBlock_wp (stA := stA) (stB := stB) (blk := mblk) (wrk := wrk) (curSt := curSt)
      (stBk := stBk) (blkBs := mBlk) (wrkK := wrkK) (R := EA(mPre, msg.dataAddr) ⋆ EA(mPost,
      msg.dataAddr + b64 (64 * k + 64)) ⋆ EA(w2, blk.dataAddr) ⋆ Rw)
      hstAv hstBv hstBkL hmBlkL hwrkKL (by
        rw [hmSplit] at hmK; dsimp only [curSt, mPre] at hmK ⊢; exact sep_ac hmK)
      fun wrkK' mK2 hwrkK'L hmK2 => ?_
    refine hP mK2 ⟨by omega, (compressBytes curSt mBlk).toLEBytes, wrkK', sha256State_le_len _,
      hwrkK'L, ?_⟩
    have hcb : chunkBlocks (k + 1) (msgBs.take (64 * (k + 1))) = chunkBlocks k mPre ++ [mBlk] := by
      rw [show 64 * (k + 1) = 64 * k + 64 by omega, List.take_add, show k + 1 = k + mBlk.length /
        64 by rw [hmBlkL], chunkBlocks_append64 k mPre mBlk (List.length_take_of_le (by omega)),
        hmBlkL, Nat.div_self nat_pos64, chunkBlocks_exact1 mBlk hmBlkL]
    dsimp only; rw [hcb, List.foldl_append]; simp only [List.foldl]
    rw [hmSplit]; dsimp only [curSt] at hmK2 ⊢; exact sep_ac hmK2
  · rw [show msg.len / 64#64 = b64 nblks from BitVec.eq_of_toNat_eq (bv64_ofNat_toNat (msg.len /
      64#64).isLt).symm]
    exact sha256_tail_wp hov hmv hwv hstAv hstBv
      (sliceValid_congr hblkv (by rw [show (128#64 : B64).toNat = 128 from rfl,
        show (64#64 : B64).toNat = 64 from rfl])) hoGe hwGe hmL hmLeMax hstAA'
      hstBA' hblkA' hwrkA' hw2L hstB2L hwrk2L hnblks rfl (by
        dsimp only [Rw, wTail] at hm2; dsimp only [wTail]; exact sep_ac hm2) hQok
public abbrev shaSA (p : HVal (sha256ReqTy).ptr) (vs : HVal sha256ReqTy) : MPred :=
  sliceStructAt p.addr ["out", "msg", "work"] vs
@[expose] public def sha256SliceSpec (exactOut : Bool) : FnSpec [(sha256ReqTy).ptr] hareCryptoRes
    := fun (p, ()) m Q _ => ∃ (vs : HVal (sha256ReqTy)) (out0 msgBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 msgBs.length ∧ SliceNoWrap vs.2.1 msgBs.length ∧
    SliceValid vs.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.1 workBs.length ∧
    (shaSA p vs ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(msgBs, vs.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.1.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (out' = sha256Digest msgBs ++ out0.drop 32 → work' = List.replicate 192 0 ++
          workBs.drop 192 → (shaSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(msgBs, vs.2.1.dataAddr) ⋆
          EA(work', vs.2.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if exactOut && out0.length != 32 then some errInvalidLen else if workBs.length < 192 then
          some errSmallBuf else if out0.length < 32 then some errSmallBuf else
          if 2305843009213693951 < msgBs.length then some errMsgTooLong else none)
@[expose] public def mkSha256Body {V L F} (exactOut : Bool) (shaCore : F shaCoreSig hareCryptoRes)
    (req : V (sha256ReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "sha256_req" ["out", "msg", "work"] req fun out msg work =>
    let call := .call shaCore (.cons (.var out) (.cons (.var msg) (.cons (.var work) .nil)))
    if exactOut then .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out)) (.const 32#64))
      (retErr errInvalidLen) call else call
private theorem mkSha256Body_wf {V₁ V₂ L₁ L₂ F₁ F₂} (exactOut : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {s₁ : F₁ shaCoreSig hareCryptoRes}
    {s₂ : F₂ shaCoreSig hareCryptoRes} {p₁ : V₁ (sha256ReqTy).ptr} {p₂ : V₂ (sha256ReqTy).ptr}
    (hs : ⟨(shaCoreSig, hareCryptoRes), s₁, s₂⟩ ∈ Gf) (hp : ⟨(sha256ReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkSha256Body exactOut s₁ p₁) (mkSha256Body exactOut s₂ p₂) := by
  cases exactOut <;> simp only [mkSha256Body, Bool.false_eq_true, ↓reduceIte] <;> hwf
private theorem mkSha256_wp (exactOut : Bool) : ∀ args m Q A, sha256SliceSpec exactOut args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkSha256Body exactOut sha256CoreSpec args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, msgBs, workBs, R, hov, hmv, hmnw, hwv, hwnw, hm, hQ⟩
  dsimp only [shaSA] at hm hQ; dsimp only [mkSha256Body]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "sha256_req"
    ["out", "msg", "work"] (p := p) (vs := vs) (m := m) (R := EA(out0, vs.1.dataAddr) ⋆
      EA(msgBs, vs.2.1.dataAddr) ⋆ EA(workBs, vs.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  have doCall : ¬ (exactOut = true ∧ out0.length ≠ 32) → HWp(hareCryptoRes) [] Q Q A (.call
    sha256CoreSpec (.cons (.var vs.1) (.cons (.var vs.2.1) (.cons (.var vs.2.2.1) .nil)))) m := by
    intro hEx; dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
    refine ⟨_, A, ⟨out0, msgBs, workBs, shaSA p vs ⋆ R, hov,
      hmv, hmnw, hwv, hwnw, by dsimp only [shaSA]; exact sep_ac hm, fun m' out' work' => ?_⟩,
      fun _ _ h => h, fun _ _ h => h⟩
    have hQ' := hQ m' out' work'; dsimp only [errOr] at hQ' ⊢
    rw [show (exactOut && out0.length != 32) = false by
      cases exactOut
      · rfl
      · rw [Bool.true_and, bne_eq_false_iff_eq]
        exact Classical.byContradiction fun h => hEx ⟨rfl, h⟩] at hQ'
    by_cases hw : workBs.length < 192
    · simp only [hw, ↓reduceIte] at hQ' ⊢; exact hQ'
    by_cases ho : out0.length < 32
    · simp only [hw, ho, ↓reduceIte] at hQ' ⊢; exact hQ'
    by_cases hmB : 2305843009213693951 < msgBs.length
    · simp only [hw, ho, hmB, ↓reduceIte] at hQ' ⊢; exact hQ'
    simp only [hw, ho, hmB, ↓reduceIte, Bool.false_eq_true] at hQ' ⊢
    exact fun h1 h2 hm' => hQ' h1 h2 (sep_ac hm')
  cases exactOut
  · exact doCall (fun h => absurd h.1 Bool.false_ne_true)
  · simp only [↓reduceIte]; refine hare_slice_ne_err errInvalidLen _ hov nat_lt64_32
      (fun h => by
        have hq := hQ m out0 workBs; rw [unwind_nil_len]
        have hne : (out0.length != 32) = true := bne_iff_ne.mpr h
        simp only [errOr, Bool.true_and, hne, ↓reduceIte] at hq; exact hq)
      fun h => doCall fun ⟨_, hn⟩ => hn h
/-! ### 2C. Verified Hare Ed25519, Poly1305, & `aeadCore` Wrappers -/
local notation "edReqTy" => slicesReqTy "ed_req" ["out", "in"]
local notation "polyReqTy" => slicesReqTy "poly1305_req" ["tag", "key", "msg", "work"]
public abbrev edSA (p : HVal (edReqTy).ptr) (vs : HVal edReqTy) : MPred :=
  sliceStructAt p.addr ["out", "in"] vs
public abbrev polySA (p : HVal (polyReqTy).ptr) (vs : HVal polyReqTy) : MPred :=
  sliceStructAt p.addr ["tag", "key", "msg", "work"] vs
public abbrev edBytesSig : List HareTy :=
  [.nullablePtr .u8, .size, .size, .size, .nullablePtr .u8, .size]
public abbrev aeadSig : List HareTy :=
  [.nullablePtr .u8, .nullablePtr .u8, .nullablePtr .u8, .size, .nullablePtr .u8, .size]
private theorem nptr_data (s : SliceVal) : nptr s.data = s.dataAddr := by
  rcases s with ⟨d, _⟩; cases d <;> rfl
private theorem sv_len_eq {s : SliceVal} {n : Nat} (hv : SliceValid s n) : s.len = b64 n :=
  BitVec.eq_of_toNat_eq (by rw [hv.1.symm, bv64_ofNat_toNat hv.2.2.1])
@[expose] public def edBytesSliceSpec (isPub : Bool) : FnSpec [(edReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (edReqTy)) (out0 in0Bs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 in0Bs.length ∧
    (edSA p vs ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m ∧ ∀ m' out',
      errOr Q m (out' = (if isPub then edDerivePubkeySpec in0Bs else edScalarReduceBytes in0Bs) →
          (edSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if in0Bs.length != (if isPub then 32 else 64) ∨ out0.length != 32 then some errInvalidLen
          else none)
@[expose] public def mkEdBytesBody {V L F} (isPub : Bool) (edFn : F edBytesSig .size)
    (req : V (edReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "ed_req" ["out", "in"] req fun out in0 =>
    .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var in0)) (.const (b64 (if isPub then 32 else
      64)))) (retErr errInvalidLen) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out))
      (.const (b64 32))) (retErr errInvalidLen) <| .let_ (.call edFn (.cons (.sliceData (.var
      in0)) (.cons (.sliceLen (.var in0)) (.cons (.const (t := .size) 0#64) (.cons (.const (t :=
      .size) 0#64) (.cons (.sliceData (.var out)) (.cons (.sliceLen (.var out)) .nil))))))) fun _ =>
      retOk
private theorem mkEdBytesBody_wf {V₁ V₂ L₁ L₂ F₁ F₂} (isPub : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {f₁ : F₁ edBytesSig .size} {f₂ : F₂ edBytesSig .size} {p₁ :
    V₁ (edReqTy).ptr} {p₂ : V₂ (edReqTy).ptr} (hf : ⟨(edBytesSig, .size), f₁, f₂⟩ ∈ Gf)
    (hp : ⟨(edReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkEdBytesBody isPub f₁ p₁) (mkEdBytesBody isPub f₂ p₂) := by
  dsimp only [mkEdBytesBody]; hwf
private theorem mkEdBytes_wp (isPub : Bool) : ∀ args m Q A, edBytesSliceSpec isPub args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkEdBytesBody isPub (if isPub then edDerivePubkeyHSpec else
      edScalarReduceHSpec) args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, in0Bs, R, hov, hiv, hm, hQ⟩
  dsimp only [edSA] at hm hQ; dsimp only [mkEdBytesBody]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "ed_req"
    ["out", "in"] (p := p) (vs := vs) (m := m) (R := EA(out0, vs.1.dataAddr) ⋆ EA(in0Bs,
      vs.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_ne_err errInvalidLen _ hiv
    (by cases isPub <;> first | exact nat_lt64_32 | exact nat_lt64_64)
    (fun h => by
      have hq := hQ m out0; rw [unwind_nil_len]
      have hne : (in0Bs.length != if isPub then 32 else 64) = true := bne_iff_ne.mpr h
      simp only [errOr, hne, true_or, ↓reduceIte] at hq; exact hq) fun hin => ?_
  refine hare_slice_ne_err errInvalidLen _ hov nat_lt64_32
    (fun h => by
      have hq := hQ m out0; rw [unwind_nil_len]
      have hne : (out0.length != 32) = true := bne_iff_ne.mpr h
      simp only [errOr, hne, or_true, ↓reduceIte] at hq; exact hq)
    fun hou => ?_
  have hQok := hQ; simp only [errOr, hin, hou, bne_self_eq_false, or_self] at hQok
  rw [hare_wp_let]; dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
  let Pout : B64 → Mem 64 → Prop := fun _ m' => ∃ out', out' = (if isPub then
    edDerivePubkeySpec in0Bs else edScalarReduceBytes in0Bs) ∧
    (edSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m'
  refine ⟨Pout, A, ?_,
    fun _ m' ⟨out', hout, hm'⟩ => retOk_wp (hQok m' out' hout (by
      dsimp only [edSA] at hm'; exact sep_ac hm')), fun _ _ h => h⟩
  · have hmax : ∀ k, k ≤ 64 → k ≤ maxNativeArenaBytes := fun _ h => by
      dsimp only [maxNativeArenaBytes]; omega
    have hpub : (if isPub then 32 else 64) ≤ maxNativeArenaBytes := by
      cases isPub <;> exact hmax _ (by decide)
    have hspec : edBytesHSpec (if isPub then 32 else 64) 32 (if isPub then (fun h _ =>
        edDerivePubkeySpec h) else (fun bs _ => edScalarReduceBytes bs)) (vs.2.1.data, vs.2.1.len,
        0#64, 0#64, vs.1.data, vs.1.len, ()) m Pout A := by
      refine ⟨in0Bs, [], out0, edSA p vs ⋆ R,
        hin.symm ▸ hpub, hmax _ (Nat.zero_le _), hmax _ (by omega), ?_,
        sv_len_eq hiv, rfl, sv_len_eq hov, fun rc outBs m' ho hrc hiff hok _ hm' => ?_⟩
      · rw [nptr_data, nptr_data, eq_nil_At] at *; dsimp only [edSA]; exact sep_ac hm
      · have hout := hok (hiff.mpr ⟨hin, hou⟩); rw [nptr_data, nptr_data, eq_nil_At] at hm'
        refine ⟨outBs, ?_, by dsimp only [edSA] at *; exact sep_ac hm'⟩; cases isPub <;> exact hout
    cases isPub
    · exact hspec
    · exact hspec
@[expose] public def poly1305SliceSpec : FnSpec [(polyReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (polyReqTy)) (tag0 keyBs msgBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 tag0.length ∧ SliceValid vs.2.1 keyBs.length ∧ SliceValid vs.2.2.1
    msgBs.length ∧ SliceValid vs.2.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.2.1 workBs.length ∧
    (polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(msgBs, vs.2.2.1.dataAddr) ⋆ EA(workBs, vs.2.2.2.1.dataAddr) ⋆ R) m ∧ ∀ m' tag' work',
      errOr Q m (tag' = poly1305_mac keyBs msgBs → work' = List.replicate 56 0 ++ workBs.drop 56 →
          (polySA p vs ⋆ EA(tag', vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
            EA(msgBs, vs.2.2.1.dataAddr) ⋆ EA(work', vs.2.2.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if workBs.length < 56 then some errSmallBuf else
          if tag0.length != 16 ∨ keyBs.length != 32 then some errInvalidLen else none)
@[expose] public def harePoly1305Body {V L F} (poly : F poly1305Decl.as poly1305Decl.r)
    (req : V (polyReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "poly1305_req" ["tag", "key", "msg", "work"] req fun tag key msg work =>
    .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const (b64 56)))
      (retErr errSmallBuf) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var tag))
      (.const (b64 16))) (retErr errInvalidLen) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen
      (.var key)) (.const (b64 32))) (retErr errInvalidLen) <| .let_ (.subslice (.var work)
      (.const 0#64) (.const 56#64)) fun tw => .let_ (.const (t := .size) 0#64) fun c0 => .let_
      (.const (t := .size) 16#64) fun c16 => .let_ (.const (t := .size) 56#64) fun c56 => .defer_
      (hareZeroExpr tw c56) (.let_ (.call poly (.cons (.sliceData (.var tw)) (.cons (.sliceData
      (.var key)) (.cons (.sliceLen (.var key)) (.cons (.sliceData (.var msg)) (.cons (.sliceLen
      (.var msg)) .nil)))))) fun _ => .let_ (hareCopyExpr tag tw c0 c0 c16) fun _ => retOk)
private theorem harePoly1305Body_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {pf₁ : F₁ poly1305Decl.as poly1305Decl.r} {pf₂ : F₂ poly1305Decl.as
    poly1305Decl.r} {p₁ p₂ : _} (hp : ⟨(polyReqTy).ptr, (p₁, p₂)⟩ ∈ Gv)
    (hpf : ⟨(poly1305Decl.as, poly1305Decl.r), pf₁, pf₂⟩ ∈ Gf) :
    HWf Gv Gl Gf (harePoly1305Body pf₁ p₁) (harePoly1305Body pf₂ p₂) := by
  dsimp only [harePoly1305Body]; hwf
private theorem hare_wipe_prefix0 {sub work : HVal (.slice .u8)} {k : Nat} {zBs workBs : Bytes}
    {R : MPred} {rv : HVal hareCryptoRes} {Q : HPost hareCryptoRes} {A : HAbortPost} {m : Mem 64}
    (hwv : SliceValid work workBs.length) (hsubv : SliceValid sub k) (hzL : zBs.length = k)
    (hk : k ≤ workBs.length) (hk64 : k < 2 ^ 64) (hsubA : 0 < k → sub.dataAddr = work.dataAddr)
    (hm : (EA(zBs, sub.dataAddr) ⋆ EA(workBs.drop k, work.dataAddr + b64 k) ⋆ R) m)
    (hQ : ∀ m', (EA(List.replicate k 0 ++ workBs.drop k, work.dataAddr) ⋆ R) m' → Q rv m') :
    HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr sub (b64 k)) m := by
  refine hareZeroExact_wp k (bs := zBs) (R := EA(workBs.drop k, work.dataAddr + b64 k) ⋆ R)
    (sliceValid_congr hsubv hzL.symm) hzL hk64 (sep_ac hm) fun m' hm' => ?_
  refine hQ m' ?_; by_cases hpos : 0 < k
  · rw [hsubA hpos] at hm'
    rw [eq_append_At work.dataAddr (List.replicate k 0) (workBs.drop k) (by
      have := hwv.2.2.1; rw [List.length_drop, List.length_replicate]; omega),
      List.length_replicate]
    exact sep_ac hm'
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [List.replicate_zero, List.drop_zero, BitVec.add_zero, eq_nil_At, emp_sep] at hm'
    rw [List.replicate_zero, List.drop_zero, List.nil_append]; exact hm'
private theorem harePoly1305_wp : ∀ args m Q A, poly1305SliceSpec args m Q A →
    HWp(hareCryptoRes) [] Q Q A (harePoly1305Body poly1305HSpec args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, tag0, keyBs, msgBs, workBs, R, htv, hkv, hmv, hwv, hwnw, hm, hQ⟩
  dsimp only [polySA] at hm hQ; dsimp only [harePoly1305Body]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "poly1305_req"
    ["tag", "key", "msg", "work"] (p := p) (vs := vs) (m := m) (R := EA(tag0, vs.1.dataAddr) ⋆
      EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_lt_err errSmallBuf _ hwv nat_lt64_56 (fun h => by
    have hq := hQ m tag0 workBs; rw [unwind_nil_len]
    simp only [errOr, h, ↓reduceIte] at hq; exact hq) fun hw => ?_
  refine hare_slice_ne_err errInvalidLen _ htv nat_lt64_16 (fun h => by
    have hq := hQ m tag0 workBs; rw [unwind_nil_len]
    have hne : (tag0.length != 16) = true := bne_iff_ne.mpr h
    simp only [errOr, show ¬ workBs.length < 56 by omega, hne, true_or, ↓reduceIte] at hq
    exact hq) fun ht => ?_
  refine hare_slice_ne_err errInvalidLen _ hkv nat_lt64_32 (fun h => by
    have hq := hQ m tag0 workBs; rw [unwind_nil_len]
    have hne : (keyBs.length != 32) = true := bne_iff_ne.mpr h
    simp only [errOr, show ¬ workBs.length < 56 by omega, ht, bne_self_eq_false,
      Bool.false_eq_true, false_or, hne, ↓reduceIte] at hq; exact hq) fun hk => ?_
  have hQok := hQ; simp only [errOr, show ¬ workBs.length < 56 by omega, ht, hk, bne_self_eq_false,
    or_self, ↓reduceIte] at hQok
  rw [hare_wp_let]
  refine subslice_prefix_wp (polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(msgBs, vs.2.2.1.dataAddr) ⋆ R) 56 rfl2 rfl2 hwv hwnw hw nat_pos56
    (by dsimp only [polySA]; exact sep_ac hm) fun tw htwv _ htwA' hm0 => ?_
  repeat rw [hare_wp_let_pure _ rfl2]
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
  let Ppoly : B64 → Mem 64 → Prop := fun _ m1 =>
    (EA(poly1305_mac keyBs msgBs ++ List.replicate 40 0, tw.dataAddr) ⋆ polySA p vs ⋆
      EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
      EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R) m1
  refine ⟨Ppoly, A, ⟨workBs.take 56, keyBs, msgBs, polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆
      EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R,
    List.length_take_of_le hw, hkv.2.2.1, hmv.2.2.1, sv_len_eq hkv, sv_len_eq hmv, by
      simp only [nptr_data]; dsimp only [polySA] at hm0 ⊢; exact sep_ac hm0,
    fun rc tagOut wsTail m1 htagL hwtL hrc hiff hok hm1 => ?_⟩, fun _ m1 hm1 => ?_, fun _ _ h => h⟩
  · simp only [nptr_data] at hm1; obtain ⟨hmac, hwt⟩ := hok (hiff.mpr hk)
    dsimp only [Ppoly, polySA]; rw [← hmac, ← hwt]; exact sep_ac hm1
  · have hpm56 : (poly1305_mac keyBs msgBs ++ List.replicate 40 0).length = 56 := by
      rw [List.length_append, poly1305_mac_length, List.length_replicate]
    refine hareCopy0_wp 0 16 (dstBs := tag0)
      (srcBs := poly1305_mac keyBs msgBs ++ List.replicate 40 0)
      (R := polySA p vs ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
        EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R) htv
      (sliceValid_congr htwv hpm56.symm) (by omega) (by omega)
      (by dsimp only [Ppoly, polySA] at hm1 ⊢; sep_ac hm1) fun m2 hm2 => retOk_wp ?_
    rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_of_length_le (by omega),
      List.append_nil, List.take_append_of_le_length (Nat.le_of_eq (poly1305_mac_length _ _).symm),
      List.take_of_length_le (Nat.le_of_eq (poly1305_mac_length _ _))] at hm2
    dsimp only [List.length]; rw [unwind_one]
    exact hare_wipe_prefix0 (zBs := poly1305_mac keyBs msgBs ++ List.replicate 40 0)
      (R := polySA p vs ⋆ EA(poly1305_mac keyBs msgBs, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr)
        ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆ R)
      hwv htwv hpm56 hw nat_lt64_56 (fun _ => htwA')
      (by dsimp only [polySA] at hm2 ⊢; exact sep_ac hm2)
      fun m3 hm3 => hQok m3 _ _ rfl rfl (by dsimp only [polySA] at hm3 ⊢; exact sep_ac hm3)
public abbrev aeadOutNeed (isSeal : Bool) (dataLen : Nat) : Nat :=
  if isSeal then dataLen + 16 else dataLen - 16
public abbrev aeadWorkNeed (isSeal : Bool) (dataLen : Nat) : Nat :=
  (if isSeal then dataLen else dataLen - 16) + 88
@[expose] public def aeadBodyErr? (isSeal : Bool) (outLen dataLen workLen pre : Nat) :
    Option (BitVec 8) :=
  if !isSeal && dataLen < 16 then some errInvalidLen
  else if (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dataLen then some errMsgTooLong
  else if outLen != aeadOutNeed isSeal dataLen then some errInvalidLen
  else if workLen < pre + aeadWorkNeed isSeal dataLen then some errSmallBuf else none
@[expose] public def aeadEval (isSeal : Bool) (key nonce aad data : Bytes) : Bool × Bytes :=
  if isSeal then (true, aeadSealCombined key nonce aad data)
  else aeadOpenCT key nonce aad (data.take (data.length - 16)) (data.drop (data.length - 16))
private theorem aeadBodyErr_none_work {isSeal oL dL wL p}
    (h : aeadBodyErr? isSeal oL dL wL p = none) : p + aeadWorkNeed isSeal dL ≤ wL := by
  dsimp only [aeadBodyErr?] at h
  by_cases h1 : (!isSeal && decide (dL < 16)) = true
  · simp only [h1, ↓reduceIte] at h; exact nomatch h
  by_cases h2 : (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dL
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  by_cases h3 : (oL != aeadOutNeed isSeal dL) = true
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  by_cases h4 : wL < p + aeadWorkNeed isSeal dL
  · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  omega
@[expose] public def aeadCoreSpec (isSeal : Bool) : FnSpec
    [.slice .u8, .slice .u8, .slice .u8, .slice .u8, .slice .u8] hareCryptoRes :=
  fun (kn, out, aad, data, work, ()) m Q _ => ∃ (kn0 out0 aadBs dataBs workBs : Bytes) (R : MPred),
    SliceValid kn kn0.length ∧ SliceValid out out0.length ∧ SliceValid aad aadBs.length ∧
    SliceValid data dataBs.length ∧ SliceValid work workBs.length ∧ SliceNoWrap work workBs.length ∧
    (EA(kn0, kn.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
      EA(dataBs, data.dataAddr) ⋆ EA(workBs, work.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
          let workNeed := aeadWorkNeed isSeal dataBs.length
          out' = res.2 → work' = List.replicate workNeed 0 ++ workBs.drop workNeed →
          (EA(kn0, kn.dataAddr) ⋆ EA(out', out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆ EA(dataBs,
            data.dataAddr) ⋆ EA(work', work.dataAddr) ⋆ R) m' →
          Q (if res.1 then retOkVal else retErrVal errAuthFailed) m')
        (if kn0.length != 44 then some errInvalidLen else
          aeadBodyErr? isSeal out0.length dataBs.length workBs.length 0)
@[expose] public def aeadTailExpr {V L F} (aeadFn : F aeadSig .size)
    (kn out aad data work : V (.slice .u8)) (outNeed workNeed : V .size) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out)) (.var outNeed)) (retErr errInvalidLen) <|
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.var workNeed)) (retErr errSmallBuf) <|
  .let_ (.subslice (.var work) (.const 0#64) (.var workNeed)) fun ows =>
  .defer_ (hareZeroExpr ows workNeed) (.let_ (.call aeadFn (.cons (.sliceData (.var ows)) (.cons
    (.sliceData (.var kn)) (.cons (.sliceData (.var aad)) (.cons (.sliceLen (.var aad)) (.cons
    (.sliceData (.var data)) (.cons (.sliceLen (.var data)) .nil))))))) fun rc =>
    .let_ (.const (t := .size) 0#64) fun c0 => .if_ (.binop (.intCmp .ne .size) (.var rc) (.const
    0#64)) (.let_ (hareCopyExpr out ows c0 c0 outNeed) fun _ => retOk)
    (.let_ (hareZeroExpr out outNeed) fun _ => retErr errAuthFailed))
@[expose] public def aeadCoreExpr {V L F} (isSeal : Bool) (aeadFn : F aeadSig .size)
    (kn out aad data work : V (.slice .u8)) : HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var kn)) (.const (b64 44)))
    (retErr errInvalidLen) <| if isSeal then
    .if_ (.binop (.intCmp .lt .size) (.const (b64 aeadMaxPtLen)) (.sliceLen (.var data)))
      (retErr errMsgTooLong) <| .let_ (.binop (.add .size) (.sliceLen (.var data)) (.const 16#64))
      fun oN => .let_ (.binop (.add .size) (.sliceLen (.var data)) (.const 88#64)) fun wN =>
      aeadTailExpr aeadFn kn out aad data work oN wN
  else
    .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var data)) (.const (b64 16)))
      (retErr errInvalidLen) <| .if_ (.binop (.intCmp .lt .size) (.const (b64 (16 +
      aeadMaxPtLen))) (.sliceLen (.var data))) (retErr errMsgTooLong) <| .let_ (.binop (.sub .size)
      (.sliceLen (.var data)) (.const 16#64)) fun ctL => .let_ (.binop (.add .size) (.var ctL)
      (.const 88#64)) fun wN => aeadTailExpr aeadFn kn out aad data work ctL wN
private theorem aeadCoreExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} (isSeal : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {af₁ af₂ : _} {kn₁ out₁ aad₁ data₁ work₁ kn₂ out₂ aad₂ data₂
    work₂ : _} (haf : ⟨(aeadSig, .size), af₁, af₂⟩ ∈ Gf) (hk : ⟨.slice .u8, (kn₁, kn₂)⟩ ∈ Gv)
    (ho : ⟨.slice .u8, (out₁, out₂)⟩ ∈ Gv) (ha : ⟨.slice .u8, (aad₁, aad₂)⟩ ∈ Gv)
    (hd : ⟨.slice .u8, (data₁, data₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (work₁, work₂)⟩ ∈ Gv) : HWf Gv Gl
    Gf (aeadCoreExpr isSeal af₁ kn₁ out₁ aad₁ data₁ work₁) (aeadCoreExpr isSeal af₂ kn₂ out₂ aad₂
    data₂ work₂) := by
  cases isSeal <;> simp only [aeadCoreExpr, aeadTailExpr, Bool.false_eq_true, ↓reduceIte] <;> hwf
private theorem aeadCore_fin_wp (isSeal : Bool) {out ows work : HVal (.slice .u8)}
    {Q : HPost hareCryptoRes} {A : HAbortPost} {kn0 out0 aadBs dataBs workBs : Bytes} {R : MPred}
    {ptLen oNeedN wNeedN padN : Nat} {rc : B64} {m1 : Mem 64}
    (hov : SliceValid out out0.length) (hwv : SliceValid work workBs.length)
    (howsv : SliceValid ows wNeedN) (howsA' : ows.dataAddr = work.dataAddr)
    (hwGe : wNeedN ≤ workBs.length)
    (hpt : ptLen = if isSeal then dataBs.length else dataBs.length - 16)
    (hoNeed : oNeedN = if isSeal then dataBs.length + 16 else ptLen)
    (hwNeed : wNeedN = ptLen + 88) (hW64 : wNeedN < 2 ^ 64)
    (hoEq : out0.length = oNeedN) (hpad : padN = if isSeal then 72 else 88)
    (hres : let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
      rc = (if res.1 then 1#64 else 0#64) ∧ res.2.length = oNeedN ∧
      (res.1 = false → res.2 = List.replicate oNeedN 0)) :
    ∀ {knA aadA dataA : B64}, (hm1' : (EA((aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs
        dataBs).2 ++ List.replicate padN 0, ows.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆ EA(kn0, knA) ⋆
      EA(aadBs, aadA) ⋆ EA(dataBs, dataA) ⋆
      EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R) m1) →
    (hQok : ∀ m' out' work', let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs;
      out' = res.2 → work' = List.replicate (aeadWorkNeed isSeal dataBs.length) 0 ++
        workBs.drop (aeadWorkNeed isSeal dataBs.length) →
      (EA(kn0, knA) ⋆ EA(out', out.dataAddr) ⋆ EA(aadBs, aadA) ⋆ EA(dataBs, dataA) ⋆
        EA(work', work.dataAddr) ⋆ R) m' →
      Q (if res.1 then retOkVal else retErrVal errAuthFailed) m') →
    HWp(hareCryptoRes) [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A
        (hareZeroExpr ows (b64 (ptLen + 88))) m']
      (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A (hareZeroExpr ows (b64 (ptLen +
        88))) m') Q A (.let_ (.const (t := .size) 0#64) fun c0 => .if_ (.binop (.intCmp
      .ne .size) (.const rc) (.const 0#64)) (.let_ (hareCopyExpr out ows c0 c0 (b64 oNeedN))
      fun _ => retOk) (.let_ (hareZeroExpr out (b64 oNeedN)) fun _ => retErr errAuthFailed))
      m1 := by
  intro knA aadA dataA hm1' hQok
  let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
  let Rw : MPred := EA(kn0, knA) ⋆ EA(aadBs, aadA) ⋆ EA(dataBs, dataA) ⋆
    EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R
  let slots : Bytes → Bytes → Mem 64 → Prop := fun wB oB =>
    EA(wB, ows.dataAddr) ⋆ EA(oB, out.dataAddr) ⋆ Rw
  rcases hres with ⟨hrc, hresL, hres0⟩
  have hwNeed' : wNeedN = aeadWorkNeed isSeal dataBs.length := by rw [hwNeed, hpt]
  rw [hare_wp_let_pure _ rfl2]
  have howL : (res.2 ++ List.replicate padN 0).length = wNeedN := by
    rw [List.length_append, List.length_replicate, hresL, hpad, hoNeed, hwNeed, hpt]
    cases isSeal <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hwipe : ∀ (vOut : HVal hareCryptoRes) (m2 : Mem 64),
      slots (res.2 ++ List.replicate padN 0) res.2 m2 →
      vOut = (if res.1 then retOkVal else retErrVal errAuthFailed) →
      unwind 1 [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A
        (hareZeroExpr ows (b64 (ptLen + 88))) m'] (fun m' => Q vOut m') m2 := by
    intro vOut m2 hm2 hvEq; rw [unwind_one, ← hwNeed]
    exact hare_wipe_prefix0 (zBs := res.2 ++ List.replicate padN 0)
      (R := EA(kn0, knA) ⋆ EA(res.2, out.dataAddr) ⋆ EA(aadBs, aadA) ⋆ EA(dataBs, dataA) ⋆ R)
      hwv howsv howL hwGe hW64 (fun _ => howsA')
      (by dsimp only [slots, Rw] at hm2; sep_ac hm2) fun m3 hm3 => by
        rw [hwNeed'] at hm3
        have hQ2 := hQok m3 res.2
          (List.replicate (aeadWorkNeed isSeal dataBs.length) 0 ++
            workBs.drop (aeadWorkNeed isSeal dataBs.length))
          rfl rfl (sep_ac hm3)
        rw [← hvEq] at hQ2; exact hQ2
  refine hare_guard_ne_wp _ _ _ _ rfl2 rfl2 (fun hne => ?_) (fun heq => ?_)
  · have hT : res.1 = true := by
      cases h : res.1
      · exfalso; exact hne (by rw [hrc, h]; rfl)
      · rfl
    have hoFit : oNeedN ≤ (res.2 ++ List.replicate padN 0).length := by
      rw [howL, hoNeed, hwNeed, hpt]
      cases isSeal <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine hareCopy0_wp 0 oNeedN (dstBs := out0) (srcBs := res.2 ++ List.replicate padN 0)
      (R := Rw) hov (sliceValid_congr howsv howL.symm) (by omega) hoFit
      (by dsimp only [slots, Rw] at hm1' ⊢; sep_ac hm1') fun m2 hm2 => ?_
    rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_of_length_le (by omega),
      List.append_nil, List.take_append_of_le_length (Nat.le_of_eq hresL.symm),
      List.take_of_length_le (Nat.le_of_eq hresL)] at hm2
    exact retOk_wp (hwipe retOkVal m2 (by dsimp only [slots]; exact sep_ac hm2)
      (by rw [hT]; rfl))
  · have hF : res.1 = false := by
      cases h : res.1
      · rfl
      · exfalso; exact absurd (by rw [hrc, h] at heq; exact heq) (by decide : 1 ≠ 0)
    refine hareZeroExact_wp oNeedN (bs := out0) (R := EA(res.2 ++ List.replicate padN 0,
        ows.dataAddr) ⋆ Rw) hov hoEq (by rw [← hoEq]; exact hov.2.2.1)
      (by dsimp only [slots, Rw] at hm1' ⊢; sep_ac hm1') fun m2 hm2 => ?_
    rw [← hres0 hF] at hm2
    exact retErr_wp (hwipe (retErrVal errAuthFailed) m2
      (by dsimp only [slots]; exact sep_ac hm2) (by rw [hF]; rfl))
private theorem aeadCore_tail_wp (isSeal : Bool) {kn out aad data work : HVal (.slice .u8)}
    {Q : HPost hareCryptoRes} {A : HAbortPost} {kn0 out0 aadBs dataBs workBs : Bytes} {R : MPred}
    {m : Mem 64} (hov : SliceValid out out0.length)
    (hav : SliceValid aad aadBs.length) (hdv : SliceValid data dataBs.length)
    (hwv : SliceValid work workBs.length) (hwnw : SliceNoWrap work workBs.length)
    (hkn44 : kn0.length = 44) (hmaxB : 16 + aeadMaxPtLen + 88 < 2 ^ 64)
    (hm : (EA(kn0, kn.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
      EA(dataBs, data.dataAddr) ⋆ EA(workBs, work.dataAddr) ⋆ R) m)
    (hQ : ∀ m' out' work', errOr Q m
      (let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
       let workNeed := aeadWorkNeed isSeal dataBs.length
       out' = res.2 →
       work' = List.replicate workNeed 0 ++ workBs.drop workNeed →
       (EA(kn0, kn.dataAddr) ⋆ EA(out', out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
         EA(dataBs, data.dataAddr) ⋆ EA(work', work.dataAddr) ⋆ R) m' →
       Q (if res.1 then retOkVal else retErrVal errAuthFailed) m')
      (aeadBodyErr? isSeal out0.length dataBs.length workBs.length 0))
    (ptLen : Nat) (hpt : ptLen = (if isSeal then dataBs.length else dataBs.length - 16))
    (h16 : ¬ isSeal → 16 ≤ dataBs.length) (hleMax : ptLen ≤ aeadMaxPtLen) :
    HWp(hareCryptoRes) [] Q Q A (aeadTailExpr (if isSeal then aeadSealHSpec else aeadOpenHSpec)
      kn out aad data work (b64 (if isSeal then dataBs.length + 16 else ptLen))
      (b64 (ptLen + 88))) m := by
  let oNeedN := if isSeal then dataBs.length + 16 else ptLen; let wNeedN := ptLen + 88
  have hoNeed' : oNeedN = aeadOutNeed isSeal dataBs.length := by
    dsimp only [oNeedN, aeadOutNeed]; rw [hpt]; cases isSeal <;> rfl
  have hwNeed' : wNeedN = aeadWorkNeed isSeal dataBs.length := by
    dsimp only [wNeedN, aeadWorkNeed]; rw [← hpt]
  have hPre1 : (!isSeal && decide (dataBs.length < 16)) = false := by
    cases isSeal
    · have := h16 Bool.false_ne_true; simp only [Bool.not_false, Bool.true_and,
        decide_eq_false_iff_not]; omega
    · rfl
  have hPre2 : ¬ (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dataBs.length := by
    cases isSeal
    · have := h16 Bool.false_ne_true; simp only [Bool.false_eq_true, ↓reduceIte] at hpt ⊢; omega
    · simp only [↓reduceIte] at hpt ⊢; omega
  have ho64 : oNeedN < 2 ^ 64 := by
    dsimp only [oNeedN]; cases isSeal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpt ⊢ <;>
      omega
  have hbO : (b64 oNeedN).toNat = oNeedN := bv64_ofNat_toNat ho64
  have hbW : (b64 wNeedN).toNat = wNeedN := bv64_ofNat_toNat (by omega)
  unfold aeadTailExpr
  refine hare_guard_ne_wp _ _ _ _ rfl2 rfl2 (fun h => retErr_wp (by
    rw [hov.1.symm, hbO] at h; have hQ' := hQ m out0 workBs; rw [unwind_nil_len]
    simp only [errOr, aeadBodyErr?, hPre1, Bool.false_eq_true, ↓reduceIte, hPre2, ← hoNeed', h,
      bne_iff_ne, ne_eq, not_false_eq_true] at hQ'
    exact hQ')) fun hoEq => ?_
  rw [hov.1.symm, hbO] at hoEq
  refine hare_guard_lt_wp _ _ _ _ rfl2 rfl2 (fun h => retErr_wp (by
    rw [hwv.1.symm, hbW] at h; have hQ' := hQ m out0 workBs; rw [unwind_nil_len]
    simp only [errOr, aeadBodyErr?, hPre1, Bool.false_eq_true, ↓reduceIte, hPre2, ← hoNeed', hoEq,
      bne_self_eq_false, ← hwNeed', Nat.zero_add, h] at hQ'
    exact hQ')) fun hwGe => ?_
  rw [hwv.1.symm, hbW] at hwGe
  have hQok := hQ; dsimp only [errOr] at hQok
  simp only [aeadBodyErr?, hPre1, Bool.false_eq_true, ↓reduceIte, hPre2, ← hoNeed', hoEq,
    bne_self_eq_false, ← hwNeed', Nat.zero_add, show ¬ workBs.length < wNeedN by omega] at hQok
  rw [hare_wp_let]; refine subslice_prefix_wp (EA(kn0, kn.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆
      EA(aadBs, aad.dataAddr) ⋆ EA(dataBs, data.dataAddr) ⋆ R) wNeedN rfl2 rfl2 hwv hwnw hwGe
    (by omega) (by sep_ac hm) fun ows howsv _ howsA' hm0 => ?_
  have hws0L : (workBs.take wNeedN).length = wNeedN := List.length_take_of_le hwGe
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
  let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
  let RoW := EA(out0, out.dataAddr) ⋆ EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R
  refine ⟨fun rc m1 => rc = (if res.1 then 1#64 else 0#64) ∧
      (EA(res.2 ++ List.replicate (if isSeal then 72 else 88) 0, ows.dataAddr) ⋆
        EA(out0, out.dataAddr) ⋆ EA(kn0, kn.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
        EA(dataBs, data.dataAddr) ⋆ EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R) m1,
      A, ?_, fun rc m1 ⟨hrc, hm1⟩ => ?_, fun _ _ h => h⟩
  · cases isSeal
    · have h16' := h16 Bool.false_ne_true
      simp only [Bool.false_eq_true, ↓reduceIte] at hpt
      refine Or.inr ⟨workBs.take wNeedN, kn0, aadBs, dataBs, ptLen, RoW,
        (by rw [hpt]; omega), by dsimp only [wNeedN] at hws0L ⊢; exact hws0L, hkn44, hav.2.2.1,
        hleMax, by omega, sv_len_eq hav, sv_len_eq hdv,
        by simp only [nptr_data, RoW]; exact sep_ac hm0, fun m' hm' => ?_⟩
      simp only [nptr_data, RoW] at hm'
      refine ⟨?_, by
        dsimp only [res, aeadEval]; simp only [Bool.false_eq_true, ↓reduceIte, ← hpt]
        exact sep_ac hm'⟩
      dsimp only [res, aeadEval]; simp only [Bool.false_eq_true, ↓reduceIte, ← hpt]
      cases (aeadOpenCT (kn0.take 32) (kn0.drop 32) aadBs (dataBs.take ptLen)
        (dataBs.drop ptLen)).1 <;> rfl
    · simp only [↓reduceIte] at hpt
      refine Or.inr ⟨workBs.take wNeedN, kn0, aadBs, dataBs, RoW,
        by dsimp only [wNeedN] at hws0L; rw [hws0L, hpt], hkn44, hav.2.2.1,
        by rw [← hpt]; exact hleMax, by omega, sv_len_eq hav, sv_len_eq hdv,
        by simp only [nptr_data, RoW]; exact sep_ac hm0, fun m' hm' => ?_⟩
      simp only [nptr_data, RoW] at hm'
      exact ⟨rfl, by dsimp only [res, aeadEval]; simp only [↓reduceIte]; exact sep_ac hm'⟩
  · have hresP : rc = (if res.1 then 1#64 else 0#64) ∧ res.2.length = oNeedN ∧
        (res.1 = false → res.2 = List.replicate oNeedN 0) := by
      cases isSeal
      · have hs := aeadOpenCT_spec (kn0.take 32) (kn0.drop 32) aadBs (dataBs.take ptLen)
          (dataBs.drop ptLen)
        simp only [Bool.false_eq_true, ↓reduceIte] at hpt
        have htakeL : (dataBs.take ptLen).length = ptLen := List.length_take_of_le (by omega)
        refine ⟨hrc, by dsimp only [res, aeadEval, oNeedN]
                        simp only [Bool.false_eq_true, ↓reduceIte, ← hpt, hs.1, htakeL],
          fun hF => by dsimp only [res, aeadEval] at hF ⊢
                       simp only [Bool.false_eq_true, ↓reduceIte, ← hpt] at hF ⊢
                       rw [(hs.2.2 hF).2, htakeL]; rfl⟩
      · refine ⟨hrc, ?_, fun h => by
          dsimp only [res, aeadEval] at h; simp only [↓reduceIte] at h; exact Bool.noConfusion h⟩
        dsimp only [res, aeadEval, oNeedN]; simp only [↓reduceIte, aeadSealCombined_length]
    exact aeadCore_fin_wp isSeal hov hwv howsv howsA' hwGe hpt rfl rfl (by omega) hoEq rfl hresP
      hm1 (fun m' out' work' ho hw hm' => hQok m' out' work' ho (by rw [hwNeed']; exact hw) hm')
private theorem aeadCore_wp (isSeal : Bool) : ∀ args m Q A, aeadCoreSpec isSeal args m Q A →
    HWp(hareCryptoRes) [] Q Q A (aeadCoreExpr isSeal (if isSeal then aeadSealHSpec else
      aeadOpenHSpec) args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2.1) m := by
  rintro ⟨kn, out, aad, data, work, ⟨⟩⟩ m Q A ⟨kn0, out0, aadBs, dataBs, workBs, R, hkv, hov,
    hav, hdv, hwv, hwnw, hm, hQ⟩
  have hmaxB : 16 + aeadMaxPtLen + 88 < 2 ^ 64 := by dsimp only [aeadMaxPtLen]; decide
  unfold aeadCoreExpr
  refine hare_slice_ne_err errInvalidLen _ hkv nat_lt64_44 (fun h => by
    have hq := hQ m out0 workBs; rw [unwind_nil_len]
    have hne : (kn0.length != 44) = true := bne_iff_ne.mpr h
    simp only [errOr, hne, ↓reduceIte] at hq; exact hq)
    fun hkn44 => ?_
  have hQ' : ∀ m' out' work', errOr Q m
      (let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
       let workNeed := aeadWorkNeed isSeal dataBs.length
       out' = res.2 →
       work' = List.replicate workNeed 0 ++ workBs.drop workNeed → (EA(kn0, kn.dataAddr) ⋆
        EA(out', out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆ EA(dataBs, data.dataAddr) ⋆
        EA(work', work.dataAddr) ⋆ R) m' → Q (if res.1 then retOkVal else retErrVal errAuthFailed)
        m') (aeadBodyErr? isSeal out0.length dataBs.length workBs.length 0) := by
    intro m' out' work'
    have hq := hQ m' out' work'
    simp only [hkn44, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq; exact hq
  have b64AddC : ∀ {x : B64} {a c : Nat}, x.toNat = a → c < 2 ^ 64 → a + c < 2 ^ 64 →
      x + b64 c = b64 (a + c) := fun hx hc hac => BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, hx, bv64_ofNat_toNat hc, bv64_ofNat_toNat hac, Nat.mod_eq_of_lt hac])
  have b64SubC : ∀ {x : B64} {a c : Nat}, x.toNat = a → c ≤ a → a < 2 ^ 64 →
      x - b64 c = b64 (a - c) := fun hx hca ha => BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx, bv64_ofNat_toNat (by omega)]; exact hca),
      hx, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega)])
  cases isSeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine hare_slice_lt_err errInvalidLen _ hdv nat_lt64_16 (fun h => by
      have hq := hQ' m out0 workBs; rw [unwind_nil_len]
      simp only [errOr, aeadBodyErr?, Bool.not_false, Bool.true_and, h, decide_true,
        ↓reduceIte] at hq; exact hq) fun h16 => ?_
    refine hare_slice_gt_err errMsgTooLong _ hdv (by omega) (fun h => by
      have hq := hQ' m out0 workBs; rw [unwind_nil_len]
      simp only [errOr, aeadBodyErr?, Bool.not_false, Bool.true_and,
        show ¬ dataBs.length < 16 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, h] at hq
      exact hq) fun hMax => ?_
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [b64SubC hdv.1.symm h16 (by omega), b64AddC (bv64_ofNat_toNat (by omega))
      nat_lt64_88 (by omega)]
    exact aeadCore_tail_wp false hov hav hdv hwv hwnw hkn44 hmaxB hm hQ'
      (dataBs.length - 16) rfl (fun _ => h16) (by omega)
  · simp only [↓reduceIte]
    refine hare_slice_gt_err errMsgTooLong _ hdv (by omega) (fun h => by
      have hq := hQ' m out0 workBs; rw [unwind_nil_len]
      simp only [errOr, aeadBodyErr?, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, h] at hq; exact hq) fun hMax => ?_
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [b64AddC hdv.1.symm nat_lt64_16 (by omega),
      b64AddC hdv.1.symm (nat_lt64_of (by omega)) (by omega)]
    exact aeadCore_tail_wp true hov hav hdv hwv hwnw hkn44 hmaxB hm hQ'
      dataBs.length rfl (fun h => absurd rfl h) hMax
/-! ### 2D. `aeadOrSeed`, 4 Verified `HareExtModule`s, `ModuleOk.linkExits`, `#assert_std3` -/
local notation "cryptoReqTy" =>
  slicesReqTy "crypto_req" ["out", "key", "nonce", "aad", "data", "work"]
public abbrev aeadCoreSig : List HareTy :=
  [.slice .u8, .slice .u8, .slice .u8, .slice .u8, .slice .u8]
private theorem rep0_drop_overwrite (a b : Nat) (xs : Bytes) :
    List.replicate a 0 ++ (List.replicate b 0 ++ xs.drop b).drop a =
      List.replicate (max a b) 0 ++ xs.drop (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, show b = a + (b - a) by omega, rep_add, List.append_assoc,
      List.drop_left' (by rw [List.length_replicate]), ← List.append_assoc, ← rep_add]
  · rw [Nat.max_eq_left (by omega), List.drop_append, List.length_replicate, List.drop_replicate,
      show b - a = 0 by omega, List.replicate_zero, List.nil_append, List.drop_drop,
      show b + (a - b) = a by omega]
private theorem hare_wp_defer {ret t ds cleanup body} {Q : HPost t} {PR : HPost ret} {A m}
    (h : HWp(ret) ((fun K m' => HWp [] (fun _ m'' => K m'') neverPost A cleanup m') :: ds)
      (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A cleanup m') PR A body m) :
    HWp(ret) ds Q PR A (.defer_ cleanup body) m := h
public abbrev cryptoSA (p : HVal (cryptoReqTy).ptr) (vs : HVal cryptoReqTy) : MPred :=
  sliceStructAt p.addr ["out", "key", "nonce", "aad", "data", "work"] vs
public abbrev aeadPre5R (Fbase : MPred) (vs : HVal cryptoReqTy)
    (outBs keyBs nonceBs aadBs dataBs : Bytes) (R : MPred) : MPred :=
  Fbase ⋆ EA(outBs, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆
  EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ R
public abbrev aeadFullSlotsR (Fbase : MPred) (vs : HVal cryptoReqTy)
    (outBs keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred) : MPred :=
  aeadPre5R Fbase vs outBs keyBs nonceBs aadBs dataBs
    (EA(workBs, vs.2.2.2.2.2.1.dataAddr) ⋆ R)
public abbrev aeadAfterPreQ (isSeed isSeal : Bool) (Fbase : MPred) (vs : HVal cryptoReqTy)
    (out0 keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred) (Q : HPost hareCryptoRes) : Prop :=
  ∀ m' out' work',
    let preWork := if isSeed then 236 else 44
    let effKey := if isSeed then sha256Digest keyBs else keyBs
    if isSeed && 2305843009213693951 < keyBs.length then
      out' = out0 → work' = List.replicate 44 0 ++ workBs.drop 44 →
      aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' →
      Q (retErrVal errMsgTooLong) m'
    else match aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 with
    | some e => out' = out0 → work' = List.replicate preWork 0 ++ workBs.drop preWork →
        aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' → Q (retErrVal e) m'
    | none =>
        let res := aeadEval isSeal effKey nonceBs aadBs dataBs
        let totWork := max preWork (44 + aeadWorkNeed isSeal dataBs.length)
        out' = res.2 → work' = List.replicate totWork 0 ++ workBs.drop totWork →
        aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' →
        Q (if res.1 then retOkVal else retErrVal errAuthFailed) m'
@[expose] public def aeadOrSeedSliceSpec (isSeed isSeal : Bool) :
    FnSpec [(cryptoReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (cryptoReqTy))
      (out0 keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 keyBs.length ∧
    SliceNoWrap vs.2.1 keyBs.length ∧ SliceValid vs.2.2.1 nonceBs.length ∧
    SliceValid vs.2.2.2.1 aadBs.length ∧ SliceValid vs.2.2.2.2.1 dataBs.length ∧
    SliceValid vs.2.2.2.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.2.2.2.1 workBs.length ∧
    aeadFullSlotsR (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs workBs R m ∧
    errOr Q m (aeadAfterPreQ isSeed isSeal (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs workBs
      R Q) (if nonceBs.length != 12 then some errInvalidLen else if !isSeed && keyBs.length != 32
      then some errInvalidLen else if workBs.length < (if isSeed then 236 else 44) then some
      errSmallBuf else none)
@[expose] public def aeadOrSeedTail {V L F} (shaCore? : Option (F shaCoreSig hareCryptoRes))
    (aeadCore : F aeadCoreSig hareCryptoRes) (out key nonce aad data work : V (.slice .u8)) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const (b64 (if shaCore?.isSome then
    236 else 44)))) (retErr errSmallBuf) <| .let_ (.const (t := .size) 0#64) fun c0 => .let_ (.const
    (t := .size) 12#64) fun c12 => .let_ (.const (t := .size) 32#64) fun c32 => .let_ (.const
    (t := .size) 44#64) fun c44 => .let_ (.subslice (.var work) (.var c0) (.var c44)) fun kn =>
    .let_ (.subslice (.var work) (.var c44) (.sliceLen (.var work))) fun subWork => .defer_
    (hareZeroExpr kn c44) <| (match shaCore? with
    | some shaCore => .let_ (.subslice (.var kn) (.var c0) (.var c32)) fun knKey => .let_
        (.tryProp cryptoResPart (.call shaCore (.cons (.var knKey) (.cons (.var key) (.cons (.var
        subWork) .nil))))) fun _ => .let_ (hareCopyExpr kn nonce c32 c0 c12) fun _ => .call
        aeadCore (.cons (.var kn) (.cons (.var out) (.cons (.var aad) (.cons (.var data) (.cons
        (.var subWork) .nil)))))
    | none => .let_ (hareCopyExpr kn key c0 c0 c32) fun _ => .let_ (hareCopyExpr kn nonce c32 c0
        c12) fun _ => .call aeadCore (.cons (.var kn) (.cons (.var out) (.cons (.var aad) (.cons
        (.var data) (.cons (.var subWork) .nil))))))
@[expose] public def mkAeadOrSeedBody {V L F} (shaCore? : Option (F shaCoreSig hareCryptoRes))
    (aeadCore : F aeadCoreSig hareCryptoRes) (req : V (cryptoReqTy).ptr) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "crypto_req" ["out", "key", "nonce", "aad", "data", "work"] req
    fun out key nonce aad data work =>
      .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var nonce)) (.const 12#64))
        (retErr errInvalidLen) <| match shaCore? with
        | some _ => aeadOrSeedTail shaCore? aeadCore out key nonce aad data work
        | none => .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var key)) (.const 32#64))
            (retErr errInvalidLen) (aeadOrSeedTail shaCore? aeadCore out key nonce aad data work)
private theorem aeadOrSeedTail_none_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {ac₁ : F₁ aeadCoreSig hareCryptoRes} {ac₂ : F₂ aeadCoreSig hareCryptoRes}
    {o₁ k₁ n₁ a₁ d₁ w₁ : V₁ (.slice .u8)} {o₂ k₂ n₂ a₂ d₂ w₂ : V₂ (.slice .u8)}
    (hac : ⟨(aeadCoreSig, hareCryptoRes), ac₁, ac₂⟩ ∈ Gf)
    (ho : ⟨.slice .u8, (o₁, o₂)⟩ ∈ Gv) (hk : ⟨.slice .u8, (k₁, k₂)⟩ ∈ Gv)
    (hn : ⟨.slice .u8, (n₁, n₂)⟩ ∈ Gv) (ha : ⟨.slice .u8, (a₁, a₂)⟩ ∈ Gv)
    (hd : ⟨.slice .u8, (d₁, d₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (aeadOrSeedTail none ac₁ o₁ k₁ n₁ a₁ d₁ w₁)
      (aeadOrSeedTail none ac₂ o₂ k₂ n₂ a₂ d₂ w₂) := by
  dsimp only [aeadOrSeedTail, Option.isSome]; hwf
private theorem aeadOrSeedTail_some_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {s₁ : F₁ shaCoreSig hareCryptoRes} {s₂ : F₂ shaCoreSig hareCryptoRes}
    {ac₁ : F₁ aeadCoreSig hareCryptoRes} {ac₂ : F₂ aeadCoreSig hareCryptoRes}
    {o₁ k₁ n₁ a₁ d₁ w₁ : V₁ (.slice .u8)} {o₂ k₂ n₂ a₂ d₂ w₂ : V₂ (.slice .u8)}
    (hs : ⟨(shaCoreSig, hareCryptoRes), s₁, s₂⟩ ∈ Gf)
    (hac : ⟨(aeadCoreSig, hareCryptoRes), ac₁, ac₂⟩ ∈ Gf)
    (ho : ⟨.slice .u8, (o₁, o₂)⟩ ∈ Gv) (hk : ⟨.slice .u8, (k₁, k₂)⟩ ∈ Gv)
    (hn : ⟨.slice .u8, (n₁, n₂)⟩ ∈ Gv) (ha : ⟨.slice .u8, (a₁, a₂)⟩ ∈ Gv)
    (hd : ⟨.slice .u8, (d₁, d₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (aeadOrSeedTail (some s₁) ac₁ o₁ k₁ n₁ a₁ d₁ w₁)
      (aeadOrSeedTail (some s₂) ac₂ o₂ k₂ n₂ a₂ d₂ w₂) := by
  dsimp only [aeadOrSeedTail, Option.isSome]; hwf
private theorem mkAeadOrSeedBody_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (sc?₁ : Option (F₁ shaCoreSig hareCryptoRes))
    (sc?₂ : Option (F₂ shaCoreSig hareCryptoRes)) {ac₁ : F₁ aeadCoreSig hareCryptoRes}
    {ac₂ : F₂ aeadCoreSig hareCryptoRes} {p₁ : V₁ (cryptoReqTy).ptr} {p₂ : V₂ (cryptoReqTy).ptr}
    (hsc : (sc?₁ = none ∧ sc?₂ = none) ∨
      ∃ s₁ s₂, sc?₁ = some s₁ ∧ sc?₂ = some s₂ ∧ ⟨(shaCoreSig, hareCryptoRes), s₁, s₂⟩ ∈ Gf)
    (hac : ⟨(aeadCoreSig, hareCryptoRes), ac₁, ac₂⟩ ∈ Gf)
    (hp : ⟨(cryptoReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkAeadOrSeedBody sc?₁ ac₁ p₁) (mkAeadOrSeedBody sc?₂ ac₂ p₂) := by
  dsimp only [mkAeadOrSeedBody]
  refine withReqSlices_wf _ _ _ _ hp _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  rcases hsc with ⟨rfl, rfl⟩ | ⟨s₁, s₂, rfl, rfl, hmem⟩
  · refine .if_ (.binop _ (.sliceLen (.var (by hvmem))) (.const _)) (retErr_wf _) (.if_ (.binop _
      (.sliceLen (.var (by hvmem))) (.const _)) (retErr_wf _) ?_)
    exact aeadOrSeedTail_none_wf hac (by hvmem) (by hvmem) (by hvmem) (by hvmem) (by hvmem)
      (by hvmem)
  · refine .if_ (.binop _ (.sliceLen (.var (by hvmem))) (.const _)) (retErr_wf _) ?_
    exact aeadOrSeedTail_some_wf hmem hac (by hvmem) (by hvmem) (by hvmem) (by hvmem) (by hvmem)
      (by hvmem)
private theorem aead_wrep_seed (n : Nat) (xs : Bytes) :
    List.replicate 44 0 ++ (List.replicate n 0 ++ (List.replicate 192 0 ++ xs.drop 236).drop n) =
      List.replicate (max 236 (44 + n)) 0 ++ xs.drop (max 236 (44 + n)) := by
  rw [show (236 : Nat) = 44 + 192 from rfl, ← List.drop_drop (l := xs)]
  rw [rep0_drop_overwrite n 192 (xs.drop 44), ← List.append_assoc, ← rep_add, List.drop_drop,
    show 44 + max n 192 = max (44 + 192) (44 + n) by omega]
private theorem hare_wipeKn_at {kn subWork sWrk : HVal (.slice .u8)} {kn44 sw' workBs : Bytes}
    {Rmid : MPred} {rv : HVal hareCryptoRes} {Q : HPost hareCryptoRes} {A : AbortPost} {m : Mem 64}
    (hwv : SliceValid sWrk workBs.length) (hknv : SliceValid kn 44) (hknL : kn44.length = 44)
    (hswL : sw'.length = workBs.length - 44) (hknA : kn.dataAddr = sWrk.dataAddr)
    (hswA : 44 < workBs.length → subWork.dataAddr = sWrk.dataAddr + 44#64)
    (hm : (EA(kn44, kn.dataAddr) ⋆ (EA(sw', subWork.dataAddr) ⋆ Rmid)) m)
    (hQ : ∀ m', (EA(List.replicate 44 0 ++ sw', sWrk.dataAddr) ⋆ Rmid) m' → Q rv m') :
    HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr kn 44#64) m := by
  refine hareZeroExact_wp 44 (bs := kn44) (R := EA(sw', subWork.dataAddr) ⋆ Rmid)
    (sliceValid_congr hknv hknL.symm) hknL nat_lt64_44 hm fun m' hm' => ?_
  refine hQ m' ?_
  by_cases hgt : 44 < workBs.length
  · rw [hknA, hswA hgt] at hm'
    rw [eq_append_At sWrk.dataAddr (List.replicate 44 0) sw' (by
      rw [List.length_replicate]; have := hwv.2.2.1; omega), List.length_replicate,
      show b64 44 = 44#64 from rfl]
    exact sep_ac hm'
  · have hsw0 : sw' = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hsw0, eq_nil_At, emp_sep] at hm'
    rw [hsw0, List.append_nil, ← hknA]; exact hm'
private theorem mkAeadAfterKey_wp (isSeed isSeal : Bool) (vs : HVal cryptoReqTy)
    (kn subWork : HVal (.slice .u8)) (out0 keyBs nonceBs aadBs dataBs workBs : Bytes)
    (Fbase R : MPred) (mK : Mem 64) (knMid subW0 : Bytes) (Q : HPost hareCryptoRes)
    (A : AbortPost) (hov : SliceValid vs.1 out0.length) (_hkv : SliceValid vs.2.1 keyBs.length)
    (hnv : SliceValid vs.2.2.1 nonceBs.length) (hav : SliceValid vs.2.2.2.1 aadBs.length)
    (hdv : SliceValid vs.2.2.2.2.1 dataBs.length) (hwv : SliceValid vs.2.2.2.2.2.1 workBs.length)
    (hknv : SliceValid kn 44) (hswv : SliceValid subWork (workBs.length - 44))
    (hswnw : SliceNoWrap subWork (workBs.length - 44))
    (hknA' : kn.dataAddr = vs.2.2.2.2.2.1.dataAddr)
    (hswA : 44 < workBs.length → subWork.dataAddr = vs.2.2.2.2.2.1.dataAddr + 44#64)
    (hnon : nonceBs.length = 12) (hwGe : (if isSeed then 236 else 44) ≤ workBs.length)
    (hkeyCond : !isSeed = true → keyBs.length = 32)
    (hknMidL : knMid.length = 44) (hkBound : isSeed = true → keyBs.length ≤ 2305843009213693951)
    (htake32 : knMid.take 32 = (if isSeed then sha256Digest keyBs else keyBs))
    (hsubW0 : subW0 = (if isSeed then List.replicate 192 0 ++ workBs.drop 236 else workBs.drop 44))
    (hmK : aeadPre5R Fbase vs out0 keyBs nonceBs aadBs dataBs (EA(knMid, kn.dataAddr) ⋆
      EA(subW0, subWork.dataAddr) ⋆ R) mK)
    (hQok : aeadAfterPreQ isSeed isSeal Fbase vs out0 keyBs nonceBs aadBs dataBs workBs R Q) :
    HWp(hareCryptoRes) [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A (hareZeroExpr kn 44#64)
        m'] (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A (hareZeroExpr kn 44#64) m') Q A
      (.let_ (hareCopyExpr kn vs.2.2.1 32#64 0#64 12#64) fun _ => .call (aeadCoreSpec isSeal)
        (.cons (.var kn) (.cons (.var vs.1) (.cons (.var vs.2.2.2.1) (.cons (.var vs.2.2.2.2.1)
          (.cons (.var subWork) .nil)))))) mK := by
  dsimp only [aeadPre5R] at hmK
  have hsw0L : subW0.length = workBs.length - 44 := by
    rw [hsubW0]; cases isSeed
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop]
    · simp only [↓reduceIte] at hwGe; simp only [↓reduceIte, List.length_append,
        List.length_replicate, List.length_drop]; omega
  rw [hare_wp_let]; refine hareCopy0_wp 32 12 (dstBs := knMid) (srcBs := nonceBs)
    (R := Fbase ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆
      EA(subW0, subWork.dataAddr) ⋆ R) (sliceValid_congr hknv hknMidL.symm) hnv
    (by omega) (by omega) (by sep_ac hmK) fun m1 hm1 => ?_
  rw [List.take_of_length_le (l := nonceBs) (by omega), List.drop_of_length_le (l := knMid) (by
    omega), List.append_nil, htake32] at hm1
  let effKey := if isSeed then sha256Digest keyBs else keyBs; have heffL : effKey.length = 32 := by
    cases isSeed
    · exact hkeyCond rfl
    · exact sha256Digest_length keyBs
  let kn44 := effKey ++ nonceBs
  have hkn44L : kn44.length = 44 := by rw [List.length_append, heffL, hnon]
  have hkn44T : kn44.take 32 = effKey := by rw [List.take_append_of_le_length
    (Nat.le_of_eq heffL.symm), List.take_of_length_le (Nat.le_of_eq heffL)]
  have hkn44D : kn44.drop 32 = nonceBs := by rw [List.drop_append_of_le_length
    (Nat.le_of_eq heffL.symm), List.drop_of_length_le (Nat.le_of_eq heffL), List.nil_append]
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp, unwindIfNever]
  refine ⟨_, A, ⟨kn44, out0, aadBs, dataBs, subW0, Fbase ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
    EA(nonceBs, vs.2.2.1.dataAddr) ⋆ R, sliceValid_congr hknv hkn44L.symm, hov, hav, hdv,
    sliceValid_congr hswv hsw0L.symm, sliceNoWrap_congr hswnw (by omega), sep_ac hm1,
    fun m2 out' sw' => ?_⟩, fun rv m2 hrv => hrv, fun _ _ h => h⟩
  have hwipeKn : ∀ (m2 : Mem 64) (rv : HVal hareCryptoRes) (out' sw' : Bytes),
      sw'.length = workBs.length - 44 →
      (EA(kn44, kn.dataAddr) ⋆ EA(out', vs.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
        EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA(sw', subWork.dataAddr) ⋆ Fbase ⋆
        EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ R) m2 →
      (∀ m3, aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs
          (List.replicate 44 0 ++ sw') R m3 → Q rv m3) →
      HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr kn 44#64) m2 := by
    intro m2 rv out' sw' hsw'L hm2 hQ3
    exact hare_wipeKn_at (Rmid := Fbase ⋆ EA(out', vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
      EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ R) hwv hknv hkn44L hsw'L hknA' hswA (by sep_ac hm2)
      fun m3 hm3 => hQ3 m3 (by dsimp only [aeadFullSlotsR, aeadPre5R]; exact sep_ac hm3)
  have hSeedF : (isSeed && decide (2305843009213693951 < keyBs.length)) = false := by
    cases isSeed; rfl; simp only [Bool.true_and, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (hkBound rfl)
  have hPreW : List.replicate 44 0 ++ subW0 = List.replicate (if isSeed then 236 else 44) 0 ++
      workBs.drop (if isSeed then 236 else 44) := by
    rw [hsubW0]; cases isSeed; rfl; simp only [↓reduceIte]; rw [← List.append_assoc, ← rep_add]
  have hknNeF : (kn44.length != 44) = false := by rw [hkn44L]; rfl
  have hShift44 : aeadBodyErr? isSeal out0.length dataBs.length (workBs.length - 44) 0 =
      aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 := by
    simp only [aeadBodyErr?, aeadWorkNeed, Nat.zero_add]; congr 4; exact propext (by omega)
  dsimp only; simp only [hknNeF, Bool.false_eq_true, ↓reduceIte, hsw0L, hShift44]
  rcases herr : aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 with _ | e
  · intro h1 h2 hm2
    have hWorkGe := aeadBodyErr_none_work herr
    have hsw'L : sw'.length = workBs.length - 44 := by
      rw [h2, List.length_append, List.length_replicate, List.length_drop]; omega
    refine hwipeKn m2 _ out' sw' hsw'L (by sep_ac hm2) fun m3 hm3 => ?_
    have hWrep : List.replicate 44 0 ++ sw' = List.replicate (max (if isSeed then 236 else 44)
        (44 + aeadWorkNeed isSeal dataBs.length)) 0 ++ workBs.drop
        (max (if isSeed then 236 else 44) (44 + aeadWorkNeed isSeal dataBs.length)) := by
      rw [h2, hsubW0]; cases isSeed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← List.append_assoc, ← rep_add, List.drop_drop, Nat.max_eq_right (Nat.le_add_right _ _)]
      · simp only [↓reduceIte]; exact aead_wrep_seed (aeadWorkNeed isSeal dataBs.length) workBs
    have hQ3 := hQok m3 out' (List.replicate 44 0 ++ sw')
    simp only [hSeedF, Bool.false_eq_true, ↓reduceIte, herr] at hQ3
    rw [hkn44T, hkn44D] at h1 ⊢; exact hQ3 h1 hWrep hm3
  · refine hwipeKn m1 (retErrVal e) out0 subW0 hsw0L (by sep_ac hm1) fun m3 hm3 => ?_
    have hQ3 := hQok m3 out0 (List.replicate 44 0 ++ subW0)
    simp only [hSeedF, Bool.false_eq_true, ↓reduceIte, herr] at hQ3; exact hQ3 trivial hPreW hm3
private theorem mkAeadOrSeed_seed_wp (isSeal : Bool) (p : HVal (cryptoReqTy).ptr)
    (vs : HVal cryptoReqTy) (kn subWork : HVal (.slice .u8))
    (out0 keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred) (m : Mem 64)
    (Q : HPost hareCryptoRes) (A : AbortPost) (hov : SliceValid vs.1 out0.length)
    (hkv : SliceValid vs.2.1 keyBs.length) (hknw : SliceNoWrap vs.2.1 keyBs.length)
    (hnv : SliceValid vs.2.2.1 nonceBs.length) (hav : SliceValid vs.2.2.2.1 aadBs.length)
    (hdv : SliceValid vs.2.2.2.2.1 dataBs.length) (hwv : SliceValid vs.2.2.2.2.2.1 workBs.length)
    (hknv : SliceValid kn 44) (hknnw : SliceNoWrap kn 44)
    (hswv : SliceValid subWork (workBs.length - 44))
    (hswnw : SliceNoWrap subWork (workBs.length - 44))
    (hknA' : kn.dataAddr = vs.2.2.2.2.2.1.dataAddr)
    (hswA : 44 < workBs.length → subWork.dataAddr = vs.2.2.2.2.2.1.dataAddr + 44#64)
    (hnon : nonceBs.length = 12) (hwGe : 236 ≤ workBs.length)
    (hmkn : aeadPre5R (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs
      (EA(workBs.take 44, kn.dataAddr) ⋆ EA(workBs.drop 44, subWork.dataAddr) ⋆ R) m)
    (hQok : aeadAfterPreQ true isSeal (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs workBs R
      Q) :
    HWp(hareCryptoRes) [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A (hareZeroExpr kn 44#64)
        m'] (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A (hareZeroExpr kn 44#64) m') Q A
      (.let_ (.subslice (.var kn) (.const 0#64) (.const 32#64)) fun knKey => .let_
        (.tryProp cryptoResPart (.call sha256CoreSpec (.cons (.var knKey) (.cons (.var vs.2.1)
          (.cons (.var subWork) .nil))))) fun _ => .let_ (hareCopyExpr kn vs.2.2.1 32#64 0#64
          12#64) fun _ => .call (aeadCoreSpec isSeal) (.cons (.var kn) (.cons (.var vs.1)
            (.cons (.var vs.2.2.2.1) (.cons (.var vs.2.2.2.2.1) (.cons (.var subWork) .nil))))))
        m := by
  let preR : MPred → MPred := aeadPre5R (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs
  have hw44 : 44 ≤ workBs.length := by omega
  have hw44L : (workBs.take 44).length = 44 := List.length_take_of_le hw44
  rw [hare_wp_let]
  refine subslice_prefix_wp (preR (EA(workBs.drop 44, subWork.dataAddr) ⋆ R)) 32 rfl2 rfl2
    (bs := workBs.take 44) (sliceValid_congr hknv hw44L.symm)
    (sliceNoWrap_congr hknnw (by rw [hw44L]; exact Nat.le_refl _))
    (by rw [hw44L]; exact nat_le_32_44) nat_pos32
    (by dsimp only [preR, aeadPre5R] at hmkn ⊢; sep_ac hmkn)
    fun knKey hkkv _ hkkA' hmkn' => ?_
  dsimp only [preR, aeadPre5R] at hmkn'; rw [hare_wp_let, wp_tryProp cryptoResPart]
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp, unwindIfNever]
  let Psha : HVal hareCryptoRes → Mem 64 → Prop := fun rv m1 =>
    if 2305843009213693951 < keyBs.length then
      rv = retErrVal errMsgTooLong ∧ preR (EA((workBs.take 44).take 32, knKey.dataAddr) ⋆
        EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆ EA(workBs.drop 44,
          subWork.dataAddr) ⋆ R) m1
    else
      rv = retOkVal ∧ preR (EA(sha256Digest keyBs, knKey.dataAddr) ⋆
        EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆
        EA(List.replicate 192 0 ++ workBs.drop 236, subWork.dataAddr) ⋆ R) m1
  have hswL : (workBs.drop 44).length = workBs.length - 44 := List.length_drop
  have hkk32L : ((workBs.take 44).take 32).length = 32 :=
    List.length_take_of_le (by rw [hw44L]; exact nat_le_32_44)
  refine ⟨Psha, A, ⟨(workBs.take 44).take 32, keyBs, workBs.drop 44, cryptoSA p vs ⋆ EA(out0,
    vs.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
    EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆ R,
      sliceValid_congr hkkv hkk32L.symm, hkv, hknw, sliceValid_congr hswv hswL.symm,
    sliceNoWrap_congr hswnw (by rw [hswL]; exact Nat.le_refl _), sep_ac hmkn', fun m1 out' sw' =>
    ?_⟩, fun rv m1 hrv => ?_, fun _ _ h => h⟩
  · have hsw192 : ¬ (workBs.drop 44).length < 192 := by rw [hswL]; omega
    have hkk32 : ¬ ((workBs.take 44).take 32).length < 32 := by rw [hkk32L]; omega
    by_cases hkBig : 2305843009213693951 < keyBs.length
    · simp only [errOr, hsw192, hkk32, hkBig, ↓reduceIte, Psha]
      exact ⟨trivial, by dsimp only [preR, aeadPre5R]; exact sep_ac hmkn'⟩
    · simp only [errOr, hsw192, hkk32, hkBig, ↓reduceIte, Psha]
      rintro rfl rfl hm1
      rw [List.drop_of_length_le (by omega), List.append_nil, List.drop_drop,
        show 44 + 192 = 236 from rfl] at hm1
      exact ⟨trivial, by dsimp only [preR, aeadPre5R]; exact sep_ac hm1⟩
  · dsimp only [Psha] at hrv; by_cases hkBig : 2305843009213693951 < keyBs.length
    · simp only [hkBig, ↓reduceIte] at hrv; rcases hrv with ⟨rfl, hm1⟩
      dsimp only [cryptoResPart, ErrPartition.split, ErrInject.apply, retErrVal, List.length]
      rw [unwind_one]
      refine hare_wipeKn_at (Rmid := preR R) hwv hknv hw44L
        hswL hknA' hswA ?_ fun m3 hm3 => ?_
      · have hknSp := eq_At_split2 (p := kn.dataAddr) (bs := workBs.take 44) 32
          (by rw [hw44L]; exact nat_le_32_44) (by rw [hw44L]; exact Nat.le_of_lt nat_lt64_44)
        dsimp only [preR, aeadPre5R] at hm1 ⊢
        rw [hknSp, show EA((workBs.take 44).take 32, kn.dataAddr) = EA((workBs.take 44).take 32,
          knKey.dataAddr) from hkkA' ▸ rfl]; exact sep_ac hm1
      · have hQ2 := hQok m3 out0 (List.replicate 44 0 ++ workBs.drop 44)
        simp only [hkBig, ↓reduceIte] at hQ2
        exact hQ2 trivial trivial (by dsimp only [preR, aeadPre5R, aeadFullSlotsR] at hm3 ⊢
                                      exact sep_ac hm3)
    · simp only [hkBig, ↓reduceIte] at hrv; rcases hrv with ⟨rfl, hm1⟩
      dsimp only [cryptoResPart, ErrPartition.split, ValTagged.unwrap]
      let knMid := sha256Digest keyBs ++ (workBs.take 44).drop 32; rw [hkkA'] at hm1
      have hknMidL : knMid.length = 44 := by
        dsimp only [knMid]
        rw [List.length_append, sha256Digest_length, List.length_drop, hw44L]
      have hm1' : preR (EA(knMid, kn.dataAddr) ⋆
          EA(List.replicate 192 0 ++ workBs.drop 236, subWork.dataAddr) ⋆ R) m1 := by
        rw [eq_append_At kn.dataAddr (sha256Digest keyBs) ((workBs.take 44).drop 32) (by
          rw [sha256Digest_length, List.length_drop, hw44L]; exact nat_le64_of (by omega)),
          sha256Digest_length, show b64 32 = 32#64 from rfl]
        dsimp only [preR, aeadPre5R] at hm1 ⊢; exact sep_ac hm1
      dsimp only [preR, aeadPre5R] at hm1'
      exact mkAeadAfterKey_wp true isSeal vs kn subWork out0 keyBs nonceBs aadBs dataBs
        workBs (cryptoSA p vs) R m1 knMid (List.replicate 192 0 ++ workBs.drop 236) Q A hov hkv
        hnv hav hdv hwv hknv hswv hswnw hknA' hswA hnon hwGe (fun h => absurd h Bool.false_ne_true)
        hknMidL (fun _ => Nat.not_lt.mp hkBig) (by
          dsimp only [knMid]
          rw [List.take_append_of_le_length (Nat.le_of_eq (sha256Digest_length keyBs).symm),
            List.take_of_length_le (Nat.le_of_eq (sha256Digest_length keyBs))]; rfl)
        rfl (by dsimp only [aeadPre5R]; exact sep_ac hm1') hQok
private theorem mkAeadOrSeed_wp (isSeed isSeal : Bool) : ∀ args m Q A,
    aeadOrSeedSliceSpec isSeed isSeal args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkAeadOrSeedBody (if isSeed then some sha256CoreSpec else none)
      (aeadCoreSpec isSeal) args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, keyBs, nonceBs, aadBs, dataBs, workBs, R, hov, hkv, hknw, hnv,
    hav, hdv, hwv, hwnw, hm, hQ⟩
  dsimp only [aeadFullSlotsR, aeadPre5R, cryptoSA] at hm
  dsimp only [mkAeadOrSeedBody]; refine withReqSlices_wp hareCryptoRes hareCryptoRes "crypto_req"
    ["out", "key", "nonce", "aad", "data", "work"] (p := p) (vs := vs) (m := m) (R := EA(out0,
      vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆
      EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.2.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_ne_err errInvalidLen _ hnv nat_lt64_12 (fun h => by
    have hq := hQ; rw [unwind_nil_len]
    have hne : (nonceBs.length != 12) = true := bne_iff_ne.mpr h
    simp only [errOr, hne, ↓reduceIte] at hq; exact hq)
    fun hnon => ?_
  have doWork : (!isSeed = true → keyBs.length = 32) → HWp(hareCryptoRes) [] Q Q A
      (aeadOrSeedTail (if isSeed then some sha256CoreSpec else none) (aeadCoreSpec isSeal)
        vs.1 vs.2.1 vs.2.2.1 vs.2.2.2.1 vs.2.2.2.2.1 vs.2.2.2.2.2.1) m := by
    intro hkeyCond; dsimp only [aeadOrSeedTail]
    have hPreK : (!isSeed && (keyBs.length != 32)) = false := by
      cases isSeed; rw [hkeyCond rfl]; rfl; rfl
    have hisSome : (if isSeed then some sha256CoreSpec else none).isSome = isSeed := by
      cases isSeed <;> rfl
    simp only [hisSome]
    refine hare_slice_lt_err errSmallBuf _ hwv
      (by cases isSeed <;> first | exact nat_lt64_44 | exact nat_lt64_236) (fun h => by
        have hq := hQ; rw [unwind_nil_len]
        simp only [errOr, hnon, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hPreK, h] at hq
        exact hq) fun hwGe => ?_
    have hQok := hQ; simp only [errOr, hnon, bne_self_eq_false, hPreK, Bool.false_eq_true,
      show ¬ workBs.length < (if isSeed then 236 else 44) by omega, ↓reduceIte] at hQok
    have hw44 : 44 ≤ workBs.length := by cases isSeed <;> simp only [Bool.false_eq_true,
      ↓reduceIte] at hwGe <;> omega
    let preR : MPred → MPred := aeadPre5R (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [hare_wp_let]; refine subslice_prefix_wp (preR R) 44 rfl2 rfl2 hwv hwnw hw44 nat_pos44
      (by dsimp only [preR, aeadPre5R, cryptoSA]; sep_ac hm) fun kn hknv hknnw hknA' hmkn0 => ?_
    rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (by
      rw [bv64_ofNat_toNat nat_lt64_44, hwv.1.symm]; exact hw44)
      (by rw [hwv.1.symm]; exact Nat.le_refl _) fun subWork hswv hswnw hswA => ?_
    rw [show (44#64 : B64).toNat = 44 from rfl, hwv.1.symm] at hswv hswnw hswA
    have hmkn : preR (EA(workBs.take 44, kn.dataAddr) ⋆
        EA(workBs.drop 44, subWork.dataAddr) ⋆ R) m := by
      dsimp only [preR, aeadPre5R, cryptoSA] at hmkn0 ⊢
      by_cases hgt : 44 < workBs.length
      · rw [show b64 44 = (44#64 : B64) from rfl, ← hswA (by omega)] at hmkn0; exact sep_ac hmkn0
      · have hnil : workBs.drop 44 = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil, eq_nil_At] at hmkn0 ⊢; simp only [sep_emp] at hmkn0 ⊢; exact sep_ac hmkn0
    refine hare_wp_defer ?_; cases isSeed
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hare_wp_let]
      have hw44L : (workBs.take 44).length = 44 := List.length_take_of_le hw44
      refine hareCopy0_wp 0 32 (dstBs := workBs.take 44) (srcBs := keyBs) (R := cryptoSA p vs ⋆
        EA(out0, vs.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr)
        ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA(workBs.drop 44, subWork.dataAddr) ⋆ R)
        (sliceValid_congr hknv hw44L.symm) hkv (by rw [hw44L]; exact nat_le_32_44)
        (by rw [hkeyCond rfl]; exact Nat.le_refl _)
        (by dsimp only [preR, aeadPre5R] at hmkn; sep_ac hmkn) fun mK hmK => ?_
      rw [List.take_zero, List.nil_append, Nat.zero_add,
        List.take_of_length_le (Nat.le_of_eq (hkeyCond rfl))] at hmK
      have hknMidL : (keyBs ++ (workBs.take 44).drop 32).length = 44 := by
        rw [List.length_append, hkeyCond rfl, List.length_drop, hw44L]
      exact mkAeadAfterKey_wp false isSeal vs kn subWork out0 keyBs nonceBs aadBs dataBs workBs
        (cryptoSA p vs) R mK (keyBs ++ (workBs.take 44).drop 32) (workBs.drop 44) Q A hov hkv hnv
        hav hdv hwv hknv hswv hswnw hknA' (fun h => hswA (by omega)) hnon hwGe hkeyCond
        hknMidL (fun h => absurd h Bool.false_ne_true)
        (by rw [List.take_append_of_le_length (Nat.le_of_eq (hkeyCond rfl).symm),
          List.take_of_length_le (Nat.le_of_eq (hkeyCond rfl))]; rfl)
        rfl (by dsimp only [aeadPre5R]; exact sep_ac hmK) hQok
    · simp only [↓reduceIte]
      exact mkAeadOrSeed_seed_wp isSeal p vs kn subWork out0 keyBs nonceBs aadBs dataBs workBs R m Q
        A hov hkv hknw hnv hav hdv hwv hknv hknnw hswv hswnw hknA' (fun h => hswA (by omega)) hnon
        hwGe hmkn hQok
  cases isSeed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine hare_slice_ne_err errInvalidLen _ hkv nat_lt64_32 (fun h => by
      have hq := hQ; rw [unwind_nil_len]
      have hne : (keyBs.length != 32) = true := bne_iff_ne.mpr h
      simp only [errOr, hnon, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and, hne] at hq; exact hq)
      fun hk => doWork (fun _ => hk)
  · simp only [↓reduceIte]; exact doWork (fun h => absurd h Bool.false_ne_true)
local macro "gfmem" : tactic => `(tactic| ((try dsimp only [Tup.zip]); repeat
  (first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_)))
@[expose] public def sha256Exts : List ExtDecl := [sha256CompressDecl]
@[expose] public def chachaExts : List ExtDecl := [poly1305Decl, aeadSealDecl, aeadOpenDecl]
@[expose] public def edExts : List ExtDecl := [edDerivePubkeyDecl, edScalarReduceDecl]
@[expose] public def suiteExts : List ExtDecl :=
  [sha256CompressDecl, poly1305Decl, aeadSealDecl, aeadOpenDecl, edDerivePubkeyDecl,
    edScalarReduceDecl]
public abbrev hsig (t : HareTy) : Frontend.Hare.FnSig := ([t.ptr], hareCryptoRes)
@[expose] public def hareSha256Mod : HareExtModule sha256Exts [hsig sha256ReqTy] where
  build _ _ _ f :=
    .letFn (as := shaCoreSig) "hare_sha256_core" (fun (o, m, w, ()) => sha256CoreExpr f.1 o m w)
      fun sc => .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256" (fun (p, ()) => mkSha256Body true
        sc p) fun hs => .export_ (hs, ())
@[expose] public def hareChaChaMod :
    HareExtModule chachaExts [hsig polyReqTy, hsig cryptoReqTy, hsig cryptoReqTy] where
  build _ _ _ f :=
    .letFn (as := aeadCoreSig) "hare_aead_seal_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr true f.2.1 kn o a d w) fun acS =>
    .letFn (as := aeadCoreSig) "hare_aead_open_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr false f.2.2.1 kn o a d w) fun acO =>
    .letFn (as := [(polyReqTy).ptr]) "hare_poly1305" (fun (p, ()) => harePoly1305Body f.1 p)
      fun fp =>
    .letFn (as := [(cryptoReqTy).ptr]) "hare_aead_seal" (fun (p, ()) => mkAeadOrSeedBody none acS
      p) fun fs => .letFn (as := [(cryptoReqTy).ptr]) "hare_aead_open" (fun (p, ()) =>
      mkAeadOrSeedBody none acO p) fun fo => .export_ (fp, fs, fo, ())
@[expose] public def hareEd25519Mod :
    HareExtModule edExts [hsig edReqTy, hsig edReqTy] where
  build _ _ _ f :=
    .letFn (as := [(edReqTy).ptr]) "hare_ed25519_pubkey" (fun (p, ()) => mkEdBytesBody true f.1 p)
      fun pk => .letFn (as := [(edReqTy).ptr]) "hare_ed25519_scalar_reduce" (fun (p, ()) =>
      mkEdBytesBody false f.2.1 p) fun sr => .export_ (pk, sr, ())
@[expose] public def hareCryptoSuiteMod : HareExtModule suiteExts [hsig sha256ReqTy,
    hsig sha256ReqTy, hsig polyReqTy, hsig cryptoReqTy, hsig cryptoReqTy, hsig cryptoReqTy,
    hsig cryptoReqTy, hsig edReqTy, hsig edReqTy] where
  build _ _ _ f :=
    let (fCmp, fPoly, fSeal, fOpen, fPub, fRed, ()) := f
    .letFn (as := shaCoreSig) "hare_sha256_core" (fun (o, m, w, ()) => sha256CoreExpr fCmp o m w)
      fun sc =>
    .letFn (as := aeadCoreSig) "hare_aead_seal_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr true fSeal kn o a d w) fun acS =>
    .letFn (as := aeadCoreSig) "hare_aead_open_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr false fOpen kn o a d w) fun acO =>
    .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256" (fun (p, ()) => mkSha256Body true sc p)
      fun s1 => .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256_prefix" (fun (p, ()) =>
      mkSha256Body false sc p) fun s2 => .letFn (as := [(polyReqTy).ptr]) "hare_poly1305"
      (fun (p, ()) => harePoly1305Body fPoly p) fun fp => .letFn (as := [(cryptoReqTy).ptr])
      "hare_aead_seal" (fun (p, ()) => mkAeadOrSeedBody none acS p) fun aS => .letFn
      (as := [(cryptoReqTy).ptr]) "hare_aead_open" (fun (p, ()) => mkAeadOrSeedBody none acO p)
      fun aO => .letFn (as := [(cryptoReqTy).ptr]) "hare_seed_aead_seal" (fun (p, ()) =>
      mkAeadOrSeedBody (some sc) acS p) fun ss => .letFn (as := [(cryptoReqTy).ptr])
      "hare_seed_aead_open" (fun (p, ()) => mkAeadOrSeedBody (some sc) acO p) fun so =>
    .letFn (as := [(edReqTy).ptr]) "hare_ed25519_pubkey" (fun (p, ()) => mkEdBytesBody true fPub p)
      fun pk => .letFn (as := [(edReqTy).ptr]) "hare_ed25519_scalar_reduce" (fun (p, ()) =>
      mkEdBytesBody false fRed p) fun sr => .export_ (s1, s2, fp, aS, aO, ss, so, pk, sr, ())
local macro "wf1" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, ⟨⟩⟩; rcases xs₂ with ⟨_, ⟨⟩⟩; refine $t ?_ ?_ <;> gfmem) fun _ _ => ?_)
local macro "wf3" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, _, _, ⟨⟩⟩; rcases xs₂ with ⟨_, _, _, ⟨⟩⟩
  refine $t ?_ ?_ ?_ ?_ <;> gfmem) fun _ _ => ?_)
local macro "wf5" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, _, _, _, _, ⟨⟩⟩; rcases xs₂ with ⟨_, _, _, _, _, ⟨⟩⟩
  refine $t ?_ ?_ ?_ ?_ ?_ ?_ <;> gfmem) fun _ _ => ?_)
private theorem trC {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop} {a : α}
    {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)} (h : R a xs.1 ys.1)
    (hr : TRel R xs.2 ys.2) : TRel R xs ys := TRel.cons h hr
local macro "gfcons" : tactic =>
  `(tactic| (refine .export_ ?_; repeat (first | exact .nil | refine trC (by gfmem) ?_)))
private theorem hareSha256Mod_wf : hareSha256Mod.Wf := by
  intro _ _ _ _ _ _ _ _; wf3 sha256CoreExpr_wf; wf1 (mkSha256Body_wf true); gfcons
private theorem hareChaChaMod_wf : hareChaChaMod.Wf := by
  intro _ _ _ _ _ _ _ _
  wf5 (aeadCoreExpr_wf true); wf5 (aeadCoreExpr_wf false); wf1 harePoly1305Body_wf
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩)); gfcons
private theorem hareEd25519Mod_wf : hareEd25519Mod.Wf := by
  intro _ _ _ _ _ _ _ _; wf1 (mkEdBytesBody_wf true); wf1 (mkEdBytesBody_wf false); gfcons
private theorem hareCryptoSuiteMod_wf : hareCryptoSuiteMod.Wf := by
  rintro _ _ _ _ _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩
  wf3 sha256CoreExpr_wf; wf5 (aeadCoreExpr_wf true); wf5 (aeadCoreExpr_wf false)
  wf1 (mkSha256Body_wf true); wf1 (mkSha256Body_wf false); wf1 harePoly1305Body_wf
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf (some _) (some _) (Or.inr ⟨_, _, rfl, rfl, by gfmem⟩))
  wf1 (mkAeadOrSeedBody_wf (some _) (some _) (Or.inr ⟨_, _, rfl, rfl, by gfmem⟩))
  wf1 (mkEdBytesBody_wf true); wf1 (mkEdBytesBody_wf false); gfcons
@[expose] public def hareSha256Fs : List AnyHareSpec :=
  [⟨"hare_sha256_core", shaCoreSig, hareCryptoRes, sha256CoreSpec⟩,
   ⟨"hare_sha256", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec true⟩]
@[expose] public def hareChaChaFs : List AnyHareSpec :=
  [⟨"hare_aead_seal_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec true⟩,
   ⟨"hare_aead_open_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec false⟩,
   ⟨"hare_poly1305", [(polyReqTy).ptr], hareCryptoRes, poly1305SliceSpec⟩,
   ⟨"hare_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false true⟩,
   ⟨"hare_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false false⟩]
@[expose] public def hareEd25519Fs : List AnyHareSpec :=
  [⟨"hare_ed25519_pubkey", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec true⟩,
   ⟨"hare_ed25519_scalar_reduce", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec false⟩]
@[expose] public def hareCryptoSuiteFs : List AnyHareSpec :=
  [⟨"hare_sha256_core", shaCoreSig, hareCryptoRes, sha256CoreSpec⟩,
   ⟨"hare_aead_seal_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec true⟩,
   ⟨"hare_aead_open_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec false⟩,
   ⟨"hare_sha256", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec true⟩,
   ⟨"hare_sha256_prefix", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec false⟩,
   ⟨"hare_poly1305", [(polyReqTy).ptr], hareCryptoRes, poly1305SliceSpec⟩,
   ⟨"hare_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false true⟩,
   ⟨"hare_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false false⟩,
   ⟨"hare_seed_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec true true⟩,
   ⟨"hare_seed_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec true false⟩,
   ⟨"hare_ed25519_pubkey", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec true⟩,
   ⟨"hare_ed25519_scalar_reduce", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec false⟩]
private theorem hare_trel_id : ∀ {xs : List Frontend.Hare.FnSig}
    (fs : Tup (fun s : Frontend.Hare.FnSig => FnSpec s.1 s.2) xs),
    TRel (fun _ f g => ∀ args m P E, f args m P E → g args m P E) fs fs
  | [], () => .nil
  | _ :: _, (_, fs) => .cons (fun _ _ _ _ h => h) (hare_trel_id fs)
public abbrev hareLinkedSpec {exts outs} (M : HareExtModule exts outs) (fs : List AnyHareSpec)
    (specs : Tup (fun s : Frontend.Hare.FnSig => FnSpec s.1 s.2) outs) : Prop :=
  ModuleOk (Env.linkUnion cryptoCMod cryptoCEnv M.toT (hareExtEnv exts cryptoCEnv fs))
    (cryptoCMod.linkExits M.toT) ∧
  TRel (fun sig spec sym => FnOk (hareExtEnv exts cryptoCEnv fs) sig.1 sig.2 spec sym) specs
    M.exportSyms
public theorem hareSha256Mod_linked_ok :
    hareLinkedSpec hareSha256Mod hareSha256Fs (sha256SliceSpec true, ()) :=
  hareSha256Mod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareSha256Fs hareSha256Mod_wf
    (extSpecs := (sha256CompressHSpec, ())) ⟨sha256CompressHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨sha256CoreSpec, rfl, sha256Core_wp, sha256SliceSpec true, rfl, mkSha256_wp true,
      hare_trel_id _⟩ (by decide) (by decide)
public theorem hareChaChaMod_linked_ok :
    hareLinkedSpec hareChaChaMod hareChaChaFs
      (poly1305SliceSpec, aeadOrSeedSliceSpec false true, aeadOrSeedSliceSpec false false, ()) :=
  hareChaChaMod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareChaChaFs hareChaChaMod_wf
    (extSpecs := (poly1305HSpec, aeadSealHSpec, aeadOpenHSpec, ()))
    ⟨poly1305HSpec_ok, aeadSealHSpec_ok, aeadOpenHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨aeadCoreSpec true, rfl, aeadCore_wp true, aeadCoreSpec false, rfl, aeadCore_wp false,
      poly1305SliceSpec, rfl, harePoly1305_wp, aeadOrSeedSliceSpec false true, rfl,
      mkAeadOrSeed_wp false true, aeadOrSeedSliceSpec false false, rfl,
      mkAeadOrSeed_wp false false, hare_trel_id _⟩ (by decide) (by decide)
public theorem hareEd25519Mod_linked_ok :
    hareLinkedSpec hareEd25519Mod hareEd25519Fs
      (edBytesSliceSpec true, edBytesSliceSpec false, ()) :=
  hareEd25519Mod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareEd25519Fs hareEd25519Mod_wf
    (extSpecs := (edDerivePubkeyHSpec, edScalarReduceHSpec, ()))
    ⟨edDerivePubkeyHSpec_ok, edScalarReduceHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨edBytesSliceSpec true, rfl, mkEdBytes_wp true, edBytesSliceSpec false, rfl, mkEdBytes_wp false,
      hare_trel_id _⟩ (by decide) (by decide)
public theorem hareCryptoSuiteMod_linked_ok :
    hareLinkedSpec hareCryptoSuiteMod hareCryptoSuiteFs
      (sha256SliceSpec true, sha256SliceSpec false, poly1305SliceSpec,
        aeadOrSeedSliceSpec false true, aeadOrSeedSliceSpec false false,
        aeadOrSeedSliceSpec true true, aeadOrSeedSliceSpec true false,
        edBytesSliceSpec true, edBytesSliceSpec false, ()) :=
  hareCryptoSuiteMod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareCryptoSuiteFs
    hareCryptoSuiteMod_wf (extSpecs := (sha256CompressHSpec, poly1305HSpec, aeadSealHSpec,
      aeadOpenHSpec, edDerivePubkeyHSpec, edScalarReduceHSpec, ()))
    ⟨sha256CompressHSpec_ok, poly1305HSpec_ok, aeadSealHSpec_ok, aeadOpenHSpec_ok,
      edDerivePubkeyHSpec_ok, edScalarReduceHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨sha256CoreSpec, rfl, sha256Core_wp, aeadCoreSpec true, rfl, aeadCore_wp true,
      aeadCoreSpec false, rfl, aeadCore_wp false, sha256SliceSpec true, rfl, mkSha256_wp true,
      sha256SliceSpec false, rfl, mkSha256_wp false, poly1305SliceSpec, rfl, harePoly1305_wp,
      aeadOrSeedSliceSpec false true, rfl, mkAeadOrSeed_wp false true,
      aeadOrSeedSliceSpec false false, rfl, mkAeadOrSeed_wp false false,
      aeadOrSeedSliceSpec true true, rfl, mkAeadOrSeed_wp true true,
      aeadOrSeedSliceSpec true false, rfl, mkAeadOrSeed_wp true false,
      edBytesSliceSpec true, rfl, mkEdBytes_wp true, edBytesSliceSpec false, rfl,
      mkEdBytes_wp false, hare_trel_id _⟩ (by decide) (by decide)
@[expose] public def hareCryptoSuiteUnit : QbeUnit where
  mod := cryptoCMod.linkExits hareCryptoSuiteMod.toT
  env := Env.linkUnion cryptoCMod cryptoCEnv hareCryptoSuiteMod.toT
    (hareExtEnv suiteExts cryptoCEnv hareCryptoSuiteFs)
  modOk := hareCryptoSuiteMod_linked_ok.1

#assert_std3 hareSha256Mod_linked_ok
#assert_std3 hareChaChaMod_linked_ok
#assert_std3 hareEd25519Mod_linked_ok
#assert_std3 hareCryptoSuiteMod_linked_ok
#assert_std3 hareCryptoSuiteUnit
end LeanQbe.T.Examples.HareCrypto
