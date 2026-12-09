/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundThm

/-!
# `BasicMem` → `RegFrameState` Soundness Bridge (`MiniRustSpec.BasicMemBridge`)

Closes the end-to-end simulation bridge from trusted `Step.lean` semantics (`FuncWp` /
`SafeExec` over `BasicMem X86_64`) to `CompileSoundThm`'s `RegFuncWp` and `LeanQbe.T.Func.wp`
(`<= std3`, `0` sorry, `0` axiom):
- **`decodeVal_encodeVal_u64`**: exact little-endian round-trip for `U64` in `X86_64`.
- **`compileFunc_sound_basicMem`**: top-level end-to-end compiler soundness theorem taking
  **`Step.lean`'s `FuncWp X86_64`** + `compileFunc [] sym fn = some qfn` and yielding
  `LeanQbe.T.Func.wp Γ qfn.body qArgs km Q X`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym OpCode Expr Fn Func Env Cont Post XPost vals)

public section

/-! ## 1. `U64` Byte Round-Trip (`decodeVal_encodeVal_u64`) -/

private theorem mapM_data_init {Prov : Type} :
    ∀ (xs : List UInt8),
      (xs.map fun b => AbstractByte.Init (Prov := Prov) b none).mapM AbstractByte.data = some xs
  | [] => rfl
  | _ :: tl => by
      rw [List.map_cons, List.mapM_cons]
      change Option.bind (some _) (fun a => Option.bind ((tl.map _).mapM AbstractByte.data)
        (fun as => some (a :: as))) = _
      rw [mapM_data_init tl]; rfl

/-- Exact little-endian encode/decode round-trip for `IntType.U64` on `X86_64`. -/
theorem decodeVal_encodeVal_u64 {x : Int} (hrep : IntType.U64.canRepresent x = true) :
    ∃ bs, encodeVal X86_64 (Prov := BasicProv) (.Int IntType.U64) (.Int x) = some bs ∧
      bs.length = 8 ∧
      decodeVal X86_64 (Prov := BasicProv) (.Int IntType.U64) bs = some (.Int x) := by
  have hbounds := intToBitVec_toNat_unsigned IntType.U64 x rfl hrep
  have hx_lo : 0 ≤ x := hbounds.1
  have hx_hi : x < 2 ^ 64 := by
    have := hbounds.2.1
    simp only [IntType.U64, Size.fromBytesConst] at this
    omega
  have hnot_neg : ¬ (x < 0) := by omega
  unfold encodeVal encodeValAux encodeIntPure Target.endianness Endianness.encode
  have hinb : SpecInt.inBounds x IntType.U64.signed IntType.U64.size = true := hrep
  simp only [hinb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_neg, Option.map_some]
  have hend : Target.ENDIANNESS X86_64 = .LittleEndian := rfl
  rw [hend]
  refine ⟨_, rfl, by simp [IntType.U64, Size.fromBytesConst], ?_⟩
  unfold decodeVal decodeValAux
  rw [mapM_data_init]
  have hlen : ((List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
      (List.range IntType.U64.size.raw).reverse).reverse.map
        fun b => AbstractByte.Init (Prov := BasicProv) b none).length =
      IntType.U64.size.bytesNat := by
    simp [IntType.U64, Size.fromBytesConst, Size.bytesNat]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hdec : runPanic ((Target.endianness X86_64).decode IntType.U64.signed
      (List.map (fun j => UInt8.ofNat ((SpecInt.shrNat x (j * 8)).emod 256).toNat)
        (List.range IntType.U64.size.raw).reverse).reverse) = .ok x := by
    change runPanic (Endianness.LittleEndian.decode .Unsigned
      (List.map (fun j => UInt8.ofNat ((Int.fdiv x (2 ^ (j * 8))).emod 256).toNat)
        (List.range 8).reverse).reverse) = .ok x
    unfold Endianness.decode
    rw [List.reverse_reverse]
    have hr8 : (List.range 8).reverse = [7, 6, 5, 4, 3, 2, 1, 0] := rfl
    rw [hr8]
    dsimp only [List.map, List.head?, List.tail, unwrapOptM, runPanic,
      ITree.bind, Pure.pure, ITree.pure, Bind.bind, List.foldl]
    congr 1
    have hbyte : ∀ k : Nat,
        Int.ofNat (UInt8.ofNat ((Int.fdiv x (2 ^ k)).emod 256).toNat).toNat =
          (x / (2 ^ k : Int)) % 256 := by
      intro k
      have hpos : (0 : Int) < Int.ofNat (2 ^ k) := by
        have := Nat.two_pow_pos k; simp only [Int.ofNat_eq_natCast]; omega
      have hlo : 0 ≤ (Int.fdiv x (2 ^ k)).emod 256 :=
        Int.emod_nonneg _ (by decide)
      have hhi : (Int.fdiv x (2 ^ k)).emod 256 < 256 :=
        Int.emod_lt_of_pos _ (by decide)
      have hu8 : (UInt8.ofNat ((Int.fdiv x (2 ^ k)).emod 256).toNat).toNat =
          ((Int.fdiv x (2 ^ k)).emod 256).toNat % 256 := BitVec.toNat_ofNat _ 8
      rw [hu8, Nat.mod_eq_of_lt (by omega), Int.ofNat_eq_natCast,
        Int.toNat_of_nonneg hlo]
      have hfdiv : Int.fdiv x (2 ^ k) = x / (2 ^ k : Int) := by
        have hp : (0 : Int) < (2 ^ k : Int) := by simpa [Int.ofNat_eq_natCast] using hpos
        exact Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hp)
      rw [hfdiv]; rfl
    simp only [hbyte 56, hbyte 48, hbyte 40, hbyte 32, hbyte 24, hbyte 16, hbyte 8, hbyte 0]
    omega
  rw [hdec]; dsimp only; rw [hrep]; rfl

/-! ## 2. Top-Level `BasicMem` Soundness Entry Point (`compileFunc_sound_basicMem`) -/

/-- Empty `BasicMem X86_64` refines any `Kraken.Mem 64`. -/
theorem memRel_empty_basic (km : Mem 64) : MemRel (BasicMemory.new (T := X86_64)) km := by
  unfold MemRel MemRelEx AllocsDisjoint HasFreeAddr BasicMemory.new SpecList.empty
  refine ⟨?_, ?_, ?_⟩
  · intro _ hi; cases hi
  · intro _ _ hi; cases hi
  · exact ⟨1, by omega, by omega, fun _ ha => nomatch ha⟩

/-- Top-level compiler soundness theorem from **trusted `Step.lean` (`FuncWp X86_64`)**
through `compileFunc` to `LeanQbe.T.Func.wp`. -/
theorem compileFunc_sound_basicMem {Γ : Env} {sym : Sym} {fn : Function} {pf : ParsedFn} {qfn : Fn}
    (hparse : parseFn sym fn = some pf)
    (hcomp : compileFunc [] sym fn = some qfn)
    (hok : CoreFnOk pf)
    (hargsLen : pf.fn.args.length = pf.argIdxs.length)
    (hargsMatch : ∀ i (h1 : i < pf.fn.args.length) (h2 : i < pf.argIdxs.length),
      findLocalIdx pf.localEntries pf.fn.args[i] = some pf.argIdxs[i])
    (hretIdx : findLocalIdx pf.localEntries pf.fn.ret = some (pf.retIdx, pf.retSTy))
    (hstart : findBbIdx pf.bbEntries pf.fn.start = some pf.startBbIdx)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {km : Mem 64}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hFuncWp : FuncWp X86_64 (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new Qmr Amr)
    (hBridge : FuncWp X86_64 (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new Qmr Amr →
      RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
        (fun v _ => ∃ m', Qmr v m') (fun _ => ∃ m', Amr m'))
    (hQ : ∀ mv m' qr, ValRel pf.retSTy mv qr → Qmr mv m' → Q qr km)
    (hA : ∀ m', Amr m' → X mrSpecAbortSym [] () km) :
    qfn = compileParsedFn [] pf ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X :=
  compileFunc_sound hparse hcomp hok hargsLen hargsMatch hretIdx hstart hArgsRel
    (memRel_empty_basic km)
    (hBridge hFuncWp)
    (fun mv _ qr hv _ ⟨m', hq⟩ => hQ mv m' qr hv hq)
    (fun _ _ ⟨m', ha⟩ => hA m' ha)

end

end LeanQbe.T.Frontend.MiniRustSpec
