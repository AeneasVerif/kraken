module

public import LeanQbe.T.Examples.Crypto.Blake3.Program
public import LeanQbe.T.Module
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Functional Correctness & DOIT Constant-Time Proofs for `blake3_compress`

Strictly `<= std3` (`0` sorry, `0` unsafe, `0` warnings, `0` arch imports):
- Modular `wp` fragment proofs (`loadWordK_spec`, `storeWordK_spec`, `gK_spec`, `roundK_spec`,
  `finalizePairK_spec`, `finalizeK_spec`).
- `blake3Compress_correct`: full functional correctness of `blake3_compress` matching
  `Spec.compress` over arbitrary `CV`, `Block`, `Meta`, and separation-logic frame `R`.
- `blake3Compress_wf`, `blake3_moduleOk`, `blake3Fi_moduleOk`: modular 100%-PHOAS
  well-formedness and acyclic module soundness for both the 4-arg native module and the 6-arg
  `FastInterp` wrapper module.
- `blake3Compress_isDoitSafe`, `blake3Compress_isCT`, `blake3Compress_noninterference`, and
  `blake3Compress_functional_and_ct`: formal DOIT constant-time (`Func.IsCT`) and 2-run
  noninterference proofs showing zero branches, zero calls, zero secret-dependent memory
  addresses, and exclusively DOIT-safe opcodes.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Blake3

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.Blake3.Spec

/-! ## 1. Public Specifications -/

/-- Functional `Spec` for `blake3_compress(out, cv, block, meta) -> 0`. -/
@[expose] public def blake3CompressSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, cvP, blkP, mtP, ()) m Q _ =>
    ∃ (cv : CV) (blk : Block) (mt : Meta) (old : List Word) (R : Mem 64 → Prop),
      old.length = 16 ∧
      (array (t := i32) out old ⋆ array (t := i32) cvP cv.toList ⋆
        array (t := i32) blkP blk.toList ⋆ array (t := i32) mtP mt.toList ⋆ R) m ∧
      ∀ m',
        (array (t := i32) out (compress cv blk mt).toList ⋆ array (t := i32) cvP cv.toList ⋆
          array (t := i32) blkP blk.toList ⋆ array (t := i32) mtP mt.toList ⋆ R) m' →
        Q (0#64, ()) m'

/-- Functional `Spec` for the 6-arg `FastInterp` wrapper
`blake3_compress_fi(pBlk, lBlk, pCtx, lCtx, pOut, nOut) -> 1`. -/
@[expose] public def blake3CompressFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pBlk, _lBlk, pCtx, _lCtx, pOut, _nOut, ()) m Q _ =>
    ∃ (cv : CV) (blk : Block) (mt : Meta) (old : List Word) (R : Mem 64 → Prop),
      old.length = 16 ∧
      (array (t := i32) pOut old ⋆ array (t := i32) pCtx cv.toList ⋆
        array (t := i32) pBlk blk.toList ⋆ array (t := i32) (pCtx + 32#64) mt.toList ⋆ R) m ∧
      ∀ m',
        (array (t := i32) pOut (compress cv blk mt).toList ⋆ array (t := i32) pCtx cv.toList ⋆
          array (t := i32) pBlk blk.toList ⋆ array (t := i32) (pCtx + 32#64) mt.toList ⋆ R) m' →
        Q (1#64, ()) m'

@[expose] public def blake3Env : Env
  | "blake3_compress", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => blake3CompressSpec
  | _, _, _ => fun _ _ _ _ => False

@[expose] public def blake3FiEnv : Env
  | "blake3_compress", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => blake3CompressSpec
  | "blake3_compress_fi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => blake3CompressFiSpec
  | _, _, _ => fun _ _ _ _ => False

/-! ## 2. Modular Word Load/Store & Quarter-Round WP Lemmas -/

private theorem i32_bytes_le : i32.bytes ≤ 2 ^ 64 := by decide

private theorem block_toList_get (blk : Block) (i : Nat) (hi : i < 16) :
    blk.toList[i]'(by simp [Block.toList, hi]) = blk.get i := by
  match i with
  | 0  => rfl | 1  => rfl | 2  => rfl | 3  => rfl
  | 4  => rfl | 5  => rfl | 6  => rfl | 7  => rfl
  | 8  => rfl | 9  => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | _ + 16 => omega

private theorem loadWordK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} {idx : Nat}
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k xs[idx]) m) :
    wp Γ Q X (loadWordK base idx k) m := by
  have hld := loadVal_array (t := i32) (i := idx) i32_bytes_le hi hm
  cases idx with
  | zero =>
    dsimp only [loadWordK, wp, Arg.val]
    refine ⟨xs[0], ?_, hk⟩
    simpa [Ty.bytes, Ty.size] using hld
  | succ j =>
    dsimp only [loadWordK, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i64]
    refine ⟨xs[j + 1], ?_, hk⟩
    simpa [Ty.bytes, Ty.size, lift2] using hld

private theorem storeWordK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} {idx : Nat} (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeWordK base idx v k) m := by
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := idx) v i32_bytes_le hi hm
  cases idx with
  | zero =>
    dsimp only [storeWordK, wp, Arg.val]
    refine ⟨by simpa [Ty.bytes, Ty.size] using hok, hk _ ?_⟩
    simpa [Ty.bytes, Ty.size] using hm'
  | succ j =>
    dsimp only [storeWordK, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i64]
    refine ⟨by simpa [Ty.bytes, Ty.size, lift2] using hok, hk _ ?_⟩
    simpa [Ty.bytes, Ty.size, lift2] using hm'

private theorem gK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {blkP : BitVec 64} {blk : Block} {R : Mem 64 → Prop} {ix iy : Nat}
    (hix : ix < 16) (hiy : iy < 16)
    (hm : (array (t := i32) blkP blk.toList ⋆ R) m)
    (a b c d : Word)
    {k : Word → Word → Word → Word → Expr Val Cont rs}
    (hk : let r := g a b c d (blk.get ix) (blk.get iy)
          wp Γ Q X (k r.1 r.2.1 r.2.2.1 r.2.2.2) m) :
    wp Γ Q X (gK blkP ix iy a b c d k) m := by
  unfold gK
  refine loadWordK_spec (by simp [Block.toList, hix]) hm ?_
  rw [block_toList_get blk ix hix]
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i32, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2]
  refine loadWordK_spec (by simp [Block.toList, hiy]) hm ?_
  rw [block_toList_get blk iy hiy]
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i32, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2]
  simpa [g] using hk

private theorem roundK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {blkP : BitVec 64} {blk : Block} {R : Mem 64 → Prop}
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat}
    (h0 : p0 < 16) (h1 : p1 < 16) (h2 : p2 < 16) (h3 : p3 < 16)
    (h4 : p4 < 16) (h5 : p5 < 16) (h6 : p6 < 16) (h7 : p7 < 16)
    (h8 : p8 < 16) (h9 : p9 < 16) (h10 : p10 < 16) (h11 : p11 < 16)
    (h12 : p12 < 16) (h13 : p13 < 16) (h14 : p14 < 16) (h15 : p15 < 16)
    (hm : (array (t := i32) blkP blk.toList ⋆ R) m)
    (s : State)
    {k : Word → Word → Word → Word → Word → Word → Word → Word →
         Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs}
    (hk : let s' := round s (blockOfIdx blk p0 p1 p2 p3 p4 p5 p6 p7
                                            p8 p9 p10 p11 p12 p13 p14 p15)
          wp Γ Q X (k s'.v0 s'.v1 s'.v2 s'.v3 s'.v4 s'.v5 s'.v6 s'.v7
                      s'.v8 s'.v9 s'.v10 s'.v11 s'.v12 s'.v13 s'.v14 s'.v15) m) :
    wp Γ Q X (roundK blkP p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
      s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15 k) m := by
  unfold roundK
  refine gK_spec h0 h1 hm s.v0 s.v4 s.v8 s.v12 ?_
  dsimp only
  refine gK_spec h2 h3 hm s.v1 s.v5 s.v9 s.v13 ?_
  dsimp only
  refine gK_spec h4 h5 hm s.v2 s.v6 s.v10 s.v14 ?_
  dsimp only
  refine gK_spec h6 h7 hm s.v3 s.v7 s.v11 s.v15 ?_
  dsimp only
  refine gK_spec h8 h9 hm _ _ _ _ ?_
  dsimp only
  refine gK_spec h10 h11 hm _ _ _ _ ?_
  dsimp only
  refine gK_spec h12 h13 hm _ _ _ _ ?_
  dsimp only
  refine gK_spec h14 h15 hm _ _ _ _ ?_
  simpa [round, blockOfIdx] using hk

private theorem finalizePairK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out cvP : BitVec 64} {outWords : List Word} {cv : CV} {R : Mem 64 → Prop}
    {idx : Nat} (hi : idx < 8) (hlen : outWords.length = 16)
    (hm : (array (t := i32) out outWords ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m)
    (lo hiW : Word) {k : Expr Val Cont rs}
    (hk : ∀ m',
      (array (t := i32) out
          ((outWords.set idx (lo ^^^ hiW)).set (idx + 8)
            (hiW ^^^ cv.toList[idx]'(by simp [CV.toList, hi]))) ⋆
        (array (t := i32) cvP cv.toList ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (finalizePairK out cvP idx lo hiW k) m := by
  unfold finalizePairK
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i32, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2]
  refine storeWordK_spec (lo ^^^ hiW) (by omega) hm fun m1 hm1 => ?_
  have hm1Cv : (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) out (outWords.set idx (lo ^^^ hiW)) ⋆ R)) m1 := by fperm hm1
  refine loadWordK_spec (by simp [CV.toList, hi]) hm1Cv ?_
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, i32, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2]
  refine storeWordK_spec (hiW ^^^ cv.toList[idx]'(by simp [CV.toList, hi]))
    (by rw [List.length_set, hlen]; omega) hm1 fun m2 hm2 => ?_
  exact hk m2 hm2

private theorem finalizeK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out cvP : BitVec 64} {old : List Word} {cv : CV} {R : Mem 64 → Prop}
    (hold : old.length = 16)
    (hm : (array (t := i32) out old ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m)
    (s : State) {k : Expr Val Cont rs}
    (hk : ∀ m',
      (array (t := i32) out (finalize cv s).toList ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (finalizeK out cvP
      s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
      s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15 k) m := by
  rcases old with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14, _ | ⟨w15,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hold
  unfold finalizeK
  refine finalizePairK_spec (idx := 0) (by decide) rfl hm s.v0 s.v8 fun m0 hm0 => ?_
  refine finalizePairK_spec (idx := 1) (by decide) rfl hm0 s.v1 s.v9 fun m1 hm1 => ?_
  refine finalizePairK_spec (idx := 2) (by decide) rfl hm1 s.v2 s.v10 fun m2 hm2 => ?_
  refine finalizePairK_spec (idx := 3) (by decide) rfl hm2 s.v3 s.v11 fun m3 hm3 => ?_
  refine finalizePairK_spec (idx := 4) (by decide) rfl hm3 s.v4 s.v12 fun m4 hm4 => ?_
  refine finalizePairK_spec (idx := 5) (by decide) rfl hm4 s.v5 s.v13 fun m5 hm5 => ?_
  refine finalizePairK_spec (idx := 6) (by decide) rfl hm5 s.v6 s.v14 fun m6 hm6 => ?_
  refine finalizePairK_spec (idx := 7) (by decide) rfl hm6 s.v7 s.v15 fun m7 hm7 => ?_
  exact hk m7 (by simpa [finalize, State.toList, CV.toList, List.set] using hm7)

/-! ## 3. Top-Level Functional Correctness Proofs -/

/-- Full functional correctness of `blake3_compress` matching `Spec.compress` (`<= std3`). -/
public theorem blake3Compress_correct (Γ : Env) :
    ∀ args m Q X, blake3CompressSpec args m Q X → Func.spec Γ blake3Compress args m Q X := by
  rintro ⟨out, cvP, blkP, mtP, ⟨⟩⟩ m Q X ⟨cv, blk, mt, old, R, hold, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, blake3Compress]
  have hmCv : (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) blkP blk.toList ⋆
        array (t := i32) mtP mt.toList ⋆ R)) m := by fperm hm
  have hmMt : (array (t := i32) mtP mt.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) cvP cv.toList ⋆
        array (t := i32) blkP blk.toList ⋆ R)) m := by fperm hm
  have hmBlk : (array (t := i32) blkP blk.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) cvP cv.toList ⋆
        array (t := i32) mtP mt.toList ⋆ R)) m := by fperm hm
  have hmFin : (array (t := i32) out old ⋆ (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) blkP blk.toList ⋆ array (t := i32) mtP mt.toList ⋆ R))) m := by fperm hm
  refine loadWordK_spec (idx := 0) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 1) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 2) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 3) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 4) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 5) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 6) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 7) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_spec (idx := 0) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_spec (idx := 1) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_spec (idx := 2) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_spec (idx := 3) (by simp [Meta.toList]) hmMt ?_
  dsimp only [wp, op1, Op.wp, OpCode.wp, vals, Arg.val, CV.toList, Meta.toList,
    List.getElem_cons_zero, List.getElem_cons_succ]
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk (initState cv mt) ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine roundK_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ ?_
  dsimp only
  refine finalizeK_spec hold hmFin _ fun m' hm' => ?_
  dsimp only [wp, vals, Arg.val]
  rw [← compress_unrolled cv blk mt] at hm'
  exact hQ m' (by fperm hm')

/-- Functional correctness of the 6-arg `FastInterp` wrapper `blake3_compress_fi`. -/
public theorem blake3CompressFi_correct :
    ∀ args m Q X, blake3CompressFiSpec args m Q X →
      Func.spec blake3FiEnv blake3CompressFi args m Q X := by
  rintro ⟨pBlk, _lBlk, pCtx, _lCtx, pOut, _nOut, ⟨⟩⟩ m Q X ⟨cv, blk, mt, old, R, hold, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, blake3CompressFi, wp, op2, Op.wp, OpCode.wp, vals, Arg.val,
    i64, blake3FiEnv]
  dsimp only [lift2]
  refine ⟨fun _ m' =>
      (array (t := i32) pOut (compress cv blk mt).toList ⋆ array (t := i32) pCtx cv.toList ⋆
        array (t := i32) pBlk blk.toList ⋆ array (t := i32) (pCtx + 32#64) mt.toList ⋆ R) m',
    fun _ _ _ _ => False,
    ⟨cv, blk, mt, old, R, hold, hm, fun _ hm' => hm'⟩,
    fun _ m' hm' => hQ m' hm',
    fun _ _ _ _ hx => False.elim hx⟩

/-! ## 4. Modular 100%-PHOAS Well-Formedness & `ModuleOk` -/

private theorem loadWordK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {b₁ : V₁ i64} {b₂ : V₂ i64}
    (hb : ⟨i64, b₁, b₂⟩ ∈ G) (idx : Nat)
    {k₁ : V₁ i32 → Expr V₁ L₁ rs} {k₂ : V₂ i32 → Expr V₂ L₂ rs}
    (hk : ∀ x₁ x₂ (G' : Ctx V₁ V₂), (∀ p ∈ G, p ∈ G') → ⟨i32, x₁, x₂⟩ ∈ G' →
      Wf G' D (k₁ x₁) (k₂ x₂)) :
    Wf G D (loadWordK b₁ idx k₁) (loadWordK b₂ idx k₂) := by
  cases idx with
  | zero =>
    exact .load i32 (.var hb) fun x₁ x₂ =>
      hk x₁ x₂ _ (fun _ hp => List.mem_cons_of_mem _ hp) List.mem_cons_self
  | succ j =>
    refine .let_ (.mk _ (.cons (.var hb) (.cons (.imm _) .nil))) fun (p₁, ()) (p₂, ()) => ?_
    refine .load i32 (.var (by simp [Tup.zip])) fun x₁ x₂ => ?_
    exact hk x₁ x₂ _ (fun _ hp => List.mem_cons_of_mem _ (by simp [Tup.zip, hp])) List.mem_cons_self

private theorem storeWordK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {b₁ : V₁ i64} {b₂ : V₂ i64}
    (hb : ⟨i64, b₁, b₂⟩ ∈ G) (idx : Nat)
    {v₁ : V₁ i32} {v₂ : V₂ i32} (hv : ⟨i32, v₁, v₂⟩ ∈ G)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hk : ∀ (G' : Ctx V₁ V₂), (∀ p ∈ G, p ∈ G') → Wf G' D k₁ k₂) :
    Wf G D (storeWordK b₁ idx v₁ k₁) (storeWordK b₂ idx v₂ k₂) := by
  cases idx with
  | zero => exact .store (.var hv) (.var hb) (hk G fun _ hp => hp)
  | succ j =>
    refine .let_ (.mk _ (.cons (.var hb) (.cons (.imm _) .nil))) fun (p₁, ()) (p₂, ()) => ?_
    refine .store (.var (by simp [Tup.zip, hv])) (.var (by simp [Tup.zip])) ?_
    exact hk _ (fun _ hp => by simp [Tup.zip, hp])

private theorem gK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {blk₁ : V₁ i64} {blk₂ : V₂ i64} (hblk : ⟨i64, blk₁, blk₂⟩ ∈ G) (ix iy : Nat)
    {a₁ b₁ c₁ d₁ : V₁ i32} {a₂ b₂ c₂ d₂ : V₂ i32}
    (ha : ⟨i32, a₁, a₂⟩ ∈ G) (hb : ⟨i32, b₁, b₂⟩ ∈ G)
    (hc : ⟨i32, c₁, c₂⟩ ∈ G) (hd : ⟨i32, d₁, d₂⟩ ∈ G)
    {k₁ : V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → Expr V₁ L₁ rs}
    {k₂ : V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → Expr V₂ L₂ rs}
    (hk : ∀ a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' (G' : Ctx V₁ V₂),
      (∀ p ∈ G, p ∈ G') →
      ⟨i32, a₁', a₂'⟩ ∈ G' → ⟨i32, b₁', b₂'⟩ ∈ G' →
      ⟨i32, c₁', c₂'⟩ ∈ G' → ⟨i32, d₁', d₂'⟩ ∈ G' →
      Wf G' D (k₁ a₁' b₁' c₁' d₁') (k₂ a₂' b₂' c₂' d₂')) :
    Wf G D (gK blk₁ ix iy a₁ b₁ c₁ d₁ k₁) (gK blk₂ ix iy a₂ b₂ c₂ d₂ k₂) := by
  unfold gK
  refine loadWordK_wf hblk ix fun mx₁ mx₂ G1 hG1 hmx => ?_
  refine .let_ (.mk _ (.cons (.var (hG1 _ ha)) (.cons (.var (hG1 _ hb)) .nil)))
    fun (t0₁, ()) (t0₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip]))
    (.cons (.var (by simp [Tup.zip, hmx])) .nil))) fun (a1₁, ()) (a1₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hG1 _ hd]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (d0₁, ()) (d0₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun (d1₁, ()) (d1₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hG1 _ hc]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (c1₁, ()) (c1₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hG1 _ hb]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (b0₁, ()) (b0₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun (b1₁, ()) (b1₂, ()) => ?_
  refine loadWordK_wf (by simp [Tup.zip, hG1 _ hblk]) iy fun my₁ my₂ G2 hG2 hmy => ?_
  have ha1 : ⟨i32, a1₁, a1₂⟩ ∈ G2 := hG2 _ (by simp [Tup.zip])
  have hb1 : ⟨i32, b1₁, b1₂⟩ ∈ G2 := hG2 _ (by simp [Tup.zip])
  have hc1 : ⟨i32, c1₁, c1₂⟩ ∈ G2 := hG2 _ (by simp [Tup.zip])
  have hd1 : ⟨i32, d1₁, d1₂⟩ ∈ G2 := hG2 _ (by simp [Tup.zip])
  refine .let_ (.mk _ (.cons (.var ha1) (.cons (.var hb1) .nil))) fun (t1₁, ()) (t1₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip]))
    (.cons (.var (by simp [Tup.zip, hmy])) .nil))) fun (a2₁, ()) (a2₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hd1]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (d2₁, ()) (d2₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun (d3₁, ()) (d3₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hc1]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (c2₁, ()) (c2₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, hb1]))
    (.cons (.var (by simp [Tup.zip])) .nil))) fun (b2₁, ()) (b2₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.imm _) .nil)))
    fun (b3₁, ()) (b3₂, ()) => ?_
  exact hk a2₁ a2₂ b3₁ b3₂ c2₁ c2₂ d3₁ d3₂ _
    (fun p hp => by simp [Tup.zip, hG2 p (by simp [Tup.zip, hG1 p hp])])
    (by simp [Tup.zip]) (by simp [Tup.zip]) (by simp [Tup.zip]) (by simp [Tup.zip])

private theorem roundK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {blk₁ : V₁ i64} {blk₂ : V₂ i64} (hblk : ⟨i64, blk₁, blk₂⟩ ∈ G)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat)
    {v0₁ v1₁ v2₁ v3₁ v4₁ v5₁ v6₁ v7₁ v8₁ v9₁ v10₁ v11₁ v12₁ v13₁ v14₁ v15₁ : V₁ i32}
    {v0₂ v1₂ v2₂ v3₂ v4₂ v5₂ v6₂ v7₂ v8₂ v9₂ v10₂ v11₂ v12₂ v13₂ v14₂ v15₂ : V₂ i32}
    (hv0 : ⟨i32, v0₁, v0₂⟩ ∈ G) (hv1 : ⟨i32, v1₁, v1₂⟩ ∈ G)
    (hv2 : ⟨i32, v2₁, v2₂⟩ ∈ G) (hv3 : ⟨i32, v3₁, v3₂⟩ ∈ G)
    (hv4 : ⟨i32, v4₁, v4₂⟩ ∈ G) (hv5 : ⟨i32, v5₁, v5₂⟩ ∈ G)
    (hv6 : ⟨i32, v6₁, v6₂⟩ ∈ G) (hv7 : ⟨i32, v7₁, v7₂⟩ ∈ G)
    (hv8 : ⟨i32, v8₁, v8₂⟩ ∈ G) (hv9 : ⟨i32, v9₁, v9₂⟩ ∈ G)
    (hv10 : ⟨i32, v10₁, v10₂⟩ ∈ G) (hv11 : ⟨i32, v11₁, v11₂⟩ ∈ G)
    (hv12 : ⟨i32, v12₁, v12₂⟩ ∈ G) (hv13 : ⟨i32, v13₁, v13₂⟩ ∈ G)
    (hv14 : ⟨i32, v14₁, v14₂⟩ ∈ G) (hv15 : ⟨i32, v15₁, v15₂⟩ ∈ G)
    {k₁ : V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 →
          V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → V₁ i32 → Expr V₁ L₁ rs}
    {k₂ : V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 →
          V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → V₂ i32 → Expr V₂ L₂ rs}
    (hk : ∀ w0₁ w0₂ w1₁ w1₂ w2₁ w2₂ w3₁ w3₂ w4₁ w4₂ w5₁ w5₂ w6₁ w6₂ w7₁ w7₂
            w8₁ w8₂ w9₁ w9₂ w10₁ w10₂ w11₁ w11₂ w12₁ w12₂ w13₁ w13₂ w14₁ w14₂ w15₁ w15₂
            (G' : Ctx V₁ V₂), (∀ p ∈ G, p ∈ G') →
      ⟨i32, w0₁, w0₂⟩ ∈ G' → ⟨i32, w1₁, w1₂⟩ ∈ G' →
      ⟨i32, w2₁, w2₂⟩ ∈ G' → ⟨i32, w3₁, w3₂⟩ ∈ G' →
      ⟨i32, w4₁, w4₂⟩ ∈ G' → ⟨i32, w5₁, w5₂⟩ ∈ G' →
      ⟨i32, w6₁, w6₂⟩ ∈ G' → ⟨i32, w7₁, w7₂⟩ ∈ G' →
      ⟨i32, w8₁, w8₂⟩ ∈ G' → ⟨i32, w9₁, w9₂⟩ ∈ G' →
      ⟨i32, w10₁, w10₂⟩ ∈ G' → ⟨i32, w11₁, w11₂⟩ ∈ G' →
      ⟨i32, w12₁, w12₂⟩ ∈ G' → ⟨i32, w13₁, w13₂⟩ ∈ G' →
      ⟨i32, w14₁, w14₂⟩ ∈ G' → ⟨i32, w15₁, w15₂⟩ ∈ G' →
      Wf G' D
        (k₁ w0₁ w1₁ w2₁ w3₁ w4₁ w5₁ w6₁ w7₁ w8₁ w9₁ w10₁ w11₁ w12₁ w13₁ w14₁ w15₁)
        (k₂ w0₂ w1₂ w2₂ w3₂ w4₂ w5₂ w6₂ w7₂ w8₂ w9₂ w10₂ w11₂ w12₂ w13₂ w14₂ w15₂)) :
    Wf G D
      (roundK blk₁ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
        v0₁ v1₁ v2₁ v3₁ v4₁ v5₁ v6₁ v7₁ v8₁ v9₁ v10₁ v11₁ v12₁ v13₁ v14₁ v15₁ k₁)
      (roundK blk₂ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
        v0₂ v1₂ v2₂ v3₂ v4₂ v5₂ v6₂ v7₂ v8₂ v9₂ v10₂ v11₂ v12₂ v13₂ v14₂ v15₂ k₂) := by
  unfold roundK
  refine gK_wf hblk p0 p1 hv0 hv4 hv8 hv12 fun a0₁ a0₂ a4₁ a4₂ a8₁ a8₂ a12₁ a12₂ G1 s1
    ha0 ha4 ha8 ha12 => ?_
  refine gK_wf (s1 _ hblk) p2 p3 (s1 _ hv1) (s1 _ hv5) (s1 _ hv9) (s1 _ hv13)
    fun a1₁ a1₂ a5₁ a5₂ a9₁ a9₂ a13₁ a13₂ G2 s2 ha1 ha5 ha9 ha13 => ?_
  refine gK_wf (s2 _ (s1 _ hblk)) p4 p5 (s2 _ (s1 _ hv2)) (s2 _ (s1 _ hv6))
    (s2 _ (s1 _ hv10)) (s2 _ (s1 _ hv14))
    fun a2₁ a2₂ a6₁ a6₂ a10₁ a10₂ a14₁ a14₂ G3 s3 ha2 ha6 ha10 ha14 => ?_
  refine gK_wf (s3 _ (s2 _ (s1 _ hblk))) p6 p7 (s3 _ (s2 _ (s1 _ hv3))) (s3 _ (s2 _ (s1 _ hv7)))
    (s3 _ (s2 _ (s1 _ hv11))) (s3 _ (s2 _ (s1 _ hv15)))
    fun a3₁ a3₂ a7₁ a7₂ a11₁ a11₂ a15₁ a15₂ G4 s4 ha3 ha7 ha11 ha15 => ?_
  have s04 : ∀ p ∈ G, p ∈ G4 := fun p hp => s4 _ (s3 _ (s2 _ (s1 _ hp)))
  refine gK_wf (s04 _ hblk) p8 p9 (s4 _ (s3 _ (s2 _ ha0))) (s4 _ (s3 _ ha5)) (s4 _ ha10) ha15
    fun b0₁ b0₂ b5₁ b5₂ b10₁ b10₂ b15₁ b15₂ G5 s5 hb0 hb5 hb10 hb15 => ?_
  refine gK_wf (s5 _ (s04 _ hblk)) p10 p11 (s5 _ (s4 _ (s3 _ ha1))) (s5 _ (s4 _ ha6)) (s5 _ ha11)
    (s5 _ (s4 _ (s3 _ (s2 _ ha12))))
    fun b1₁ b1₂ b6₁ b6₂ b11₁ b11₂ b12₁ b12₂ G6 s6 hb1 hb6 hb11 hb12 => ?_
  refine gK_wf (s6 _ (s5 _ (s04 _ hblk))) p12 p13 (s6 _ (s5 _ (s4 _ ha2))) (s6 _ (s5 _ ha7))
    (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ ha8))))) (s6 _ (s5 _ (s4 _ (s3 _ ha13))))
    fun b2₁ b2₂ b7₁ b7₂ b8₁ b8₂ b13₁ b13₂ G7 s7 hb2 hb7 hb8 hb13 => ?_
  refine gK_wf (s7 _ (s6 _ (s5 _ (s04 _ hblk)))) p14 p15 (s7 _ (s6 _ (s5 _ ha3)))
    (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ ha4)))))) (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ ha9)))))
    (s7 _ (s6 _ (s5 _ (s4 _ ha14))))
    fun b3₁ b3₂ b4₁ b4₂ b9₁ b9₂ b14₁ b14₂ G8 s8 hb3 hb4 hb9 hb14 => ?_
  exact hk b0₁ b0₂ b1₁ b1₂ b2₁ b2₂ b3₁ b3₂ b4₁ b4₂ b5₁ b5₂ b6₁ b6₂ b7₁ b7₂
    b8₁ b8₂ b9₁ b9₂ b10₁ b10₂ b11₁ b11₂ b12₁ b12₂ b13₁ b13₂ b14₁ b14₂ b15₁ b15₂ G8
    (fun p hp => s8 _ (s7 _ (s6 _ (s5 _ (s04 p hp)))))
    (s8 _ (s7 _ (s6 _ hb0))) (s8 _ (s7 _ hb1)) (s8 _ hb2) hb3
    hb4 (s8 _ (s7 _ (s6 _ hb5))) (s8 _ (s7 _ hb6)) (s8 _ hb7)
    (s8 _ hb8) hb9 (s8 _ (s7 _ (s6 _ hb10))) (s8 _ (s7 _ hb11))
    (s8 _ (s7 _ hb12)) (s8 _ hb13) hb14 (s8 _ (s7 _ (s6 _ hb15)))

private theorem finalizePairK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {out₁ cv₁ : V₁ i64} {out₂ cv₂ : V₂ i64}
    (hout : ⟨i64, out₁, out₂⟩ ∈ G) (hcv : ⟨i64, cv₁, cv₂⟩ ∈ G)
    (idx : Nat) {lo₁ hi₁ : V₁ i32} {lo₂ hi₂ : V₂ i32}
    (hlo : ⟨i32, lo₁, lo₂⟩ ∈ G) (hhi : ⟨i32, hi₁, hi₂⟩ ∈ G)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hk : ∀ (G' : Ctx V₁ V₂), (∀ p ∈ G, p ∈ G') → Wf G' D k₁ k₂) :
    Wf G D (finalizePairK out₁ cv₁ idx lo₁ hi₁ k₁) (finalizePairK out₂ cv₂ idx lo₂ hi₂ k₂) := by
  unfold finalizePairK
  refine .let_ (.mk _ (.cons (.var hlo) (.cons (.var hhi) .nil))) fun (o0₁, ()) (o0₂, ()) => ?_
  refine storeWordK_wf (by simp [Tup.zip, hout]) idx (by simp [Tup.zip]) fun G1 s1 => ?_
  refine loadWordK_wf (s1 _ (by simp [Tup.zip, hcv])) idx fun ci₁ ci₂ G2 s2 hci => ?_
  refine .let_ (.mk _ (.cons (.var (s2 _ (s1 _ (by simp [Tup.zip, hhi])))) (.cons (.var hci) .nil)))
    fun (o1₁, ()) (o1₂, ()) => ?_
  refine storeWordK_wf
    (by simp [Tup.zip]; exact s2 ⟨i64, out₁, out₂⟩ (s1 ⟨i64, out₁, out₂⟩ (by simp [Tup.zip, hout])))
    (idx + 8) (by simp [Tup.zip]) fun G3 s3 => ?_
  exact hk G3 (fun p hp => s3 p (by
    simp [Tup.zip]; exact Or.inr (s2 p (s1 p (by simp [Tup.zip, hp])))))

private theorem finalizeK_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {out₁ cv₁ : V₁ i64} {out₂ cv₂ : V₂ i64}
    (hout : ⟨i64, out₁, out₂⟩ ∈ G) (hcv : ⟨i64, cv₁, cv₂⟩ ∈ G)
    {v0₁ v1₁ v2₁ v3₁ v4₁ v5₁ v6₁ v7₁ v8₁ v9₁ v10₁ v11₁ v12₁ v13₁ v14₁ v15₁ : V₁ i32}
    {v0₂ v1₂ v2₂ v3₂ v4₂ v5₂ v6₂ v7₂ v8₂ v9₂ v10₂ v11₂ v12₂ v13₂ v14₂ v15₂ : V₂ i32}
    (hv0 : ⟨i32, v0₁, v0₂⟩ ∈ G) (hv1 : ⟨i32, v1₁, v1₂⟩ ∈ G)
    (hv2 : ⟨i32, v2₁, v2₂⟩ ∈ G) (hv3 : ⟨i32, v3₁, v3₂⟩ ∈ G)
    (hv4 : ⟨i32, v4₁, v4₂⟩ ∈ G) (hv5 : ⟨i32, v5₁, v5₂⟩ ∈ G)
    (hv6 : ⟨i32, v6₁, v6₂⟩ ∈ G) (hv7 : ⟨i32, v7₁, v7₂⟩ ∈ G)
    (hv8 : ⟨i32, v8₁, v8₂⟩ ∈ G) (hv9 : ⟨i32, v9₁, v9₂⟩ ∈ G)
    (hv10 : ⟨i32, v10₁, v10₂⟩ ∈ G) (hv11 : ⟨i32, v11₁, v11₂⟩ ∈ G)
    (hv12 : ⟨i32, v12₁, v12₂⟩ ∈ G) (hv13 : ⟨i32, v13₁, v13₂⟩ ∈ G)
    (hv14 : ⟨i32, v14₁, v14₂⟩ ∈ G) (hv15 : ⟨i32, v15₁, v15₂⟩ ∈ G)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs}
    (hk : ∀ (G' : Ctx V₁ V₂), (∀ p ∈ G, p ∈ G') → Wf G' D k₁ k₂) :
    Wf G D
      (finalizeK out₁ cv₁ v0₁ v1₁ v2₁ v3₁ v4₁ v5₁ v6₁ v7₁
        v8₁ v9₁ v10₁ v11₁ v12₁ v13₁ v14₁ v15₁ k₁)
      (finalizeK out₂ cv₂ v0₂ v1₂ v2₂ v3₂ v4₂ v5₂ v6₂ v7₂
        v8₂ v9₂ v10₂ v11₂ v12₂ v13₂ v14₂ v15₂ k₂) := by
  unfold finalizeK
  refine finalizePairK_wf hout hcv 0 hv0 hv8 fun G0 s0 => ?_
  refine finalizePairK_wf (s0 _ hout) (s0 _ hcv) 1 (s0 _ hv1) (s0 _ hv9) fun G1 s1 => ?_
  have s01 : ∀ p ∈ G, p ∈ G1 := fun p hp => s1 _ (s0 _ hp)
  refine finalizePairK_wf (s01 _ hout) (s01 _ hcv) 2 (s01 _ hv2) (s01 _ hv10) fun G2 s2 => ?_
  have s02 : ∀ p ∈ G, p ∈ G2 := fun p hp => s2 _ (s01 _ hp)
  refine finalizePairK_wf (s02 _ hout) (s02 _ hcv) 3 (s02 _ hv3) (s02 _ hv11) fun G3 s3 => ?_
  have s03 : ∀ p ∈ G, p ∈ G3 := fun p hp => s3 _ (s02 _ hp)
  refine finalizePairK_wf (s03 _ hout) (s03 _ hcv) 4 (s03 _ hv4) (s03 _ hv12) fun G4 s4 => ?_
  have s04 : ∀ p ∈ G, p ∈ G4 := fun p hp => s4 _ (s03 _ hp)
  refine finalizePairK_wf (s04 _ hout) (s04 _ hcv) 5 (s04 _ hv5) (s04 _ hv13) fun G5 s5 => ?_
  have s05 : ∀ p ∈ G, p ∈ G5 := fun p hp => s5 _ (s04 _ hp)
  refine finalizePairK_wf (s05 _ hout) (s05 _ hcv) 6 (s05 _ hv6) (s05 _ hv14) fun G6 s6 => ?_
  have s06 : ∀ p ∈ G, p ∈ G6 := fun p hp => s6 _ (s05 _ hp)
  refine finalizePairK_wf (s06 _ hout) (s06 _ hcv) 7 (s06 _ hv7) (s06 _ hv15) fun G7 s7 => ?_
  exact hk G7 (fun p hp => s7 _ (s06 _ hp))

/-- 100%-PHOAS well-formedness of `blake3Compress`. -/
public theorem blake3Compress_wf : Func.Wf blake3Compress := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  rcases xs₁ with ⟨out₁, cv₁, blk₁, mt₁, ⟨⟩⟩
  rcases xs₂ with ⟨out₂, cv₂, blk₂, mt₂, ⟨⟩⟩
  dsimp only [blake3Compress]
  let G00 : Ctx V₁ V₂ :=
    Tup.zip (as := [i64, i64, i64, i64]) (out₁, cv₁, blk₁, mt₁, ()) (out₂, cv₂, blk₂, mt₂, ())
  have hout0 : ⟨i64, out₁, out₂⟩ ∈ G00 := by simp [G00, Tup.zip]
  have hcv0 : ⟨i64, cv₁, cv₂⟩ ∈ G00 := by simp [G00, Tup.zip]
  have hblk0 : ⟨i64, blk₁, blk₂⟩ ∈ G00 := by simp [G00, Tup.zip]
  have hmt0 : ⟨i64, mt₁, mt₂⟩ ∈ G00 := by simp [G00, Tup.zip]
  refine loadWordK_wf (G := G00) hcv0 0 fun v0₁ v0₂ G0 s0 hv0 => ?_
  refine loadWordK_wf (s0 _ hcv0) 1 fun v1₁ v1₂ G1 s1 hv1 => ?_
  have t1 : ∀ p ∈ G00, p ∈ G1 := fun p hp => s1 _ (s0 _ hp)
  refine loadWordK_wf (t1 _ hcv0) 2 fun v2₁ v2₂ G2 s2 hv2 => ?_
  have t2 : ∀ p ∈ G00, p ∈ G2 := fun p hp => s2 _ (t1 _ hp)
  refine loadWordK_wf (t2 _ hcv0) 3 fun v3₁ v3₂ G3 s3 hv3 => ?_
  have t3 : ∀ p ∈ G00, p ∈ G3 := fun p hp => s3 _ (t2 _ hp)
  refine loadWordK_wf (t3 _ hcv0) 4 fun v4₁ v4₂ G4 s4 hv4 => ?_
  have t4 : ∀ p ∈ G00, p ∈ G4 := fun p hp => s4 _ (t3 _ hp)
  refine loadWordK_wf (t4 _ hcv0) 5 fun v5₁ v5₂ G5 s5 hv5 => ?_
  have t5 : ∀ p ∈ G00, p ∈ G5 := fun p hp => s5 _ (t4 _ hp)
  refine loadWordK_wf (t5 _ hcv0) 6 fun v6₁ v6₂ G6 s6 hv6 => ?_
  have t6 : ∀ p ∈ G00, p ∈ G6 := fun p hp => s6 _ (t5 _ hp)
  refine loadWordK_wf (t6 _ hcv0) 7 fun v7₁ v7₂ G7 s7 hv7 => ?_
  have t7 : ∀ p ∈ G00, p ∈ G7 := fun p hp => s7 _ (t6 _ hp)
  refine loadWordK_wf (t7 _ hmt0) 0 fun v12₁ v12₂ G8 s8 hv12 => ?_
  have t8 : ∀ p ∈ G00, p ∈ G8 := fun p hp => s8 _ (t7 _ hp)
  refine loadWordK_wf (t8 _ hmt0) 1 fun v13₁ v13₂ G9 s9 hv13 => ?_
  have t9 : ∀ p ∈ G00, p ∈ G9 := fun p hp => s9 _ (t8 _ hp)
  refine loadWordK_wf (t9 _ hmt0) 2 fun v14₁ v14₂ G10 s10 hv14 => ?_
  have t10 : ∀ p ∈ G00, p ∈ G10 := fun p hp => s10 _ (t9 _ hp)
  refine loadWordK_wf (t10 _ hmt0) 3 fun v15₁ v15₂ G11 s11 hv15 => ?_
  refine .let_ (.mk _ (.cons (.imm _) .nil)) fun (v8₁, ()) (v8₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.imm _) .nil)) fun (v9₁, ()) (v9₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.imm _) .nil)) fun (v10₁, ()) (v10₂, ()) => ?_
  refine .let_ (.mk _ (.cons (.imm _) .nil)) fun (v11₁, ()) (v11₂, ()) => ?_
  let G15 : Ctx V₁ V₂ :=
    Tup.zip (as := [i32]) (v11₁, ()) (v11₂, ()) ++
    (Tup.zip (as := [i32]) (v10₁, ()) (v10₂, ()) ++
    (Tup.zip (as := [i32]) (v9₁, ()) (v9₂, ()) ++
    (Tup.zip (as := [i32]) (v8₁, ()) (v8₂, ()) ++ G11)))
  have lift11 : ∀ p ∈ G11, p ∈ G15 := fun p hp => by simp [G15, Tup.zip, hp]
  have lift0 : ∀ p ∈ G00, p ∈ G15 := fun p hp => lift11 _ (s11 _ (t10 _ hp))
  refine roundK_wf (G := G15) (lift0 _ hblk0) 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ (s1 _ hv0))))))))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ hv1)))))))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ hv2))))))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ (s4 _ hv3)))))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ (s5 _ hv4))))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ (s6 _ hv5)))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ (s7 _ hv6))))))
    (lift11 _ (s11 _ (s10 _ (s9 _ (s8 _ hv7)))))
    (by simp [G15, Tup.zip]) (by simp [G15, Tup.zip])
    (by simp [G15, Tup.zip]) (by simp [G15, Tup.zip])
    (lift11 _ (s11 _ (s10 _ (s9 _ hv12))))
    (lift11 _ (s11 _ (s10 _ hv13)))
    (lift11 _ (s11 _ hv14))
    (lift11 _ hv15)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 r0
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb0 := r0 _ (lift0 _ hblk0)
  refine roundK_wf hb0 2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 r1
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb1 := r1 _ hb0
  refine roundK_wf hb1 3 4 10 12 13 2 7 14 6 5 9 0 11 15 8 1
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R2 r2
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb2 := r2 _ hb1
  refine roundK_wf hb2 10 7 12 9 14 3 13 15 4 0 11 2 5 8 1 6
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R3 r3
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb3 := r3 _ hb2
  refine roundK_wf hb3 12 13 9 11 15 10 14 8 7 2 5 3 0 1 6 4
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R4 r4
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb4 := r4 _ hb3
  refine roundK_wf hb4 9 14 11 5 8 12 15 1 13 3 0 10 2 6 4 7
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R5 r5
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have hb5 := r5 _ hb4
  refine roundK_wf hb5 11 15 5 0 1 9 8 6 14 10 2 12 3 4 7 13
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R6 r6
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => ?_
  have liftR : ∀ p ∈ G00, p ∈ R6 :=
    fun p hp => r6 _ (r5 _ (r4 _ (r3 _ (r2 _ (r1 _ (r0 _ (lift0 p hp)))))))
  refine finalizeK_wf (liftR _ hout0) (liftR _ hcv0)
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 fun _ _ => ?_
  exact .ret (.cons (.imm _) .nil)

public theorem blake3CompressFi_wf : Func.Wf blake3CompressFi := by
  t_wf_reify

public theorem blake3Module_checkAcyclic : blake3Module.checkAcyclic = true := by
  decide +kernel

public theorem blake3_moduleOk : ModuleOk blake3Env blake3Module :=
  Module.moduleOk_of_checkAcyclic blake3Module_checkAcyclic
    (fun fn hmem => by
      simp only [blake3Module, List.mem_singleton] at hmem
      subst hmem; exact blake3Compress_wf)
    (fun fn hmem => by
      simp only [blake3Module, List.mem_singleton] at hmem
      subst hmem; exact blake3Compress_correct blake3Env)

public theorem blake3FiModule_checkAcyclic : blake3FiModule.checkAcyclic = true := by
  decide +kernel

public theorem blake3Fi_moduleOk : ModuleOk blake3FiEnv blake3FiModule :=
  Module.moduleOk_of_checkAcyclic blake3FiModule_checkAcyclic
    (fun fn hmem => by
      simp only [blake3FiModule, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact blake3Compress_wf
      · exact blake3CompressFi_wf)
    (fun fn hmem => by
      simp only [blake3FiModule, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact blake3Compress_correct blake3FiEnv
      · exact blake3CompressFi_correct)

/-! ## 5. Formal DOIT Constant-Time (`Func.IsCT`) & Noninterference Proofs -/

/-- Static syntactic DOIT check: every opcode in `blake3Compress` is DOIT-safe (zero div/rem/FP). -/
public theorem blake3Compress_isDoitSafe : funcIsDoitSafe blake3Compress = true := by
  decide +kernel

/-- Deterministic public leakage trace for a single word load at `base + 4 * idx`. -/
@[expose] public def loadWordLeak (base : BitVec 64) (idx : Nat) : LeakTrace :=
  [.load i32 (base + BitVec.ofNat 64 (4 * idx))]

/-- Deterministic public leakage trace for a single word store at `base + 4 * idx`. -/
@[expose] public def storeWordLeak (base : BitVec 64) (idx : Nat) : LeakTrace :=
  [.store i32 (base + BitVec.ofNat 64 (4 * idx))]

/-- Deterministic public leakage trace for `gK`: two static-offset loads from `blkP`. -/
@[expose] public def gLeak (blkP : BitVec 64) (ix iy : Nat) : LeakTrace :=
  loadWordLeak blkP ix ++ loadWordLeak blkP iy

/-- Deterministic public leakage trace for one `roundK`. -/
@[expose] public def roundLeak (blkP : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat) : LeakTrace :=
  gLeak blkP p0 p1 ++ gLeak blkP p2 p3 ++ gLeak blkP p4 p5 ++ gLeak blkP p6 p7 ++
  gLeak blkP p8 p9 ++ gLeak blkP p10 p11 ++ gLeak blkP p12 p13 ++ gLeak blkP p14 p15

/-- Deterministic public leakage trace for one `finalizePairK`. -/
@[expose] public def finalizePairLeak (out cvP : BitVec 64) (idx : Nat) : LeakTrace :=
  storeWordLeak out idx ++ loadWordLeak cvP idx ++ storeWordLeak out (idx + 8)

/-- Deterministic public leakage trace for `finalizeK`. -/
@[expose] public def finalizeLeak (out cvP : BitVec 64) : LeakTrace :=
  finalizePairLeak out cvP 0 ++ finalizePairLeak out cvP 1 ++
  finalizePairLeak out cvP 2 ++ finalizePairLeak out cvP 3 ++
  finalizePairLeak out cvP 4 ++ finalizePairLeak out cvP 5 ++
  finalizePairLeak out cvP 6 ++ finalizePairLeak out cvP 7

/-- Complete deterministic public leakage trace of `blake3_compress` — depends ONLY on the four
public buffer pointers `(out, cvP, blkP, mtP)`, NEVER on secret `CV`, `Block`, `Meta`, or old
memory contents! Contains zero `.branch` events and zero `.call` events. -/
@[expose] public def blake3CompressLeak (out cvP blkP mtP : BitVec 64) : LeakTrace :=
  loadWordLeak cvP 0 ++ loadWordLeak cvP 1 ++ loadWordLeak cvP 2 ++ loadWordLeak cvP 3 ++
  loadWordLeak cvP 4 ++ loadWordLeak cvP 5 ++ loadWordLeak cvP 6 ++ loadWordLeak cvP 7 ++
  loadWordLeak mtP 0 ++ loadWordLeak mtP 1 ++ loadWordLeak mtP 2 ++ loadWordLeak mtP 3 ++
  roundLeak blkP 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 ++
  roundLeak blkP 2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8 ++
  roundLeak blkP 3 4 10 12 13 2 7 14 6 5 9 0 11 15 8 1 ++
  roundLeak blkP 10 7 12 9 14 3 13 15 4 0 11 2 5 8 1 6 ++
  roundLeak blkP 12 13 9 11 15 10 14 8 7 2 5 3 0 1 6 4 ++
  roundLeak blkP 9 14 11 5 8 12 15 1 13 3 0 10 2 6 4 7 ++
  roundLeak blkP 11 15 5 0 1 9 8 6 14 10 2 12 3 4 7 13 ++
  finalizeLeak out cvP

/-- Predicate: a leakage event is purely a memory load or store
(never a prefetch, branch, call, or exit). -/
@[expose] public def LeakEvent.isMemOnly : LeakEvent → Bool
  | .load _ _ | .store _ _ => true
  | _ => false

private theorem roundLeak_memOnly (blkP : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat) :
    (roundLeak blkP p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15).all
      LeakEvent.isMemOnly = true := by
  rfl

private theorem finalizeLeak_memOnly (out cvP : BitVec 64) :
    (finalizeLeak out cvP).all LeakEvent.isMemOnly = true := by
  rfl

/-- Every event in `blake3CompressLeak` is a public-address load/store (`0` branches, `0` calls). -/
public theorem blake3CompressLeak_memOnly (out cvP blkP mtP : BitVec 64) :
    (blake3CompressLeak out cvP blkP mtP).all LeakEvent.isMemOnly = true := by
  simp only [blake3CompressLeak, List.all_append, roundLeak_memOnly, finalizeLeak_memOnly]
  rfl

/-- `blake3CompressLeak` contains zero conditional branch events. -/
public theorem blake3CompressLeak_no_branch (out cvP blkP mtP : BitVec 64) :
    ∀ e ∈ blake3CompressLeak out cvP blkP mtP, ∀ b, e ≠ .branch b := by
  intro e he b hEq
  have hall := List.all_eq_true.mp (blake3CompressLeak_memOnly out cvP blkP mtP) e he
  subst hEq
  simp [LeakEvent.isMemOnly] at hall

/-- `blake3CompressLeak` contains zero call events. -/
public theorem blake3CompressLeak_no_call (out cvP blkP mtP : BitVec 64) :
    ∀ e ∈ blake3CompressLeak out cvP blkP mtP, ∀ f, e ≠ .call f := by
  intro e he f hEq
  have hall := List.all_eq_true.mp (blake3CompressLeak_memOnly out cvP blkP mtP) e he
  subst hEq
  simp [LeakEvent.isMemOnly] at hall

private theorem loadWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} {idx : Nat}
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Word → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k xs[idx]) m (tr ++ loadWordLeak base idx)) :
    wpGen ObsSem.ct Γ Q X (loadWordK base idx k) m tr := by
  have hld := loadVal_array (t := i32) (i := idx) i32_bytes_le hi hm
  cases idx with
  | zero =>
    change ∃ v, loadVal m i32 base = some v ∧
      wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load i32 base])
    refine ⟨xs[0], by simpa [Ty.bytes, Ty.size] using hld, ?_⟩
    simpa [loadWordLeak] using hk
  | succ j =>
    change OpCode.isDoitSafe (.add i64) = true ∧
      ∃ v, loadVal m i32 (base + BitVec.ofNat 64 (4 * (j + 1))) = some v ∧
        wpGen ObsSem.ct Γ Q X (k v) m
          (tr ++ [.load i32 (base + BitVec.ofNat 64 (4 * (j + 1)))])
    refine ⟨rfl, xs[j + 1], by simpa [Ty.bytes, Ty.size] using hld, ?_⟩
    simpa [loadWordLeak] using hk

private theorem storeWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} {idx : Nat} (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ storeWordLeak base idx)) :
    wpGen ObsSem.ct Γ Q X (storeWordK base idx v k) m tr := by
  obtain ⟨hok, hm'⟩ := store_array (t := i32) (i := idx) v i32_bytes_le hi hm
  cases idx with
  | zero =>
    change storeOk m i32 base ∧
      wpGen ObsSem.ct Γ Q X k (storeMem m i32 base v) (tr ++ [.store i32 base])
    refine ⟨by simpa [Ty.bytes, Ty.size] using hok, ?_⟩
    simpa [storeWordLeak] using hk _ (by simpa [Ty.bytes, Ty.size] using hm')
  | succ j =>
    change OpCode.isDoitSafe (.add i64) = true ∧
      storeOk m i32 (base + BitVec.ofNat 64 (4 * (j + 1))) ∧
      wpGen ObsSem.ct Γ Q X k
        (storeMem m i32 (base + BitVec.ofNat 64 (4 * (j + 1))) v)
        (tr ++ [.store i32 (base + BitVec.ofNat 64 (4 * (j + 1)))])
    refine ⟨rfl, by simpa [Ty.bytes, Ty.size] using hok, ?_⟩
    simpa [storeWordLeak] using hk _ (by simpa [Ty.bytes, Ty.size] using hm')

private theorem gK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {blkP : BitVec 64} {blk : Block} {R : Mem 64 → Prop} {ix iy : Nat}
    (hix : ix < 16) (hiy : iy < 16)
    (hm : (array (t := i32) blkP blk.toList ⋆ R) m)
    (a b c d : Word)
    {k : Word → Word → Word → Word → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ a' b' c' d', wpGen ObsSem.ct Γ Q X (k a' b' c' d') m (tr ++ gLeak blkP ix iy)) :
    wpGen ObsSem.ct Γ Q X (gK blkP ix iy a b c d k) m tr := by
  unfold gK
  refine loadWordK_ct (by simp [Block.toList, hix]) hm ?_
  repeat (rw [wpGen]; refine ⟨rfl, ?_⟩; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, i32,
    lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte])
  refine loadWordK_ct (by simp [Block.toList, hiy]) hm ?_
  repeat (rw [wpGen]; refine ⟨rfl, ?_⟩; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, i32,
    lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte])
  simpa [gLeak, List.append_assoc] using hk _ _ _ _

private theorem roundK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {blkP : BitVec 64} {blk : Block} {R : Mem 64 → Prop}
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat}
    (h0 : p0 < 16) (h1 : p1 < 16) (h2 : p2 < 16) (h3 : p3 < 16)
    (h4 : p4 < 16) (h5 : p5 < 16) (h6 : p6 < 16) (h7 : p7 < 16)
    (h8 : p8 < 16) (h9 : p9 < 16) (h10 : p10 < 16) (h11 : p11 < 16)
    (h12 : p12 < 16) (h13 : p13 < 16) (h14 : p14 < 16) (h15 : p15 < 16)
    (hm : (array (t := i32) blkP blk.toList ⋆ R) m)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Word)
    {k : Word → Word → Word → Word → Word → Word → Word → Word →
         Word → Word → Word → Word → Word → Word → Word → Word → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15,
      wpGen ObsSem.ct Γ Q X
        (k w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) m
        (tr ++ roundLeak blkP p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15)) :
    wpGen ObsSem.ct Γ Q X (roundK blkP p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 k) m tr := by
  unfold roundK
  refine gK_ct h0 h1 hm v0 v4 v8 v12 fun _ _ _ _ => ?_
  refine gK_ct h2 h3 hm v1 v5 v9 v13 fun _ _ _ _ => ?_
  refine gK_ct h4 h5 hm v2 v6 v10 v14 fun _ _ _ _ => ?_
  refine gK_ct h6 h7 hm v3 v7 v11 v15 fun _ _ _ _ => ?_
  refine gK_ct h8 h9 hm _ _ _ _ fun _ _ _ _ => ?_
  refine gK_ct h10 h11 hm _ _ _ _ fun _ _ _ _ => ?_
  refine gK_ct h12 h13 hm _ _ _ _ fun _ _ _ _ => ?_
  refine gK_ct h14 h15 hm _ _ _ _ fun _ _ _ _ => ?_
  simpa [roundLeak, List.append_assoc] using hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem finalizePairK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {out cvP : BitVec 64} {outWords : List Word} {cv : CV} {R : Mem 64 → Prop}
    {idx : Nat} (hi : idx < 8) (hlen : outWords.length = 16)
    (hm : (array (t := i32) out outWords ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m)
    (lo hiW : Word) {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ outWords' m', outWords'.length = 16 →
      (array (t := i32) out outWords' ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ finalizePairLeak out cvP idx)) :
    wpGen ObsSem.ct Γ Q X (finalizePairK out cvP idx lo hiW k) m tr := by
  unfold finalizePairK
  rw [wpGen]
  refine ⟨rfl, ?_⟩
  dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, i32, lift2, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  refine storeWordK_ct (lo ^^^ hiW) (by omega) hm fun m1 hm1 => ?_
  have hm1Cv : (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) out (outWords.set idx (lo ^^^ hiW)) ⋆ R)) m1 := by fperm hm1
  refine loadWordK_ct (by simp [CV.toList, hi]) hm1Cv ?_
  rw [wpGen]
  refine ⟨rfl, ?_⟩
  dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, i32, lift2, Ty.hasFloat,
    Bool.false_eq_true, ↓reduceIte]
  refine storeWordK_ct _ (by rw [List.length_set, hlen]; omega) hm1 fun m2 hm2 => ?_
  simpa [finalizePairLeak, List.append_assoc] using hk _ m2 (by simp [hlen]) hm2

private theorem finalizeK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {out cvP : BitVec 64} {old : List Word} {cv : CV} {R : Mem 64 → Prop}
    (hold : old.length = 16)
    (hm : (array (t := i32) out old ⋆ (array (t := i32) cvP cv.toList ⋆ R)) m)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Word)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ m', wpGen ObsSem.ct Γ Q X k m' (tr ++ finalizeLeak out cvP)) :
    wpGen ObsSem.ct Γ Q X (finalizeK out cvP
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 k) m tr := by
  unfold finalizeK
  refine finalizePairK_ct (idx := 0) (by decide) hold hm v0 v8 fun _ _ h0 hm0 => ?_
  refine finalizePairK_ct (idx := 1) (by decide) h0 hm0 v1 v9 fun _ _ h1 hm1 => ?_
  refine finalizePairK_ct (idx := 2) (by decide) h1 hm1 v2 v10 fun _ _ h2 hm2 => ?_
  refine finalizePairK_ct (idx := 3) (by decide) h2 hm2 v3 v11 fun _ _ h3 hm3 => ?_
  refine finalizePairK_ct (idx := 4) (by decide) h3 hm3 v4 v12 fun _ _ h4 hm4 => ?_
  refine finalizePairK_ct (idx := 5) (by decide) h4 hm4 v5 v13 fun _ _ h5 hm5 => ?_
  refine finalizePairK_ct (idx := 6) (by decide) h5 hm5 v6 v14 fun _ _ h6 hm6 => ?_
  refine finalizePairK_ct (idx := 7) (by decide) h6 hm6 v7 v15 fun _ m7 _ _ => ?_
  simpa [finalizeLeak, List.append_assoc] using hk m7

/-- Public pointer configuration for `blake3_compress` CT contract. -/
public structure Blake3Pub where
  out  : BitVec 64
  cvP  : BitVec 64
  blkP : BitVec 64
  mtP  : BitVec 64

/-- Secret input data and memory snapshot for `blake3_compress` CT contract. -/
public structure Blake3Sec where
  cv   : CV
  blk  : Block
  mt   : Meta
  old  : List Word
  mem  : Mem 64

/-- Validity predicate linking public buffer addresses to secret memory contents. -/
@[expose] public def Blake3CTValid (pub : Blake3Pub) (sec : Blake3Sec) : Prop :=
  sec.old.length = 16 ∧
  ∃ R : Mem 64 → Prop,
    (array (t := i32) pub.out sec.old ⋆ array (t := i32) pub.cvP sec.cv.toList ⋆
      array (t := i32) pub.blkP sec.blk.toList ⋆ array (t := i32) pub.mtP sec.mt.toList ⋆ R)
      sec.mem

/-- SmoothCT-style DOIT constant-time theorem (`Func.IsCT`) for `blake3_compress`:
for any secret chaining value `cv`, message block `blk`, metadata `mt`, and initial output memory,
executing `blake3_compress` uses exclusively DOIT-safe ops and deterministically appends
`blake3CompressLeak pub.out pub.cvP pub.blkP pub.mtP`. -/
public theorem blake3Compress_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := Blake3Pub) (Sec := Blake3Sec)
      Γ blake3Compress
      (fun pub _ => (pub.out, pub.cvP, pub.blkP, pub.mtP, ()))
      (fun _ sec => sec.mem)
      Blake3CTValid
      (fun pub => blake3CompressLeak pub.out pub.cvP pub.blkP pub.mtP) := by
  rintro ⟨out, cvP, blkP, mtP⟩ ⟨cv, blk, mt, old, m⟩ tr₀ ⟨hold, R, hm⟩
  dsimp only at hold hm
  dsimp only [Func.wpGen, blake3Compress]
  have hmCv : (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) blkP blk.toList ⋆
        array (t := i32) mtP mt.toList ⋆ R)) m := by fperm hm
  have hmMt : (array (t := i32) mtP mt.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) cvP cv.toList ⋆
        array (t := i32) blkP blk.toList ⋆ R)) m := by fperm hm
  have hmBlk : (array (t := i32) blkP blk.toList ⋆
      (array (t := i32) out old ⋆ array (t := i32) cvP cv.toList ⋆
        array (t := i32) mtP mt.toList ⋆ R)) m := by fperm hm
  have hmFin : (array (t := i32) out old ⋆ (array (t := i32) cvP cv.toList ⋆
      (array (t := i32) blkP blk.toList ⋆ array (t := i32) mtP mt.toList ⋆ R))) m := by fperm hm
  refine loadWordK_ct (idx := 0) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 1) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 2) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 3) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 4) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 5) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 6) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 7) (by simp [CV.toList]) hmCv ?_
  refine loadWordK_ct (idx := 0) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_ct (idx := 1) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_ct (idx := 2) (by simp [Meta.toList]) hmMt ?_
  refine loadWordK_ct (idx := 3) (by simp [Meta.toList]) hmMt ?_
  repeat (rw [wpGen]; refine ⟨rfl, ?_⟩; dsimp only [op1, Op.wp, OpCode.wp, vals, Arg.val])
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine roundK_ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hmBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine finalizeK_ct hold hmFin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ => ?_
  rw [wpGen]
  simp only [blake3CompressLeak, List.append_assoc]

/-- Two-run secret-input noninterference for `blake3_compress` via `blake3Compress_isCT`. -/
public theorem blake3Compress_noninterference (Γ : WpEnvG LeakTrace)
    {pub : Blake3Pub} {sec₁ sec₂ : Blake3Sec}
    (hv₁ : Blake3CTValid pub sec₁) (hv₂ : Blake3CTValid pub sec₂) :
    ∃ L : LeakTrace,
      blake3Compress.wpGen ObsSem.ct Γ (pub.out, pub.cvP, pub.blkP, pub.mtP, ()) sec₁.mem []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      blake3Compress.wpGen ObsSem.ct Γ (pub.out, pub.cvP, pub.blkP, pub.mtP, ()) sec₂.mem []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (blake3Compress_isCT Γ) hv₁ hv₂

/-- Conjoined functional correctness (`Spec.compress`) + DOIT constant-time contract via
`Func.wp_and_ct_conj` (`Func.wpGen_conj_prod`). -/
public theorem blake3Compress_functional_and_ct (Γ : Env) (Γ_ct : WpEnvG LeakTrace)
    (pub : Blake3Pub) (sec : Blake3Sec) (R : Mem 64 → Prop)
    (hold : sec.old.length = 16)
    (hm : (array (t := i32) pub.out sec.old ⋆ array (t := i32) pub.cvP sec.cv.toList ⋆
      array (t := i32) pub.blkP sec.blk.toList ⋆ array (t := i32) pub.mtP sec.mt.toList ⋆ R)
      sec.mem) :
    blake3Compress.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct)
      (pub.out, pub.cvP, pub.blkP, pub.mtP, ()) sec.mem ((), [])
      (fun (rc, ()) m' w =>
        rc = 0#64 ∧
        (array (t := i32) pub.out (compress sec.cv sec.blk sec.mt).toList ⋆
          array (t := i32) pub.cvP sec.cv.toList ⋆
          array (t := i32) pub.blkP sec.blk.toList ⋆
          array (t := i32) pub.mtP sec.mt.toList ⋆ R) m' ∧
        w.2 = blake3CompressLeak pub.out pub.cvP pub.blkP pub.mtP)
      (fun _ _ _ _ _ => False) := by
  have hwp : blake3Compress.wp Γ (pub.out, pub.cvP, pub.blkP, pub.mtP, ()) sec.mem
      (fun (rc, ()) m' =>
        rc = 0#64 ∧
        (array (t := i32) pub.out (compress sec.cv sec.blk sec.mt).toList ⋆
          array (t := i32) pub.cvP sec.cv.toList ⋆
          array (t := i32) pub.blkP sec.blk.toList ⋆
          array (t := i32) pub.mtP sec.mt.toList ⋆ R) m')
      (fun _ _ _ _ => False) :=
    blake3Compress_correct Γ (pub.out, pub.cvP, pub.blkP, pub.mtP, ()) sec.mem _ _
      ⟨sec.cv, sec.blk, sec.mt, sec.old, R, hold, hm, fun _ hm' => ⟨rfl, hm'⟩⟩
  have hct := blake3Compress_isCT Γ_ct pub sec [] ⟨hold, R, hm⟩
  have hcomb := Func.wp_and_ct_conj blake3Compress_wf hwp hct
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) blake3Compress_wf
    (fun (rc, ()) m' w ⟨⟨hrc, hmem⟩, htr⟩ => ⟨hrc, hmem, by simpa using htr⟩)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf)
    hcomb

end LeanQbe.T.Examples.Crypto.Blake3
