module

public import LeanQbe.T.LegalCheck1

/-!
# Target legality proofs for `LeanQbe.T.Legal` (Part 2: Scalarized SIMD/SHA & Tree Lifters)

Proves `TFlat.isLegal` for scalarized 128-bit SIMD and SHA-256 helpers, generic unary/binary/
ternary/cmp/select/blend/fcmp tree lifters, and explicit 128-bit shuffle/blendw/alignr/shufb.
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalIsLegal

/-! ### Scalarized 128-bit SIMD & SHA-256 legality -/

private theorem isLegalTy_bits {target : LegalTarget} {w : Nat} (hw : w ∈ target.bitWidths) :
    target.isLegalTy (.bits w) = true :=
  decide_eq_true hw

private theorem isLegalOp_of_decide {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {w : Nat} (hw : w ∈ target.bitWidths)
    (h : target.isLegalOp op false = decide (w ∈ target.bitWidths)) :
    target.isLegalOp op false = true :=
  h.trans (decide_eq_true hw)

private theorem isLegalOp_of_and2 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {w : Nat} {b : Bool} (hw : w ∈ target.bitWidths) (hb : b = true)
    (h : target.isLegalOp op false = (decide (w ∈ target.bitWidths) && b)) :
    target.isLegalOp op false = true := by
  rw [h, decide_eq_true hw, hb]; rfl

private theorem ArgNormal_getD_i8 (target : LegalTarget) {Γ : List (Ty × VarKind)}
  (h8 : 8 ∈ target.bitWidths)
    (bs : List (Arg K i8)) (hbs : ∀ x ∈ bs, ArgNormal target Γ i8 x) (i : Nat) :
    ArgNormal target Γ i8 (bs.getD i (.imm 0#8)) := by
  have hleg8 : target.isLegalTy i8 = true := isLegalTy_bits h8
  induction bs generalizing i with
  | nil => exact hleg8
  | cons b bs ih =>
    cases i with
    | zero => exact hbs b List.mem_cons_self
    | succ i => exact ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) i

public theorem CtxExtends.cons' {α : Type} {Γ Γ' : List α} (p : α) (h : CtxExtends Γ Γ') :
    CtxExtends Γ (p :: Γ') :=
  h.trans (CtxExtends.cons p Γ')

public theorem words2ToDwords4_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) (h64 : 64 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (w0 w1 : Arg K i64) (hw0 : ArgNormal target Γ i64 w0) (hw1 : ArgNormal target Γ i64 w1)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' d0 d1 d2 d3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 d0 → ArgNormal target Γ' i32 d1 →
      ArgNormal target Γ' i32 d2 → ArgNormal target Γ' i32 d3 →
      (toTFlat (k d0 d1 d2 d3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (words2ToDwords4 w0 w1 k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  (words2ToDwords4_bundle target).isLegal ⟨h32, h64⟩ (w0, w1, ()) ⟨hw0, hw1, trivial⟩
    (k := fun (d0, d1, d2, d3, ()) => k d0 d1 d2 d3)
    fun Γ' (d0, d1, d2, d3, ()) hExt ⟨hd0, hd1, hd2, hd3, _⟩ =>
      hk Γ' d0 d1 d2 d3 hExt hd0 hd1 hd2 hd3

public theorem dwords4ToWords2_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) (h64 : 64 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (d0 d1 d2 d3 : Arg K i32)
    (hd0 : ArgNormal target Γ i32 d0) (hd1 : ArgNormal target Γ i32 d1)
    (hd2 : ArgNormal target Γ i32 d2) (hd3 : ArgNormal target Γ i32 d3)
    {k : Arg K i64 → Arg K i64 → Expr K KL rs}
    (hk : ∀ Γ' w0 w1, CtxExtends Γ Γ' → ArgNormal target Γ' i64 w0 → ArgNormal target Γ' i64 w1 →
      (toTFlat (k w0 w1) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (dwords4ToWords2 d0 d1 d2 d3 k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  (dwords4ToWords2_bundle target).isLegal ⟨h32, h64⟩ (d0, d1, d2, d3, ())
    ⟨hd0, hd1, hd2, hd3, trivial⟩ (k := fun (w0, w1, ()) => k w0 w1)
    fun Γ' (w0, w1, ()) hExt ⟨hw0, hw1, _⟩ => hk Γ' w0 w1 hExt hw0 hw1

private theorem dwordToBytes4_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (d : Arg K i32) (hd : ArgNormal target Γ i32 d)
    {k : Arg K i8 → Arg K i8 → Arg K i8 → Arg K i8 → Expr K KL rs}
    (hk : ∀ Γ' b0 b1 b2 b3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i8 b0 → ArgNormal target Γ' i8 b1 →
      ArgNormal target Γ' i8 b2 → ArgNormal target Γ' i8 b3 →
      (toTFlat (k b0 b1 b2 b3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (dwordToBytes4 d k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  (dwordToBytes4_bundle target).isLegal ⟨h8, h32⟩ (d, ()) ⟨hd, trivial⟩
    (k := fun (b0, b1, b2, b3, ()) => k b0 b1 b2 b3)
    fun Γ' (b0, b1, b2, b3, ()) hExt ⟨hb0, hb1, hb2, hb3, _⟩ =>
      hk Γ' b0 b1 b2 b3 hExt hb0 hb1 hb2 hb3

private theorem bytes4ToDword_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (b0 b1 b2 b3 : Arg K i8)
    (hb0 : ArgNormal target Γ i8 b0) (hb1 : ArgNormal target Γ i8 b1)
    (hb2 : ArgNormal target Γ i8 b2) (hb3 : ArgNormal target Γ i8 b3)
    {k : Arg K i32 → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' d => ArgNormal target Γ' i32 d) k) :
    (toTFlat (bytes4ToDword b0 b1 b2 b3 k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  (bytes4ToDword_bundle target).isLegal ⟨h8, h32⟩ (b0, b1, b2, b3, ())
    ⟨hb0, hb1, hb2, hb3, trivial⟩ hk

private theorem dwords4ToBytes16_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (d0 d1 d2 d3 : Arg K i32)
    (hd0 : ArgNormal target Γ i32 d0) (hd1 : ArgNormal target Γ i32 d1)
    (hd2 : ArgNormal target Γ i32 d2) (hd3 : ArgNormal target Γ i32 d3)
    {k : List (Arg K i8) → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' bs => ∀ b ∈ bs, ArgNormal target Γ' i8 b) k) :
    (toTFlat (dwords4ToBytes16 d0 d1 d2 d3 k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  dsimp only [dwords4ToBytes16]
  refine dwordToBytes4_isLegal target h8 h32 d0 hd0 fun Γ1 b0 b1 b2 b3 hExt1 hb0 hb1 hb2 hb3 => ?_
  refine dwordToBytes4_isLegal target h8 h32 d1 (hd1.mono hExt1) fun Γ2 b4 b5 b6 b7 hExt2 hb4 hb5
    hb6 hb7 => ?_
  have hExt12 := hExt1.trans hExt2
  refine dwordToBytes4_isLegal target h8 h32 d2 (hd2.mono hExt12) fun Γ3 b8 b9 b10 b11 hExt3 hb8 hb9
    hb10 hb11 => ?_
  have hExt13 := hExt12.trans hExt3
  refine dwordToBytes4_isLegal target h8 h32 d3 (hd3.mono hExt13) fun Γ4 b12 b13 b14 b15 hExt4 hb12
    hb13 hb14 hb15 => ?_
  have hExt24 := hExt2.trans (hExt3.trans hExt4)
  have hExt34 := hExt3.trans hExt4
  refine hk Γ4 _ (hExt13.trans hExt4) fun b hb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact hb0.mono hExt24
  · exact hb1.mono hExt24
  · exact hb2.mono hExt24
  · exact hb3.mono hExt24
  · exact hb4.mono hExt34
  · exact hb5.mono hExt34
  · exact hb6.mono hExt34
  · exact hb7.mono hExt34
  · exact hb8.mono hExt4
  · exact hb9.mono hExt4
  · exact hb10.mono hExt4
  · exact hb11.mono hExt4
  · exact hb12
  · exact hb13
  · exact hb14
  · exact hb15

private theorem bytes16ToDwords4_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (bs : List (Arg K i8)) (hbs : ∀ b ∈ bs, ArgNormal target Γ i8 b)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' d0 d1 d2 d3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 d0 → ArgNormal target Γ' i32 d1 →
      ArgNormal target Γ' i32 d2 → ArgNormal target Γ' i32 d3 →
      (toTFlat (k d0 d1 d2 d3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (bytes16ToDwords4 bs k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  dsimp only [bytes16ToDwords4]
  have gb := fun i => ArgNormal_getD_i8 target h8 bs hbs i
  refine bytes4ToDword_isLegal target h8 h32 _ _ _ _ (gb 0) (gb 1) (gb 2) (gb 3) fun Γ1 d0 hExt1
    hd0 => ?_
  have gb1 := fun i => (gb i).mono hExt1
  refine bytes4ToDword_isLegal target h8 h32 _ _ _ _ (gb1 4) (gb1 5) (gb1 6) (gb1 7) fun Γ2 d1 hExt2
    hd1 => ?_
  have hExt12 := hExt1.trans hExt2
  have gb2 := fun i => (gb i).mono hExt12
  refine bytes4ToDword_isLegal target h8 h32 _ _ _ _ (gb2 8) (gb2 9) (gb2 10) (gb2 11) fun Γ3 d2
    hExt3 hd2 => ?_
  have hExt13 := hExt12.trans hExt3
  have gb3 := fun i => (gb i).mono hExt13
  refine bytes4ToDword_isLegal target h8 h32 _ _ _ _ (gb3 12) (gb3 13) (gb3 14) (gb3 15) fun Γ4 d3
    hExt4 hd3 => ?_
  exact hk Γ4 d0 d1 d2 d3 (hExt13.trans hExt4)
    (hd0.mono (hExt2.trans (hExt3.trans hExt4))) (hd1.mono (hExt3.trans hExt4)) (hd2.mono hExt4) hd3

public theorem ArgNormal_scalarShufd128 (target : LegalTarget) {Γ : List (Ty × VarKind)}
    (imm : BitVec 8)
    (d0 d1 d2 d3 : Arg K i32)
    (hd0 : ArgNormal target Γ i32 d0) (hd1 : ArgNormal target Γ i32 d1)
    (hd2 : ArgNormal target Γ i32 d2) (hd3 : ArgNormal target Γ i32 d3) :
    let r := scalarShufd128 imm d0 d1 d2 d3
    ArgNormal target Γ i32 r.1 ∧ ArgNormal target Γ i32 r.2.1 ∧
    ArgNormal target Γ i32 r.2.2.1 ∧ ArgNormal target Γ i32 r.2.2.2 := by
  have hpick : ∀ k : Nat, ArgNormal target Γ i32
      (match k with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3) := by
    intro k
    cases k with
    | zero => exact hd0
    | succ k => cases k with
      | zero => exact hd1
      | succ k => cases k with
        | zero => exact hd2
        | succ _ => exact hd3
  exact ⟨hpick _, hpick _, hpick _, hpick _⟩

public theorem scalarBlendw128_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)} (imm : BitVec 8)
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32)
    (ha0 : ArgNormal target Γ i32 a0) (ha1 : ArgNormal target Γ i32 a1)
    (ha2 : ArgNormal target Γ i32 a2) (ha3 : ArgNormal target Γ i32 a3)
    (hb0 : ArgNormal target Γ i32 b0) (hb1 : ArgNormal target Γ i32 b1)
    (hb2 : ArgNormal target Γ i32 b2) (hb3 : ArgNormal target Γ i32 b3)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarBlendw128 imm a0 a1 a2 a3 b0 b1 b2 b3 k) Γ.length Δ.length).isLegal target Γ Δ =
      true :=
  (scalarBlendw128_bundle target imm).isLegal h32 (a0, a1, a2, a3, b0, b1, b2, b3, ())
    ⟨ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, trivial⟩
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun Γ' (r0, r1, r2, r3, ()) hExt ⟨hr0, hr1, hr2, hr3, _⟩ =>
      hk Γ' r0 r1 r2 r3 hExt hr0 hr1 hr2 hr3

public theorem scalarAlignr128_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
      (imm : BitVec 8)
    (h0 h1 h2 h3 l0 l1 l2 l3 : Arg K i32)
    (hh0 : ArgNormal target Γ i32 h0) (hh1 : ArgNormal target Γ i32 h1)
    (hh2 : ArgNormal target Γ i32 h2) (hh3 : ArgNormal target Γ i32 h3)
    (hl0 : ArgNormal target Γ i32 l0) (hl1 : ArgNormal target Γ i32 l1)
    (hl2 : ArgNormal target Γ i32 l2) (hl3 : ArgNormal target Γ i32 l3)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarAlignr128 imm h0 h1 h2 h3 l0 l1 l2 l3 k) Γ.length Δ.length).isLegal target Γ Δ =
      true := by
  have hleg8 : target.isLegalTy i8 = true := isLegalTy_bits h8
  dsimp only [scalarAlignr128]
  refine dwords4ToBytes16_isLegal target h8 h32 l0 l1 l2 l3 hl0 hl1 hl2 hl3 fun Γ1 lbs hExt1 hlbs =>
    ?_
  refine dwords4ToBytes16_isLegal target h8 h32 h0 h1 h2 h3 (hh0.mono hExt1) (hh1.mono hExt1)
    (hh2.mono hExt1) (hh3.mono hExt1) fun Γ2 hbs hExt2 hhbs => ?_
  have hExt12 := hExt1.trans hExt2
  refine bytes16ToDwords4_isLegal target h8 h32 _ ?_ fun Γ3 r0 r1 r2 r3 hExt3 hr0 hr1 hr2 hr3 =>
    hk Γ3 r0 r1 r2 r3 (hExt12.trans hExt3) hr0 hr1 hr2 hr3
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  by_cases h1 : i + imm.toNat < 16
  · rw [ite_eq_left h1]
    exact ArgNormal_getD_i8 target h8 lbs (fun x hx => (hlbs x hx).mono hExt2) _
  · rw [ite_eq_right h1]
    by_cases h2 : i + imm.toNat < 32
    · rw [ite_eq_left h2]
      exact ArgNormal_getD_i8 target h8 hbs hhbs _
    · rw [ite_eq_right h2]
      exact hleg8

private theorem scalarShufb128_muxBytes_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) {Γ : List (Ty × VarKind)} (idx : Arg K i8) :
    ∀ (bs : List (Arg K i8)) (j : Nat) {cont : Arg K i8 → Expr K KL rs},
      ArgNormal target Γ i8 idx → (∀ b ∈ bs, ArgNormal target Γ i8 b) →
      IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' i8 r) cont →
      (toTFlat (scalarShufb128.muxBytes idx bs j cont) Γ.length Δ.length).isLegal target Γ Δ = true
  | [], _, cont, _, _, hcont => by
    have hleg8 : target.isLegalTy i8 = true := isLegalTy_bits h8
    dsimp only [scalarShufb128.muxBytes]
    exact hcont Γ (.imm 0#8) (CtxExtends.refl Γ) hleg8
  | [b], _, cont, _, hbs, hcont => by
    dsimp only [scalarShufb128.muxBytes]
    exact hcont Γ b (CtxExtends.refl Γ) (hbs b List.mem_cons_self)
  | b :: b' :: bs, j, cont, hidx, hbs, hcont => by
    have hleg8 : target.isLegalTy i8 = true := isLegalTy_bits h8
    dsimp only [scalarShufb128.muxBytes]
    refine scalarShufb128_muxBytes_isLegal target h8 idx (b' :: bs) (j + 1) hidx
      (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) fun Γ1 rest hExt1 hrest => ?_
    refine isLegal_let_op2_normal target (.eq i8) idx (.imm _) _ rfl
      (isLegalOp_of_and2 h8 rfl rfl) (hidx.mono hExt1) hleg8 rfl ?_
    let Γ2 := (.bool, VarKind.normal) :: Γ1
    have hExt12 : CtxExtends Γ Γ2 := CtxExtends.cons' _ hExt1
    refine isLegal_let_op3_normal target (.select i8) (.var Γ1.length) b rest _ rfl
      (isLegalOp_of_decide h8 rfl) (ArgNormal.head target Γ1 rfl)
      ((hbs b List.mem_cons_self).mono hExt12) (hrest.mono (CtxExtends.cons _ _)) hleg8 ?_
    let Γ3 := (i8, VarKind.normal) :: Γ2
    exact hcont Γ3 (.var Γ2.length) (CtxExtends.cons' _ hExt12) (ArgNormal.head target Γ2 hleg8)

private theorem scalarShufb128_doBytes_isLegal_aux (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths)
    (k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) :
    ∀ (d i : Nat), 16 - i ≤ d →
      ∀ {Γ : List (Ty × VarKind)} (abs mbs acc : List (Arg K i8)),
        (∀ b ∈ abs, ArgNormal target Γ i8 b) → (∀ b ∈ mbs, ArgNormal target Γ i8 b) →
        (∀ b ∈ acc, ArgNormal target Γ i8 b) →
        (∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
          ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
          ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
          (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) →
        (toTFlat (scalarShufb128.doBytes k abs mbs i acc) Γ.length Δ.length).isLegal
          target Γ Δ = true
  | 0, i, hle, Γ, abs, mbs, acc, _, _, hacc, hk => by
    have hi : 16 ≤ i := by omega
    rw [scalarShufb128.doBytes.eq_1, ite_eq_left hi]
    exact bytes16ToDwords4_isLegal target h8 h32 acc hacc hk
  | d + 1, i, hle, Γ, abs, mbs, acc, habs, hmbs, hacc, hk => by
    rw [scalarShufb128.doBytes.eq_1]
    by_cases hi : 16 ≤ i
    · rw [ite_eq_left hi]
      exact bytes16ToDwords4_isLegal target h8 h32 acc hacc hk
    · rw [ite_eq_right hi]
      have hleg8 : target.isLegalTy i8 = true := isLegalTy_bits h8
      have hmb := ArgNormal_getD_i8 target h8 mbs hmbs i
      refine isLegal_let_op2_normal target (.slt i8) _ (.imm 0#8) _ rfl
        (isLegalOp_of_and2 h8 rfl rfl) hmb hleg8 rfl ?_
      let Γ1 := (.bool, VarKind.normal) :: Γ
      have hExt1 : CtxExtends Γ Γ1 := CtxExtends.cons _ _
      refine isLegal_let_op2_normal target (.and i8) _ (.imm 15#8) _ rfl
        (isLegalOp_of_decide h8 rfl) (hmb.mono hExt1) hleg8 hleg8 ?_
      let Γ2 := (i8, VarKind.normal) :: Γ1
      have hExt12 : CtxExtends Γ Γ2 := hExt1.trans (CtxExtends.cons _ _)
      refine scalarShufb128_muxBytes_isLegal target h8 (.var Γ1.length) abs 0
        (ArgNormal.head target Γ1 hleg8) (fun b hb => (habs b hb).mono hExt12)
        fun Γ3 sel hExt3 hsel => ?_
      have hExt13 : CtxExtends Γ Γ3 := hExt12.trans hExt3
      have hneg : ArgNormal target Γ3 .bool (.var Γ.length) :=
        (ArgNormal.head target Γ rfl).mono ((CtxExtends.cons (i8, VarKind.normal) Γ1).trans hExt3)
      refine isLegal_let_op3_normal target (.select i8) (.var Γ.length) (.imm 0#8) sel _ rfl
        (isLegalOp_of_decide h8 rfl) hneg hleg8 hsel hleg8 ?_
      let Γ4 := (i8, VarKind.normal) :: Γ3
      have hExt14 : CtxExtends Γ Γ4 := CtxExtends.cons' _ hExt13
      exact scalarShufb128_doBytes_isLegal_aux target h8 h32 k d (i + 1) (by omega) abs mbs
        (acc ++ [.var Γ3.length])
        (fun b hb => (habs b hb).mono hExt14) (fun b hb => (hmbs b hb).mono hExt14)
        (fun b hb => by
          rcases List.mem_append.1 hb with hm | hm
          · exact (hacc b hm).mono hExt14
          · cases hm with
            | head => exact ArgNormal.head target Γ3 hleg8
            | tail _ h => cases h)
        fun Γ' r0 r1 r2 r3 hExt' => hk Γ' r0 r1 r2 r3 (hExt14.trans hExt')

private theorem scalarShufb128_doBytes_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths)
    (k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) :
    ∀ {Γ : List (Ty × VarKind)} (abs mbs : List (Arg K i8)) (i : Nat) (acc : List (Arg K i8)),
      (∀ b ∈ abs, ArgNormal target Γ i8 b) → (∀ b ∈ mbs, ArgNormal target Γ i8 b) →
      (∀ b ∈ acc, ArgNormal target Γ i8 b) →
      (∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
        ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
        ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
        (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) →
      (toTFlat (scalarShufb128.doBytes k abs mbs i acc) Γ.length Δ.length).isLegal target Γ Δ = true
  | _, abs, mbs, i, acc, habs, hmbs, hacc, hk =>
    scalarShufb128_doBytes_isLegal_aux target h8 h32 k (16 - i) i (Nat.le_refl _) abs mbs acc
      habs hmbs hacc hk

public theorem scalarShufb128_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h8 : 8 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (a0 a1 a2 a3 m0 m1 m2 m3 : Arg K i32)
    (ha0 : ArgNormal target Γ i32 a0) (ha1 : ArgNormal target Γ i32 a1)
    (ha2 : ArgNormal target Γ i32 a2) (ha3 : ArgNormal target Γ i32 a3)
    (hm0 : ArgNormal target Γ i32 m0) (hm1 : ArgNormal target Γ i32 m1)
    (hm2 : ArgNormal target Γ i32 m2) (hm3 : ArgNormal target Γ i32 m3)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarShufb128 a0 a1 a2 a3 m0 m1 m2 m3 k) Γ.length Δ.length).isLegal target Γ Δ =
      true := by
  dsimp only [scalarShufb128]
  refine dwords4ToBytes16_isLegal target h8 h32 a0 a1 a2 a3 ha0 ha1 ha2 ha3 fun Γ1 abs hExt1 habs =>
    ?_
  refine dwords4ToBytes16_isLegal target h8 h32 m0 m1 m2 m3 (hm0.mono hExt1) (hm1.mono hExt1)
    (hm2.mono hExt1) (hm3.mono hExt1) fun Γ2 mbs hExt2 hmbs => ?_
  have hExt12 := hExt1.trans hExt2
  exact scalarShufb128_doBytes_isLegal target h8 h32 k abs mbs 0 []
    (fun b hb => (habs b hb).mono hExt2) hmbs (fun _ h => by cases h)
    fun Γ' r0 r1 r2 r3 hExt' => hk Γ' r0 r1 r2 r3 (hExt12.trans hExt')

section ShaIsLegal

public theorem scalarSha256rnds2_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 : Arg K i32)
    (hcd0 : ArgNormal target Γ i32 cd0) (hcd1 : ArgNormal target Γ i32 cd1)
    (hcd2 : ArgNormal target Γ i32 cd2) (hcd3 : ArgNormal target Γ i32 cd3)
    (hab0 : ArgNormal target Γ i32 ab0) (hab1 : ArgNormal target Γ i32 ab1)
    (hab2 : ArgNormal target Γ i32 ab2) (hab3 : ArgNormal target Γ i32 ab3)
    (hwk0 : ArgNormal target Γ i32 wk0) (hwk1 : ArgNormal target Γ i32 wk1)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarSha256rnds2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 k)
      Γ.length Δ.length).isLegal target Γ Δ = true :=
  have hz : ArgNormal target Γ i32 (.imm 0#32) := isLegalTy_bits h32
  (scalarSha256rnds2_bundle target).isLegal h32
    (cd0, cd1, cd2, cd3, ab0, ab1, ab2, ab3, wk0, wk1, .imm 0#32, .imm 0#32, ())
    ⟨hcd0, hcd1, hcd2, hcd3, hab0, hab1, hab2, hab3, hwk0, hwk1, hz, hz, trivial⟩
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun Γ' (r0, r1, r2, r3, ()) hExt ⟨hr0, hr1, hr2, hr3, _⟩ =>
      hk Γ' r0 r1 r2 r3 hExt hr0 hr1 hr2 hr3

public theorem scalarSha256msg1_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32)
    (ha0 : ArgNormal target Γ i32 a0) (ha1 : ArgNormal target Γ i32 a1)
    (ha2 : ArgNormal target Γ i32 a2) (ha3 : ArgNormal target Γ i32 a3)
    (hb0 : ArgNormal target Γ i32 b0)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarSha256msg1 a0 a1 a2 a3 b0 b1 b2 b3 k) Γ.length Δ.length).isLegal target Γ Δ =
      true :=
  have hz : ArgNormal target Γ i32 (.imm 0#32) := isLegalTy_bits h32
  (scalarSha256msg1_bundle target).isLegal h32
    (a0, a1, a2, a3, b0, .imm 0#32, .imm 0#32, .imm 0#32, ())
    ⟨ha0, ha1, ha2, ha3, hb0, hz, hz, hz, trivial⟩
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun Γ' (r0, r1, r2, r3, ()) hExt ⟨hr0, hr1, hr2, hr3, _⟩ =>
      hk Γ' r0 r1 r2 r3 hExt hr0 hr1 hr2 hr3

public theorem scalarSha256msg2_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (h32 : 32 ∈ target.bitWidths) {Γ : List (Ty × VarKind)}
    (s0 s1 s2 s3 w0 w1 w2 w3 : Arg K i32)
    (hs0 : ArgNormal target Γ i32 s0) (hs1 : ArgNormal target Γ i32 s1)
    (hs2 : ArgNormal target Γ i32 s2) (hs3 : ArgNormal target Γ i32 s3)
    (hw2 : ArgNormal target Γ i32 w2) (hw3 : ArgNormal target Γ i32 w3)
    {k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs}
    (hk : ∀ Γ' r0 r1 r2 r3, CtxExtends Γ Γ' →
      ArgNormal target Γ' i32 r0 → ArgNormal target Γ' i32 r1 →
      ArgNormal target Γ' i32 r2 → ArgNormal target Γ' i32 r3 →
      (toTFlat (k r0 r1 r2 r3) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (scalarSha256msg2 s0 s1 s2 s3 w0 w1 w2 w3 k) Γ.length Δ.length).isLegal target Γ Δ =
      true :=
  have hz : ArgNormal target Γ i32 (.imm 0#32) := isLegalTy_bits h32
  (scalarSha256msg2_bundle target).isLegal h32
    (s0, s1, s2, s3, .imm 0#32, .imm 0#32, w2, w3, ())
    ⟨hs0, hs1, hs2, hs3, hz, hz, hw2, hw3, trivial⟩
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun Γ' (r0, r1, r2, r3, ()) hExt ⟨hr0, hr1, hr2, hr3, _⟩ =>
      hk Γ' r0 r1 r2 r3 hExt hr0 hr1 hr2 hr3

end ShaIsLegal

private theorem legalSimdScalar128_goWords_isLegal (target : LegalTarget) {Δ : List (List Ty)}
  {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths) (t : Ty)
      (ht : target.supportsTy t = true)
    (on128 : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      Arg K i32 →
      (Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) → Expr K KL rs)
    (hon128 : ∀ {Γ' : List (Ty × VarKind)} (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32)
        (k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs),
      ArgNormal target Γ' i32 a0 → ArgNormal target Γ' i32 a1 → ArgNormal target Γ' i32 a2 →
        ArgNormal target Γ' i32 a3 →
      ArgNormal target Γ' i32 b0 → ArgNormal target Γ' i32 b1 → ArgNormal target Γ' i32 b2 →
        ArgNormal target Γ' i32 b3 →
      (∀ Γ'' r0 r1 r2 r3, CtxExtends Γ' Γ'' →
        ArgNormal target Γ'' i32 r0 → ArgNormal target Γ'' i32 r1 → ArgNormal target Γ'' i32 r2 →
          ArgNormal target Γ'' i32 r3 →
        (toTFlat (k r0 r1 r2 r3) Γ''.length Δ.length).isLegal target Γ'' Δ = true) →
      (toTFlat (on128 a0 a1 a2 a3 b0 b1 b2 b3 k) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (k : Tup (Arg K) (target.legalTys t) → Expr K KL rs) :
    ∀ {Γ : List (Ty × VarKind)} (wx wy acc : List (Arg K i64)),
      (∀ w ∈ wx, ArgNormal target Γ i64 w) → (∀ w ∈ wy, ArgNormal target Γ i64 w) →
      (∀ w ∈ acc, ArgNormal target Γ i64 w) →
      (∀ Γ' res, CtxExtends Γ Γ' → ArgsNormal target Γ' res →
        (toTFlat (k res) Γ'.length Δ.length).isLegal target Γ' Δ = true) →
      (toTFlat (legalSimdScalar128.goWords target on128 t k wx wy acc) Γ.length Δ.length).isLegal
        target Γ Δ = true
  | Γ, x0 :: x1 :: rxs, y0 :: y1 :: rys, acc, hwx, hwy, hacc, hk => by
    have h64 := valid_mem64 hv
    dsimp only [legalSimdScalar128.goWords]
    refine words2ToDwords4_isLegal target h32 h64 x0 x1
      (hwx x0 List.mem_cons_self) (hwx x1 (List.mem_cons_of_mem _ List.mem_cons_self))
      fun Γ1 a0 a1 a2 a3 hExt1 ha0 ha1 ha2 ha3 => ?_
    refine words2ToDwords4_isLegal target h32 h64 y0 y1
      ((hwy y0 List.mem_cons_self).mono hExt1)
      ((hwy y1 (List.mem_cons_of_mem _ List.mem_cons_self)).mono hExt1)
      fun Γ2 b0 b1 b2 b3 hExt2 hb0 hb1 hb2 hb3 => ?_
    have h12 := hExt1.trans hExt2
    refine hon128 a0 a1 a2 a3 b0 b1 b2 b3 _ (ha0.mono hExt2) (ha1.mono hExt2) (ha2.mono hExt2)
      (ha3.mono hExt2)
      hb0 hb1 hb2 hb3 fun Γ3 r0 r1 r2 r3 hExt3 hr0 hr1 hr2 hr3 => ?_
    refine dwords4ToWords2_isLegal target h32 h64 r0 r1 r2 r3 hr0 hr1 hr2 hr3 fun Γ4 w0 w1 hExt4 hw0
      hw1 => ?_
    have h14 := h12.trans (hExt3.trans hExt4)
    refine legalSimdScalar128_goWords_isLegal target hv h32 t ht on128 hon128 k rxs rys
      (acc ++ [w0, w1])
      (fun x hx => (hwx x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).mono h14)
      (fun y hy => (hwy y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))).mono h14)
      (fun w hw => by
        rcases List.mem_append.1 hw with hm | hm
        · exact (hacc w hm).mono h14
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact hw0
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact hw1
            · cases hm)
      (fun Γ' res hExt' => hk Γ' res (h14.trans hExt'))
  | Γ, [], wy, acc, _, _, hacc, hk => by
    dsimp only [legalSimdScalar128.goWords]
    refine unpackWords64ToLeaves_isLegal target hv acc hacc 0 t ht fun Γ1 fres hExt1 hfres => ?_
    exact packLeavesToLegal_isLegal target t fres hfres fun Γ2 res hExt2 =>
      hk Γ2 res (hExt1.trans hExt2)
  | Γ, [x0], wy, acc, _, _, hacc, hk => by
    dsimp only [legalSimdScalar128.goWords]
    refine unpackWords64ToLeaves_isLegal target hv acc hacc 0 t ht fun Γ1 fres hExt1 hfres => ?_
    exact packLeavesToLegal_isLegal target t fres hfres fun Γ2 res hExt2 =>
      hk Γ2 res (hExt1.trans hExt2)
  | Γ, x0 :: x1 :: rxs, [], acc, _, _, hacc, hk => by
    dsimp only [legalSimdScalar128.goWords]
    refine unpackWords64ToLeaves_isLegal target hv acc hacc 0 t ht fun Γ1 fres hExt1 hfres => ?_
    exact packLeavesToLegal_isLegal target t fres hfres fun Γ2 res hExt2 =>
      hk Γ2 res (hExt1.trans hExt2)
  | Γ, x0 :: x1 :: rxs, [y0], acc, _, _, hacc, hk => by
    dsimp only [legalSimdScalar128.goWords]
    refine unpackWords64ToLeaves_isLegal target hv acc hacc 0 t ht fun Γ1 fres hExt1 hfres => ?_
    exact packLeavesToLegal_isLegal target t fres hfres fun Γ2 res hExt2 =>
      hk Γ2 res (hExt1.trans hExt2)

public theorem legalSimdScalar128_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths)
    (on128 : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      Arg K i32 →
      (Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) → Expr K KL rs)
    (hon128 : ∀ {Γ' : List (Ty × VarKind)} (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32)
        (k : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs),
      ArgNormal target Γ' i32 a0 → ArgNormal target Γ' i32 a1 → ArgNormal target Γ' i32 a2 →
        ArgNormal target Γ' i32 a3 →
      ArgNormal target Γ' i32 b0 → ArgNormal target Γ' i32 b1 → ArgNormal target Γ' i32 b2 →
        ArgNormal target Γ' i32 b3 →
      (∀ Γ'' r0 r1 r2 r3, CtxExtends Γ' Γ'' →
        ArgNormal target Γ'' i32 r0 → ArgNormal target Γ'' i32 r1 → ArgNormal target Γ'' i32 r2 →
          ArgNormal target Γ'' i32 r3 →
        (toTFlat (k r0 r1 r2 r3) Γ''.length Δ.length).isLegal target Γ'' Δ = true) →
      (toTFlat (on128 a0 a1 a2 a3 b0 b1 b2 b3 k) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (t : Ty) {Γ : List (Ty × VarKind)} (ht : target.supportsTy t = true)
    (xs ys : Tup (Arg K) (target.legalTys t)) (hxs : ArgsNormal target Γ xs)
      (hys : ArgsNormal target Γ ys)
    {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalSimdScalar128 target on128 t xs ys k) Γ.length Δ.length).isLegal target Γ Δ =
      true := by
  dsimp only [legalSimdScalar128]
  refine splitLegalToLeaves_isLegal target t xs hxs fun Γ1 fx hExt1 hfx => ?_
  refine splitLegalToLeaves_isLegal target t ys (hys.mono hExt1) fun Γ2 fy hExt2 hfy => ?_
  have h12 := hExt1.trans hExt2
  refine packLeavesToWords64_isLegal target hv t ht fx (hfx.mono hExt2) fun Γ3 wx hExt3 hwx => ?_
  have h13 := h12.trans hExt3
  refine packLeavesToWords64_isLegal target hv t ht fy (hfy.mono hExt3) fun Γ4 wy hExt4 hwy => ?_
  have h14 := h13.trans hExt4
  exact legalSimdScalar128_goWords_isLegal target hv h32 t ht on128 hon128 k wx wy []
    (fun w hw => (hwx w hw).mono hExt4) hwy (fun _ h => by cases h)
    fun Γ' res hExt' => hk Γ' res (h14.trans hExt')


end LegalIsLegal

end LeanQbe.T
