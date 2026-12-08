module

public import AnnealQbe.CompileV1
public import LeanQbe.T.Wf
meta import LeanQbe.T.Native.Std3Guard

/-!
# Structural Well-Formedness & Call-Graph Acyclicity (`AnnealQbe.CompileV1Wf`)

Proves the three structural obligations of `LeanQbe.T.ModuleOk` for `compileProgV1`:
1. `M.namesNodup` from `stringsNodup`
2. `fn.Wf` (PHOAS parametricity) for every compiled function
3. `fn.callsOk` (callees-first acyclic call graph) from `checkOrderedBodiesV1`
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. `stringsNodup` & `memNat` helpers -/

public theorem stringsNodup_implies_nodup :
    ∀ {xs : List String}, stringsNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | s :: rest, h => by
    simp only [stringsNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, stringsNodup_implies_nodup h.2⟩
    intro hmem
    have hany : rest.any (· == s) = true := List.any_eq_true.mpr ⟨s, hmem, beq_self_eq_true s⟩
    rw [h.1] at hany
    cases hany

public theorem memNat_iff {x : Nat} : ∀ {xs : List Nat}, memNat x xs = true ↔ x ∈ xs
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, memNat_iff]

/-! ## 2. Repeat-signature label lookup parametricity -/

public theorem lookupRepLabel_mem_zip {L₁ L₂ : List Ty → Type} {ts : List Ty}
    {D : Ctx L₁ L₂} :
    ∀ (k : Nat) (Js₁ : Tup L₁ (List.replicate k ts)) (Js₂ : Tup L₂ (List.replicate k ts))
      (idx : Nat) (_hsub : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D),
      match lookupRepLabel k Js₁ idx, lookupRepLabel k Js₂ idx with
      | some j₁, some j₂ => ⟨ts, j₁, j₂⟩ ∈ D
      | none, none => True
      | _, _ => False
  | 0, (), (), _, _ => trivial
  | _ + 1, (j₁, _), (j₂, _), 0, hsub => hsub ⟨ts, j₁, j₂⟩ (List.mem_cons_self ..)
  | k + 1, (_, js₁), (_, js₂), idx + 1, hsub =>
      lookupRepLabel_mem_zip k js₁ js₂ idx (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

/-! ## 3. PHOAS `Wf` parametricity for `CompileV1` combinators -/

public theorem argRel_mono_wf {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hsub : ∀ x, x ∈ G → x ∈ G') {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    (h : ArgRel G t a₁ a₂) : ArgRel G' t a₁ a₂ := by
  cases h with
  | var hm => exact .var (hsub _ hm)
  | imm c => exact .imm c

private theorem letOp1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t r : Ty} (c : OpCode [t] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t}
    {k₁ : Arg V₁ r → Expr V₁ L₁ rs} {k₂ : Arg V₂ r → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂)
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r),
      Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ (.var v₁)) (k₂ (.var v₂))) :
    Wf G D (letOp1 c a₁ k₁) (letOp1 c a₂ k₂) :=
  .let_ (.mk c (.cons ha .nil)) (fun (v₁, ()) (v₂, ()) => hk v₁ v₂)

public theorem letOp2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u r : Ty} (c : OpCode [t, u] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {k₁ : Arg V₁ r → Expr V₁ L₁ rs} {k₂ : Arg V₂ r → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r),
      Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ (.var v₁)) (k₂ (.var v₂))) :
    Wf G D (letOp2 c a₁ b₁ k₁) (letOp2 c a₂ b₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb .nil))) (fun (v₁, ()) (v₂, ()) => hk v₁ v₂)

private theorem letOp2_2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u r1 r2 : Ty} (c : OpCode [t, u] [r1, r2])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {k₁ : Arg V₁ r1 → Arg V₁ r2 → Expr V₁ L₁ rs} {k₂ : Arg V₂ r1 → Arg V₂ r2 → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂)
    (hk : ∀ (v₁ : V₁ r1) (w₁ : V₁ r2) (v₂ : V₂ r1) (w₂ : V₂ r2),
      Wf (⟨r1, v₁, v₂⟩ :: ⟨r2, w₁, w₂⟩ :: G) D (k₁ (.var v₁) (.var w₁)) (k₂ (.var v₂) (.var w₂))) :
    Wf G D (letOp2_2 c a₁ b₁ k₁) (letOp2_2 c a₂ b₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb .nil))) (fun (v₁, w₁, ()) (v₂, w₂, ()) => hk v₁ w₁ v₂ w₂)

private theorem letOp3_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u w r : Ty} (c : OpCode [t, u, w] [r])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {d₁ : Arg V₁ w} {d₂ : Arg V₂ w}
    {k₁ : Arg V₁ r → Expr V₁ L₁ rs} {k₂ : Arg V₂ r → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂) (hd : ArgRel G w d₁ d₂)
    (hk : ∀ (v₁ : V₁ r) (v₂ : V₂ r),
      Wf (⟨r, v₁, v₂⟩ :: G) D (k₁ (.var v₁)) (k₂ (.var v₂))) :
    Wf G D (letOp3 c a₁ b₁ d₁ k₁) (letOp3 c a₂ b₂ d₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb (.cons hd .nil)))) (fun (v₁, ()) (v₂, ()) => hk v₁ v₂)

private theorem letOp3_2_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t u w r1 r2 : Ty} (c : OpCode [t, u, w] [r1, r2])
    {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} {b₁ : Arg V₁ u} {b₂ : Arg V₂ u}
    {d₁ : Arg V₁ w} {d₂ : Arg V₂ w}
    {k₁ : Arg V₁ r1 → Arg V₁ r2 → Expr V₁ L₁ rs} {k₂ : Arg V₂ r1 → Arg V₂ r2 → Expr V₂ L₂ rs}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G u b₁ b₂) (hd : ArgRel G w d₁ d₂)
    (hk : ∀ (v₁ : V₁ r1) (w₁ : V₁ r2) (v₂ : V₂ r1) (w₂ : V₂ r2),
      Wf (⟨r1, v₁, v₂⟩ :: ⟨r2, w₁, w₂⟩ :: G) D (k₁ (.var v₁) (.var w₁)) (k₂ (.var v₂) (.var w₂))) :
    Wf G D (letOp3_2 c a₁ b₁ d₁ k₁) (letOp3_2 c a₂ b₂ d₂ k₂) :=
  .let_ (.mk c (.cons ha (.cons hb (.cons hd .nil))))
    (fun (v₁, w₁, ()) (v₂, w₂, ()) => hk v₁ w₁ v₂ w₂)

private theorem evalConstAVal_rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) (c : ConstOperand) :
    match evalConstAVal (V := V₁) c, evalConstAVal (V := V₂) c with
    | some ⟨a₁, v₁⟩, some ⟨a₂, v₂⟩ => ∃ h : a₁ = a₂, AVal.rel G (h ▸ v₁) v₂
    | none, none => True
    | _, _ => False := by
  rcases c with ⟨ty, lit⟩
  unfold evalConstAVal
  cases ty <;> cases lit <;> dsimp only <;> try exact trivial
  · rename_i bits
    by_cases h0 : (bits.toNat == 0) = true
    · rw [ite_eq_left h0, ite_eq_left h0]
      exact ⟨rfl, AVal.rel.bool (ArgRel.imm (t := .bool) false)⟩
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : (bits.toNat == 1) = true
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact ⟨rfl, AVal.rel.bool (ArgRel.imm (t := .bool) true)⟩
      · rw [ite_eq_right h1, ite_eq_right h1]; trivial
  · rename_i w s bits
    cases hw : wBits w with
    | none => trivial
    | some n =>
      dsimp only
      by_cases hlt : bits.toNat < 2 ^ n
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        exact ⟨rfl, AVal.rel.int (ArgRel.imm (t := .bits n) (BitVec.ofNat n bits.toNat))⟩
      · rw [ite_eq_right hlt, ite_eq_right hlt]; trivial
  · exact ⟨rfl, .unit⟩
  · rename_i bits
    by_cases hc : (decide (bits.toNat < 2 ^ 32) && isUnicodeScalarC bits.toNat) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨rfl, AVal.rel.char (ArgRel.imm (t := i32) (BitVec.ofNat 32 bits.toNat))⟩
    · rw [ite_eq_right hc, ite_eq_right hc]; trivial
  · rename_i bits
    by_cases hc : ((bits.toNat == 255) || (bits.toNat == 0) || (bits.toNat == 1)) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨rfl, AVal.rel.ordering (ArgRel.imm (t := i8) (BitVec.ofNat 8 bits.toNat))⟩
    · rw [ite_eq_right hc, ite_eq_right hc]; trivial
  · rename_i ety bits
    cases hty : ATy.ofMirTy (.enum ety) with
    | none => trivial
    | some a =>
      cases a <;> try exact trivial
      rename_i ety' dn
      cases htr : ety.tagRepr with
      | zeroSized => trivial
      | scalar tagW tagS =>
        dsimp only
        cases hw : wBits tagW with
        | none => trivial
        | some tn =>
          dsimp only
          by_cases hlt : bits.toNat < 2 ^ tn
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            by_cases hm : listContainsNat (tagToDiscrNat tn tagS dn bits) ety'.discriminants = true
            · rw [ite_eq_left hm, ite_eq_left hm]
              exact ⟨rfl, AVal.rel.enumScalar
                (ArgRel.imm (t := .bits dn) (BitVec.ofNat dn (tagToDiscrNat tn tagS dn bits)))⟩
            · rw [ite_eq_right hm, ite_eq_right hm]; trivial
          · rw [ite_eq_right hlt, ite_eq_right hlt]; trivial
  · rename_i ety
    cases hty : ATy.ofMirTy (.enum ety) with
    | none => trivial
    | some a =>
      cases a <;> try exact trivial
      exact ⟨rfl, AVal.rel.enumZst⟩

public theorem evalOperandAVal_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {locals : List ATy}
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂) (opnd : Operand) :
    match evalOperandAVal e₁ opnd, evalOperandAVal e₂ opnd with
    | some ⟨a₁, v₁⟩, some ⟨a₂, v₂⟩ => ∃ h : a₁ = a₂, AVal.rel G (h ▸ v₁) v₂
    | none, none => True
    | _, _ => False := by
  cases opnd with
  | copy p | move p =>
    dsimp only [evalOperandAVal]
    by_cases hp : p.projection.isEmpty = true
    · simp only [hp, ↓reduceIte]; exact AEnv.rel_get? locals p.localId he
    · simp only [hp]; trivial
  | constant c => exact evalConstAVal_rel G c

public theorem jumpBlock_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJ : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂) (tgt : BasicBlockId) :
    Wf G D (jumpBlock (rs := rs) Js₁ tgt e₁) (jumpBlock Js₂ tgt e₂) := by
  unfold jumpBlock
  have hl := lookupRepLabel_mem_zip numBlocks Js₁ Js₂ tgt hJ
  cases h1 : lookupRepLabel numBlocks Js₁ tgt <;>
    cases h2 : lookupRepLabel numBlocks Js₂ tgt <;> simp [h1, h2] at hl ⊢
  · exact .hlt
  · exact .jump hl (AEnv.rel_pack he)

private theorem coerceShiftAmt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (nr nl : Nat)
    {r₁ : Arg V₁ (.bits nr)} {r₂ : Arg V₂ (.bits nr)} (hr : ArgRel G (.bits nr) r₁ r₂)
    {k₁ : Arg V₁ (.bits nl) → Expr V₁ L₁ rs} {k₂ : Arg V₂ (.bits nl) → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {a₁ a₂}, (∀ x, x ∈ G → x ∈ G') →
      ArgRel G' (.bits nl) a₁ a₂ → Wf G' D (k₁ a₁) (k₂ a₂)) :
    Wf G D (coerceShiftAmt nr nl r₁ k₁) (coerceShiftAmt nr nl r₂ k₂) := by
  unfold coerceShiftAmt
  by_cases h : nr = nl
  · subst h; simp only [↓reduceDIte]; exact hk (fun _ hx => hx) hr
  · simp only [h, ↓reduceDIte]
    by_cases hlt : nr < nl
    · simp only [hlt, ↓reduceIte]
      exact letOp1_wf (.zext nr nl) hr fun v₁ v₂ =>
        hk (fun _ hx => List.mem_cons_of_mem _ hx) (.var (List.mem_cons_self ..))
    · simp only [hlt, ↓reduceIte]
      exact letOp1_wf (.trunc nr nl) hr fun v₁ v₂ =>
        hk (fun _ hx => List.mem_cons_of_mem _ hx) (.var (List.mem_cons_self ..))

private theorem emitCmpOrdering_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (s : Bool)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ i8 → Expr V₁ L₁ rs} {k₂ : Arg V₂ i8 → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂}, (∀ x, x ∈ G → x ∈ G') →
      ArgRel G' i8 r₁ r₂ → Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (emitCmpOrdering n s a₁ b₁ k₁) (emitCmpOrdering n s a₂ b₂ k₂) := by
  unfold emitCmpOrdering
  refine letOp2_wf _ ha hb fun lt₁ lt₂ => ?_
  have h1 : ∀ x, x ∈ G → x ∈ ⟨.bool, lt₁, lt₂⟩ :: G := fun _ hx => List.mem_cons_of_mem _ hx
  refine letOp2_wf _ (argRel_mono_wf h1 ha) (argRel_mono_wf h1 hb) fun gt₁ gt₂ => ?_
  refine letOp3_wf (.select i8) (.var (List.mem_cons_self ..)) (.imm _) (.imm _) fun ge₁ ge₂ => ?_
  refine letOp3_wf (.select i8)
    (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (.imm _) (.var (List.mem_cons_self ..)) fun r₁ r₂ => ?_
  exact hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) (.var (List.mem_cons_self ..))

private theorem emitAddOv_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (s : Bool)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ (.bits n) → Arg V₁ .bool → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ (.bits n) → Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂ o₁ o₂}, (∀ x, x ∈ G → x ∈ G') →
      ArgRel G' (.bits n) r₁ r₂ → ArgRel G' .bool o₁ o₂ → Wf G' D (k₁ r₁ o₁) (k₂ r₂ o₂)) :
    Wf G D (emitAddOv n s a₁ b₁ k₁) (emitAddOv n s a₂ b₂ k₂) := by
  unfold emitAddOv
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact letOp3_2_wf (.addc n) ha hb (.imm _) fun r₁ o₁ r₂ o₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        (.var (List.mem_cons_self ..))
        (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | true =>
    simp only [↓reduceIte]
    refine letOp2_wf (.add (.bits n)) ha hb fun r₁ r₂ => ?_
    have h1 : ∀ x, x ∈ G → x ∈ ⟨.bits n, r₁, r₂⟩ :: G := fun _ hx => List.mem_cons_of_mem _ hx
    refine letOp2_wf (.xor (.bits n)) (argRel_mono_wf h1 ha) (.var (List.mem_cons_self ..))
      fun t1₁ t1₂ => ?_
    have h2 : ∀ x, x ∈ G → x ∈ ⟨.bits n, t1₁, t1₂⟩ :: ⟨.bits n, r₁, r₂⟩ :: G :=
      fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    refine letOp2_wf (.xor (.bits n)) (argRel_mono_wf h2 hb)
      (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..))) fun t2₁ t2₂ => ?_
    refine letOp2_wf (.and (.bits n))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (.var (List.mem_cons_self ..)) fun t3₁ t3₂ => ?_
    refine letOp2_wf (.cmp .slt (.bits n)) (.var (List.mem_cons_self ..)) (.imm _) fun o₁ o₂ => ?_
    exact hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
      (.var (List.mem_cons_self ..))

private theorem emitSubOv_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (s : Bool)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ (.bits n) → Arg V₁ .bool → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ (.bits n) → Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂ o₁ o₂}, (∀ x, x ∈ G → x ∈ G') →
      ArgRel G' (.bits n) r₁ r₂ → ArgRel G' .bool o₁ o₂ → Wf G' D (k₁ r₁ o₁) (k₂ r₂ o₂)) :
    Wf G D (emitSubOv n s a₁ b₁ k₁) (emitSubOv n s a₂ b₂ k₂) := by
  unfold emitSubOv
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact letOp3_2_wf (.subb n) ha hb (.imm _) fun r₁ o₁ r₂ o₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        (.var (List.mem_cons_self ..))
        (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | true =>
    simp only [↓reduceIte]
    refine letOp2_wf (.sub (.bits n)) ha hb fun r₁ r₂ => ?_
    have h1 : ∀ x, x ∈ G → x ∈ ⟨.bits n, r₁, r₂⟩ :: G := fun _ hx => List.mem_cons_of_mem _ hx
    refine letOp2_wf (.xor (.bits n)) (argRel_mono_wf h1 ha) (argRel_mono_wf h1 hb)
      fun t1₁ t1₂ => ?_
    have h2 : ∀ x, x ∈ G → x ∈ ⟨.bits n, t1₁, t1₂⟩ :: ⟨.bits n, r₁, r₂⟩ :: G :=
      fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    refine letOp2_wf (.xor (.bits n)) (argRel_mono_wf h2 ha)
      (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..))) fun t2₁ t2₂ => ?_
    refine letOp2_wf (.and (.bits n))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (.var (List.mem_cons_self ..)) fun t3₁ t3₂ => ?_
    refine letOp2_wf (.cmp .slt (.bits n)) (.var (List.mem_cons_self ..)) (.imm _) fun o₁ o₂ => ?_
    exact hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
      (.var (List.mem_cons_self ..))

private theorem emitMulOv_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (n : Nat) (s : Bool)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {k₁ : Arg V₁ (.bits n) → Arg V₁ .bool → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ (.bits n) → Arg V₂ .bool → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂ o₁ o₂}, (∀ x, x ∈ G → x ∈ G') →
      ArgRel G' (.bits n) r₁ r₂ → ArgRel G' .bool o₁ o₂ → Wf G' D (k₁ r₁ o₁) (k₂ r₂ o₂)) :
    Wf G D (emitMulOv n s a₁ b₁ k₁) (emitMulOv n s a₂ b₂ k₂) := by
  unfold emitMulOv
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine letOp2_2_wf (.umulw n) ha hb fun lo₁ hi₁ lo₂ hi₂ => ?_
    refine letOp2_wf (.cmp .ne (.bits n)) (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (.imm _) fun o₁ o₂ => ?_
    exact hk (fun _ hx =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (.var (List.mem_cons_self ..))
  | true =>
    simp only [↓reduceIte]
    refine letOp2_2_wf (.smulw n) ha hb fun lo₁ hi₁ lo₂ hi₂ => ?_
    refine letOp2_wf (.ashr (.bits n)) (.var (List.mem_cons_self ..)) (.imm _) fun se₁ se₂ => ?_
    refine letOp2_wf (.cmp .ne (.bits n))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (.var (List.mem_cons_self ..)) fun o₁ o₂ => ?_
    exact hk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
      (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (.var (List.mem_cons_self ..))

private theorem emitIntBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp) (w : IntWidth) (s : Bool) (n : Nat)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    (dstTy : ATy) {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitIntBinOp op w s n a₁ b₁ dstTy k₁) (emitIntBinOp op w s n a₂ b₂ dstTy k₂) := by
  unfold emitIntBinOp
  cases op <;> cases dstTy <;> dsimp only <;> try exact .hlt
  all_goals first
    | exact letOp2_wf _ ha hb fun r₁ r₂ =>
        hk (fun _ hx => List.mem_cons_of_mem _ hx) (.bool (.var (List.mem_cons_self ..)))
    | exact emitCmpOrdering_wf n s ha hb fun hsub hr => hk hsub (.ordering hr)
    | split
  all_goals first
    | exact .hlt
    | (rename_i h
       have hn : n = _ := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
       subst hn
       first
         | exact letOp2_wf _ ha hb fun r₁ r₂ =>
             hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
         | exact emitAddOv_wf n s ha hb fun hsub hr ho => hk hsub (.ovPair hr ho)
         | exact emitSubOv_wf n s ha hb fun hsub hr ho => hk hsub (.ovPair hr ho)
         | exact emitMulOv_wf n s ha hb fun hsub hr ho => hk hsub (.ovPair hr ho))

private theorem emitBoolBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    (dstTy : ATy) {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitBoolBinOp op a₁ b₁ dstTy k₁) (emitBoolBinOp op a₂ b₂ dstTy k₂) := by
  unfold emitBoolBinOp
  cases dstTy <;> dsimp only <;> try exact .hlt
  cases op <;> dsimp only <;> try exact .hlt
  all_goals
    exact letOp2_wf _ ha hb fun r₁ r₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ hx) (.bool (.var (List.mem_cons_self ..)))

private theorem emitCharBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp)
    {a₁ a₂ b₁ b₂} (ha : ArgRel G i32 a₁ a₂) (hb : ArgRel G i32 b₁ b₂)
    (dstTy : ATy) {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitCharBinOp op a₁ b₁ dstTy k₁) (emitCharBinOp op a₂ b₂ dstTy k₂) := by
  unfold emitCharBinOp
  cases op <;> cases dstTy <;> try exact .hlt
  all_goals first
    | exact letOp2_wf _ ha hb fun r₁ r₂ =>
        hk (fun _ hx => List.mem_cons_of_mem _ hx) (.bool (.var (List.mem_cons_self ..)))
    | exact emitCmpOrdering_wf 32 false ha hb fun hsub hr => hk hsub (.ordering hr)

private theorem emitShiftBinOp_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (op : BinOp) (wl : IntWidth) (sl : Bool) (nl nr : Nat)
    {a₁ a₂} (ha : ArgRel G (.bits nl) a₁ a₂) {b₁ b₂} (hb : ArgRel G (.bits nr) b₁ b₂)
    (dstTy : ATy) {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitShiftBinOp op wl sl nl nr a₁ b₁ dstTy k₁)
      (emitShiftBinOp op wl sl nl nr a₂ b₂ dstTy k₂) := by
  unfold emitShiftBinOp
  cases dstTy <;> try exact .hlt
  rename_i wd sd nd
  by_cases h : (intWidthEq wl wd && (sl == sd) && (nl == nd)) = true
  · simp only [h, ↓reduceDIte]
    have hn : nl = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
    subst hn
    refine coerceShiftAmt_wf nr nl hb fun hsub hamt => ?_
    exact letOp2_wf _ (argRel_mono_wf hsub ha) hamt fun r₁ r₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ (hsub _ hx)) (.int (.var (List.mem_cons_self ..)))
  · simp only [h]
    exact .hlt

private theorem emitIntCast_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {srcTy : ATy} {av₁ : AVal V₁ srcTy} {av₂ : AVal V₂ srcTy}
    (hav : AVal.rel G av₁ av₂) (dstTy : ATy)
    {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (emitIntCast av₁ dstTy k₁) (emitIntCast av₂ dstTy k₂) := by
  unfold emitIntCast
  cases hav <;> cases dstTy <;> try exact .hlt
  · rename_i h1 wd sd nd
    exact letOp1_wf (.ofBool nd) h1 fun r₁ r₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
  · rename_i h1
    exact letOp1_wf (.ofBool 32) h1 fun r₁ r₂ =>
      hk (fun _ hx => List.mem_cons_of_mem _ hx) (.char (.var (List.mem_cons_self ..)))
  · rename_i ws ss ns v₁ v₂ h1 wd sd nd
    by_cases h : ns = nd
    · subst h; simp only [↓reduceDIte]; exact hk (fun _ hx => hx) (.int h1)
    · simp only [h, ↓reduceDIte]
      by_cases hlt : ns < nd
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf _ h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf _ h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
  · rename_i ws ss ns v₁ v₂ h1
    by_cases h : ns = 32
    · subst h; simp only [↓reduceDIte]; exact hk (fun _ hx => hx) (.char h1)
    · simp only [h, ↓reduceDIte]
      by_cases hlt : ns < 32
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf (.zext ns 32) h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.char (.var (List.mem_cons_self ..)))
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf (.trunc ns 32) h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.char (.var (List.mem_cons_self ..)))
  · rename_i h1 wd sd nd
    by_cases h : 32 = nd
    · subst h; simp only [↓reduceDIte]; exact hk (fun _ hx => hx) (.int h1)
    · simp only [h, ↓reduceDIte]
      by_cases hlt : 32 < nd
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf (.zext 32 nd) h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
      · simp only [hlt, ↓reduceIte]
        exact letOp1_wf (.trunc 32 nd) h1 fun r₁ r₂ =>
          hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
  · rename_i h1
    exact hk (fun _ hx => hx) (.char h1)

public theorem compileRvalueV1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List ATy} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂)
    (dstTy : ATy) (rv : Rvalue)
    {k₁ : AVal V₁ dstTy → Expr V₁ L₁ rs} {k₂ : AVal V₂ dstTy → Expr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {v₁ v₂}, (∀ x, x ∈ G → x ∈ G') →
      AVal.rel G' v₁ v₂ → Wf G' D (k₁ v₁) (k₂ v₂)) :
    Wf G D (compileRvalueV1 e₁ dstTy rv k₁) (compileRvalueV1 e₂ dstTy rv k₂) := by
  unfold compileRvalueV1
  cases rv with
  | use opnd =>
    have ho := evalOperandAVal_rel he opnd
    cases h1 : evalOperandAVal e₁ opnd <;> cases h2 : evalOperandAVal e₂ opnd <;>
      simp only [h1, h2] at ho ⊢
    · exact .hlt
    · rename_i p1 p2
      rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
      obtain ⟨heqa, hav⟩ := ho
      cases heqa
      by_cases heq : a1.beq dstTy = true
      · simp only [heq, ↓reduceDIte]
        have h : a1 = dstTy := ATy.beq_iff.mp heq
        subst h
        exact hk (fun _ hx => hx) hav
      · simp only [heq]; exact .hlt
  | unaryOp uop opnd =>
    cases uop with
    | not =>
      have ho := evalOperandAVal_rel he opnd
      cases h1 : evalOperandAVal e₁ opnd <;> cases h2 : evalOperandAVal e₂ opnd <;>
        simp only [h1, h2] at ho ⊢
      · exact .hlt
      · rename_i p1 p2
        rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
        obtain ⟨heqa, hav⟩ := ho
        cases heqa
        cases hav <;> cases dstTy <;> try exact .hlt
        · rename_i harg
          exact letOp1_wf (.not .bool) harg fun r₁ r₂ =>
            hk (fun _ hx => List.mem_cons_of_mem _ hx) (.bool (.var (List.mem_cons_self ..)))
        · rename_i ws ss ns v₁ v₂ harg wd sd nd
          by_cases h : (intWidthEq ws wd && (ss == sd) && (ns == nd)) = true
          · simp only [h, ↓reduceDIte]
            have hn : ns = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
            subst hn
            exact letOp1_wf (.not (.bits ns)) harg fun r₁ r₂ =>
              hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
          · simp only [h]; exact .hlt
    | neg =>
      have ho := evalOperandAVal_rel he opnd
      cases h1 : evalOperandAVal e₁ opnd <;> cases h2 : evalOperandAVal e₂ opnd <;>
        simp only [h1, h2] at ho ⊢
      · exact .hlt
      · rename_i p1 p2
        rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
        obtain ⟨heqa, hav⟩ := ho
        cases heqa
        cases hav with
        | int harg =>
          rename_i ws ss ns v₁ v₂
          cases ss with
          | false => exact .hlt
          | true =>
            cases dstTy <;> dsimp only <;> try exact .hlt
            rename_i wd sd nd
            cases sd with
            | false => exact .hlt
            | true =>
              by_cases h : (intWidthEq ws wd && (ns == nd)) = true
              · simp only [h, ↓reduceDIte]
                have hn : ns = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
                subst hn
                exact letOp1_wf (.neg (.bits ns)) harg fun r₁ r₂ =>
                  hk (fun _ hx => List.mem_cons_of_mem _ hx) (.int (.var (List.mem_cons_self ..)))
              · simp only [h]; exact .hlt
        | unit | bool _ | char _ | ordering _ | enumZst | enumScalar _
        | ovPair _ _ | sliceRef _ _ => exact .hlt
    | ptrMetadata => exact .hlt
  | cast ck opnd castTy =>
    cases ck with
    | intToInt =>
      cases hct : ATy.ofMirTy castTy with
      | none => simp only [hct]; exact .hlt
      | some cTy =>
        simp only [hct]
        have ho := evalOperandAVal_rel he opnd
        cases h1 : evalOperandAVal e₁ opnd <;> cases h2 : evalOperandAVal e₂ opnd <;>
          simp only [h1, h2] at ho ⊢
        · exact .hlt
        · rename_i p1 p2
          rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
          obtain ⟨heqa, hav⟩ := ho
          cases heqa
          by_cases heq : cTy.beq dstTy = true
          · simp only [heq, ↓reduceIte]; exact emitIntCast_wf hav dstTy hk
          · simp only [heq]; exact .hlt
    | _ => exact .hlt
  | discriminant place =>
    by_cases hp : (!place.projection.isEmpty) = true
    · simp only [hp, ↓reduceIte]; exact .hlt
    · simp only [hp]
      have hg := AEnv.rel_get? locals place.localId he
      cases h1 : AEnv.get? e₁ place.localId <;> cases h2 : AEnv.get? e₂ place.localId <;>
        simp only [h1, h2] at hg ⊢
      · exact .hlt
      · rename_i p1 p2
        rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
        obtain ⟨heqa, hav⟩ := hg
        cases heqa
        cases hav <;> cases dstTy <;> try exact .hlt
        · rename_i v₁ v₂ harg wd sd nd
          cases wd <;> cases sd <;> cases nd <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          rename_i k; cases k <;> try exact .hlt
          exact hk (fun _ hx => hx) (.int harg)
        · rename_i ety dn d0 wd sd nd
          by_cases h :
              (intWidthEq ety.discrWidth wd && (ety.discrSigned == sd) && (dn == nd)) = true
          · simp only [h, ↓reduceIte]; exact hk (fun _ hx => hx) (.int (.imm _))
          · simp only [h]; exact .hlt
        · rename_i ety dn v₁ v₂ harg wd sd nd
          by_cases h :
              (intWidthEq ety.discrWidth wd && (ety.discrSigned == sd) && (dn == nd)) = true
          · simp only [h, ↓reduceDIte]
            have hn : dn = nd := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
            subst hn
            exact hk (fun _ hx => hx) (.int harg)
          · simp only [h]; exact .hlt
  | binaryOp op lhs rhs =>
    have hl := evalOperandAVal_rel he lhs
    have hr := evalOperandAVal_rel he rhs
    cases h1 : evalOperandAVal e₁ lhs <;> cases h2 : evalOperandAVal e₂ lhs <;>
      simp only [h1, h2] at hl ⊢
    · exact .hlt
    · rename_i pl1 pl2
      rcases pl1 with ⟨al1, vl1⟩; rcases pl2 with ⟨al2, vl2⟩
      obtain ⟨heql, havl⟩ := hl
      cases heql
      cases h3 : evalOperandAVal e₁ rhs <;> cases h4 : evalOperandAVal e₂ rhs <;>
        simp only [h3, h4] at hr ⊢
      · exact .hlt
      · rename_i pr1 pr2
        rcases pr1 with ⟨ar1, vr1⟩; rcases pr2 with ⟨ar2, vr2⟩
        obtain ⟨heqr, havr⟩ := hr
        cases heqr
        cases havl <;> cases havr <;> try exact .hlt
        · exact emitBoolBinOp_wf op ‹_› ‹_› dstTy hk
        · rename_i wl sl nl a₁ a₂ ha wr sr nr b₁ b₂ hb
          cases op
          case shl | shlUnchecked | shr | shrUnchecked =>
            exact emitShiftBinOp_wf _ wl sl nl nr ha hb dstTy hk
          all_goals
            by_cases h : (intWidthEq wl wr && (sl == sr) && (nl == nr)) = true
            · simp only [h, ↓reduceDIte]
              have hn : nr = nl := (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2).symm
              cases hn
              exact emitIntBinOp_wf _ wl sl nl ha hb dstTy hk
            · simp only [h]; exact .hlt
        · exact emitCharBinOp_wf op ‹_› ‹_› dstTy hk
  | _ => exact .hlt

private theorem packCallArgs_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {locals : List ATy}
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂) :
    ∀ (paramTys : List ATy) (args : List Operand),
      match packCallArgs e₁ paramTys args, packCallArgs e₂ paramTys args with
      | some p₁, some p₂ => TRel (ArgRel G) p₁ p₂
      | none, none => True
      | _, _ => False
  | [], [] => .nil
  | [], _ :: _ => trivial
  | _ :: _, [] => trivial
  | pTy :: restTys, opnd :: restOps => by
    dsimp only [packCallArgs]
    have ho := evalOperandAVal_rel he opnd
    have hr := packCallArgs_rel he restTys restOps
    cases h1 : evalOperandAVal e₁ opnd <;> cases h2 : evalOperandAVal e₂ opnd <;>
      simp only [h1, h2] at ho ⊢
    rename_i p1 p2
    rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
    obtain ⟨heqa, hav⟩ := ho
    cases heqa
    cases h3 : packCallArgs e₁ restTys restOps <;> cases h4 : packCallArgs e₂ restTys restOps <;>
      simp only [h3, h4] at hr ⊢
    by_cases hb : a1.beq pTy = true
    · simp only [hb, ↓reduceDIte]
      have h : a1 = pTy := ATy.beq_iff.mp hb
      subst h
      exact tupAppend_trel (AVal.rel_toTup hav) hr
    · simp only [hb]; trivial

private theorem emitSwitchInt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJ : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂)
    (otherwise : BasicBlockId) {a : ATy} {av₁ : AVal V₁ a} {av₂ : AVal V₂ a}
    (hav : AVal.rel G av₁ av₂) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)),
      Wf G D (emitSwitchInt (rs := rs) Js₁ e₁ otherwise av₁ branches)
        (emitSwitchInt Js₂ e₂ otherwise av₂ branches)
  | [] => jumpBlock_wf hJ he otherwise
  | (cb, tgt) :: rest => by
    cases hav with
    | int harg =>
      rename_i w s n v₁ v₂
      dsimp only [emitSwitchInt]
      by_cases hlt : cb.toNat < 2 ^ n
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        refine letOp2_wf (.cmp .eq _) harg (.imm _) fun b₁ b₂ => ?_
        have hsub : ∀ x, x ∈ G → x ∈ ⟨.bool, b₁, b₂⟩ :: G := fun _ hx => List.mem_cons_of_mem _ hx
        exact .jnz (.var (List.mem_cons_self ..))
          (jumpBlock_wf hJ (AEnv.rel_mono hsub he) tgt)
          (emitSwitchInt_wf hJ (AEnv.rel_mono hsub he) otherwise
            (.int (argRel_mono_wf hsub harg)) rest)
      · rw [ite_eq_right hlt, ite_eq_right hlt]; exact .hlt
    | bool harg =>
      dsimp only [emitSwitchInt]
      by_cases h0 : (cb.toNat == 0) = true
      · simp only [h0, ↓reduceIte]
        exact .jnz harg (emitSwitchInt_wf hJ he otherwise (.bool harg) rest)
          (jumpBlock_wf hJ he tgt)
      · simp only [h0]
        by_cases h1 : (cb.toNat == 1) = true
        · simp only [h1, ↓reduceIte]
          exact .jnz harg (jumpBlock_wf hJ he tgt)
            (emitSwitchInt_wf hJ he otherwise (.bool harg) rest)
        · simp only [h1]; exact .hlt
    | char harg =>
      dsimp only [emitSwitchInt]
      by_cases hc : (decide (cb.toNat < 2 ^ 32) && isUnicodeScalarC cb.toNat) = true
      · simp only [hc, ↓reduceIte]
        refine letOp2_wf (.cmp .eq i32) harg (.imm _) fun b₁ b₂ => ?_
        have hsub : ∀ x, x ∈ G → x ∈ ⟨.bool, b₁, b₂⟩ :: G := fun _ hx => List.mem_cons_of_mem _ hx
        exact .jnz (.var (List.mem_cons_self ..))
          (jumpBlock_wf hJ (AEnv.rel_mono hsub he) tgt)
          (emitSwitchInt_wf hJ (AEnv.rel_mono hsub he) otherwise
            (.char (argRel_mono_wf hsub harg)) rest)
      · simp only [hc]; exact .hlt
    | unit | ordering _ | enumZst | enumScalar _ | ovPair _ _ | sliceRef _ _ => exact .hlt

public theorem compileTermV1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJ : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D)
    {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals} (he : AEnv.rel G e₁ e₂)
    (term : TerminatorKind) :
    Wf G D (compileTermV1 (retTy := retTy) calleeTable Js₁ e₁ term)
      (compileTermV1 calleeTable Js₂ e₂ term) := by
  cases term with
  | goto tgt => exact jumpBlock_wf hJ he tgt
  | return_ =>
    dsimp only [compileTermV1]
    have hg := AEnv.rel_get? locals 0 he
    cases h1 : AEnv.get? e₁ 0 <;> cases h2 : AEnv.get? e₂ 0 <;> simp only [h1, h2] at hg ⊢
    · exact .hlt
    · rename_i p1 p2
      rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
      obtain ⟨heqa, hav⟩ := hg
      cases heqa
      by_cases heq : a1.beq retTy = true
      · simp only [heq, ↓reduceDIte]
        have h : a1 = retTy := ATy.beq_iff.mp heq
        subst h
        exact .ret (AVal.rel_toTup hav)
      · simp only [heq]; exact .hlt
  | unreachable => exact .hlt
  | assert _ _ _ tgt _ => exact jumpBlock_wf hJ he tgt
  | switchInt discr targets =>
    dsimp only [compileTermV1]
    have ho := evalOperandAVal_rel he discr
    cases h1 : evalOperandAVal e₁ discr <;> cases h2 : evalOperandAVal e₂ discr <;>
      simp only [h1, h2] at ho ⊢
    · exact .hlt
    · rename_i p1 p2
      rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
      obtain ⟨heqa, hav⟩ := ho
      cases heqa
      exact emitSwitchInt_wf hJ he targets.otherwise hav targets.branches
  | sysrootCall op args dst target _ =>
    cases target with
    | none => exact .hlt
    | some tgt =>
      dsimp only [compileTermV1]
      cases hp : dst.projection.isEmpty with
      | false => simp only [Bool.not_false, ↓reduceIte]; exact .hlt
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases args with
        | nil => exact .hlt
        | cons lhs rest =>
          cases rest with
          | nil => exact .hlt
          | cons rhs rest2 =>
            cases rest2 with
            | cons _ _ => exact .hlt
            | nil =>
              cases hw : wBits op.width with
              | none => exact .hlt
              | some n =>
                dsimp only
                have hl := evalOperandAVal_rel he lhs
                have hr := evalOperandAVal_rel he rhs
                cases h1 : evalOperandAVal e₁ lhs <;> cases h2 : evalOperandAVal e₂ lhs <;>
                  simp only [h1, h2] at hl ⊢
                · exact .hlt
                · rename_i pl1 pl2
                  rcases pl1 with ⟨al1, vl1⟩; rcases pl2 with ⟨al2, vl2⟩
                  obtain ⟨heql, havl⟩ := hl
                  cases heql
                  cases h3 : evalOperandAVal e₁ rhs <;> cases h4 : evalOperandAVal e₂ rhs <;>
                    simp only [h3, h4] at hr ⊢
                  · exact .hlt
                  · rename_i pr1 pr2
                    rcases pr1 with ⟨ar1, vr1⟩; rcases pr2 with ⟨ar2, vr2⟩
                    obtain ⟨heqr, havr⟩ := hr
                    cases heqr
                    cases havl <;> cases havr <;> dsimp only <;> try exact .hlt
                    rename_i wl sl nl a₁ a₂ ha wr sr nr b₁ b₂ hb
                    by_cases hc1 : (intWidthEq wl op.width && (sl == op.signed) && (nl == n)) = true
                    · simp only [hc1, ↓reduceDIte]
                      by_cases hc2 :
                          (intWidthEq wr op.width && (sr == op.signed) && (nr == n)) = true
                      · simp only [hc2, ↓reduceDIte]
                        have hnl : nl = n := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc1).2
                        have hnr : nr = n := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hc2).2
                        cases hnl; cases hnr
                        refine letOp2_wf _ ha hb fun r₁ r₂ => ?_
                        have hsub : ∀ x, x ∈ G → x ∈ ⟨.bits n, r₁, r₂⟩ :: G :=
                          fun _ hx => List.mem_cons_of_mem _ hx
                        have hs := AEnv.rel_set? locals dst.localId (AEnv.rel_mono hsub he)
                          (AVal.rel.int (w := op.width) (s := op.signed)
                            (.var (List.mem_cons_self ..)))
                        cases hs1 : AEnv.set? e₁ dst.localId (.int op.width op.signed n)
                            (.int (.var r₁)) <;>
                          cases hs2 : AEnv.set? e₂ dst.localId (.int op.width op.signed n)
                            (.int (.var r₂)) <;>
                          simp only [hs1, hs2] at hs ⊢
                        · exact .hlt
                        · exact jumpBlock_wf hJ hs tgt
                      · simp only [hc2]; exact .hlt
                    · simp only [hc1]; exact .hlt
  | call callee args dst target _ =>
    cases target with
    | none => exact .hlt
    | some tgt =>
      dsimp only [compileTermV1]
      cases hp : dst.projection.isEmpty with
      | false => simp only [Bool.not_false, ↓reduceIte]; exact .hlt
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hc : calleeTable callee with
        | none => exact .hlt
        | some csig =>
          dsimp only
          have hp2 := packCallArgs_rel he csig.paramTys args
          cases h1 : packCallArgs e₁ csig.paramTys args <;>
            cases h2 : packCallArgs e₂ csig.paramTys args <;> simp only [h1, h2] at hp2 ⊢
          · exact .hlt
          · refine .call csig.name hp2 fun r₁ r₂ => ?_
            have hsub : ∀ x, x ∈ G → x ∈ Tup.zip r₁ r₂ ++ G :=
              fun _ hx => List.mem_append_right _ hx
            have hrv : AVal.rel (Tup.zip r₁ r₂ ++ G) (AVal.ofTup csig.retTy r₁)
                (AVal.ofTup csig.retTy r₂) :=
              AVal.rel_ofTup csig.retTy r₁ r₂ (fun _ hx => List.mem_append_left _ hx)
            have hs := AEnv.rel_set? locals dst.localId (AEnv.rel_mono hsub he) hrv
            cases hs1 : AEnv.set? e₁ dst.localId csig.retTy (AVal.ofTup csig.retTy r₁) <;>
              cases hs2 : AEnv.set? e₂ dst.localId csig.retTy (AVal.ofTup csig.retTy r₂) <;>
              simp only [hs1, hs2] at hs ⊢
            · exact .hlt
            · exact jumpBlock_wf hJ hs tgt
  | _ => exact .hlt

private theorem compileStmtsV1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig) {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJ : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) (term : TerminatorKind) :
    ∀ (stmts : List StatementKind) {G : Ctx V₁ V₂} {e₁ : AEnv V₁ locals} {e₂ : AEnv V₂ locals},
      AEnv.rel G e₁ e₂ →
      Wf G D (compileStmtsV1 (retTy := retTy) calleeTable Js₁ term stmts e₁)
        (compileStmtsV1 calleeTable Js₂ term stmts e₂)
  | [], _, _, _, he => compileTermV1_wf calleeTable hJ he term
  | stmt :: rest, G, e₁, e₂, he => by
    cases stmt with
    | nop | storageLive _ | storageDead _ =>
      exact compileStmtsV1_wf calleeTable hJ term rest he
    | assign dst rv =>
      dsimp only [compileStmtsV1]
      cases hp : dst.projection.isEmpty with
      | false => simp only [Bool.not_false, ↓reduceIte]; exact .hlt
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hg := AEnv.rel_get? locals dst.localId he
        cases h1 : AEnv.get? e₁ dst.localId <;> cases h2 : AEnv.get? e₂ dst.localId <;>
          simp only [h1, h2] at hg ⊢
        · exact .hlt
        · rename_i p1 p2
          rcases p1 with ⟨a1, v1⟩; rcases p2 with ⟨a2, v2⟩
          obtain ⟨heqa, _⟩ := hg
          cases heqa
          refine compileRvalueV1_wf he a1 rv fun hsub hav => ?_
          have hs := AEnv.rel_set? locals dst.localId (AEnv.rel_mono hsub he) hav
          cases hs1 : AEnv.set? e₁ dst.localId a1 _ <;>
            cases hs2 : AEnv.set? e₂ dst.localId a1 _ <;> simp only [hs1, hs2] at hs ⊢
          · exact .hlt
          · exact compileStmtsV1_wf calleeTable hJ term rest hs
    | placeMention _ | unsupported => exact .hlt

private theorem compileBlocksV1_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {Js₁ : Tup L₁ (List.replicate numBlocks (flatTysList locals))}
    {Js₂ : Tup L₂ (List.replicate numBlocks (flatTysList locals))}
    (hJ : ∀ x, x ∈ Tup.zip Js₁ Js₂ → x ∈ D) :
    ∀ (bbs : List BasicBlock),
      WfB G D (compileBlocksV1 (retTy := retTy) calleeTable Js₁ bbs)
        (compileBlocksV1 calleeTable Js₂ bbs)
  | [] => .nil
  | bb :: rest =>
    .cons
      (fun st₁ st₂ =>
        compileStmtsV1_wf calleeTable hJ bb.terminator bb.statements
          (AEnv.rel_unpack locals st₁ st₂ (fun _ hx => List.mem_append_left _ hx)))
      (compileBlocksV1_wf calleeTable hJ rest)

public theorem initEntryEnv_rel {V₁ V₂ : Ty → Type}
    (retTy : ATy) (paramTys restTys : List ATy)
    (t₁ : Tup V₁ (flatTysList paramTys)) (t₂ : Tup V₂ (flatTysList paramTys)) :
    AEnv.rel (Tup.zip t₁ t₂) (initEntryEnv retTy paramTys restTys t₁)
      (initEntryEnv retTy paramTys restTys t₂) := by
  unfold initEntryEnv
  refine .cons (AVal.rel_default _ retTy) ?_
  have hgo : ∀ (ps : List ATy) (G : Ctx V₁ V₂) (a₁ : Tup V₁ (flatTysList ps))
      (a₂ : Tup V₂ (flatTysList ps)),
      (∀ x, x ∈ Tup.zip a₁ a₂ → x ∈ G) →
      AEnv.rel G (initEntryEnv.go restTys ps a₁) (initEntryEnv.go restTys ps a₂) := by
    intro ps
    induction ps with
    | nil =>
      intro G () () _
      exact AEnv.rel_defaultEnv G restTys
    | cons p ps ih =>
      intro G a₁ a₂ hsub
      dsimp only [initEntryEnv.go]
      have hzip := tupSplit_zip p.flatTys a₁ a₂
      refine .cons (AVal.rel_ofTup p _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_left _ hx))) ?_
      exact ih G _ _ (fun x hx => hsub x (hzip ▸ List.mem_append_right _ hx))
  exact hgo paramTys (Tup.zip t₁ t₂) t₁ t₂ (fun _ hx => hx)

/-- Every function compiled by `compileBodyFuncV1` satisfies PHOAS `Func.Wf`. -/
public theorem compileBodyFuncV1_wf (calleeTable : DefId → Option CalleeSig)
    (retTy : ATy) (paramTys restTys : List ATy) (bbs : List BasicBlock) :
    Func.Wf (compileBodyFuncV1 calleeTable retTy paramTys restTys bbs) := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  unfold compileBodyFuncV1
  refine .group
    (fun Js₁ Js₂ => compileBlocksV1_wf calleeTable (fun _ hx => List.mem_append_left _ hx) bbs)
    (fun Js₁ Js₂ => jumpBlock_wf (fun _ hx => List.mem_append_left _ hx)
      (initEntryEnv_rel retTy paramTys restTys xs₁ xs₂) 0)

/-! ## 4. Acyclic `callsOk` for `compileProgV1` -/

public theorem jumpBlock_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (tgt : BasicBlockId) (env : AEnv (fun _ => Unit) locals) :
    (jumpBlock (rs := rs) Js tgt env).callsOk allowed exits := by
  unfold jumpBlock
  cases lookupRepLabel numBlocks Js tgt <;> trivial

private theorem emitSwitchInt_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List ATy} {numBlocks : Nat}
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (env : AEnv (fun _ => Unit) locals) (otherwise : BasicBlockId)
    {a : ATy} (av : AVal (fun _ => Unit) a) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)),
      (emitSwitchInt (rs := rs) Js env otherwise av branches).callsOk allowed exits
  | [] => jumpBlock_callsOk Js otherwise env
  | (cb, tgt) :: rest => by
    cases av with
    | int dv =>
      rename_i w s n
      dsimp only [emitSwitchInt]
      by_cases h : cb.toNat < 2 ^ n
      · rw [ite_eq_left h]
        exact ⟨jumpBlock_callsOk Js tgt env, emitSwitchInt_callsOk Js env otherwise (.int dv) rest⟩
      · rw [ite_eq_right h]; trivial
    | bool dv =>
      dsimp only [emitSwitchInt]
      by_cases h0 : (cb.toNat == 0) = true
      · simp only [h0, ↓reduceIte]
        exact ⟨emitSwitchInt_callsOk Js env otherwise (.bool dv) rest, jumpBlock_callsOk Js tgt env⟩
      · simp only [h0]
        by_cases h1 : (cb.toNat == 1) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨jumpBlock_callsOk Js tgt env,
            emitSwitchInt_callsOk Js env otherwise (.bool dv) rest⟩
        · simp only [h1]; trivial
    | char dv =>
      dsimp only [emitSwitchInt]
      by_cases hc : (decide (cb.toNat < 2 ^ 32) && isUnicodeScalarC cb.toNat) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨jumpBlock_callsOk Js tgt env, emitSwitchInt_callsOk Js env otherwise (.char dv) rest⟩
      · simp only [hc]; trivial
    | unit | ordering _ | enumZst | enumScalar _ | ovPair _ _ | sliceRef _ _ => trivial

private theorem emitIntBinOp_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (op : BinOp) (w : IntWidth) (s : Bool) (n : Nat)
    (a b : Arg (fun _ => Unit) (.bits n)) (dstTy : ATy)
    {k : AVal (fun _ => Unit) dstTy → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ av, (k av).callsOk allowed exits) :
    (emitIntBinOp op w s n a b dstTy k).callsOk allowed exits := by
  unfold emitIntBinOp
  cases op <;> cases dstTy <;> dsimp only <;> try trivial
  all_goals first | exact hk _ | split
  all_goals first
    | trivial
    | exact hk _
    | (unfold emitAddOv; cases s <;> exact hk _)
    | (unfold emitSubOv; cases s <;> exact hk _)
    | (unfold emitMulOv; cases s <;> exact hk _)

public theorem compileRvalueV1_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {locals : List ATy} (env : AEnv (fun _ => Unit) locals) (dstTy : ATy) (rv : Rvalue)
    {k : AVal (fun _ => Unit) dstTy → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ av, (k av).callsOk allowed exits) :
    (compileRvalueV1 env dstTy rv k).callsOk allowed exits := by
  unfold compileRvalueV1
  cases rv with
  | use opnd =>
    cases h : evalOperandAVal env opnd with
    | none => simp only [h]; trivial
    | some p =>
      simp only [h]
      split
      · exact hk _
      · trivial
  | unaryOp uop opnd =>
    cases uop with
    | not =>
      dsimp only
      cases evalOperandAVal env opnd with
      | none => trivial
      | some p =>
        rcases p with ⟨a, av⟩
        cases av <;> cases dstTy <;> dsimp only <;> try trivial
        · exact hk _
        · split
          · exact hk _
          · trivial
    | neg =>
      dsimp only
      cases evalOperandAVal env opnd with
      | none => trivial
      | some p =>
        rcases p with ⟨a, av⟩
        cases av with
        | int v =>
          rename_i ws ss ns
          cases ss with
          | false => trivial
          | true =>
            cases dstTy <;> dsimp only <;> try trivial
            rename_i wd sd nd
            cases sd with
            | false => trivial
            | true =>
              dsimp only
              by_cases h : (intWidthEq ws wd && (ns == nd)) = true
              · rw [dite_eq_left h]; exact hk _
              · rw [dite_eq_right h]; trivial
        | unit | bool _ | char _ | ordering _ | enumZst | enumScalar _
        | ovPair _ _ | sliceRef _ _ => trivial
    | ptrMetadata => trivial
  | cast ck opnd castTy =>
    cases ck with
    | intToInt =>
      dsimp only
      cases ATy.ofMirTy castTy with
      | none => trivial
      | some cTy =>
        cases evalOperandAVal env opnd with
        | none => trivial
        | some p =>
          rcases p with ⟨a, av⟩
          dsimp only
          by_cases heq : cTy.beq dstTy = true
          · simp only [heq, ↓reduceIte]
            unfold emitIntCast
            cases av <;> cases dstTy <;> dsimp only <;> try trivial
            · exact hk _
            · exact hk _
            · split
              · exact hk _
              · split <;> exact hk _
            · split
              · exact hk _
              · split <;> exact hk _
            · split
              · exact hk _
              · split <;> exact hk _
            · exact hk _
          · simp only [heq]; trivial
    | _ => trivial
  | discriminant place =>
    dsimp only
    split
    · trivial
    · cases AEnv.get? env place.localId with
      | none => trivial
      | some p =>
        rcases p with ⟨a, av⟩
        cases av <;> cases dstTy <;> dsimp only <;> try trivial
        · rename_i v wd sd nd
          cases wd <;> cases sd <;> cases nd <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          rename_i m; cases m <;> try trivial
          exact hk _
        · split
          · exact hk _
          · trivial
        · split
          · exact hk _
          · trivial
  | binaryOp op lhs rhs =>
    cases h1 : evalOperandAVal env lhs with
    | none => simp only [h1]; trivial
    | some pl =>
      cases h2 : evalOperandAVal env rhs with
      | none => simp only [h1, h2]; trivial
      | some pr =>
        simp only [h1, h2]
        rcases pl with ⟨al, avl⟩; rcases pr with ⟨ar, avr⟩
        cases avl <;> cases avr <;> dsimp only <;> try trivial
        · unfold emitBoolBinOp
          cases dstTy <;> dsimp only <;> try trivial
          cases op <;> dsimp only <;> try trivial
          all_goals exact hk _
        · rename_i wl sl nl a wr sr nr b
          cases op <;> dsimp only
          case shl | shlUnchecked | shr | shrUnchecked =>
            unfold emitShiftBinOp
            cases dstTy <;> dsimp only <;> try trivial
            split
            · unfold coerceShiftAmt
              split
              · exact hk _
              · split <;> exact hk _
            · trivial
          all_goals
            split
            · exact emitIntBinOp_callsOk _ wl sl nl a _ dstTy hk
            · trivial
        · unfold emitCharBinOp
          cases op <;> cases dstTy <;> dsimp only <;> try trivial
          all_goals exact hk _
  | _ => trivial

public theorem compileTermV1_callsOk {allowed : List SigEntry} {exits : List Sym}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (allowedIds : List DefId)
    (hcallSig : ∀ id csig, memNat id allowedIds = true → calleeTable id = some csig →
      (csig.name, flatTysList csig.paramTys, csig.retTy.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (env : AEnv (fun _ => Unit) locals) (term : TerminatorKind)
    (htok : termCallsIn allowedIds term = true) :
    (compileTermV1 (retTy := retTy) calleeTable Js env term).callsOk allowed exits := by
  cases term with
  | goto tgt => exact jumpBlock_callsOk Js tgt env
  | return_ =>
    dsimp only [compileTermV1]
    cases AEnv.get? env 0 with
    | none => trivial
    | some p =>
      rcases p with ⟨a0, av0⟩
      dsimp only
      split <;> trivial
  | unreachable => trivial
  | assert _ _ _ tgt _ => exact jumpBlock_callsOk Js tgt env
  | switchInt discr targets =>
    dsimp only [compileTermV1]
    cases evalOperandAVal env discr with
    | none => trivial
    | some p => exact emitSwitchInt_callsOk Js env targets.otherwise p.2 targets.branches
  | sysrootCall op args dst target _ =>
    cases target with
    | none => trivial
    | some tgt =>
      dsimp only [compileTermV1]
      split
      · trivial
      · cases args with
        | nil => trivial
        | cons lhs rest =>
          cases rest with
          | nil => trivial
          | cons rhs rest2 =>
            cases rest2 with
            | cons _ _ => trivial
            | nil =>
              cases wBits op.width with
              | none => trivial
              | some n =>
                dsimp only
                cases evalOperandAVal env lhs with
                | none => trivial
                | some pl =>
                  cases evalOperandAVal env rhs with
                  | none => trivial
                  | some pr =>
                    rcases pl with ⟨al, avl⟩; rcases pr with ⟨ar, avr⟩
                    cases avl <;> cases avr <;> dsimp only <;> try trivial
                    split
                    · split
                      · dsimp only [letOp2, Expr.callsOk]
                        cases AEnv.set? env dst.localId _ _ with
                        | none => trivial
                        | some env' => exact jumpBlock_callsOk Js tgt env'
                      · trivial
                    · trivial
  | call callee args dst target _ =>
    cases target with
    | none => simp [termCallsIn] at htok
    | some tgt =>
      simp only [termCallsIn, Bool.and_eq_true] at htok
      dsimp only [compileTermV1]
      split
      · trivial
      · cases hc : calleeTable callee with
        | none => trivial
        | some csig =>
          dsimp only
          cases packCallArgs env csig.paramTys args with
          | none => trivial
          | some packed =>
            dsimp only
            refine ⟨hcallSig callee csig htok.1.1 hc, ?_⟩
            dsimp only
            cases AEnv.set? env dst.localId csig.retTy _ with
            | none => trivial
            | some env' => exact jumpBlock_callsOk Js tgt env'
  | _ => trivial

private theorem compileStmtsV1_callsOk {allowed : List SigEntry} {exits : List Sym}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (allowedIds : List DefId)
    (hcallSig : ∀ id csig, memNat id allowedIds = true → calleeTable id = some csig →
      (csig.name, flatTysList csig.paramTys, csig.retTy.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals)))
    (term : TerminatorKind) (htok : termCallsIn allowedIds term = true) :
    ∀ (stmts : List StatementKind) (env : AEnv (fun _ => Unit) locals),
      (compileStmtsV1 (retTy := retTy) calleeTable Js term stmts env).callsOk allowed exits
  | [], env => compileTermV1_callsOk calleeTable allowedIds hcallSig Js env term htok
  | stmt :: rest, env => by
    cases stmt with
    | nop | storageLive _ | storageDead _ =>
      exact compileStmtsV1_callsOk calleeTable allowedIds hcallSig Js term htok rest env
    | assign dst rv =>
      dsimp only [compileStmtsV1]
      split
      · trivial
      · cases AEnv.get? env dst.localId with
        | none => trivial
        | some p =>
          refine compileRvalueV1_callsOk env p.1 rv fun av => ?_
          cases AEnv.set? env dst.localId p.1 av with
          | none => trivial
          | some env' =>
            exact compileStmtsV1_callsOk calleeTable allowedIds hcallSig Js term htok rest env'
    | placeMention _ | unsupported => trivial

private theorem compileBlocksV1_callsOk {allowed : List SigEntry} {exits : List Sym}
    {locals : List ATy} {retTy : ATy} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (allowedIds : List DefId)
    (hcallSig : ∀ id csig, memNat id allowedIds = true → calleeTable id = some csig →
      (csig.name, flatTysList csig.paramTys, csig.retTy.flatTys) ∈ allowed)
    (Js : Tup (fun _ => Unit) (List.replicate numBlocks (flatTysList locals))) :
    ∀ (bbs : List BasicBlock),
      bbs.all (fun bb => termCallsIn allowedIds bb.terminator) = true →
      (compileBlocksV1 (retTy := retTy) calleeTable Js bbs).callsOk allowed exits
  | [], _ => trivial
  | bb :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact ⟨compileStmtsV1_callsOk calleeTable allowedIds hcallSig Js bb.terminator hall.1
        bb.statements _,
      compileBlocksV1_callsOk calleeTable allowedIds hcallSig Js rest hall.2⟩

/-- Every compiled function satisfies `Fn.callsOk` against its allowed callee signature table. -/
public theorem compileParsedBodyV1_callsOk {allowed : List SigEntry} {exits : List Sym}
    (calleeTable : DefId → Option CalleeSig)
    (allowedIds : List DefId)
    (hcallSig : ∀ id csig, memNat id allowedIds = true → calleeTable id = some csig →
      (csig.name, flatTysList csig.paramTys, csig.retTy.flatTys) ∈ allowed)
    (pb : ParsedBodyV1)
    (hbody : bodyCallsOnlyIn allowedIds pb.locals pb.body = true) :
    (compileParsedBodyV1 calleeTable pb).callsOk allowed exits := by
  have hall : pb.body.basicBlocks.all (fun bb => termCallsIn allowedIds bb.terminator) = true := by
    rw [List.all_eq_true]
    intro bb hmem
    unfold bodyCallsOnlyIn at hbody
    have hbb := (List.all_eq_true.mp hbody) bb hmem
    simp only [Bool.and_eq_true] at hbb
    exact hbb.2
  exact ⟨compileBlocksV1_callsOk calleeTable allowedIds hcallSig _ pb.body.basicBlocks hall,
    jumpBlock_callsOk _ 0 _⟩

#assert_std3 stringsNodup_implies_nodup
#assert_std3 compileBodyFuncV1_wf
#assert_std3 compileParsedBodyV1_callsOk

end AnnealQbe
