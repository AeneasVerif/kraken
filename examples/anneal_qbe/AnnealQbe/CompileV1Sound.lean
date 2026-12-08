module

public import AnnealQbe.TermExtract
public import AnnealQbe.FrameStackV1
public import AnnealQbe.CompileV1Wf
public import AnnealQbe.CompileV1EvalSound
meta import LeanQbe.T.Native.Std3Guard

/-!
# Once-and-for-All Profile v1 Soundness (`AnnealQbe.CompileV1Sound`)

Proves that every `LeanQbe.T.Module` produced by `compileProgV1` satisfies
`LeanQbe.T.ModuleOk (annealEnvV1 p) M`, and bridges Anneal's `BodyContractSatisfied`
into `annealEnvV1 p` via deterministic step-count extraction (`<= std3`).
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Profile v1 Specification & Parsing Invariants -/

/-- Behavioral specification of a compiled Profile v1 body `pb` in program `p`. -/
@[expose] public def annealSpecV1 (p : Program) (pb : ParsedBodyV1) :
    Tup QVal (flatTysList pb.paramTys) → Mem 64 → Post pb.retTy.flatTys → XPost → Prop :=
  fun xs m Q _X =>
    ∃ (argVals : List MVal) (N : Nat) (retVal : MVal) (mem0 : MemoryState) (cm : CallerMemory),
      ValsRelV1 pb.paramTys argVals xs ∧
      runDetSteps p {
        frames := [{
          defId := pb.defId
          blockIdx := 0
          stmtIdx := 0
          locals := initLocalsLoop pb.body argVals 0 pb.body.locals
        }]
        callerMem := cm
        mem := mem0
      } N = .done (.returned ⟨retVal, cm⟩) ∧
      (∀ rv, ValRelV1 pb.retTy retVal rv → Q rv m)

/-- Global LeanQbe environment induced by a Profile v1 Anneal `Program`. -/
@[expose] public def annealEnvV1 (p : Program) : Env :=
  fun f as bs xs m Q X =>
    ∃ (defId : DefId) (body : Body) (pb : ParsedBodyV1),
      Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
      parseBodyV1 defId body = some pb ∧
      pb.body.identity = f ∧
      ∃ (ha : flatTysList pb.paramTys = as) (hr : pb.retTy.flatTys = bs),
        annealSpecV1 p pb (ha ▸ xs) m (fun r m' => Q (hr ▸ r) m') X

private theorem parseLocalsV1_sound :
    ∀ {tys : List MirTy} {as : List ATy},
      parseLocalsV1 tys = some as →
      as.map ATy.toMirTy = tys ∧ ∀ a, a ∈ as → a.wf ∧ a.isV1 = true
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by cases h
  | ty :: rest, as, h => by
    unfold parseLocalsV1 at h
    cases ho : ATy.ofMirTy ty with
    | none => rw [ho] at h; cases h
    | some a =>
      rw [ho] at h
      cases hr : parseLocalsV1 rest with
      | none => rw [hr] at h; cases h
      | some as' =>
        rw [hr] at h; dsimp only at h
        cases hv : a.isV1 with
        | false => rw [hv] at h; cases h
        | true =>
          rw [hv] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
          have ⟨htm, hwf⟩ := ATy.ofMirTy_sound ho
          have ⟨hmap, hall⟩ := parseLocalsV1_sound hr
          refine ⟨by simp [htm, hmap], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨hwf, hv⟩
          · exact hall x hmem

private theorem parseBodyV1_sound {defId : DefId} {b : Body} {pb : ParsedBodyV1}
    (h : parseBodyV1 defId b = some pb) :
    pb.defId = defId ∧ pb.body = b ∧ pb.locals.map ATy.toMirTy = b.locals ∧
    (∀ a, a ∈ pb.locals → a.wf ∧ a.isV1 = true) ∧
    pb.paramTys.length = b.argumentCount ∧
    b.argumentCount < b.locals.length ∧
    b.basicBlocks.isEmpty = false := by
  unfold parseBodyV1 at h
  by_cases hbad : (b.isExternal || b.basicBlocks.isEmpty || b.identity.isEmpty ||
      !(b.argumentCount < b.locals.length)) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    have hnb : b.basicBlocks.isEmpty = false := by
      cases he : b.basicBlocks.isEmpty
      · rfl
      · exfalso; apply hbad; simp [he]
    have hlt : b.argumentCount < b.locals.length := by
      by_cases h0 : b.argumentCount < b.locals.length
      · exact h0
      · exfalso; apply hbad; simp [h0]
    cases hp : parseLocalsV1 b.locals with
    | none => rw [hp] at h; cases h
    | some ls =>
      rw [hp] at h
      cases ls with
      | nil => cases h
      | cons rTy tail =>
        simp only [Option.some.injEq] at h; subst h
        have ⟨hmap, hall⟩ := parseLocalsV1_sound hp
        have hlen : tail.length = b.locals.length - 1 := by
          have := congrArg List.length hmap
          simp only [List.length_map, List.length_cons] at this
          omega
        have htakeDrop : tail.take b.argumentCount ++ tail.drop b.argumentCount = tail :=
          List.take_append_drop _ _
        refine ⟨rfl, rfl, ?_, ?_, ?_, hlt, hnb⟩
        · dsimp only [ParsedBodyV1.locals]; rw [htakeDrop]; exact hmap
        · intro a ha; dsimp only [ParsedBodyV1.locals] at ha; rw [htakeDrop] at ha; exact hall a ha
        · rw [List.length_take]; omega

private theorem parseAllBodiesV1_go_sound :
    ∀ (idx : Nat) (bodies : List Body) (pbs : List ParsedBodyV1),
      parseAllBodiesV1.go idx bodies = some pbs →
      (∀ pb, pb ∈ pbs →
        idx ≤ pb.defId ∧
        Trusted.MirSemantics.getElem? bodies (pb.defId - idx) = some pb.body ∧
        parseBodyV1 pb.defId pb.body = some pb) ∧
      (∀ pb1 pb2, pb1 ∈ pbs → pb2 ∈ pbs → pb1.defId = pb2.defId → pb1 = pb2)
  | _, [], pbs, h => by
    cases h
    exact ⟨(fun _ hm => nomatch hm), (fun _ _ hm _ _ => nomatch hm)⟩
  | idx, b :: rest, pbs, h => by
    unfold parseAllBodiesV1.go at h
    cases hb : parseBodyV1 idx b with
    | none => rw [hb] at h; cases h
    | some pb0 =>
      rw [hb] at h
      cases hr : parseAllBodiesV1.go (idx + 1) rest with
      | none => rw [hr] at h; cases h
      | some pbs' =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        have h0s := parseBodyV1_sound hb
        have h0id : pb0.defId = idx := h0s.1
        have h0b : pb0.body = b := h0s.2.1
        have ⟨hmemR, huniqR⟩ := parseAllBodiesV1_go_sound (idx + 1) rest pbs' hr
        refine ⟨fun pb hmem => ?_, fun pb1 pb2 h1 h2 heq => ?_⟩
        · rcases List.mem_cons.mp hmem with rfl | hm
          · refine ⟨by rw [h0id]; exact Nat.le_refl _, ?_, by rw [h0id, h0b]; exact hb⟩
            rw [h0id, Nat.sub_self]; exact congrArg some h0b.symm
          · have ⟨hle, hget, hpb⟩ := hmemR pb hm
            refine ⟨Nat.le_trans (Nat.le_succ _) hle, ?_, hpb⟩
            have hsub : pb.defId - idx = (pb.defId - (idx + 1)) + 1 := by
              rw [Nat.sub_succ]
              exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hle)).symm
            rw [hsub]; exact hget
        · rcases List.mem_cons.mp h1 with rfl | hm1 <;>
          rcases List.mem_cons.mp h2 with rfl | hm2
          · rfl
          · exfalso; have ⟨hle, _, _⟩ := hmemR pb2 hm2
            have heq0 : pb2.defId = idx := heq.symm.trans h0id
            rw [heq0] at hle; exact Nat.not_succ_le_self idx hle
          · exfalso; have ⟨hle, _, _⟩ := hmemR pb1 hm1
            have heq0 : pb1.defId = idx := heq.trans h0id
            rw [heq0] at hle; exact Nat.not_succ_le_self idx hle
          · exact huniqR pb1 pb2 hm1 hm2 heq

private theorem findParsedV1_mem {pbs : List ParsedBodyV1} {id : DefId} {pb : ParsedBodyV1}
    (h : findParsedV1 pbs id = some pb) : pb ∈ pbs ∧ pb.defId = id := by
  unfold findParsedV1 at h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (by simpa using List.find?_some h)⟩

private theorem getElem?_map_eq {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (x : α),
      Trusted.MirSemantics.getElem? xs i = some x →
      Trusted.MirSemantics.getElem? (xs.map f) i = some (f x)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: xs, n + 1, x, h => getElem?_map_eq f xs n x h

private theorem getElem?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (getElem?_mem h)

private theorem nodup_getElem?_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup →
      ∀ {i j : Nat} {x : α},
        Trusted.MirSemantics.getElem? xs i = some x →
        Trusted.MirSemantics.getElem? xs j = some x →
        i = j
  | [], _, _, _, _, hi, _ => by cases hi
  | a :: xs, hnd, i, j, x, hi, hj => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases hi
      cases j with
      | zero => rfl
      | succ k => exact absurd (getElem?_mem (xs := xs) hj) hnd.1
    | succ k1 =>
      cases j with
      | zero => cases hj; exact absurd (getElem?_mem (xs := xs) hi) hnd.1
      | succ k2 => exact congrArg Nat.succ (nodup_getElem?_inj hnd.2 hi hj)

private theorem termCallsIn_mono {xs ys : List DefId}
    (hsub : ∀ x, memNat x xs = true → memNat x ys = true) :
    ∀ {t : TerminatorKind}, termCallsIn xs t = true → termCallsIn ys t = true
  | .call callee args dst (some tgt) uw, h => by
    simp only [termCallsIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hsub callee h.1.1, h.1.2⟩, h.2⟩
  | .call _ _ _ none _, h => h
  | .goto _, h | .return_, h | .unreachable, h | .assert _ _ _ _ _, h
  | .switchInt _ _, h | .unwindResume, h
  | .coreCall _ _ _ _ _, h | .callNe _ _ _ _ _, h | .callVia _ _ _ _ _ _, h
  | .drop _ _ _, h | .unsupported, h => h
  | .sysrootCall _ _ _ (some _) _, h => h
  | .sysrootCall _ _ _ none _, h => h

private theorem checkOrderedBodiesV1_go_sound (pbs : List ParsedBodyV1) :
    ∀ (seen order : List DefId) (ordered : List ParsedBodyV1),
      checkOrderedBodiesV1.go pbs seen order = some ordered →
      (∀ pb, pb ∈ ordered → pb ∈ pbs) ∧
      (∀ pre pb post, ordered = pre ++ pb :: post →
        bodyCallsOnlyIn (pre.map ParsedBodyV1.defId ++ seen) pb.locals pb.body = true ∧
        (∀ id, memNat id (pre.map ParsedBodyV1.defId) = true →
          ∃ pbc, pbc ∈ pre ∧ pbc.defId = id)) := by
  intro seen order
  induction order generalizing seen with
  | nil =>
    intro ordered h
    cases h
    exact ⟨(fun _ hm => nomatch hm), (fun pre pb post heq => by cases pre <;> cases heq)⟩
  | cons id rest ih =>
    intro ordered h
    unfold checkOrderedBodiesV1.go at h
    cases hf : findParsedV1 pbs id with
    | none => rw [hf] at h; cases h
    | some pb0 =>
      rw [hf] at h
      by_cases hc : bodyCallsOnlyIn seen pb0.locals pb0.body = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.map_eq_some_iff] at h
        rcases h with ⟨ordRest, hrest, rfl⟩
        have ⟨hmem0, hid0⟩ := findParsedV1_mem hf
        have ⟨hmemR, hsplitR⟩ := ih (id :: seen) ordRest hrest
        constructor
        · intro pb hmem
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact hmem0
          · exact hmemR pb hm
        · intro pre pb post heq
          cases pre with
          | nil =>
            cases heq
            refine ⟨by simp [hc], fun _ hm => by cases hm⟩
          | cons hd tl =>
            cases heq
            have ⟨hbc, hfind⟩ := hsplitR tl pb post rfl
            constructor
            · have hsub : ∀ x, memNat x (List.map ParsedBodyV1.defId tl ++ id :: seen) = true →
                  memNat x (List.map ParsedBodyV1.defId (pb0 :: tl) ++ seen) = true := by
                intro x hx
                rw [memNat_iff] at hx ⊢
                simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
                rcases hx with htl | rfl | hs
                · exact Or.inr (Or.inl htl)
                · exact Or.inl hid0.symm
                · exact Or.inr (Or.inr hs)
              unfold bodyCallsOnlyIn at hbc ⊢
              rw [List.all_eq_true] at hbc ⊢
              intro bb hbb
              have h1 := hbc bb hbb
              simp only [Bool.and_eq_true] at h1 ⊢
              exact ⟨h1.1, termCallsIn_mono hsub h1.2⟩
            · intro cid hcid
              rw [memNat_iff] at hcid
              simp only [List.map_cons, List.mem_cons] at hcid
              rcases hcid with rfl | htl
              · exact ⟨pb0, List.mem_cons_self, rfl⟩
              · obtain ⟨pbc, hpbc, heqc⟩ := hfind cid (memNat_iff.mpr htl)
                exact ⟨pbc, List.mem_cons_of_mem _ hpbc, heqc⟩
      · simp only [hc, Bool.not_false, ↓reduceIte] at h; cases h

private theorem aenv_get?_wf {locals : List ATy} (hwf : ∀ a, a ∈ locals → a.wf)
    {env : AEnv QVal locals} {idx : Nat} {a : ATy} {av : AVal QVal a}
    (h : AEnv.get? env idx = some ⟨a, av⟩) : a.wf := by
  have go : ∀ (ls : List ATy) (e : AEnv QVal ls), (∀ x, x ∈ ls → x.wf) →
      ∀ i a av, AEnv.get? e i = some ⟨a, av⟩ → a.wf := by
    intro ls; induction ls with
    | nil => intro () _ i a av h; cases h
    | cons hd tl ih =>
      intro (x, xs) hw i a av h; cases i with
      | zero => cases h; exact hw hd List.mem_cons_self
      | succ k => exact ih xs (fun y hy => hw y (List.mem_cons_of_mem _ hy)) k a av h
  exact go locals env hwf idx a av h

private theorem aenv_set?_some {locals : List ATy} {env : AEnv QVal locals}
    {idx : Nat} {a : ATy} {av0 : AVal QVal a}
    (h : AEnv.get? env idx = some ⟨a, av0⟩) (av' : AVal QVal a) :
    ∃ env', AEnv.set? env idx a av' = some env' := by
  have go : ∀ (ls : List ATy) (e : AEnv QVal ls) (i : Nat) (a : ATy) (av0 av' : AVal QVal a),
      AEnv.get? e i = some ⟨a, av0⟩ → ∃ e', AEnv.set? e i a av' = some e' := by
    intro ls; induction ls with
    | nil => intro () _ _ _ _ h; cases h
    | cons hd tl ih =>
      intro (x, xs) i a av0 av' h; cases i with
      | zero =>
        cases h; dsimp only [AEnv.set?]
        rw [dite_eq_left (ATy.beq_iff.mpr rfl)]; exact ⟨_, rfl⟩
      | succ k =>
        obtain ⟨xs', hxs'⟩ := ih xs k a av0 av' h
        exact ⟨(x, xs'), by simp [AEnv.set?, hxs']⟩
  exact go locals env idx a av0 av' h

/-! ## 2. Entry Initialization, Call-Arg Packing & Small-Step Invariants -/

private theorem defaultEnv_relV1 :
    ∀ (as : List ATy) (_hwf : ∀ a, a ∈ as → a.wf)
      (body : Body) (args : List MVal) (idx : Nat),
      body.argumentCount < idx →
      EnvRelV1 as (initLocalsLoop body args idx (as.map ATy.toMirTy)) (AEnv.defaultEnv as)
  | [], _, _, _, _, _ => trivial
  | a :: as, hwf, body, args, idx, hgt => by
    simp only [List.map_cons, initLocalsLoop, AEnv.defaultEnv]
    have hne0 : Nat.beq idx 0 = false := by
      cases idx with | zero => omega | succ _ => rfl
    have hnotle : Nat.ble idx body.argumentCount = false := by
      cases h : Nat.ble idx body.argumentCount
      · rfl
      · exfalso; have := Nat.ble_eq.mp h; omega
    simp only [hne0, hnotle, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, defaultEnv_relV1 as (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
      body args (idx + 1) (by omega)⟩
    by_cases hsa : hasStorageAnnotation body idx = true
    · rw [ite_eq_left hsa]; trivial
    · rw [ite_eq_right hsa]
      exact slotRelV1_liveUninit a (hwf a List.mem_cons_self) (AVal.default a)

private theorem initEntryEnv_go_relV1 (body : Body) (restTys : List ATy)
    (hwfRest : ∀ a, a ∈ restTys → a.wf) :
    ∀ (ps : List ATy) (argsPrefix argsRest : List MVal) (xs : Tup QVal (flatTysList ps)),
      body.argumentCount = argsPrefix.length + ps.length →
      ValsRelV1 ps argsRest xs →
      EnvRelV1 (ps ++ restTys)
        (initLocalsLoop body (argsPrefix ++ argsRest) (argsPrefix.length + 1)
          ((ps ++ restTys).map ATy.toMirTy))
        (initEntryEnv.go restTys ps xs)
  | [], argsPrefix, [], (), hlen, _ => by
    dsimp only [List.nil_append, initEntryEnv.go]
    exact defaultEnv_relV1 restTys hwfRest body (argsPrefix ++ []) (argsPrefix.length + 1)
      (by simp at hlen; omega)
  | [], _, _ :: _, (), _, h => False.elim h
  | _ :: _, _, [], _, _, h => False.elim h
  | p :: ps, argsPrefix, v :: vs, xs, hlen, hv => by
    change EnvRelV1 (p :: (ps ++ restTys))
      (initLocalsLoop body (argsPrefix ++ v :: vs) (argsPrefix.length + 1)
        (p.toMirTy :: (ps ++ restTys).map ATy.toMirTy))
      (AVal.ofTup p (tupSplit p.flatTys xs).1, initEntryEnv.go restTys ps (tupSplit p.flatTys xs).2)
    unfold initLocalsLoop; dsimp only
    dsimp only [ValsRelV1] at hv
    have hne0 : Nat.beq (argsPrefix.length + 1) 0 = false := rfl
    have hle : Nat.ble (argsPrefix.length + 1) body.argumentCount = true :=
      Nat.ble_eq.mpr (by simp at hlen; omega)
    have hget : Trusted.MirSemantics.getElem? (argsPrefix ++ v :: vs)
        (argsPrefix.length + 1 - 1) = some v := by
      have hsub : argsPrefix.length + 1 - 1 = argsPrefix.length := by omega
      rw [hsub]
      clear hsub hlen hv hne0 hle
      induction argsPrefix with
      | nil => rfl
      | cons _ tl ih => exact ih
    simp only [hne0, hle, Bool.false_eq_true, ↓reduceIte, hget]
    refine ⟨?_, ?_⟩
    · dsimp only [SlotRelV1, AValRelV1]
      rw [AVal.eval_ofTup]
      exact hv.1
    · have happ : argsPrefix ++ v :: vs = (argsPrefix ++ [v]) ++ vs := by simp
      have hlen2 : body.argumentCount = (argsPrefix ++ [v]).length + ps.length := by
        simp [List.length_append] at hlen ⊢; omega
      have hidx : argsPrefix.length + 1 + 1 = (argsPrefix ++ [v]).length + 1 := by simp
      rw [happ, hidx]
      exact initEntryEnv_go_relV1 body restTys hwfRest ps (argsPrefix ++ [v]) vs
        (tupSplit p.flatTys xs).2 hlen2 hv.2

private theorem initEntryEnv_relV1 (pb : ParsedBodyV1)
    (hmap : pb.locals.map ATy.toMirTy = pb.body.locals)
    (hwf : ∀ a, a ∈ pb.locals → a.wf)
    (hlen : pb.paramTys.length = pb.body.argumentCount)
    {argVals : List MVal} {xs : Tup QVal (flatTysList pb.paramTys)}
    (hv : ValsRelV1 pb.paramTys argVals xs) :
    EnvRelV1 pb.locals (initLocalsLoop pb.body argVals 0 pb.body.locals)
      (initEntryEnv pb.retTy pb.paramTys pb.restTys xs) := by
  rw [← hmap]
  change EnvRelV1 (pb.retTy :: (pb.paramTys ++ pb.restTys))
    (initLocalsLoop pb.body argVals 0
      (pb.retTy.toMirTy :: (pb.paramTys ++ pb.restTys).map ATy.toMirTy))
    (AVal.default pb.retTy, initEntryEnv.go pb.restTys pb.paramTys xs)
  unfold initLocalsLoop; dsimp only
  have h0 : Nat.beq 0 0 = true := rfl
  rw [ite_eq_left h0]
  refine ⟨slotRelV1_liveUninit pb.retTy (hwf pb.retTy List.mem_cons_self) _, ?_⟩
  have hwfRest : ∀ a, a ∈ pb.restTys → a.wf := fun a ha =>
    hwf a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))
  exact initEntryEnv_go_relV1 pb.body pb.restTys hwfRest pb.paramTys [] argVals xs
    (by simp [hlen]) hv

private theorem packCallArgs_sound {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    (hasMove : Bool) :
    ∀ (paramTys : List ATy) (_hwfParams : ∀ a, a ∈ paramTys → a.wf)
      (args : List Operand) (_hsupp : args.all opndSupportedV1 = true)
      {slots slots' : List LocalSlot} {mem mem' : MemoryState}
      {env : AEnv QVal locals} (_henv : EnvRelV1 locals slots env)
      {argVals : List MVal},
      evalCallArgs (locals.map ATy.toMirTy) slots mem hasMove args
        (paramTys.map ATy.toMirTy) = .ok (argVals, slots', mem') →
      ∃ packed, packCallArgs env paramTys args = some packed ∧
        ValsRelV1 paramTys argVals (vals packed) ∧
        EnvRelV1 locals slots' env ∧ mem' = mem
  | [], _, [], _, _, _, _, _, _, henv, _, heval => by
    simp only [List.map_nil, evalCallArgs, Except.ok.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    exact ⟨(), rfl, trivial, henv, rfl⟩
  | [], _, _ :: _, _, _, _, _, _, _, _, _, heval => by cases heval
  | _ :: _, _, [], _, _, _, _, _, _, _, _, heval => by cases heval
  | pTy :: restTys, hwfP, opnd :: restOps, hsupp, slots, slots', mem, mem', env, henv,
      argVals, heval => by
    simp only [List.all_cons, Bool.and_eq_true] at hsupp
    rw [List.map_cons] at heval
    dsimp only [evalCallArgs] at heval
    cases ha : evalCallArg (locals.map ATy.toMirTy) slots mem hasMove opnd pTy.toMirTy with
    | error _ => rw [ha] at heval; cases heval
    | ok t1 =>
      rcases t1 with ⟨v0, sls1, mem1⟩
      rw [ha] at heval; dsimp only at heval
      cases hr : evalCallArgs (locals.map ATy.toMirTy) sls1 mem1 hasMove restOps
          (restTys.map ATy.toMirTy) with
      | error _ => rw [hr] at heval; cases heval
      | ok t2 =>
        rcases t2 with ⟨vs, sls2, mem2⟩
        rw [hr] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        have hnoInd : ∀ idx mp, Trusted.MirSemantics.getElem? slots idx ≠ some (.indirect mp) := by
          have go : ∀ (ls : List ATy) (sls : List LocalSlot) (e : AEnv QVal ls),
              EnvRelV1 ls sls e →
              ∀ i mp, Trusted.MirSemantics.getElem? sls i ≠ some (.indirect mp) := by
            intro ls; induction ls with
            | nil =>
              intro sls () h i mp hget
              cases sls with | nil => cases hget | cons _ _ => exact False.elim h
            | cons hd tl ih =>
              intro sls (av, rest) h i mp hget
              cases sls with
              | nil => exact False.elim h
              | cons s0 ss =>
                cases i with
                | zero => cases hget; exact h.1
                | succ k => exact ih ss rest h.2 k mp hget
          exact go locals slots env henv
        have hstepArg : ∀ {v0 sls1 mem1},
            evalCallArg (locals.map ATy.toMirTy) slots mem hasMove opnd pTy.toMirTy =
              .ok (v0, sls1, mem1) →
            (match evalOperandToSlot (locals.map ATy.toMirTy) slots mem
                (fun srcTy => MirTy.beq srcTy pTy.toMirTy) opnd with
            | .error k => Except.error k
            | .ok (srcTy, optVal, locals', mem') =>
              if !MirTy.beq srcTy pTy.toMirTy then Except.error FaultKind.unsupported
              else match optVal with
                | some v => Except.ok (v, locals', mem')
                | none => Except.error FaultKind.undefined)
            = .ok (v0, sls1, mem1) := by
          intro v0' sls1' mem1' hca0
          unfold evalCallArg at hca0
          cases opnd with
          | constant _ => exact hca0
          | copy p =>
            dsimp only at hca0
            cases hg : Trusted.MirSemantics.getElem? slots p.localId with
            | none =>
              rw [hg] at hca0
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hca0
              exact hca0
            | some sl =>
              rw [hg] at hca0
              cases sl with
              | indirect mp => exact absurd hg (hnoInd p.localId mp)
              | dead | immediate _ | partialTuple _ | movedEnumDiscr _ =>
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hca0; exact hca0
          | move p =>
            dsimp only at hca0
            cases hg : Trusted.MirSemantics.getElem? slots p.localId with
            | none =>
              rw [hg] at hca0
              simp only [Bool.false_eq_true, ↓reduceIte] at hca0
              exact hca0
            | some sl =>
              rw [hg] at hca0
              cases sl with
              | indirect mp => exact absurd hg (hnoInd p.localId mp)
              | dead | immediate _ | partialTuple _ | movedEnumDiscr _ =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hca0; exact hca0
        have hnoIndCond := hstepArg ha
        cases hs : evalOperandToSlot (locals.map ATy.toMirTy) slots mem
            (fun srcTy => MirTy.beq srcTy pTy.toMirTy) opnd with
        | error _ => rw [hs] at hnoIndCond; cases hnoIndCond
        | ok t0 =>
          rcases t0 with ⟨srcMirTy, optV, sls1', mem1'⟩
          rw [hs] at hnoIndCond; dsimp only at hnoIndCond
          by_cases hbeq : MirTy.beq srcMirTy pTy.toMirTy = true
          · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnoIndCond
            cases optV with
            | none => cases hnoIndCond
            | some v0' =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hnoIndCond
              rcases hnoIndCond with ⟨rfl, rfl, rfl⟩
              obtain ⟨a, av, hawf, htm, hevO, hrel, henv1, hmem1⟩ :=
                evalOperandAVal_sound hwfLocs henv hsupp.1 hs
              have haeq : a = pTy :=
                aty_eq_of_mirTy_beq hawf (hwfP pTy List.mem_cons_self) (htm.symm ▸ hbeq)
              subst haeq
              obtain ⟨restP, hpackR, hvalsR, henv2, hmem2⟩ :=
                packCallArgs_sound hwfLocs hasMove restTys
                  (fun x hx => hwfP x (List.mem_cons_of_mem _ hx)) restOps hsupp.2 henv1 hr
              refine ⟨tupAppend av.toTup restP, ?_, ?_, henv2, hmem2.trans hmem1⟩
              · dsimp only [packCallArgs]
                rw [hevO, hpackR]; dsimp only
                rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
              · dsimp only [ValsRelV1]
                rw [tupAppend_vals, tupSplit_tupAppend]
                exact ⟨hrel, hvalsR⟩
          · simp only [hbeq, Bool.not_false, ↓reduceIte] at hnoIndCond; cases hnoIndCond

/-! ## 3. SwitchInt, Block Lookup, Statements & Terminators WP Soundness -/

public theorem emitSwitchInt_scalar_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {locals : List ATy} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    {env : AEnv QVal locals} {otherwise tgt : BasicBlockId}
    {w : IntWidth} {s : Bool} {n : Nat} (hn : w.bitWidth = n) (h64 : n ≤ 64) (hpos : 0 < n)
    {dv : Arg QVal (.bits n)} {sv : ScalarVal} (hdv : dv.val = BitVec.ofNat n sv.bits.toNat)
    (hjumptgt : wp Γ Q X (jumpBlock Js tgt env) m) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)),
      evalSwitchBranches w sv.bits otherwise branches = .ok tgt →
      wp Γ Q X (emitSwitchInt Js env otherwise (a := .int w s n) (.int dv) branches) m
  | [], h => by
    simp only [evalSwitchBranches, Except.ok.injEq] at h; subst h; exact hjumptgt
  | (cb, bTgt) :: rest, h => by
    unfold evalSwitchBranches at h
    by_cases hov : (truncateBits w cb != cb) = true
    · simp [hov] at h
    · have hcbEq : truncateBits w cb = cb := by
        cases h0 : (truncateBits w cb == cb)
        · exfalso; exact hov (by simp [bne, h0])
        · exact beq_iff_eq.mp h0
      have hcbLt : cb.toNat < 2 ^ n := by
        have h1 := congrArg BitVec.toNat hcbEq
        rw [truncateBits_toNat hn h64 hpos] at h1
        rw [← h1]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
      simp only [hov, Bool.false_eq_true, ↓reduceIte] at h
      dsimp only [emitSwitchInt]
      simp only [hcbLt, ↓reduceIte]
      dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, liftCmp, CmpOp.evalBits]
      have hcmp : (dv.val = BitVec.ofNat n cb.toNat) ↔
          (truncateBits w sv.bits = truncateBits w cb) := by
        rw [hdv]
        constructor
        · intro heq
          apply BitVec.eq_of_toNat_eq
          rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos]
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; exact this
        · intro heq
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := congrArg BitVec.toNat heq
          rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos] at this; exact this
      cases hmatch : (truncateBits w sv.bits == truncateBits w cb) with
      | true =>
        simp only [hmatch, ↓reduceIte, Except.ok.injEq] at h; subst h
        have hdec : decide (dv.val = BitVec.ofNat n cb.toNat) = true :=
          decide_eq_true (hcmp.mpr (beq_iff_eq.mp hmatch))
        exact ⟨(fun _ => hjumptgt),
          (fun hf => by
            change decide (dv.val = BitVec.ofNat n cb.toNat) = false at hf
            rw [hdec] at hf; cases hf)⟩
      | false =>
        simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
        have hdec : decide (dv.val = BitVec.ofNat n cb.toNat) = false :=
          decide_eq_false (fun he => by rw [hcmp.mp he, beq_self_eq_true] at hmatch; cases hmatch)
        exact ⟨(fun ht => by
            change decide (dv.val = BitVec.ofNat n cb.toNat) = true at ht
            rw [hdec] at ht; cases ht),
          (fun _ => emitSwitchInt_scalar_wp hn h64 hpos hdv hjumptgt rest h)⟩

public theorem emitSwitchInt_bool_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {locals : List ATy} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    {env : AEnv QVal locals} {otherwise tgt : BasicBlockId}
    {dv : Arg QVal .bool} (hjumptgt : wp Γ Q X (jumpBlock Js tgt env) m) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)),
      evalBoolSwitchBranches dv.val otherwise branches = .ok tgt →
      wp Γ Q X (emitSwitchInt Js env otherwise (a := .bool) (.bool dv) branches) m
  | [], h => by
    simp only [evalBoolSwitchBranches, Except.ok.injEq] at h; subst h; exact hjumptgt
  | (cb, bTgt) :: rest, h => by
    unfold evalBoolSwitchBranches at h
    cases hc : evalConstLit .bool (.scalar cb) with
    | error _ => rw [hc] at h; cases h
    | ok v0 =>
      rw [hc] at h
      obtain ⟨avc, hevc, hrelc⟩ := evalConstAVal_sound (c := ⟨.bool, .scalar cb⟩) rfl rfl hc
      cases avc with
      | bool bvc =>
        dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelc; subst hrelc
        dsimp only [evalConstAVal] at hevc
        by_cases h0 : cb.toNat = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
            Sigma.mk.injEq, heq_eq_eq, AVal.bool.injEq] at hevc
          rcases hevc with ⟨_, rfl⟩
          dsimp only [Arg.val] at h
          dsimp only [emitSwitchInt]; simp only [h0, beq_self_eq_true, ↓reduceIte, wp]
          cases dv with
          | var b | imm b =>
            cases b with
            | false =>
              dsimp only [Arg.val] at h ⊢
              simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at h; subst h
              exact ⟨(fun ht => by cases ht), (fun _ => hjumptgt)⟩
            | true =>
              dsimp only [Arg.val] at h ⊢
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              exact ⟨(fun _ => emitSwitchInt_bool_wp hjumptgt rest h), (fun hf => by cases hf)⟩
        · have h0b : (cb.toNat == 0) = false := beq_false_of_ne h0
          rw [h0b] at hevc; simp only [Bool.false_eq_true, ↓reduceIte] at hevc
          by_cases h1 : cb.toNat = 1
          · simp only [h1, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
              Sigma.mk.injEq, heq_eq_eq, AVal.bool.injEq] at hevc
            rcases hevc with ⟨_, rfl⟩
            dsimp only [Arg.val] at h
            dsimp only [emitSwitchInt]
            simp only [h1, beq_self_eq_true, ↓reduceIte]
            cases dv with
            | var b | imm b =>
              cases b with
              | true =>
                dsimp only [Arg.val] at h ⊢
                simp only [↓reduceIte, Except.ok.injEq] at h; subst h
                exact ⟨(fun _ => hjumptgt), (fun hf => by cases hf)⟩
              | false =>
                dsimp only [Arg.val] at h ⊢
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                exact ⟨(fun ht => by cases ht), (fun _ => emitSwitchInt_bool_wp hjumptgt rest h)⟩
          · have h1b : (cb.toNat == 1) = false := beq_false_of_ne h1
            rw [h1b] at hevc; simp at hevc

public theorem emitSwitchInt_char_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {locals : List ATy} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    {env : AEnv QVal locals} {otherwise tgt : BasicBlockId}
    {dv : Arg QVal i32} {ch : Char} (hdv : dv.val = BitVec.ofNat 32 ch.toNat)
    (hjumptgt : wp Γ Q X (jumpBlock Js tgt env) m) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)),
      evalCharSwitchBranches ch otherwise branches = .ok tgt →
      wp Γ Q X (emitSwitchInt Js env otherwise (a := .char) (.char dv) branches) m
  | [], h => by
    simp only [evalCharSwitchBranches, Except.ok.injEq] at h; subst h; exact hjumptgt
  | (cb, bTgt) :: rest, h => by
    unfold evalCharSwitchBranches at h
    cases hc : evalConstLit .char (.scalar cb) with
    | error _ => rw [hc] at h; cases h
    | ok v0 =>
      rw [hc] at h
      obtain ⟨avc, hevc, hrelc⟩ := evalConstAVal_sound (c := ⟨.char, .scalar cb⟩) rfl rfl hc
      cases avc with
      | char cvc =>
        dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelc
        rcases hrelc with ⟨c, rfl, hcvc⟩
        dsimp only [evalConstAVal] at hevc
        by_cases hcond : (cb.toNat < 2 ^ 32 && isUnicodeScalarC cb.toNat) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq,
            Sigma.mk.injEq, heq_eq_eq, AVal.char.injEq] at hevc
          rcases hevc with ⟨_, rfl⟩
          dsimp only [Arg.val] at hcvc
          have hchLt : ch.toNat < 2 ^ 32 := by
            have hv := ch.valid; change ch.val.toNat < 2 ^ 32; unfold Nat.isValidChar at hv; omega
          have hcLt : c.toNat < 2 ^ 32 := by
            have hv := c.valid; change c.val.toNat < 2 ^ 32; unfold Nat.isValidChar at hv; omega
          have hcbLt : cb.toNat < 2 ^ 32 :=
            decide_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).1
          have hcbEqC : cb.toNat = c.toNat := by
            have := congrArg BitVec.toNat hcvc
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcbLt,
              Nat.mod_eq_of_lt hcLt] at this; exact this
          dsimp only [emitSwitchInt]; simp only [hcond, ↓reduceIte]
          dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, liftCmp, CmpOp.evalBits]
          have hcmp : (dv.val = BitVec.ofNat 32 cb.toNat) ↔ ch.toNat = c.toNat := by
            rw [hdv, hcbEqC]
            constructor
            · intro heq
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchLt,
                Nat.mod_eq_of_lt hcLt] at this; exact this
            · intro heq; rw [heq]
          by_cases heq : ch.toNat = c.toNat
          · have hbeq : Nat.beq ch.toNat c.toNat = true := Nat.beq_eq.mpr heq
            simp only [hbeq, ↓reduceIte, Except.ok.injEq] at h; subst h
            have hdec : decide (dv.val = BitVec.ofNat 32 cb.toNat) = true :=
              decide_eq_true (hcmp.mpr heq)
            exact ⟨(fun _ => hjumptgt),
              (fun hf => by
                change decide (dv.val = BitVec.ofNat 32 cb.toNat) = false at hf
                rw [hdec] at hf; cases hf)⟩
          · have hbeq : Nat.beq ch.toNat c.toNat = false := by
              cases h0 : Nat.beq ch.toNat c.toNat
              · rfl
              · exact absurd (Nat.beq_eq.mp h0) heq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
            have hdec : decide (dv.val = BitVec.ofNat 32 cb.toNat) = false :=
              decide_eq_false (fun hx => heq (hcmp.mp hx))
            exact ⟨(fun ht => by
                change decide (dv.val = BitVec.ofNat 32 cb.toNat) = true at ht
                rw [hdec] at ht; cases ht),
              (fun _ => emitSwitchInt_char_wp hdv hjumptgt rest h)⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hevc; cases hevc

private theorem lookupRepLabel_closed {Γ : Env} {locals : List ATy} {retTy : ATy}
    {Q : Post retTy.flatTys} {X : XPost} {m : Mem 64} {numBlocks : Nat}
    (calleeTable : DefId → Option CalleeSig)
    (JsAll : Tup Cont (List.replicate numBlocks (flatTysList locals))) :
    ∀ (bbs : List BasicBlock) (Js : Tup Cont (List.replicate bbs.length (flatTysList locals)))
      (bIdx : Nat) (bb : BasicBlock),
      Closed Γ Q X (compileBlocksV1 calleeTable JsAll bbs) Js →
      Trusted.MirSemantics.getElem? bbs bIdx = some bb →
      ∃ j, lookupRepLabel bbs.length Js bIdx = some j ∧
        ∀ env : AEnv QVal locals,
          wp Γ Q X (compileStmtsV1 calleeTable JsAll bb.terminator bb.statements
            (AEnv.unpack locals (vals (AEnv.pack env)))) m →
          j (vals (AEnv.pack env)) m
  | [], (), _, _, _, h => by cases h
  | bb0 :: rest, (j0, jsRest), 0, bb, hc, hget => by
    cases hget
    exact ⟨j0, rfl, fun env hwp => hc.1 (vals (AEnv.pack env)) m hwp⟩
  | _ :: rest, (_, jsRest), k + 1, bb, hc, hget =>
    lookupRepLabel_closed calleeTable JsAll rest jsRest k bb hc.2 hget

public theorem getElem?_length_none {α : Type} :
    ∀ (xs : List α), Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: tl => getElem?_length_none tl

private theorem sysrootCall_three_step {p : Program} {pb : ParsedBodyV1}
    {bb : BasicBlock} {slots : List LocalSlot} {mem : MemoryState} {cm : CallerMemory}
    {op : SysrootNumOp} {args : List Operand} {dst : Place} {tgt : BasicBlockId}
    {uw : UnwindAction} {N : Nat} {retVal : MVal} {bIdx : Nat}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    (hterm : bb.terminator = .sysrootCall op args dst (some tgt) uw)
    (hrun : runDetSteps p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length
        locals := slots
      }]
      callerMem := cm, mem
    } N = .done (.returned ⟨retVal, cm⟩)) :
    ∃ (lhs rhs : Operand) (vl vr resVal : MVal) (slots1 slots2 : List LocalSlot)
      (mem1 mem2 : MemoryState) (dstTy : MirTy) (N' : Nat),
      args = [lhs, rhs] ∧ N' < N ∧
      evalCallArgs pb.body.locals slots mem
        (args.any fun a => match a with | .move _ => true | _ => false)
        [lhs, rhs] [.int op.width op.signed, .int op.width op.signed] =
        .ok ([vl, vr], slots1, mem1) ∧
      evalBinOp (sysrootNumBinOp op.kind) vl vr = .ok resVal ∧
      Trusted.MirSemantics.getElem? pb.body.locals dst.localId = some dstTy ∧
      writePlace slots1 mem1 dst.localId dstTy resVal = .ok (slots2, mem2) ∧
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := tgt, stmtIdx := 0, locals := slots2 }]
        callerMem := cm, mem := mem2
      } N' = .done (.returned ⟨retVal, cm⟩) := by
  have hnone := getElem?_length_none bb.statements
  cases N with
  | zero =>
    dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone] at hrun
    simp only [Nat.beq_refl, ↓reduceIte, hterm] at hrun
    exact absurd hrun ((evalCallTerminator_inv ..).1 _)
  | succ n1 =>
    dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone] at hrun
    simp only [Nat.beq_refl, ↓reduceIte, hterm] at hrun
    dsimp only [evalCallTerminator] at hrun
    by_cases hbad : (!callTargetAdmitted pb.body bb (sysrootNumBody op) args dst (some tgt) uw ||
        (sysrootNumBody op).isExternal || (sysrootNumBody op).basicBlocks.isEmpty ||
        !storageAnnotationsInBounds (sysrootNumBody op) ||
        !discriminantTypesValid (sysrootNumBody op) ||
        !castTypesValid (sysrootNumBody op) || !assignTypesValid (sysrootNumBody op) ||
        !(sysrootNumBody op).locals.all isSupportedScalarOrUnitTy) = true
    · rw [ite_eq_left hbad] at hrun; cases hrun
    · rw [ite_eq_right hbad] at hrun
      cases hca : evalCallArgs pb.body.locals slots mem _ args _ with
      | error _ => rw [hca] at hrun; cases hrun
      | ok ca =>
        rcases ca with ⟨avals, slots1, mem1⟩
        rw [hca] at hrun; dsimp only at hrun
        cases hgd : Trusted.MirSemantics.getElem? slots1 dst.localId with
        | none => rw [hgd] at hrun; cases hrun
        | some sl =>
          rw [hgd] at hrun
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases hrun
          | immediate _ =>
            dsimp only at hrun
            have hparam : ((sysrootNumBody op).locals.drop 1).take
                (sysrootNumBody op).argumentCount =
                [.int op.width op.signed, .int op.width op.signed] := rfl
            rw [hparam] at hca
            cases args with
            | nil => cases hca
            | cons lhs r1 =>
              cases r1 with
              | nil =>
                dsimp only [evalCallArgs] at hca
                cases h1 : evalCallArg _ _ _ _ lhs _ <;> rw [h1] at hca <;> cases hca
              | cons rhs r2 =>
                cases r2 with
                | cons _ _ =>
                  dsimp only [evalCallArgs] at hca
                  cases h1 : evalCallArg _ _ _ _ lhs _ with
                  | error _ => rw [h1] at hca; cases hca
                  | ok t1 =>
                    rw [h1] at hca; dsimp only at hca
                    cases h2 : evalCallArg _ _ _ _ rhs _ <;> rw [h2] at hca <;> cases hca
                | nil =>
                  have hav2 : ∃ vl vr, avals = [vl, vr] := by
                    dsimp only [evalCallArgs] at hca
                    cases h1 : evalCallArg _ _ _ _ lhs _ with
                    | error _ => rw [h1] at hca; cases hca
                    | ok t1 =>
                      rw [h1] at hca; dsimp only at hca
                      cases h2 : evalCallArg _ _ _ _ rhs _ with
                      | error _ => rw [h2] at hca; cases hca
                      | ok t2 =>
                        rw [h2] at hca; simp only [Except.ok.injEq, Prod.mk.injEq] at hca
                        exact ⟨_, _, hca.1.symm⟩
                  rcases hav2 with ⟨vl, vr, rfl⟩
                  have hsysLocs : initLocalsLoop (sysrootNumBody op) [vl, vr] 0
                      (sysrootNumBody op).locals =
                      [liveUninitSlot (.int op.width op.signed), .immediate (some vl),
                        .immediate (some vr)] := rfl
                  cases n1 with
                  | zero =>
                    dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
                    have hbb0 : Trusted.MirSemantics.getElem? (sysrootNumBody op).basicBlocks 0 =
                        some {
                          statements := [.assign ⟨0, []⟩ (.binaryOp (sysrootNumBinOp op.kind)
                            (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))]
                          terminator := .return_, cleanup := false
                        } := rfl
                    rw [hbb0] at hrun; dsimp only [Trusted.MirSemantics.getElem?] at hrun
                    let sfr : FrameState := {
                      defId := 0, blockIdx := 0, stmtIdx := 0
                      locals := initLocalsLoop (sysrootNumBody op) [vl, vr] 0
                        (sysrootNumBody op).locals
                      sysrootOp? := some op, retDst? := some dst, retTarget? := some tgt
                    }
                    let sstmt : StatementKind :=
                      .assign ⟨0, []⟩
                        (.binaryOp (sysrootNumBinOp op.kind) (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
                    have ⟨hnd, hsi⟩ := evalStatement_inv (sysrootNumBody op) sfr mem1 cm sstmt
                    cases hres : evalStatement (sysrootNumBody op) sfr mem1 cm sstmt with
                    | done o => exact absurd hres (hnd o)
                    | fault _ => rw [hres] at hrun; cases hrun
                    | step st =>
                      obtain ⟨f1, hsf, _⟩ := hsi st hres
                      rw [hres] at hrun; dsimp only [attachCallers] at hrun
                      rw [hsf] at hrun; cases hrun
                  | succ n2 =>
                    rw [hsysLocs] at hrun
                    simp only [runDetSteps, evalStep, activeFrameBody, sysrootNumBody,
                      Trusted.MirSemantics.getElem?, evalStatement, attachCallers,
                      List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      evalRvalue, evalPrimitiveOperand, evalOperandToSlot,
                      isPrimitiveReadableTy] at hrun
                    cases hbo : evalBinOp (sysrootNumBinOp op.kind) vl vr with
                    | error _ => rw [hbo] at hrun; cases hrun
                    | ok resVal =>
                      rw [hbo] at hrun; dsimp only at hrun
                      dsimp only [writePlace, liveUninitSlot, Trusted.MirSemantics.getElem?,
                        Trusted.MirSemantics.setElem?] at hrun
                      by_cases hchk : checkVal resVal (.int op.width op.signed) = true
                      · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                        cases n2 with
                        | zero =>
                          simp only [runDetSteps, evalStep, activeFrameBody, sysrootNumBody,
                            Trusted.MirSemantics.getElem?, List.cons_append, List.nil_append,
                            List.length_cons, List.length_nil, Nat.zero_add, Nat.beq_refl,
                            ↓reduceIte] at hrun
                          exact absurd hrun ((evalNonRootReturn_inv p _ _ rfl _ _ [] mem1 cm).1 _)
                        | succ n3 =>
                          simp only [runDetSteps, evalStep, activeFrameBody, sysrootNumBody,
                            Trusted.MirSemantics.getElem?, List.cons_append, List.nil_append,
                            List.length_cons, List.length_nil, Nat.zero_add, Nat.beq_refl,
                            ↓reduceIte, evalNonRootReturn, localsHaveIndirect, List.any_cons,
                            List.any_nil, Bool.or_false, Bool.false_eq_true] at hrun
                          by_cases hpe : dst.projection.isEmpty = true
                          · simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                            rw [hpb] at hrun; dsimp only at hrun
                            cases hdt : Trusted.MirSemantics.getElem? pb.body.locals
                                dst.localId with
                            | none => rw [hdt] at hrun; cases hrun
                            | some dstTy =>
                              rw [hdt] at hrun; dsimp only at hrun
                              cases hwp : writePlace slots1 mem1 dst.localId dstTy resVal with
                              | error _ => rw [hwp] at hrun; cases hrun
                              | ok wr =>
                                rcases wr with ⟨slots2, mem2⟩
                                rw [hwp] at hrun; dsimp only at hrun
                                exact ⟨lhs, rhs, vl, vr, resVal, slots1, slots2, mem1, mem2, dstTy,
                                  n3, rfl, by omega, hca, hbo, rfl, hwp, hrun⟩
                          · simp only [hpe, Bool.not_false, ↓reduceIte] at hrun; cases hrun
                      · simp only [hchk, Bool.not_false, ↓reduceIte] at hrun; cases hrun

private theorem compileTermV1_sysrootCall_wp {p : Program} {pb : ParsedBodyV1}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hmap : pb.locals.map ATy.toMirTy = pb.body.locals)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (calleeTable : DefId → Option CalleeSig)
    {Q : Post pb.retTy.flatTys} {X : XPost} {m : Mem 64}
    {cm : CallerMemory} {retVal : MVal}
    (Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals)))
    {N : Nat}
    (hIH : ∀ (N' : Nat), N' < N → ∀ (bIdx' : Nat) (slots' : List LocalSlot)
      (mem' : MemoryState) (env' : AEnv QVal pb.locals),
      EnvRelV1 pb.locals slots' env' →
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := bIdx', stmtIdx := 0, locals := slots' }]
        callerMem := cm, mem := mem'
      } N' = .done (.returned ⟨retVal, cm⟩) →
      wp (annealEnvV1 p) Q X (jumpBlock Js bIdx' env') m)
    {bIdx : Nat} {bb : BasicBlock}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    {op : SysrootNumOp} {args : List Operand} {dst : Place} {tgt : BasicBlockId}
    {uw : UnwindAction}
    (hterm : bb.terminator = .sysrootCall op args dst (some tgt) uw)
    (hwn : ∃ n, wBits op.width = some n) (hpe : dst.projection.isEmpty = true)
    (hsuppArgs : args.all opndSupportedV1 = true)
    {slots : List LocalSlot} {mem : MemoryState} {env : AEnv QVal pb.locals}
    (henv : EnvRelV1 pb.locals slots env)
    (hrun : runDetSteps p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length
        locals := slots
      }]
      callerMem := cm, mem
    } N = .done (.returned ⟨retVal, cm⟩)) :
    wp (annealEnvV1 p) Q X
      (compileTermV1 calleeTable Js env (.sysrootCall op args dst (some tgt) uw)) m := by
  rcases hwn with ⟨n, hwn⟩
  have ⟨hn, hnc⟩ := wBits_eq_bitWidth hwn
  have h64 : n ≤ 64 := by omega
  have hpos : 0 < n := by omega
  obtain ⟨lhs, rhs, vl, vr, resVal, slots1, slots2, mem1, mem2, dstTy, N',
    rfl, hltN, hca, hbo, hdt, hwp, hrun'⟩ := sysrootCall_three_step hpb hbb hterm hrun
  rw [← hmap] at hca hdt
  have hca' : evalCallArgs (pb.locals.map ATy.toMirTy) slots mem
      ([lhs, rhs].any fun a => match a with | .move _ => true | _ => false)
      [lhs, rhs] ([ATy.int op.width op.signed n, ATy.int op.width op.signed n].map ATy.toMirTy) =
      .ok ([vl, vr], slots1, mem1) := hca
  obtain ⟨packed, hpack, hvals, henv1, _⟩ :=
    packCallArgs_sound hwfLocs _
      [.int op.width op.signed n, .int op.width op.signed n]
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact ⟨hn, hnc⟩)
      [lhs, rhs] hsuppArgs henv hca'
  dsimp only [packCallArgs] at hpack
  cases hevL : evalOperandAVal env lhs with
  | none => rw [hevL] at hpack; cases hpack
  | some pl =>
    rcases pl with ⟨al, avl⟩
    rw [hevL] at hpack
    cases hevR : evalOperandAVal env rhs with
    | none => rw [hevR] at hpack; cases hpack
    | some pr =>
      rcases pr with ⟨ar, avr⟩
      rw [hevR] at hpack; dsimp only at hpack
      by_cases hbr : ar.beq (.int op.width op.signed n) = true
      · rw [dite_eq_left hbr] at hpack; dsimp only at hpack
        by_cases hbl : al.beq (.int op.width op.signed n) = true
        · rw [dite_eq_left hbl] at hpack; simp only [Option.some.injEq] at hpack
          have hal : al = .int op.width op.signed n := ATy.beq_iff.mp hbl
          have har : ar = .int op.width op.signed n := ATy.beq_iff.mp hbr
          subst hal; subst har
          cases avl with
          | int a =>
            cases avr with
            | int b =>
              rw [← hpack] at hvals
              dsimp only [ValsRelV1, AVal.toTup, tupAppend, tupSplit, vals, ValRelV1] at hvals
              rcases hvals with ⟨⟨svl, rfl, hlw, hls, _, hla⟩, ⟨svr, rfl, hrw, hrs, _, hrb⟩, _⟩
              obtain ⟨da, dav, hgetD, htmD⟩ := locals_getElem?_toMirTy (env := env) hdt
              unfold writePlace at hwp
              by_cases hchk : checkVal resVal dstTy = true
              · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwp
                obtain ⟨dsl, hdsl, hrelD⟩ :=
                  envRelV1_get? pb.locals slots1 env dst.localId henv1 hgetD
                rw [hdsl] at hwp
                cases dsl with
                | dead => cases hwp
                | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrelD
                | immediate _ =>
                  cases hsetS : Trusted.MirSemantics.setElem? slots1 dst.localId
                      (.immediate (some resVal)) with
                  | none => rw [hsetS] at hwp; cases hwp
                  | some s2' =>
                    rw [hsetS] at hwp; simp only [Except.ok.injEq, Prod.mk.injEq] at hwp
                    rcases hwp with ⟨rfl, rfl⟩
                    have hdaWf := aenv_get?_wf hwfLocs hgetD
                    have hres : ∃ sv, resVal = .scalar sv ∧ sv.width = op.width ∧
                        sv.signed = op.signed ∧ sv.wf = true ∧
                        (match op.kind with
                          | .uncheckedAdd | .wrappingAdd => a.val + b.val
                          | .uncheckedSub | .wrappingSub => a.val - b.val
                          | .uncheckedMul | .wrappingMul => a.val * b.val) =
                          BitVec.ofNat n sv.bits.toNat := by
                      dsimp only [evalBinOp] at hbo
                      have hns : (sysrootNumBinOp op.kind).isShift = false := by
                        cases op.kind <;> rfl
                      rw [hns, hlw, hls, hrw, hrs, ← intWidthEq_eq_beq,
                        intWidthEq_iff.mpr rfl] at hbo
                      simp only [beq_self_eq_true, Bool.and_self, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte] at hbo
                      have hdecL : decodeScalar svl =
                          if op.signed then a.val.toInt else (a.val.toNat : Int) := by
                        cases hs : op.signed with
                        | false =>
                          rw [decodeScalar_unsigned (hlw ▸ hn) h64 hpos (hls.trans hs), ← hla]; rfl
                        | true =>
                          rw [decodeScalar_signed (hlw ▸ hn) h64 hpos (hls.trans hs), ← hla]; rfl
                      have hdecR : decodeScalar svr =
                          if op.signed then b.val.toInt else (b.val.toNat : Int) := by
                        cases hs : op.signed with
                        | false =>
                          rw [decodeScalar_unsigned (hrw ▸ hn) h64 hpos (hrs.trans hs), ← hrb]; rfl
                        | true =>
                          rw [decodeScalar_signed (hrw ▸ hn) h64 hpos (hrs.trans hs), ← hrb]; rfl
                      rw [hdecL, hdecR] at hbo
                      cases hkind : op.kind <;> rw [hkind] at hbo <;>
                        dsimp only [sysrootNumBinOp, evalArithOp] at hbo ⊢
                      all_goals
                        simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true,
                          ↓reduceIte] at hbo
                        cases htr : truncateScalar op.width op.signed _ with
                        | error _ => rw [htr] at hbo; cases hbo
                        | ok p0 =>
                          rcases p0 with ⟨sv, lossy⟩
                          rw [htr] at hbo; dsimp only at hbo
                          have hok : Val.scalar sv = resVal := by
                            cases hfl : ((if op.signed then _ else _) || lossy)
                            · rw [hfl] at hbo
                              simp only [BinOp.isUnchecked, BinOp.isOverflowing, Bool.and_false,
                                Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                                Except.ok.injEq] at hbo
                              exact hbo
                            · rw [hfl] at hbo
                              simp only [BinOp.isUnchecked, BinOp.isOverflowing, Bool.and_false,
                                Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hbo
                              cases hbo; try rfl
                          subst hok
                          have ⟨hsw, hss, hswf, hbits, _, _⟩ :=
                            truncateScalar_ok_spec hn h64 hpos htr
                          refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
                          rw [hbits]
                          cases op.signed with
                          | false =>
                            first
                              | exact (ofInt_add_nat a.val b.val).symm
                              | exact (ofInt_sub_nat a.val b.val).symm
                              | exact (ofInt_mul_nat a.val b.val).symm
                          | true =>
                            first
                              | exact (ofInt_add_int a.val b.val).symm
                              | exact (ofInt_sub_int a.val b.val).symm
                              | exact (ofInt_mul_int a.val b.val).symm
                    rcases hres with ⟨sv, rfl, hsw, hss, hswf, hbits⟩
                    have hdaEq : da = .int op.width op.signed n := by
                      unfold checkVal Val.ty? at hchk
                      simp only [hswf, ↓reduceIte, hsw, hss, ← htmD] at hchk
                      exact (aty_eq_of_mirTy_beq (x := .int op.width op.signed n)
                        ⟨hn, hnc⟩ hdaWf hchk).symm
                    subst hdaEq
                    dsimp only [compileTermV1]
                    simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hwn]; dsimp only; rw [hevL, hevR]; dsimp only
                    have hc1 : (intWidthEq op.width op.width &&
                        (op.signed == op.signed) && (n == n)) = true := by simp [intWidthEq_iff]
                    rw [dite_eq_left hc1, dite_eq_left hc1]
                    cases hkind : op.kind <;> rw [hkind] at hbits <;>
                      dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2] at hbits ⊢
                    all_goals
                      obtain ⟨env', henv'⟩ := aenv_set?_some hgetD (.int (.var _))
                      rw [henv']
                      have hrel' : EnvRelV1 pb.locals s2' env' :=
                        envRelV1_set? pb.locals slots1 env dst.localId henv1 hsetS henv'
                          ⟨sv, rfl, hsw, hss, hswf, hbits⟩
                      exact hIH N' hltN tgt s2' mem1 env' hrel' hrun'
              · simp only [hchk, Bool.not_false, ↓reduceIte] at hwp; cases hwp
        · rw [dite_eq_right hbl] at hpack; cases hpack
      · rw [dite_eq_right hbr] at hpack; cases hpack

private theorem compileTermV1_call_wp {p : Program} {pb : ParsedBodyV1}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hmap : pb.locals.map ATy.toMirTy = pb.body.locals)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (calleeTable : DefId → Option CalleeSig)
    (htable : ∀ id csig, calleeTable id = some csig →
      ∃ cpb : ParsedBodyV1,
        Trusted.MirSemantics.getElem? p.bodies id = some cpb.body ∧
        parseBodyV1 id cpb.body = some cpb ∧
        cpb.sig = csig)
    {Q : Post pb.retTy.flatTys} {X : XPost} {m : Mem 64}
    {cm : CallerMemory} {retVal : MVal}
    (Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals)))
    {N : Nat}
    (hIH : ∀ (N' : Nat), N' < N → ∀ (bIdx' : Nat) (slots' : List LocalSlot)
      (mem' : MemoryState) (env' : AEnv QVal pb.locals),
      EnvRelV1 pb.locals slots' env' →
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := bIdx', stmtIdx := 0, locals := slots' }]
        callerMem := cm, mem := mem'
      } N' = .done (.returned ⟨retVal, cm⟩) →
      wp (annealEnvV1 p) Q X (jumpBlock Js bIdx' env') m)
    {bIdx : Nat} {bb : BasicBlock}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    {callee : DefId} {args : List Operand} {dst : Place} {tgt : BasicBlockId} {uw : UnwindAction}
    (hterm : bb.terminator = .call callee args dst (some tgt) uw)
    {csig : CalleeSig} (hcsig : calleeTable callee = some csig)
    (hpe : dst.projection.isEmpty = true) (hsuppArgs : args.all opndSupportedV1 = true)
    {slots : List LocalSlot} {mem : MemoryState} {env : AEnv QVal pb.locals}
    (henv : EnvRelV1 pb.locals slots env)
    (hrun : runDetSteps p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length
        locals := slots
      }]
      callerMem := cm, mem
    } N = .done (.returned ⟨retVal, cm⟩)) :
    wp (annealEnvV1 p) Q X
      (compileTermV1 calleeTable Js env (.call callee args dst (some tgt) uw)) m := by
  have hnone := getElem?_length_none bb.statements
  obtain ⟨cpb, hcpbGet, hcpbParse, rfl⟩ := htable callee csig hcsig
  have ⟨hcid, _, hcmap, hcwf, hclen, _, _⟩ := parseBodyV1_sound hcpbParse
  have hcwfs : ∀ a, a ∈ cpb.paramTys → a.wf := fun a ha =>
    (hcwf a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))).1
  cases N with
  | zero =>
    dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone] at hrun
    simp only [Nat.beq_refl, ↓reduceIte, hterm, hcpbGet] at hrun
    exact absurd hrun ((evalCallTerminator_inv ..).1 _)
  | succ n1 =>
    dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone] at hrun
    simp only [Nat.beq_refl, ↓reduceIte, hterm, hcpbGet] at hrun
    dsimp only [evalCallTerminator] at hrun
    by_cases hbad : (!callTargetAdmitted pb.body bb cpb.body args dst (some tgt) uw ||
        cpb.body.isExternal || cpb.body.basicBlocks.isEmpty ||
        !storageAnnotationsInBounds cpb.body || !discriminantTypesValid cpb.body ||
        !castTypesValid cpb.body || !assignTypesValid cpb.body ||
        !cpb.body.locals.all isSupportedScalarOrUnitTy) = true
    · rw [ite_eq_left hbad] at hrun; cases hrun
    · rw [ite_eq_right hbad] at hrun
      cases hca : evalCallArgs pb.body.locals slots mem _ args _ with
      | error _ => rw [hca] at hrun; cases hrun
      | ok ca =>
        rcases ca with ⟨avals, slots1, mem1⟩
        rw [hca] at hrun; dsimp only at hrun
        cases hgd : Trusted.MirSemantics.getElem? slots1 dst.localId with
        | none => rw [hgd] at hrun; cases hrun
        | some sl =>
          rw [hgd] at hrun
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases hrun
          | immediate _ =>
            dsimp only at hrun
            have hparamMap : (cpb.body.locals.drop 1).take cpb.body.argumentCount =
                cpb.paramTys.map ATy.toMirTy := by
              rw [← hcmap]; dsimp only [ParsedBodyV1.locals]
              rw [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_append,
                List.take_left' (by rw [List.length_map, hclen])]
            rw [← hmap, hparamMap] at hca
            obtain ⟨packed, hpack, hvals, henv1, _⟩ :=
              packCallArgs_sound hwfLocs _ cpb.paramTys hcwfs args hsuppArgs henv hca
            let cFrame : FrameState := {
              defId := callee, blockIdx := 0, stmtIdx := 0,
              locals := initLocalsLoop cpb.body avals 0 cpb.body.locals,
              sysrootOp? := none, retDst? := some dst, retTarget? := some tgt
            }
            let callerFrame : FrameState := {
              defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length,
              locals := slots1
            }
            obtain ⟨k, cRetVal, fRet, mRet, mem2, slots2, dst', tgt', cbody', dstTy,
              hltK, hsubD, hdst', _, htgt', hcb', hdt', hwp, hld, hlt', hrem⟩ :=
              runDetSteps_pop_frame p n1 [cFrame] (List.cons_ne_nil _ _) callerFrame cm mem1
                (.returned ⟨retVal, cm⟩) hrun
            simp only [List.getLast_singleton] at hld hlt'
            rw [hld] at hdst'; cases hdst'
            rw [hlt'] at htgt'; cases htgt'
            dsimp only [activeFrameBody] at hcb'; rw [hpb] at hcb'; cases hcb'
            have hcRoot : runDetSteps p {
              frames := [{
                defId := cpb.defId, blockIdx := 0, stmtIdx := 0,
                locals := initLocalsLoop cpb.body avals 0 cpb.body.locals
              }]
              callerMem := cm, mem := mem1
            } k = .done (.returned ⟨cRetVal, cm⟩) := by
              have hcl := runDetSteps_clear_bottom_retMeta p k [] cFrame cm mem1
                (.returned ⟨cRetVal, cm⟩) hsubD
              dsimp only [List.nil_append] at hcl
              rw [hcid]; exact hcl
            rw [← hmap] at hdt'
            obtain ⟨da, dav, hgetD, htmD⟩ := locals_getElem?_toMirTy (env := env) hdt'
            unfold writePlace at hwp
            by_cases hchk : checkVal cRetVal dstTy = true
            · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwp
              obtain ⟨dsl, hdsl, hrelD⟩ :=
                envRelV1_get? pb.locals slots1 env dst.localId henv1 hgetD
              rw [hdsl] at hwp
              cases dsl with
              | dead => cases hwp
              | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrelD
              | immediate _ =>
                cases hsetS : Trusted.MirSemantics.setElem? slots1 dst.localId
                    (.immediate (some cRetVal)) with
                | none => rw [hsetS] at hwp; cases hwp
                | some s2' =>
                  rw [hsetS] at hwp; simp only [Except.ok.injEq, Prod.mk.injEq] at hwp
                  rcases hwp with ⟨rfl, rfl⟩
                  have hcta :
                      callTargetAdmitted pb.body bb cpb.body args dst (some tgt) uw = true := by
                    cases h0 : callTargetAdmitted pb.body bb cpb.body args dst (some tgt) uw
                    · exfalso; apply hbad; simp [h0]
                    · rfl
                  have hdaEq : da = cpb.retTy := by
                    unfold callTargetAdmitted at hcta
                    have h0 : Trusted.MirSemantics.getElem? cpb.body.locals 0 =
                        some cpb.retTy.toMirTy := by rw [← hcmap]; rfl
                    have hd' : Trusted.MirSemantics.getElem? pb.body.locals dst.localId =
                        some dstTy := by rw [← hmap]; exact hdt'
                    rw [h0, hd'] at hcta; dsimp only at hcta
                    have hretMatch : MirTy.beq dstTy cpb.retTy.toMirTy = true := by
                      cases hbm : MirTy.beq dstTy cpb.retTy.toMirTy
                      · simp [hbm] at hcta
                      · rfl
                    rw [← htmD] at hretMatch
                    exact aty_eq_of_mirTy_beq (aenv_get?_wf hwfLocs hgetD)
                      (hcwf cpb.retTy List.mem_cons_self).1 hretMatch
                  subst hdaEq
                  dsimp only [compileTermV1]
                  simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [hcsig]; dsimp only [ParsedBodyV1.sig]; rw [hpack]; dsimp only
                  refine ⟨fun r m' => m' = m ∧ ValRelV1 cpb.retTy cRetVal r, fun _ _ _ _ => False,
                    ?_, ?_, fun _ _ _ _ h => False.elim h⟩
                  · exact ⟨cpb.defId, cpb.body, cpb, hcid.symm ▸ hcpbGet, hcid.symm ▸ hcpbParse,
                      rfl, rfl, rfl, avals, k, cRetVal, mem1, cm, hvals, hcRoot,
                      fun rv hrv => ⟨rfl, hrv⟩⟩
                  · intro resTup m' ⟨hm', hrv⟩
                    subst hm'
                    obtain ⟨env', henv'⟩ := aenv_set?_some hgetD (AVal.ofTup cpb.retTy resTup)
                    dsimp only
                    rw [henv']
                    have hrel' : EnvRelV1 pb.locals s2' env' :=
                      envRelV1_set? pb.locals slots1 env dst.localId henv1 hsetS henv'
                        (by dsimp only [SlotRelV1, AValRelV1]; rw [AVal.eval_ofTup]; exact hrv)
                    exact hIH (n1 - k - 1) (by omega) tgt s2' mRet env' hrel' hrem
            · simp only [hchk, Bool.not_false, ↓reduceIte] at hwp; cases hwp

private theorem evalPrimitiveOperand_preserves_envRelV1 {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf) {slots sls1 : List LocalSlot}
    {mem mem1 : MemoryState} {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {opnd : Operand} {v0 : MVal}
    (hs : evalPrimitiveOperand (locals.map ATy.toMirTy) slots mem opnd = .ok (v0, sls1, mem1)) :
    EnvRelV1 locals sls1 env := by
  unfold evalPrimitiveOperand at hs
  cases ho : evalOperandToSlot (locals.map ATy.toMirTy) slots mem isPrimitiveReadableTy opnd with
  | error _ => rw [ho] at hs; cases hs
  | ok t0 =>
    rcases t0 with ⟨ty0, ov0, sls1', mem1'⟩
    rw [ho] at hs; dsimp only at hs
    by_cases hpr : (!isPrimitiveReadableTy ty0) = true
    · rw [ite_eq_left hpr] at hs; cases hs
    · rw [ite_eq_right hpr] at hs
      cases ov0 with
      | none => cases hs
      | some _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨_, rfl, _⟩
        cases opnd with
        | constant c =>
          dsimp only [evalOperandToSlot] at ho
          cases hcl : evalConstLit c.ty c.lit with
          | error _ => rw [hcl] at ho; cases ho
          | ok _ => rw [hcl] at ho; cases ho; exact henv
        | copy p0 =>
          dsimp only [evalOperandToSlot] at ho
          cases hgl : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p0.localId with
          | none => rw [hgl] at ho; cases ho
          | some _ =>
            obtain ⟨a, av, hget, _⟩ := locals_getElem?_toMirTy (env := env) hgl
            obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? locals slots env p0.localId henv hget
            rw [hgl, hsl] at ho
            cases sl with
            | dead => cases ho
            | immediate o =>
              cases o with
              | none => dsimp only at ho; split at ho <;> cases ho
              | some _ => dsimp only at ho; split at ho <;> cases ho; exact henv
            | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrel
        | move p0 =>
          dsimp only [evalOperandToSlot] at ho
          cases hgl : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p0.localId with
          | none => rw [hgl] at ho; cases ho
          | some lty =>
            obtain ⟨a, av, hget, htm⟩ := locals_getElem?_toMirTy (env := env) hgl
            obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? locals slots env p0.localId henv hget
            rw [hgl, hsl] at ho
            cases sl with
            | dead => cases ho
            | immediate o =>
              cases o with
              | none =>
                dsimp only at ho; split at ho
                · cases ho
                · cases hst : Trusted.MirSemantics.setElem? slots p0.localId
                      (liveUninitSlot lty) <;>
                    rw [hst] at ho <;> cases ho
              | some _ =>
                dsimp only at ho; split at ho <;> try cases ho
                cases hset : Trusted.MirSemantics.setElem? slots p0.localId
                    (liveUninitSlot lty) with
                | none => rw [hset] at ho; cases ho
                | some sls' =>
                  rw [hset] at ho; simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                  rcases ho with ⟨_, _, rfl, _⟩
                  refine envRelV1_deinit_slot locals slots sls' env p0.localId henv hset ?_
                  intro a' av' hget'; rw [hget] at hget'; cases hget'
                  rw [← htm]; exact slotRelV1_liveUninit a (aenv_get?_wf hwfLocs hget) av
            | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrel

private theorem compileTermV1_wp {p : Program} {pb : ParsedBodyV1}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hmap : pb.locals.map ATy.toMirTy = pb.body.locals)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (calleeTable : DefId → Option CalleeSig)
    (htable : ∀ id csig, calleeTable id = some csig →
      ∃ cpb : ParsedBodyV1,
        Trusted.MirSemantics.getElem? p.bodies id = some cpb.body ∧
        parseBodyV1 id cpb.body = some cpb ∧
        cpb.sig = csig)
    {Q : Post pb.retTy.flatTys} {X : XPost} {m : Mem 64}
    {cm : CallerMemory} {retVal : MVal}
    (hretQ : ∀ rv, ValRelV1 pb.retTy retVal rv → Q rv m)
    (Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals)))
    {N : Nat}
    (hIH : ∀ (N' : Nat), N' < N → ∀ (bIdx' : Nat) (slots' : List LocalSlot)
      (mem' : MemoryState) (env' : AEnv QVal pb.locals),
      EnvRelV1 pb.locals slots' env' →
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := bIdx', stmtIdx := 0, locals := slots' }]
        callerMem := cm, mem := mem'
      } N' = .done (.returned ⟨retVal, cm⟩) →
      wp (annealEnvV1 p) Q X (jumpBlock Js bIdx' env') m)
    {bIdx : Nat} {bb : BasicBlock}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    (hclean : bb.cleanup = false)
    {allowedIds : List DefId}
    (htok : termCallsIn allowedIds bb.terminator = true)
    (hcallKnown : ∀ id, memNat id allowedIds = true → ∃ csig, calleeTable id = some csig)
    {slots : List LocalSlot} {mem : MemoryState} {env : AEnv QVal pb.locals}
    (henv : EnvRelV1 pb.locals slots env)
    (hrun : runDetSteps p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length
        locals := slots
      }]
      callerMem := cm, mem
    } N = .done (.returned ⟨retVal, cm⟩)) :
    wp (annealEnvV1 p) Q X (compileTermV1 calleeTable Js env bb.terminator) m := by
  have hnone := getElem?_length_none bb.statements
  cases hterm : bb.terminator with
  | goto tgt =>
    cases N with
    | zero =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm, evalTerminator,
        attachCallers, jumpToBlock] at hrun
      cases hrun
    | succ n' =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm, evalTerminator,
        attachCallers, jumpToBlock] at hrun
      exact hIH n' (by omega) tgt slots mem env henv hrun
  | return_ =>
    cases N <;> dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
    all_goals
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm, evalTerminator, hclean,
        Bool.false_eq_true, ↓reduceIte] at hrun
      cases env with
      | mk av0 rest =>
        cases slots with
        | nil => exact False.elim henv
        | cons sl0 sls =>
          dsimp only [Trusted.MirSemantics.getElem?] at hrun
          cases sl0 with
          | immediate o =>
            cases o with
            | none => cases hrun
            | some v0 =>
              simp only [StepResult.done.injEq, TerminalOut.returned.injEq, Out.mk.injEq] at hrun
              rcases hrun with ⟨rfl, _⟩
              dsimp only [ParsedBodyV1.locals, compileTermV1, AEnv.get?, wp]
              rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
              exact hretQ _ henv.1
          | dead => cases hrun
          | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim henv.1
  | unreachable =>
    exfalso
    cases N <;> dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun <;>
      (rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun;
       rw [hnone] at hrun; simp [hterm, evalTerminator, attachCallers] at hrun)
  | assert cond expected msg tgt uw =>
    cases N with
    | zero =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm] at hrun
      let fr : FrameState :=
        { defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length, locals := slots }
      have ⟨hnd, hti⟩ := evalTerminator_not_return_inv pb.body bb fr mem cm p.panicStrategy
        p.hasLocalPanicHandler (by rw [hterm]; intro h; cases h)
      cases hres : evalTerminator pb.body bb fr mem cm p.panicStrategy p.hasLocalPanicHandler with
      | done o => exact absurd hres (hnd o)
      | fault _ => rw [hres] at hrun; cases hrun
      | step st =>
        obtain ⟨f1, hsf, _⟩ := hti st hres
        rw [hres] at hrun; dsimp only [attachCallers] at hrun; cases hrun
    | succ n' =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm, evalTerminator, attachCallers] at hrun
      rw [← hmap] at hrun
      cases hs : evalPrimitiveOperand (pb.locals.map ATy.toMirTy) slots mem cond with
      | error _ => rw [hs] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨v0, sls1, mem1⟩
        rw [hs] at hrun; dsimp only at hrun
        cases v0 with
        | bool b =>
          dsimp only at hrun
          by_cases he : (b == expected) = true
          · rw [ite_eq_left he] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) tgt sls1 mem1 env
              (evalPrimitiveOperand_preserves_envRelV1 hwfLocs henv hs) hrun
          · rw [ite_eq_right he] at hrun; cases hrun
        | _ => cases hrun
  | switchInt discr targets =>
    rw [hterm] at htok; dsimp only [termCallsIn] at htok
    cases N with
    | zero =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm] at hrun
      let fr : FrameState :=
        { defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length, locals := slots }
      have ⟨hnd, hti⟩ := evalTerminator_not_return_inv pb.body bb fr mem cm p.panicStrategy
        p.hasLocalPanicHandler (by rw [hterm]; intro h; cases h)
      cases hres : evalTerminator pb.body bb fr mem cm p.panicStrategy p.hasLocalPanicHandler with
      | done o => exact absurd hres (hnd o)
      | fault _ => rw [hres] at hrun; cases hrun
      | step st =>
        obtain ⟨f1, hsf, _⟩ := hti st hres
        rw [hres] at hrun; dsimp only [attachCallers] at hrun; cases hrun
    | succ n' =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone] at hrun
      simp only [Nat.beq_refl, ↓reduceIte, hterm, evalTerminator, attachCallers] at hrun
      rw [← hmap] at hrun
      cases hs : evalPrimitiveOperand (pb.locals.map ATy.toMirTy) slots mem discr with
      | error _ => rw [hs] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨dv, sls1, mem1⟩
        rw [hs] at hrun; dsimp only at hrun
        obtain ⟨a, av, hawf, hevO, hrel, henv1, _⟩ :=
          evalPrimitiveOperand_sound hwfLocs henv htok hs
        dsimp only [compileTermV1]; rw [hevO]; dsimp only
        cases av with
        | int iv =>
          rcases hawf with ⟨hn, hnc⟩
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨sv, rfl, rfl, rfl, _, hiv⟩
          change iv.val = BitVec.ofNat _ sv.bits.toNat at hiv
          dsimp only at hrun
          cases htres : evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches with
          | error _ => rw [htres] at hrun; cases hrun
          | ok tgt =>
            rw [htres] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact emitSwitchInt_scalar_wp hn (by omega) (by omega) hiv
              (hIH n' (by omega) tgt sls1 mem1 env henv1 hrun) targets.branches htres
        | bool bv =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel; subst hrel
          dsimp only at hrun
          cases htres : evalBoolSwitchBranches bv.val targets.otherwise targets.branches with
          | error _ => rw [htres] at hrun; cases hrun
          | ok tgt =>
            rw [htres] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact emitSwitchInt_bool_wp (hIH n' (by omega) tgt sls1 mem1 env henv1 hrun)
              targets.branches htres
        | char cv =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨ch, rfl, hcv⟩
          change cv.val = BitVec.ofNat 32 ch.toNat at hcv
          dsimp only at hrun
          cases htres : evalCharSwitchBranches ch targets.otherwise targets.branches with
          | error _ => rw [htres] at hrun; cases hrun
          | ok tgt =>
            rw [htres] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact emitSwitchInt_char_wp hcv (hIH n' (by omega) tgt sls1 mem1 env henv1 hrun)
              targets.branches htres
        | unit =>
          dsimp only [AValRelV1, ValRelV1] at hrel; subst hrel
          cases hbr : targets.branches with
          | nil =>
            rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) targets.otherwise sls1 mem1 env henv1 hrun
          | cons _ _ => rw [hbr] at hrun; cases hrun
        | ordering _ =>
          dsimp only [AValRelV1, ValRelV1] at hrel; rcases hrel with ⟨_, rfl, _⟩
          cases hbr : targets.branches with
          | nil =>
            rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) targets.otherwise sls1 mem1 env henv1 hrun
          | cons _ _ => rw [hbr] at hrun; cases hrun
        | enumZst =>
          dsimp only [AValRelV1, ValRelV1] at hrel; subst hrel
          cases hbr : targets.branches with
          | nil =>
            rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) targets.otherwise sls1 mem1 env henv1 hrun
          | cons _ _ => rw [hbr] at hrun; cases hrun
        | enumScalar _ =>
          dsimp only [AValRelV1, ValRelV1] at hrel; rcases hrel with ⟨_, _, rfl, _, _⟩
          cases hbr : targets.branches with
          | nil =>
            rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) targets.otherwise sls1 mem1 env henv1 hrun
          | cons _ _ => rw [hbr] at hrun; cases hrun
        | ovPair _ _ =>
          dsimp only [AValRelV1, ValRelV1] at hrel; rcases hrel with ⟨_, rfl, _, _, _, _⟩
          cases hbr : targets.branches with
          | nil =>
            rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
            exact hIH n' (by omega) targets.otherwise sls1 mem1 env henv1 hrun
          | cons _ _ => rw [hbr] at hrun; cases hrun
        | sliceRef _ _ => exact False.elim hrel
  | sysrootCall op args dst optTgt uw =>
    rw [hterm] at htok
    cases optTgt with
    | none => simp [termCallsIn] at htok
    | some tgt =>
      dsimp only [termCallsIn] at htok
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at htok
      exact compileTermV1_sysrootCall_wp hpb hmap hwfLocs calleeTable Js hIH hbb hterm
        htok.1.1 htok.1.2 htok.2 henv hrun
  | call callee args dst optTgt uw =>
    rw [hterm] at htok
    cases optTgt with
    | none => simp [termCallsIn] at htok
    | some tgt =>
      dsimp only [termCallsIn] at htok
      simp only [Bool.and_eq_true] at htok
      obtain ⟨csig, hcsig⟩ := hcallKnown callee htok.1.1
      exact compileTermV1_call_wp hpb hmap hwfLocs calleeTable htable Js hIH hbb hterm
        hcsig htok.1.2 htok.2 henv hrun
  | unwindResume | coreCall _ _ _ _ _ | callNe _ _ _ _ _ | callVia _ _ _ _ _ _
  | drop _ _ _ | unsupported =>
    rw [hterm] at htok; cases htok

private theorem compileStmtsV1_wp {p : Program} {pb : ParsedBodyV1}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hmap : pb.locals.map ATy.toMirTy = pb.body.locals)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (calleeTable : DefId → Option CalleeSig)
    (htable : ∀ id csig, calleeTable id = some csig →
      ∃ cpb : ParsedBodyV1,
        Trusted.MirSemantics.getElem? p.bodies id = some cpb.body ∧
        parseBodyV1 id cpb.body = some cpb ∧
        cpb.sig = csig)
    {Q : Post pb.retTy.flatTys} {X : XPost} {m : Mem 64}
    {cm : CallerMemory} {retVal : MVal}
    (hretQ : ∀ rv, ValRelV1 pb.retTy retVal rv → Q rv m)
    (Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals)))
    {bIdx : Nat} {bb : BasicBlock}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    (hclean : bb.cleanup = false)
    {allowedIds : List DefId}
    (htok : termCallsIn allowedIds bb.terminator = true)
    (hcallKnown : ∀ id, memNat id allowedIds = true → ∃ csig, calleeTable id = some csig)
    {N0 : Nat}
    (hIH : ∀ (N' : Nat), N' < N0 → ∀ (bIdx' : Nat) (slots' : List LocalSlot)
      (mem' : MemoryState) (env' : AEnv QVal pb.locals),
      EnvRelV1 pb.locals slots' env' →
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := bIdx', stmtIdx := 0, locals := slots' }]
        callerMem := cm, mem := mem'
      } N' = .done (.returned ⟨retVal, cm⟩) →
      wp (annealEnvV1 p) Q X (jumpBlock Js bIdx' env') m) :
    ∀ (stmtsRest : List StatementKind) (stmtIdx N : Nat),
      N ≤ N0 →
      bb.statements.drop stmtIdx = stmtsRest →
      stmtIdx + stmtsRest.length = bb.statements.length →
      stmtsRest.all (stmtSupportedV1 pb.locals) = true →
      ∀ (slots : List LocalSlot) (mem : MemoryState) (env : AEnv QVal pb.locals),
        EnvRelV1 pb.locals slots env →
        runDetSteps p {
          frames := [{ defId := pb.defId, blockIdx := bIdx, stmtIdx, locals := slots }]
          callerMem := cm, mem
        } N = .done (.returned ⟨retVal, cm⟩) →
        wp (annealEnvV1 p) Q X (compileStmtsV1 calleeTable Js bb.terminator stmtsRest env) m := by
  intro stmtsRest
  induction stmtsRest with
  | nil =>
    intro stmtIdx N hle _ hlen _ slots mem env henv hrun
    have hidx : stmtIdx = bb.statements.length := by simp at hlen; exact hlen
    subst hidx
    exact compileTermV1_wp hpb hmap hwfLocs calleeTable htable hretQ Js
      (fun N' hlt => hIH N' (by omega)) hbb hclean htok hcallKnown henv hrun
  | cons stmt rest ih =>
    intro stmtIdx N hle hdrop hlen hsupp slots mem env henv hrun
    simp only [List.all_cons, Bool.and_eq_true] at hsupp
    have hgetStmt : Trusted.MirSemantics.getElem? bb.statements stmtIdx = some stmt := by
      have go : ∀ {α : Type} (xs : List α) (i : Nat) (x : α) (tl : List α),
          xs.drop i = x :: tl → Trusted.MirSemantics.getElem? xs i = some x := by
        intro α xs; induction xs with
        | nil => intro i x tl h; simp at h
        | cons hd ys ihy =>
          intro i x tl h; cases i with | zero => cases h; rfl | succ k => exact ihy k x tl h
      exact go bb.statements stmtIdx stmt rest hdrop
    have hdrop' : bb.statements.drop (stmtIdx + 1) = rest := by
      have go : ∀ {α : Type} (xs : List α) (i : Nat) (x : α) (tl : List α),
          xs.drop i = x :: tl → xs.drop (i + 1) = tl := by
        intro α xs; induction xs with
        | nil => intro i x tl h; simp at h
        | cons hd ys ihy =>
          intro i x tl h; cases i with | zero => cases h; rfl | succ k => exact ihy k x tl h
      exact go bb.statements stmtIdx stmt rest hdrop
    have hlen' : (stmtIdx + 1) + rest.length = bb.statements.length := by simp at hlen; omega
    cases N with
    | zero =>
      exfalso
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hgetStmt] at hrun; dsimp only at hrun
      let fr : FrameState := { defId := pb.defId, blockIdx := bIdx, stmtIdx, locals := slots }
      have ⟨hnd, _⟩ := evalStatement_inv pb.body fr mem cm stmt
      cases hres : evalStatement pb.body fr mem cm stmt with
      | done o => exact absurd hres (hnd o)
      | fault _ => rw [hres] at hrun; cases hrun
      | step _ => rw [hres] at hrun; cases hrun
    | succ n' =>
      dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hgetStmt] at hrun
      cases stmt with
      | nop =>
        dsimp only [evalStatement, attachCallers] at hrun
        exact ih (stmtIdx + 1) n' (by omega) hdrop' hlen' hsupp.2 slots mem env henv hrun
      | storageLive id =>
        dsimp only [evalStatement, attachCallers] at hrun
        rw [← hmap] at hrun
        cases hty : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) id with
        | none => rw [hty] at hrun; cases hrun
        | some lty =>
          obtain ⟨a, av, hget, htm⟩ := locals_getElem?_toMirTy (env := env) hty
          obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? pb.locals slots env id henv hget
          rw [hty] at hrun; dsimp only at hrun; rw [hsl] at hrun; dsimp only at hrun
          cases hset : Trusted.MirSemantics.setElem? slots id (liveUninitSlot lty) with
          | none => rw [hset] at hrun; cases hrun
          | some slots' =>
            rw [hset] at hrun; dsimp only at hrun
            have hdealloc : deallocateLocal mem sl = .ok mem := by
              cases sl <;> try rfl
              exact False.elim hrel
            rw [hdealloc] at hrun; dsimp only [attachCallers] at hrun
            have henv' : EnvRelV1 pb.locals slots' env := by
              refine envRelV1_deinit_slot pb.locals slots slots' env id henv hset ?_
              intro a' av' hget'; rw [hget] at hget'; cases hget'
              rw [← htm]; exact slotRelV1_liveUninit a (aenv_get?_wf hwfLocs hget) av
            exact ih (stmtIdx + 1) n' (by omega) hdrop' hlen' hsupp.2 slots' mem env henv' hrun
      | storageDead id =>
        dsimp only [evalStatement, attachCallers] at hrun
        by_cases h0 : Nat.beq id 0 = true
        · rw [ite_eq_left h0] at hrun; cases hrun
        · rw [ite_eq_right h0] at hrun
          cases hsl : Trusted.MirSemantics.getElem? slots id with
          | none => rw [hsl] at hrun; cases hrun
          | some sl =>
            rw [hsl] at hrun; dsimp only at hrun
            cases hset : Trusted.MirSemantics.setElem? slots id .dead with
            | none => rw [hset] at hrun; cases hrun
            | some slots' =>
              rw [hset] at hrun; dsimp only at hrun
              cases hd : deallocateLocal mem sl with
              | error _ => rw [hd] at hrun; cases hrun
              | ok mem' =>
                rw [hd] at hrun; dsimp only [attachCallers] at hrun
                have henv' : EnvRelV1 pb.locals slots' env :=
                  envRelV1_deinit_slot pb.locals slots slots' env id henv hset
                    (fun _ _ _ => trivial)
                exact ih (stmtIdx + 1) n' (by omega) hdrop' hlen' hsupp.2 slots' mem' env henv' hrun
      | assign dst rv =>
        have hrvs := rvalueSupportedV1_of_stmtSupportedV1 hsupp.1
        dsimp only [evalStatement, attachCallers] at hrun
        by_cases hpe : dst.projection.isEmpty = true
        · simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
          rw [← hmap] at hrun
          cases hty : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) dst.localId with
          | none => rw [hty] at hrun; cases hrun
          | some dstMirTy =>
            obtain ⟨dstTy, dav, hgetD, htmD⟩ := locals_getElem?_toMirTy (env := env) hty
            rw [hty] at hrun; dsimp only at hrun
            cases hrv : evalRvalue (pb.locals.map ATy.toMirTy) slots mem dstMirTy rv with
            | error _ => rw [hrv] at hrun; cases hrun
            | ok tup =>
              rcases tup with ⟨resVal, sls1, mem1⟩
              rw [hrv] at hrun; dsimp only at hrun
              cases hwp : writePlace sls1 mem1 dst.localId dstMirTy resVal with
              | error _ => rw [hwp] at hrun; cases hrun
              | ok wr =>
                rcases wr with ⟨sls2, mem2⟩
                rw [hwp] at hrun; dsimp only [attachCallers] at hrun
                have hdwf := aenv_get?_wf hwfLocs hgetD
                unfold writePlace at hwp
                by_cases hchk : checkVal resVal dstMirTy = true
                · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwp
                  dsimp only [compileStmtsV1]
                  simp only [hpe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetD]
                  rw [← htmD] at hrv hchk
                  have henv1 : EnvRelV1 pb.locals sls1 env :=
                    (compileRvalueV1_wp (Γ := annealEnvV1 p) (rs := []) (Q := fun _ _ => True)
                      (X := fun _ _ _ _ => True) (m := m) hwfLocs henv hdwf hrvs hrv hchk
                      (k := fun _ => .ret ()) (fun _ _ => trivial)).2.1
                  obtain ⟨dsl, hdsl, hrelD⟩ :=
                    envRelV1_get? pb.locals sls1 env dst.localId henv1 hgetD
                  rw [hdsl] at hwp
                  cases dsl with
                  | dead => cases hwp
                  | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrelD
                  | immediate _ =>
                    cases hsetS : Trusted.MirSemantics.setElem? sls1 dst.localId
                        (.immediate (some resVal)) with
                    | none => rw [hsetS] at hwp; cases hwp
                    | some s2' =>
                      rw [hsetS] at hwp; simp only [Except.ok.injEq, Prod.mk.injEq] at hwp
                      rcases hwp with ⟨rfl, rfl⟩
                      refine (compileRvalueV1_wp (Γ := annealEnvV1 p)
                        (rs := pb.retTy.flatTys) (Q := Q) (X := X) (m := m)
                        hwfLocs henv hdwf hrvs hrv hchk (k := _) (fun av' hrel' => by
                          obtain ⟨env', henv'⟩ := aenv_set?_some hgetD av'
                          rw [henv']
                          have hrel2 : EnvRelV1 pb.locals s2' env' :=
                            envRelV1_set? pb.locals sls1 env dst.localId henv1 hsetS henv' hrel'
                          exact ih (stmtIdx + 1) n' (by omega) hdrop' hlen' hsupp.2 s2' mem1 env'
                            hrel2 hrun)).1
                · simp only [hchk, Bool.not_false, ↓reduceIte] at hwp; cases hwp
        · simp only [hpe, Bool.not_false, ↓reduceIte] at hrun; cases hrun
      | placeMention _ | unsupported =>
        dsimp only [stmtSupportedV1] at hsupp; cases hsupp.1

/-! ## 4. Whole-Body, Whole-Program & Contract Bridge Theorems (`<= std3`) -/

/-- Soundness of a single compiled Profile v1 body against `annealSpecV1`. -/
public theorem compileBodyFuncV1_sound {p : Program} {pb : ParsedBodyV1}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hparse : parseBodyV1 pb.defId pb.body = some pb)
    (calleeTable : DefId → Option CalleeSig)
    (htable : ∀ id csig, calleeTable id = some csig →
      ∃ cpb : ParsedBodyV1,
        Trusted.MirSemantics.getElem? p.bodies id = some cpb.body ∧
        parseBodyV1 id cpb.body = some cpb ∧
        cpb.sig = csig)
    {allowedIds : List DefId}
    (hbody : bodyCallsOnlyIn allowedIds pb.locals pb.body = true)
    (hcallKnown : ∀ id, memNat id allowedIds = true → ∃ csig, calleeTable id = some csig)
    {xs : Tup QVal (flatTysList pb.paramTys)} {m : Mem 64} {Q : Post pb.retTy.flatTys} {X : XPost}
    (hspec : annealSpecV1 p pb xs m Q X) :
    Func.wp (annealEnvV1 p)
      (compileBodyFuncV1 calleeTable pb.retTy pb.paramTys pb.restTys pb.body.basicBlocks)
      xs m Q X := by
  have ⟨_, _, hmap, hwfAll, hlen, _, _⟩ := parseBodyV1_sound hparse
  have hwfLocs : ∀ a, a ∈ pb.locals → a.wf := fun a ha => (hwfAll a ha).1
  rcases hspec with ⟨argVals, N0, retVal, mem0, cm, hvals, hrun0, hretQ⟩
  dsimp only [Func.wp, compileBodyFuncV1, wp]
  intro Js hc
  have hmain : ∀ (N : Nat) (bIdx : Nat) (slots : List LocalSlot) (mem : MemoryState)
      (env : AEnv QVal pb.locals),
      EnvRelV1 pb.locals slots env →
      runDetSteps p {
        frames := [{ defId := pb.defId, blockIdx := bIdx, stmtIdx := 0, locals := slots }]
        callerMem := cm, mem
      } N = .done (.returned ⟨retVal, cm⟩) →
      wp (annealEnvV1 p) Q X (jumpBlock Js bIdx env) m := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro bIdx slots mem env henv hrun
      have hbbEx : ∃ bb, Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb := by
        cases hb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx with
        | some bb => exact ⟨bb, rfl⟩
        | none =>
          exfalso
          cases N <;> dsimp only [runDetSteps, evalStep, activeFrameBody] at hrun <;>
            (rw [hpb] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun)
      rcases hbbEx with ⟨bb, hbb⟩
      obtain ⟨j, hj, hclosed⟩ := lookupRepLabel_closed calleeTable Js pb.body.basicBlocks Js
        bIdx bb hc hbb
      dsimp only [jumpBlock]; rw [hj]; dsimp only [wp]
      apply hclosed env
      have hbbOk : !bb.cleanup = true ∧ bb.statements.all (stmtSupportedV1 pb.locals) = true ∧
          termCallsIn allowedIds bb.terminator = true := by
        unfold bodyCallsOnlyIn at hbody
        have h1 := (List.all_eq_true.mp hbody) bb (getElem?_mem hbb)
        simp only [Bool.and_eq_true] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      have hclean : bb.cleanup = false := by
        cases hc : bb.cleanup <;> simp [hc] at hbbOk ⊢
      exact compileStmtsV1_wp hpb hmap hwfLocs calleeTable htable hretQ Js hbb hclean hbbOk.2.2
        hcallKnown ih bb.statements 0 N (Nat.le_refl N) (List.drop_zero (l := bb.statements))
        (Nat.zero_add _) hbbOk.2.1 slots mem (AEnv.unpack pb.locals (vals (AEnv.pack env)))
        (envRelV1_unpack_pack pb.locals slots env henv) hrun
  exact hmain N0 0 (initLocalsLoop pb.body argVals 0 pb.body.locals) mem0
    (initEntryEnv pb.retTy pb.paramTys pb.restTys xs)
    (initEntryEnv_relV1 pb hmap hwfLocs hlen hvals) hrun0

/-- Once-and-for-all Profile v1 compiler soundness theorem (`<= std3`):
every `LeanQbe.T.Module` produced by `compileProgV1 p` satisfies `ModuleOk (annealEnvV1 p) M`. -/
public theorem compileProgV1_sound (p : Program) (M : LeanQbe.T.Module)
    (hcomp : compileProgV1 p = .ok M) :
    ModuleOk (annealEnvV1 p) M := by
  unfold compileProgV1 at hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  by_cases hndAll : stringsNodup (p.bodies.map Body.identity) = true
  · simp only [hndAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
    cases hpAll : parseAllBodiesV1 p.bodies with
    | none => rw [hpAll] at hcomp; cases hcomp
    | some pbs =>
      rw [hpAll] at hcomp; dsimp only at hcomp
      cases htopo : topoSortLoop (pbs.map fun pb => (pb.defId, bodyCallsV1 pb.body))
          (pbs.length + 1) [] (pbs.map fun pb => (pb.defId, bodyCallsV1 pb.body)) with
      | none => rw [htopo] at hcomp; cases hcomp
      | some order =>
        rw [htopo] at hcomp; dsimp only at hcomp
        cases hord : checkOrderedBodiesV1 pbs order with
        | none => rw [hord] at hcomp; cases hcomp
        | some ordered =>
          rw [hord] at hcomp; dsimp only at hcomp
          by_cases hndOrd : stringsNodup (ordered.map fun pb => pb.body.identity) = true
          · simp only [hndOrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Except.ok.injEq] at hcomp
            subst hcomp
            have ⟨hmemAll, huniqId⟩ := parseAllBodiesV1_go_sound 0 p.bodies pbs hpAll
            have ⟨hmemOrd, hsplitOrd⟩ := checkOrderedBodiesV1_go_sound pbs [] order ordered hord
            have hnodupBodies : (p.bodies.map Body.identity).Nodup :=
              stringsNodup_implies_nodup hndAll
            let calleeTable : DefId → Option CalleeSig :=
              fun id => (findParsedV1 pbs id).map ParsedBodyV1.sig
            have htable : ∀ id csig, calleeTable id = some csig →
                ∃ cpb : ParsedBodyV1,
                  Trusted.MirSemantics.getElem? p.bodies id = some cpb.body ∧
                  parseBodyV1 id cpb.body = some cpb ∧
                  cpb.sig = csig := by
              intro id csig hc
              simp only [calleeTable, Option.map_eq_some_iff] at hc
              rcases hc with ⟨cpb, hfp, rfl⟩
              have ⟨hmem, hid⟩ := findParsedV1_mem hfp
              have ⟨_, hget, hparse⟩ := hmemAll cpb hmem
              rw [Nat.sub_zero, hid] at hget
              rw [hid] at hparse
              exact ⟨cpb, hget, hparse, rfl⟩
            refine ⟨?_, ?_⟩
            · dsimp only [Module.namesNodup, Module.names]
              simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def,
                compileParsedBodyV1]
              exact stringsNodup_implies_nodup hndOrd
            · intro pre fn post hsplit
              have hsplitPb : ∃ prePb pb postPb,
                  ordered = prePb ++ pb :: postPb ∧
                  pre = prePb.map (compileParsedBodyV1 calleeTable) ∧
                  fn = compileParsedBodyV1 calleeTable pb ∧
                  post = postPb.map (compileParsedBodyV1 calleeTable) := by
                have go : ∀ (f : ParsedBodyV1 → Fn) (xs : List ParsedBodyV1) (l : List Fn)
                    (y : Fn) (r : List Fn), xs.map f = l ++ y :: r →
                    ∃ (l' : List ParsedBodyV1) (x : ParsedBodyV1) (r' : List ParsedBodyV1),
                      xs = l' ++ x :: r' ∧ l = l'.map f ∧ y = f x ∧ r = r'.map f := by
                  intro f xs; induction xs with
                  | nil => intro l y r h; cases l <;> cases h
                  | cons hd tl ih =>
                    intro l y r h; cases l with
                    | nil => cases h; exact ⟨[], hd, tl, rfl, rfl, rfl, rfl⟩
                    | cons b l' =>
                      injection h with hhd htl
                      obtain ⟨l0, x0, r0, h1, h2, h3, h4⟩ := ih l' y r htl
                      exact ⟨hd :: l0, x0, r0, by simp [h1], by simp [hhd, h2], h3, h4⟩
                exact go (compileParsedBodyV1 calleeTable) ordered pre fn post hsplit
              rcases hsplitPb with ⟨prePb, pb, postPb, hordEq, rfl, rfl, rfl⟩
              have hpbMem : pb ∈ pbs :=
                hmemOrd pb (by rw [hordEq]; exact List.mem_append_right _ List.mem_cons_self)
              have ⟨_, hpbGet, hpbParse⟩ := hmemAll pb hpbMem
              rw [Nat.sub_zero] at hpbGet
              have ⟨hbodyCalls, hfindPre⟩ := hsplitOrd prePb pb postPb hordEq
              rw [List.append_nil] at hbodyCalls
              have hcallKnown : ∀ id, memNat id (prePb.map ParsedBodyV1.defId) = true →
                  ∃ csig, calleeTable id = some csig := by
                intro id hid
                obtain ⟨pbc, hpbcPre, hpbcId⟩ := hfindPre id hid
                have hpbcMem : pbc ∈ pbs :=
                  hmemOrd pbc (by rw [hordEq]; exact List.mem_append_left _ hpbcPre)
                have hfp : ∃ pb', findParsedV1 pbs id = some pb' := by
                  cases h0 : findParsedV1 pbs id with
                  | some pb' => exact ⟨pb', rfl⟩
                  | none =>
                    exfalso
                    have := List.find?_eq_none.mp h0 pbc hpbcMem
                    simp [hpbcId] at this
                rcases hfp with ⟨pb', hfp⟩
                exact ⟨pb'.sig, by simp [calleeTable, hfp]⟩
              have hcallSig : ∀ id csig, memNat id (prePb.map ParsedBodyV1.defId) = true →
                  calleeTable id = some csig →
                  (csig.name, flatTysList csig.paramTys, csig.retTy.flatTys) ∈
                    (prePb.map (compileParsedBodyV1 calleeTable)).map Fn.sig ++
                    List.map Extern.sig [] := by
                intro id csig hid hcs
                obtain ⟨pbc, hpbcPre, hpbcId⟩ := hfindPre id hid
                have hpbcMem : pbc ∈ pbs :=
                  hmemOrd pbc (by rw [hordEq]; exact List.mem_append_left _ hpbcPre)
                simp only [calleeTable, Option.map_eq_some_iff] at hcs
                rcases hcs with ⟨pb', hfp, rfl⟩
                have ⟨hpb'Mem, hpb'Id⟩ := findParsedV1_mem hfp
                have heq : pb' = pbc := huniqId pb' pbc hpb'Mem hpbcMem (hpb'Id.trans hpbcId.symm)
                subst heq
                exact List.mem_append_left _ (List.mem_map.mpr
                  ⟨compileParsedBodyV1 calleeTable pb',
                    List.mem_map.mpr ⟨pb', hpbcPre, rfl⟩, rfl⟩)
              refine ⟨compileBodyFuncV1_wf calleeTable pb.retTy pb.paramTys pb.restTys
                  pb.body.basicBlocks,
                compileParsedBodyV1_callsOk calleeTable (prePb.map ParsedBodyV1.defId)
                  hcallSig pb hbodyCalls,
                fun xs m Q X hspec => ?_⟩
              rcases hspec with ⟨defId', body', pb', hget', hparse', hidEq, ha, hr, hspec'⟩
              have ⟨_, hbody', _, _, _, _, _⟩ := parseBodyV1_sound hparse'
              have h1 := getElem?_map_eq Body.identity p.bodies pb.defId pb.body hpbGet
              have h2 := getElem?_map_eq Body.identity p.bodies defId' body' hget'
              rw [← hbody', hidEq] at h2
              have hidSame : defId' = pb.defId := nodup_getElem?_inj hnodupBodies h2 h1
              subst hidSame
              rw [hpbGet] at hget'; cases hget'
              have hpbEq : pb' = pb := Option.some.inj (hparse'.symm.trans hpbParse)
              subst hpbEq
              exact compileBodyFuncV1_sound hpbGet hpbParse calleeTable htable
                hbodyCalls hcallKnown hspec'
          · simp only [hndOrd, Bool.not_false, ↓reduceIte] at hcomp; cases hcomp
  · simp only [hndAll, Bool.not_false, ↓reduceIte] at hcomp; cases hcomp

/-- Bridge from Anneal's `BodyContractSatisfied` (`c.effects = .totalNormal`) into `annealEnvV1 p`,
giving total-correctness functional postconditions on the compiled `LeanQbe.T` function
(`<= std3`). -/
public theorem annealSpecV1_of_bodyContract {p : Program} {defId : DefId} {body : Body}
    {pb : ParsedBodyV1} {c : FnContract}
    (hparse : parseBodyV1 defId body = some pb)
    (hbc : BodyContractSatisfied p defId body c)
    (heff : c.effects = EffectMask.totalNormal)
    {argVals : List MVal} {xs : Tup QVal (flatTysList pb.paramTys)}
    (hvalid : ValidEntryArgs body argVals)
    (hvals : ValsRelV1 pb.paramTys argVals xs)
    (hpre : c.effectiveBehaviorPre body.isUnsafe { args := argVals })
    (m : Mem 64) :
    annealEnvV1 p pb.body.identity (flatTysList pb.paramTys) pb.retTy.flatTys xs m
      (fun rv m' => m' = m ∧ ∃ retVal, ValRelV1 pb.retTy retVal rv ∧
        c.postReturn { args := argVals } ⟨retVal, { allocations := [] }⟩)
      (fun _ _ _ _ => False) := by
  have ⟨hget, _, hforall⟩ := hbc
  have ⟨hwfFn, hbehFn⟩ := hforall argVals hvalid
  have hwf := hwfFn hpre.1
  have ⟨hpostAll, hndivFn⟩ := hbehFn hpre
  have hndiv : ¬ Diverges (entryProgForBody p defId) { args := argVals } :=
    hndivFn (by rw [heff]; rfl)
  obtain ⟨s₀, N, out, hinit, hrun, hbeh⟩ :=
    terminates_of_wellFormed_not_diverges (entryProgForBody p defId) { args := argVals } hwf hndiv
  have hsat := hpostAll out hbeh
  cases out with
  | unwound _ =>
    dsimp only [contractTerminalOutSatisfied] at hsat
    rw [heff] at hsat; cases hsat.1
  | aborted _ => exact False.elim hsat
  | returned retOut =>
    rcases retOut with ⟨retVal, outCm⟩
    have hs0 : s₀ = {
      frames := [{
        defId := defId
        blockIdx := 0
        stmtIdx := 0
        locals := initLocalsLoop body argVals 0 body.locals
      }]
      callerMem := { allocations := [] }
      mem := entryMemory
    } := by
      unfold initState entryProgForBody at hinit
      dsimp only at hinit
      by_cases h1 : (!Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 1) = true
      · rw [ite_eq_left h1] at hinit; cases hinit
      · rw [ite_eq_right h1] at hinit
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
        rw [hget] at hinit; dsimp only at hinit
        by_cases h2 : (body.isExternal || body.basicBlocks.isEmpty) = true
        · rw [ite_eq_left h2] at hinit; cases hinit
        · rw [ite_eq_right h2] at hinit
          by_cases h3 : (!Nat.blt body.argumentCount body.locals.length) = true
          · rw [ite_eq_left h3] at hinit; cases hinit
          · rw [ite_eq_right h3] at hinit
            by_cases h4 : (!storageAnnotationsInBounds body) = true
            · rw [ite_eq_left h4] at hinit; cases hinit
            · rw [ite_eq_right h4] at hinit
              by_cases h5 : (!discriminantTypesValid body) = true
              · rw [ite_eq_left h5] at hinit; cases hinit
              · rw [ite_eq_right h5] at hinit
                by_cases h6 : (!castTypesValid body) = true
                · rw [ite_eq_left h6] at hinit; cases hinit
                · rw [ite_eq_right h6] at hinit
                  by_cases h7 : (!assertConditionTypesValid body) = true
                  · rw [ite_eq_left h7] at hinit; cases hinit
                  · rw [ite_eq_right h7] at hinit
                    by_cases h8 : (!body.locals.all isSupportedScalarOrUnitTy) = true
                    · rw [ite_eq_left h8] at hinit; cases hinit
                    · rw [ite_eq_right h8] at hinit
                      by_cases h9 : (!callsAdmitted { p with entryDefId := defId } body) = true
                      · rw [ite_eq_left h9] at hinit; cases hinit
                      · rw [ite_eq_right h9] at hinit
                        by_cases h10 :
                            (!allCallBodiesStaticAdmitted
                              { p with entryDefId := defId } body) = true
                        · rw [ite_eq_left h10] at hinit; cases hinit
                        · rw [ite_eq_right h10] at hinit
                          by_cases h11 :
                              (!checkArgsMatch argVals
                                ((body.locals.drop 1).take body.argumentCount)) =
                                true
                          · rw [ite_eq_left h11] at hinit; cases hinit
                          · rw [ite_eq_right h11] at hinit
                            cases hinit; rfl
    have hstepEq : ∀ n s, runDetSteps (entryProgForBody p defId) s n = runDetSteps p s n := by
      intro n; induction n with
      | zero => intro s; rfl
      | succ k ih =>
        intro s; dsimp only [runDetSteps]
        have hstep1 : evalStep (entryProgForBody p defId) 0 s = evalStep p 0 s := rfl
        rw [hstep1]
        cases evalStep p 0 s <;> try rfl
        exact ih _
    rw [hs0, hstepEq] at hrun
    have hcmEq : outCm = { allocations := [] } :=
      runDetSteps_preserves_callerMem p N _ ⟨retVal, outCm⟩ hrun
    subst hcmEq
    have ⟨hpid, hpb', _, _, _, _, _⟩ := parseBodyV1_sound hparse
    refine ⟨defId, body, pb, hget, hparse, rfl, rfl, rfl,
      argVals, N, retVal, entryMemory, { allocations := [] }, hvals, ?_, ?_⟩
    · rw [hpid, hpb']; exact hrun
    · intro rv hrv; exact ⟨rfl, retVal, hrv, hsat⟩

#assert_std3 compileProgV1_sound
#assert_std3 annealSpecV1_of_bodyContract

end AnnealQbe
