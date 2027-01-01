module

public import LeanQbe.T.Bootstrap0.Sound0
import LeanQbe.T.FlatLemmas

/-!
# Bootstrap Stage B (`Bridge0Sound`): `Bridge0.ofTFlatModule` End-to-End Soundness

Bridges `Frontend.C0.TFlatFn` modules compiled via `Bridge0.ofTFlatModule` +
`Compiler0.leanqbe0Compile` + `PrintAsm0.printAsm0` into `Sound0` (`bridge_checkCallsOk0`,
`bridge_leanqbe0Compile_fnSpec`, `bridge_leanqbe0Compile_linked_layout`,
`bridge_leanqbe0Compile_layout`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64

/-! ## 1. `Bridge0.ofTFlatModule` + `Module.checkAcyclic` + `ModuleOk` Pipeline -/

private theorem except_bind_eq_ok {α β ε : Type} (x : Except ε α) (f : α → Except ε β)
    (y : β) (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => simp [bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem ty0ToTy_tyToTy0_loc {t : Ty} {t0 : Ty0} (h : tyToTy0 t = .ok t0) :
    ty0ToTy t0 = t := by
  cases t with
  | bool => cases h; rfl
  | bits n =>
    by_cases h8 : n = 8
    · subst h8; cases h; rfl
    · by_cases h16 : n = 16
      · subst h16; cases h; rfl
      · by_cases h32 : n = 32
        · subst h32; cases h; rfl
        · by_cases h64 : n = 64
          · subst h64; cases h; rfl
          · simp [tyToTy0, h8, h16, h32, h64] at h
  | float _ | pair _ _ => cases h

private theorem ty0ListToTy_tyListToTy0_loc :
    ∀ {ts : List Ty} {ts0 : List Ty0}, tyListToTy0 ts = .ok ts0 → ty0ListToTy ts0 = ts
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | t :: ts, ts0, h => by
    dsimp only [tyListToTy0] at h
    obtain ⟨t0, ht, h⟩ := except_bind_eq_ok _ _ _ h
    obtain ⟨rest0, hts, h⟩ := except_bind_eq_ok _ _ _ h
    simp only [Except.ok.injEq] at h
    subst h
    dsimp only [ty0ListToTy]
    rw [List.map_cons, ty0ToTy_tyToTy0_loc ht]
    exact congrArg (t :: ·) (ty0ListToTy_tyListToTy0_loc hts)

private inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons : ∀ {a b as bs}, R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

private theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → Forall2 S xs ys
  | _, _, .nil => .nil
  | _, _, .cons r hr => .cons (h _ _ r) (hr.imp h)

private theorem Forall2.append {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      Forall2 R xs₁ ys₁ → Forall2 R xs₂ ys₂ → Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons r h₁, h₂ => .cons r (Forall2.append h₁ h₂)

private theorem Forall2.map {α β γ δ : Type} {R : γ → δ → Prop} (f : α → γ) (g : β → δ) :
    ∀ {xs : List α} {ys : List β},
      Forall2 (fun x y => R (f x) (g y)) xs ys → Forall2 R (xs.map f) (ys.map g)
  | _, _, .nil => .nil
  | _, _, .cons r hr => .cons r (hr.map f g)

private theorem Forall2.exists_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → ∀ {a : α}, a ∈ xs → ∃ b ∈ ys, R a b
  | _, _, .cons h hr, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hrel⟩ := hr.exists_mem_left ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hrel⟩

private theorem Forall2.exists_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → ∀ {b : β}, b ∈ ys → ∃ a ∈ xs, R a b
  | _, _, .cons h hr, _, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hrel⟩ := hr.exists_mem_right hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hrel⟩

private theorem list_mapM_loop_except {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (acc ys : List β),
      List.mapM.loop f xs acc = .ok ys →
      ∃ zs, ys = acc.reverse ++ zs ∧ Forall2 (fun x y => f x = .ok y) xs zs
  | [], acc, ys, h => by
    simp only [List.mapM.loop, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simpa using h.symm, .nil⟩
  | x :: xs, acc, ys, h => by
    dsimp only [List.mapM.loop] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h; dsimp only [bind, Except.bind] at h
      obtain ⟨zs, hys, hrel⟩ := list_mapM_loop_except f xs (y :: acc) ys h
      refine ⟨y :: zs, ?_, .cons hx hrel⟩
      simpa [List.reverse_cons, List.append_assoc] using hys

private theorem list_mapM_except_forall₂ {α β ε : Type} (f : α → Except ε β)
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) :
    Forall2 (fun x y => f x = .ok y) xs ys := by
  obtain ⟨zs, hys, hrel⟩ := list_mapM_loop_except f xs [] ys h
  simpa using hys ▸ hrel

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, xs.eraseDups.Nodup
  | [] => by rw [List.eraseDups_nil]; exact List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at hm
      simp at hm
    · have : (List.filter (fun b => !b == a) as).length ≤ as.length :=
        List.length_filter_le _ _
      exact eraseDups_nodup (List.filter (fun b => !b == a) as)
termination_by xs => xs.length

private theorem ofTFlatModule_symTable_props (tfs : List Frontend.C0.TFlatFn)
    (externs : List Extern) (exits : List Sym) {mod : TFlatModule0} {tbl : List (Sym × Sym0)}
    (hof : ofTFlatModule tfs externs exits = .ok (mod, tbl))
    (hlt : tbl.length < 2 ^ 32) :
    (∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s) ∧
    Forall2 (fun tf fn0 =>
      lookupSymId? tbl tf.name = some fn0.name ∧
      ty0ListToTy fn0.as = tf.as ∧
      ty0ListToTy fn0.rs = tf.rs ∧
      tflatToTFlat0 tbl tf.flat = .ok fn0.body) tfs mod.fns ∧
    Forall2 (fun ex ex0 =>
      lookupSymId? tbl ex.name = some ex0.name ∧
      ty0ListToTy ex0.as = ex.as ∧
      ty0ListToTy ex0.rs = ex.rs) externs mod.externs ∧
    Forall2 (fun g g0 => lookupSymId? tbl g = some g0) exits mod.exits := by
  dsimp only [ofTFlatModule] at hof
  let allNames := (tfs.map (·.name) ++ externs.map (·.name) ++ exits).eraseDups
  let tbl' := allNames.zip ((List.range allNames.length).map UInt32.ofNat)
  have hof' :
      (do
        let fns0 ← tfs.mapM fun (tf : Frontend.C0.TFlatFn) => do
          let some fid := lookupSymId? tbl' tf.name
            | .error s!"ofTFlatModule: missing fn '{tf.name}'"
          let as0 ← tyListToTy0 tf.as
          let rs0 ← tyListToTy0 tf.rs
          let body0 ← tflatToTFlat0 tbl' tf.flat
          .ok { name := fid, as := as0, rs := rs0, body := body0 : TFlatFn0 }
        let exts0 ← externs.mapM fun (ex : Extern) => do
          let some eid := lookupSymId? tbl' ex.name
            | .error s!"ofTFlatModule: missing extern '{ex.name}'"
          let as0 ← tyListToTy0 ex.as
          let rs0 ← tyListToTy0 ex.rs
          .ok { name := eid, as := as0, rs := rs0 : ExtSig0 }
        let exits0 ← exits.mapM fun (ex : Sym) => do
          let some eid := lookupSymId? tbl' ex
            | .error s!"ofTFlatModule: missing exit '{ex}'"
          .ok eid
        .ok (({ fns := fns0, externs := exts0, exits := exits0 } : TFlatModule0), tbl')) =
      .ok (mod, tbl) := hof
  obtain ⟨fns0, hf0, hof1⟩ := except_bind_eq_ok _ _ _ hof'
  obtain ⟨exts0, he0, hof2⟩ := except_bind_eq_ok _ _ _ hof1
  obtain ⟨exits0, hx0, hof3⟩ := except_bind_eq_ok _ _ _ hof2
  simp only [Except.ok.injEq, Prod.mk.injEq] at hof3
  rcases hof3 with ⟨rfl, rfl⟩
  have hlen_tbl : tbl'.length = allNames.length := by
    dsimp only [tbl']
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self]
  have hall_lt : allNames.length < 2 ^ 32 := hlen_tbl ▸ hlt
  have hnd1 : (tbl'.map Prod.fst).Nodup := by
    dsimp only [tbl']
    rw [List.map_fst_zip (by simp only [List.length_map, List.length_range, Nat.le_refl])]
    exact eraseDups_nodup _
  have hnd2 : (tbl'.map Prod.snd).Nodup := by
    dsimp only [tbl']
    rw [List.map_snd_zip (by simp only [List.length_map, List.length_range, Nat.le_refl])]
    have map_nodup_of_injOn : ∀ {xs : List Nat}, xs.Nodup →
        (∀ a ∈ xs, ∀ b ∈ xs, UInt32.ofNat a = UInt32.ofNat b → a = b) →
        (xs.map UInt32.ofNat).Nodup := by
      intro xs
      induction xs with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hinj
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
        simp only [List.nodup_cons] at hnd
        refine ⟨fun a ha he => hnd.1 ((hinj _ (List.mem_cons_of_mem _ ha) _
          List.mem_cons_self he) ▸ ha), ih hnd.2 fun a ha b hb =>
            hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    refine map_nodup_of_injOn List.nodup_range fun x hx y hy he => ?_
    rw [List.mem_range] at hx hy
    have hxn : (UInt32.ofNat x).toNat = x := by
      rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (by omega)]
    have hyn : (UInt32.ofNat y).toNat = y := by
      rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (by omega)]
    rw [← hxn, ← hyn, he]
  refine ⟨fun _ _ => lookupSymId?_symNameOf tbl' hnd1 hnd2, ?_, ?_, ?_⟩
  · refine (list_mapM_except_forall₂ _ hf0).imp fun tf fn0 h => ?_
    cases hfid : lookupSymId? tbl' tf.name with
    | none => rw [hfid] at h; cases h
    | some fid =>
      rw [hfid] at h; dsimp only at h
      obtain ⟨as0, has, h⟩ := except_bind_eq_ok _ _ _ h
      obtain ⟨rs0, hrs, h⟩ := except_bind_eq_ok _ _ _ h
      obtain ⟨body0, hbd, h⟩ := except_bind_eq_ok _ _ _ h
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, ty0ListToTy_tyListToTy0_loc has,
        ty0ListToTy_tyListToTy0_loc hrs, hbd⟩
  · refine (list_mapM_except_forall₂ _ he0).imp fun ex ex0 h => ?_
    cases hfid : lookupSymId? tbl' ex.name with
    | none => rw [hfid] at h; cases h
    | some fid =>
      rw [hfid] at h; dsimp only at h
      obtain ⟨as0, has, h⟩ := except_bind_eq_ok _ _ _ h
      obtain ⟨rs0, hrs, h⟩ := except_bind_eq_ok _ _ _ h
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, ty0ListToTy_tyListToTy0_loc has,
        ty0ListToTy_tyListToTy0_loc hrs⟩
  · refine (list_mapM_except_forall₂ _ hx0).imp fun g g0 h => ?_
    cases hfid : lookupSymId? tbl' g with
    | none => rw [hfid] at h; cases h
    | some eid =>
      rw [hfid] at h; simp only [Except.ok.injEq] at h
      subst h; rfl

private theorem list_get?_map_fst {α : Type} {f : α → Type} :
    ∀ {xs : List ((a : α) × f a)} {vT : List α} {i : Nat} {a : α},
      xs.map Sigma.fst = vT → listGet? vT i = some a →
      ∃ x : f a, listGet? xs i = some ⟨a, x⟩
  | [], [], i, _, _, hg => by cases i <;> (dsimp only [listGet?] at hg; cases hg)
  | _ :: _, [], _, _, hm, _ => by simp at hm
  | [], _ :: _, _, _, hm, _ => by simp at hm
  | ⟨a', x⟩ :: xs, t :: vT, 0, a, hm, hg => by
    simp only [List.map_cons, List.cons.injEq] at hm
    dsimp only [listGet?] at hg ⊢
    injection hg with hta; subst hta; cases hm.1
    exact ⟨x, rfl⟩
  | _ :: xs, _ :: vT, i + 1, a, hm, hg => by
    simp only [List.map_cons, List.cons.injEq] at hm
    dsimp only [listGet?] at hg ⊢
    exact list_get?_map_fst hm.2 hg

private theorem tyDecEq_self : ∀ x : Ty, tyDecEq x x = isTrue rfl
  | .bool => rfl
  | .bits _ | .float _ => by dsimp only [tyDecEq]; exact dite_eq_left rfl
  | .pair a b => by dsimp only [tyDecEq]; rw [tyDecEq_self a, tyDecEq_self b]

private theorem castTy_unit_refl (t : Ty) :
    @castTy (fun _ => Unit) t t () = some () := by
  cases t with
  | bool => rfl
  | bits n => simp [castTy]
  | float f => simp [castTy]
  | pair a b => dsimp only [castTy]; rw [tyDecEq_self a, tyDecEq_self b]

private theorem castListTy_unit_refl (ts : List Ty) :
    @castListTy (fun _ => Unit) ts ts () = some () := by
  dsimp only [castListTy]
  have hd : ∀ xs : List Ty, listTyDecEq xs xs = isTrue rfl := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => dsimp only [listTyDecEq]; rw [tyDecEq_self x, ih]
  rw [hd ts]

private theorem denoteArg_unit_isSome {vT : List Ty} {vs : List ((_ : Ty) × Unit)}
    (hvs : vs.map Sigma.fst = vT) {t : Ty} {a : Arg K t} (ha : checkArg vT t a = true) :
    denoteArg vs a = some (match a with | .var _ => .var () | .imm c => .imm c) := by
  cases a with
  | imm c => rfl
  | var i =>
    dsimp only [checkArg] at ha
    cases hl : listGet? vT i with
    | none => rw [hl] at ha; cases ha
    | some t' =>
      rw [hl] at ha; dsimp only at ha
      cases hd : tyDecEq t' t with
      | isTrue heq =>
        subst heq
        obtain ⟨u, hxs⟩ := list_get?_map_fst hvs hl
        cases u
        dsimp only [denoteArg, lookupV]
        rw [hxs]; dsimp only; rw [castTy_unit_refl t']
      | isFalse _ => rw [hd] at ha; cases ha

private theorem denoteArgs_unit_isSome {vT : List Ty} {vs : List ((_ : Ty) × Unit)}
    (hvs : vs.map Sigma.fst = vT) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts},
      checkArgs vT args = true → ∃ args', denoteArgs vs args = some args'
  | [], (), _ => ⟨(), rfl⟩
  | _ :: ts, (a, rest), h => by
    dsimp only [checkArgs] at h; rw [Bool.and_eq_true] at h
    obtain ⟨r', hr'⟩ := denoteArgs_unit_isSome hvs h.2
    exact ⟨_, by dsimp only [denoteArgs]; rw [denoteArg_unit_isSome hvs h.1, hr']⟩

private theorem pushTup_map_fst {α : Type} {f : α → Type} :
    ∀ {ts : List α} (xs : Tup f ts) (acc : List ((a : α) × f a)),
      (pushTup xs acc).map Sigma.fst = pushTypes ts (acc.map Sigma.fst)
  | [], (), acc => rfl
  | a :: ts, (x, xs), acc => by
    dsimp only [pushTup, pushTypes]
    exact pushTup_map_fst xs (⟨a, x⟩ :: acc)

mutual
private theorem tflatToTFlat0_checkCallsOk0 {tbl : List (Sym × Sym0)}
    (hsym : ∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s)
    {allowed0 : List (Sym0 × List Ty0 × List Ty0)} {allowed : List SigEntry}
    {exits0 : List Sym0} {exits : List Sym} {rs0 : List Ty0}
    (hal : ∀ s (fid : Sym0) as0 bs0, lookupSymId? tbl s = some fid →
      (s, ty0ListToTy as0, ty0ListToTy bs0) ∈ allowed → (fid, as0, bs0) ∈ allowed0)
    (hex : ∀ s (fid : Sym0), lookupSymId? tbl s = some fid → s ∈ exits → fid ∈ exits0) :
    ∀ {rs : List Ty} (tf : TFlat rs) (tf0 : TFlat0)
      (vT : List Ty) (lT : List (List Ty))
      (vs : List ((_ : Ty) × Unit)) (ls : List ((_ : List Ty) × Unit)),
      tflatToTFlat0 tbl tf = .ok tf0 →
      tf.wfCheck vT lT = true →
      vs.map Sigma.fst = vT →
      ls.map Sigma.fst = lT →
      (denote (fun _ => Unit) (fun _ => Unit) tf vs ls).callsOk allowed exits →
      tf0.checkCallsOk0 allowed0 rs0 exits0 = true
  | _, .let_ op k, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; rw [Bool.and_eq_true] at hwf
    obtain ⟨k0, hk0, htf⟩ := except_bind_eq_ok _ _ _ htf
    dsimp only [opToTFlat0] at htf
    obtain ⟨args0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨args', hda⟩ := denoteArgs_unit_isSome hvs hwf.1
    dsimp only [denote] at hco; rw [hda] at hco; dsimp only [Expr.callsOk] at hco
    have hk := tflatToTFlat0_checkCallsOk0 (rs0 := rs0) hsym hal hex k k0 (pushTypes _ vT) lT
      (pushTup (Tup.units _) vs) ls hk0 hwf.2 (by rw [pushTup_map_fst, hvs]) hls hco
    rcases opCodeToTFlat0_cases op.code args0 k0 tf0 htf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact hk
  | _, .roAddr _ _, _, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; cases htf
  | _, .fnAddr _ _, _, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; cases htf
  | _, .callTable .., _, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; cases htf
  | _, .callInd .., _, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; cases htf
  | _, .stackalloc .., _, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; cases htf
  | _, .load t a k, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; rw [Bool.and_eq_true] at hwf
    obtain ⟨t0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨a0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨k0, hk0, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf
    dsimp only [denote] at hco; rw [denoteArg_unit_isSome hvs hwf.1] at hco
    dsimp only [Expr.callsOk] at hco
    dsimp only [TFlat0.checkCallsOk0]
    exact tflatToTFlat0_checkCallsOk0 hsym hal hex k k0 (t :: vT) lT (⟨t, ()⟩ :: vs) ls
      hk0 hwf.2 (by simp [hvs]) hls hco
  | _, .store (t := t) v a k, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨t0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨v0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨a0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨k0, hk0, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf
    dsimp only [denote] at hco
    rw [denoteArg_unit_isSome hvs hwf.1.1, denoteArg_unit_isSome hvs hwf.1.2] at hco
    dsimp only [Expr.callsOk] at hco
    dsimp only [TFlat0.checkCallsOk0]
    exact tflatToTFlat0_checkCallsOk0 hsym hal hex k k0 vT lT vs ls hk0 hwf.2 hvs hls hco
  | _, .call f (as := as) bs args k _, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; rw [Bool.and_eq_true] at hwf
    cases hfid : lookupSymId? tbl f with
    | none => rw [hfid] at htf; cases htf
    | some fid =>
      rw [hfid] at htf; dsimp only at htf
      obtain ⟨as0, has0, htf⟩ := except_bind_eq_ok _ _ _ htf
      obtain ⟨bs0, hbs0, htf⟩ := except_bind_eq_ok _ _ _ htf
      obtain ⟨args0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
      obtain ⟨k0, hk0, htf⟩ := except_bind_eq_ok _ _ _ htf
      simp only [Except.ok.injEq] at htf; subst htf
      obtain ⟨args', hda⟩ := denoteArgs_unit_isSome hvs hwf.1
      dsimp only [denote] at hco; rw [hda] at hco; dsimp only [Expr.callsOk] at hco
      have has_eq := ty0ListToTy_tyListToTy0_loc has0
      have hbs_eq := ty0ListToTy_tyListToTy0_loc hbs0
      have hmem0 := hal f _ _ _ hfid (has_eq ▸ hbs_eq ▸ hco.1)
      have hk := tflatToTFlat0_checkCallsOk0 (rs0 := rs0) hsym hal hex k k0 (pushTypes bs vT) lT
        (pushTup (Tup.units bs) vs) ls hk0 hwf.2 (by rw [pushTup_map_fst, hvs]) hls hco.2
      dsimp only [TFlat0.checkCallsOk0]; rw [Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨(_, _, _), hmem0, sigEq0_iff_eq.mpr rfl⟩, hk⟩
  | _, .jnz c t e, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨c0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨t0, ht0, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨e0, he0, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf
    dsimp only [denote] at hco; rw [denoteArg_unit_isSome hvs hwf.1.1] at hco
    dsimp only [Expr.callsOk] at hco
    dsimp only [TFlat0.checkCallsOk0]; rw [Bool.and_eq_true]
    exact ⟨tflatToTFlat0_checkCallsOk0 hsym hal hex t t0 vT lT vs ls ht0 hwf.1.2 hvs hls hco.1,
           tflatToTFlat0_checkCallsOk0 hsym hal hex e e0 vT lT vs ls he0 hwf.2 hvs hls hco.2⟩
  | _, .jump (ts := ts) j args, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, _ => by
    dsimp only [tflatToTFlat0] at htf
    obtain ⟨args0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf; rfl
  | _, .ret _, tf0, vT, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf
    obtain ⟨vs0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf; rfl
  | _, .exit f (as := as) args, tf0, vT, _, vs, ls, htf, hwf, hvs, _, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf
    cases hfid : lookupSymId? tbl f with
    | none => rw [hfid] at htf; cases htf
    | some fid =>
      rw [hfid] at htf; dsimp only at htf
      obtain ⟨as0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
      obtain ⟨args0, _, htf⟩ := except_bind_eq_ok _ _ _ htf
      simp only [Except.ok.injEq] at htf; subst htf
      obtain ⟨args', hda⟩ := denoteArgs_unit_isSome hvs hwf
      dsimp only [denote] at hco; rw [hda] at hco; dsimp only [Expr.callsOk] at hco
      dsimp only [TFlat0.checkCallsOk0]; rw [List.any_eq_true]
      exact ⟨_, hex f _ hfid hco, beq_iff_eq.mpr rfl⟩
  | _, .hlt, tf0, _, _, _, _, htf, _, _, _, _ => by
    dsimp only [tflatToTFlat0] at htf; simp only [Except.ok.injEq] at htf; subst htf; rfl
  | _, .group (sig := sig) bodies k, tf0, vT, lT, vs, ls, htf, hwf, hvs, hls, hco => by
    dsimp only [tflatToTFlat0] at htf
    dsimp only [TFlat.wfCheck] at hwf; rw [Bool.and_eq_true] at hwf
    obtain ⟨bs0, hbs0, htf⟩ := except_bind_eq_ok _ _ _ htf
    obtain ⟨k0, hk0, htf⟩ := except_bind_eq_ok _ _ _ htf
    simp only [Except.ok.injEq] at htf; subst htf
    dsimp only [denote, Expr.callsOk] at hco
    dsimp only [TFlat0.checkCallsOk0]; rw [Bool.and_eq_true]
    exact ⟨tblocksToList0_checkCallsOk0 hsym hal hex bodies bs0 vT (pushTypes sig lT)
        vs (pushTup (Tup.units sig) ls) hbs0 hwf.1 hvs (by rw [pushTup_map_fst, hls]) hco.1,
      tflatToTFlat0_checkCallsOk0 hsym hal hex k k0 vT (pushTypes sig lT)
        vs (pushTup (Tup.units sig) ls) hk0 hwf.2 hvs (by rw [pushTup_map_fst, hls]) hco.2⟩

private theorem tblocksToList0_checkCallsOk0 {tbl : List (Sym × Sym0)}
    (hsym : ∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s)
    {allowed0 : List (Sym0 × List Ty0 × List Ty0)} {allowed : List SigEntry}
    {exits0 : List Sym0} {exits : List Sym} {rs0 : List Ty0}
    (hal : ∀ s (fid : Sym0) as0 bs0, lookupSymId? tbl s = some fid →
      (s, ty0ListToTy as0, ty0ListToTy bs0) ∈ allowed → (fid, as0, bs0) ∈ allowed0)
    (hex : ∀ s (fid : Sym0), lookupSymId? tbl s = some fid → s ∈ exits → fid ∈ exits0) :
    ∀ {rs : List Ty} {sig : List (List Ty)}
      (bodies : TBlocks rs sig) (bs0 : List (List Ty0 × TFlat0))
      (vT : List Ty) (lT : List (List Ty))
      (vs : List ((_ : Ty) × Unit)) (ls : List ((_ : List Ty) × Unit)),
      tblocksToList0 tbl bodies = .ok bs0 →
      bodies.wfCheck vT lT = true →
      vs.map Sigma.fst = vT →
      ls.map Sigma.fst = lT →
      (denoteB (fun _ => Unit) (fun _ => Unit) bodies vs ls).callsOk allowed exits →
      blocksCheckCallsOk0 allowed0 rs0 exits0 bs0 = true
  | _, _, .nil, bs0, _, _, _, _, hbs, _, _, _, _ => by cases hbs; rfl
  | _, _, .cons (ts := ts) b bs, bs0, vT, lT, vs, ls, hbs, hwf, hvs, hls, hco => by
    dsimp only [tblocksToList0] at hbs
    dsimp only [TBlocks.wfCheck] at hwf; rw [Bool.and_eq_true] at hwf
    obtain ⟨ts0, _, hbs⟩ := except_bind_eq_ok _ _ _ hbs
    obtain ⟨b0, hb, hbs⟩ := except_bind_eq_ok _ _ _ hbs
    obtain ⟨rest0, hr, hbs⟩ := except_bind_eq_ok _ _ _ hbs
    simp only [Except.ok.injEq] at hbs; subst hbs
    dsimp only [denoteB, Blocks.callsOk] at hco
    dsimp only [blocksCheckCallsOk0]; rw [Bool.and_eq_true]
    exact ⟨tflatToTFlat0_checkCallsOk0 hsym hal hex b b0 (pushTypes ts vT) lT
        (pushTup (Tup.units ts) vs) ls hb hwf.1 (by rw [pushTup_map_fst, hvs]) hls hco.1,
      tblocksToList0_checkCallsOk0 hsym hal hex bs rest0 vT lT vs ls hr hwf.2 hvs hls hco.2⟩
end

private theorem ty0ToTy_inj_loc {a b : Ty0} (h : ty0ToTy a = ty0ToTy b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [ty0ToTy])

private theorem ty0ListToTy_inj_loc :
    ∀ {as bs : List Ty0}, ty0ListToTy as = ty0ListToTy bs → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by dsimp only [ty0ListToTy, List.map] at h; cases h
  | _ :: _, [], h => by dsimp only [ty0ListToTy, List.map] at h; cases h
  | _ :: _, _ :: _, h => by
    dsimp only [ty0ListToTy] at h
    simp only [List.map_cons, List.cons.injEq] at h
    exact congr (congrArg List.cons (ty0ToTy_inj_loc h.1)) (ty0ListToTy_inj_loc h.2)

private theorem forall2_symId_nodup {tbl : List (Sym × Sym0)}
    (hsym : ∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s) :
    ∀ {xs : List Sym} {ys : List Sym0},
      Forall2 (fun s s0 => lookupSymId? tbl s = some s0) xs ys → xs.Nodup → ys.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons hx hr, hnd => by
    simp only [List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, forall2_symId_nodup hsym hr hnd.2⟩
    obtain ⟨s', hs', hsx⟩ := hr.exists_mem_right hm
    exact hnd.1 ((hsym _ _ hx).symm.trans (hsym _ _ hsx) ▸ hs')

private theorem forall2_map_sym {α β : Type} (tbl : List (Sym × Sym0))
    (hsym : ∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s)
    (fnA : α → Sym) (fnB : β → Sym0) {R : α → β → Prop}
    (hrel : ∀ a b, R a b → lookupSymId? tbl (fnA a) = some (fnB b)) :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys →
      ys.map (fun b => symNameOf tbl (fnB b)) = xs.map fnA
  | _, _, .nil => rfl
  | _, _, .cons h hr => by
    simp only [List.map_cons, hsym _ _ (hrel _ _ h),
      forall2_map_sym tbl hsym fnA fnB hrel hr]

/-- Bridge a `Module.checkAcyclic = true` + `TFlat.wfCheck = true` `Frontend.C0.TFlatFn` pipeline
into `mod.namesNodup` + `checkFnsCallsOk0 = true` cleanly. -/
theorem bridge_checkCallsOk0 (tfs : List Frontend.C0.TFlatFn)
    (externs : List Extern) (exits : List Sym) {mod : TFlatModule0} {tbl : List (Sym × Sym0)}
    (hof : ofTFlatModule tfs externs exits = .ok (mod, tbl))
    (hlt : tbl.length < 2 ^ 32)
    (hwf_chk : ∀ tf ∈ tfs, tf.flat.wfCheck (pushTypes tf.as []) [] = true)
    (hacyc : (Module.mk (tfs.map Frontend.C0.TFlatFn.toFn) externs exits []).checkAcyclic = true) :
    (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name).Nodup ∧
    TFlatModule0.checkFnsCallsOk0 mod.exits (mod.externs.map ExtSig0.sig0) [] mod.fns =
      true := by
  let M : Module := { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
  obtain ⟨hsym, hf2, he2, hx2⟩ := ofTFlatModule_symTable_props tfs externs exits hof hlt
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  have hMnd : M.namesNodup := M.namesNodup_of_checkNamesNodup hacyc.1
  have hmod_nd : (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name).Nodup := by
    have h1 : Forall2 (fun s s0 => lookupSymId? tbl s = some s0)
        (tfs.map (·.name) ++ externs.map (·.name))
        (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name) :=
      Forall2.append
        (Forall2.map (fun x => x.name) (fun x => x.name) (hf2.imp fun _ _ h => h.1))
        (Forall2.map (fun x => x.name) (fun x => x.name) (he2.imp fun _ _ h => h.1))
    have hnd_src : (tfs.map (·.name) ++ externs.map (·.name)).Nodup := by
      simpa [M, Module.namesNodup, Module.names, List.map_map, Function.comp_def,
        Frontend.C0.TFlatFn.toFn] using hMnd
    exact forall2_symId_nodup hsym h1 hnd_src
  have hex_mem : ∀ s (fid : Sym0), lookupSymId? tbl s = some fid → s ∈ exits → fid ∈ mod.exits := by
    intro s fid hlk hs
    obtain ⟨g0, hg0_mem, hg0⟩ := hx2.exists_mem_left hs
    have heq : fid = g0 := Option.some.inj (hlk.symm.trans hg0)
    exact heq ▸ hg0_mem
  have hal_fns_exts : ∀ (preTf : List Frontend.C0.TFlatFn) (pre0 : List TFlatFn0),
      Forall2 (fun tf fn0 =>
        lookupSymId? tbl tf.name = some fn0.name ∧ ty0ListToTy fn0.as = tf.as ∧
        ty0ListToTy fn0.rs = tf.rs ∧ tflatToTFlat0 tbl tf.flat = .ok fn0.body) preTf pre0 →
      ∀ s (fid : Sym0) as0 bs0, lookupSymId? tbl s = some fid →
        (s, ty0ListToTy as0, ty0ListToTy bs0) ∈
          (preTf.map Frontend.C0.TFlatFn.toFn).map Fn.sig ++ externs.map Extern.sig →
        (fid, as0, bs0) ∈ pre0.map TFlatFn0.sig0 ++ mod.externs.map ExtSig0.sig0 := by
    intro preTf pre0 hpre s fid as0 bs0 hlk hmem
    rcases List.mem_append.mp hmem with hfn | hex
    · rw [List.mem_map] at hfn
      obtain ⟨f, hf, hsig⟩ := hfn
      rw [List.mem_map] at hf
      obtain ⟨tf, htf_mem, rfl⟩ := hf
      obtain ⟨fn0, hfn0_mem, hfn0⟩ := hpre.exists_mem_left htf_mem
      simp only [Frontend.C0.TFlatFn.toFn, Fn.sig, Prod.mk.injEq] at hsig
      rcases hsig with ⟨hs_eq, has_eq, hbs_eq⟩
      subst hs_eq
      have hfid_eq : fid = fn0.name := Option.some.inj (hlk.symm.trans hfn0.1)
      have has0_eq : as0 = fn0.as := (ty0ListToTy_inj_loc (hfn0.2.1.trans has_eq)).symm
      have hbs0_eq : bs0 = fn0.rs := (ty0ListToTy_inj_loc (hfn0.2.2.1.trans hbs_eq)).symm
      subst hfid_eq; subst has0_eq; subst hbs0_eq
      exact List.mem_append_left _ (List.mem_map.mpr ⟨fn0, hfn0_mem, rfl⟩)
    · rw [List.mem_map] at hex
      obtain ⟨ex, hex_mem', hsig⟩ := hex
      obtain ⟨ex0, hex0_mem, hex0⟩ := he2.exists_mem_left hex_mem'
      simp only [Extern.sig, Prod.mk.injEq] at hsig
      rcases hsig with ⟨hs_eq, has_eq, hbs_eq⟩
      subst hs_eq
      have hfid_eq : fid = ex0.name := Option.some.inj (hlk.symm.trans hex0.1)
      have has0_eq : as0 = ex0.as := (ty0ListToTy_inj_loc (hex0.2.1.trans has_eq)).symm
      have hbs0_eq : bs0 = ex0.rs := (ty0ListToTy_inj_loc (hex0.2.2.trans hbs_eq)).symm
      subst hfid_eq; subst has0_eq; subst hbs0_eq
      exact List.mem_append_right _ (List.mem_map.mpr ⟨ex0, hex0_mem, rfl⟩)
  have hwalk : ∀ (seenTf restTf : List Frontend.C0.TFlatFn) (seen0 rest0 : List TFlatFn0),
      Forall2 (fun tf fn0 =>
        lookupSymId? tbl tf.name = some fn0.name ∧ ty0ListToTy fn0.as = tf.as ∧
        ty0ListToTy fn0.rs = tf.rs ∧ tflatToTFlat0 tbl tf.flat = .ok fn0.body) seenTf seen0 →
      Forall2 (fun tf fn0 =>
        lookupSymId? tbl tf.name = some fn0.name ∧ ty0ListToTy fn0.as = tf.as ∧
        ty0ListToTy fn0.rs = tf.rs ∧ tflatToTFlat0 tbl tf.flat = .ok fn0.body) restTf rest0 →
      (∀ tf ∈ restTf, tf.flat.wfCheck (pushTypes tf.as []) [] = true) →
      Module.checkFnsCallsOk exits (externs.map Extern.sig)
        ((seenTf.map Frontend.C0.TFlatFn.toFn).map Fn.sig)
        (restTf.map Frontend.C0.TFlatFn.toFn) = true →
      TFlatModule0.checkFnsCallsOk0 mod.exits (mod.externs.map ExtSig0.sig0)
        (seen0.map TFlatFn0.sig0) rest0 = true := by
    intro seenTf restTf
    induction restTf generalizing seenTf with
    | nil =>
      intro seen0 rest0 _ hr _ _
      cases hr
      rfl
    | cons tf rtf ih =>
      intro seen0 rest0 hseen hr hwf_r hchk
      cases hr with
      | cons hcur hrest =>
        rename_i fn0 r0
        simp only [List.map_cons, Module.checkFnsCallsOk, Bool.and_eq_true] at hchk
        have hco : (denote (fun _ => Unit) (fun _ => Unit) tf.flat
            (pushTup (Tup.units tf.as) []) []).callsOk
            ((seenTf.map Frontend.C0.TFlatFn.toFn).map Fn.sig ++ externs.map Extern.sig) exits :=
          Fn.callsOk_of_checkCallsOk hchk.1
        have hwf_tf : tf.flat.wfCheck (pushTypes tf.as []) [] = true :=
          hwf_r tf List.mem_cons_self
        have hcalls_cur : fn0.body.checkCallsOk0
            (seen0.map TFlatFn0.sig0 ++ mod.externs.map ExtSig0.sig0) fn0.rs mod.exits = true :=
          tflatToTFlat0_checkCallsOk0 hsym (hal_fns_exts seenTf seen0 hseen) hex_mem
            tf.flat fn0.body (pushTypes tf.as []) [] (pushTup (Tup.units tf.as) []) []
            hcur.2.2.2 hwf_tf (by rw [pushTup_map_fst]; rfl) rfl hco
        have ih_res := ih (seenTf ++ [tf]) (seen0 ++ [fn0]) r0
          (Forall2.append hseen (.cons hcur .nil)) hrest
          (fun q hq => hwf_r q (List.mem_cons_of_mem _ hq))
          (by simpa [List.map_append, Frontend.C0.TFlatFn.toFn, Fn.sig] using hchk.2)
        dsimp only [TFlatModule0.checkFnsCallsOk0]; rw [Bool.and_eq_true]
        exact ⟨hcalls_cur,
          by simpa only [List.map_append, List.map_cons, List.map_nil] using ih_res⟩
  exact ⟨hmod_nd, hwalk [] tfs [] mod.fns .nil hf2 hwf_chk (by simpa [M] using hacyc.2)⟩

private theorem fnSpec_congr_env {h : Host} (Γ : Env) {s₁ s₂ : Sym} {as₁ as₂ bs₁ bs₂ : List Ty}
    {n nX : Nat} (hs : s₁ = s₂) (ha : as₁ = as₂) (hb : bs₁ = bs₂)
    (hf : x64ScalarTarget.FnSpec h s₁ (Γ s₁ as₁ bs₁) n nX) :
    x64ScalarTarget.FnSpec h s₂ (Γ s₂ as₂ bs₂) n nX := by
  subst hs; subst ha; subst hb; exact hf

private theorem bridge_fn_wp0 {Γ : Env} {M : Module} {tbl : List (Sym × Sym0)}
    (hsym : ∀ s fid, lookupSymId? tbl s = some fid → symNameOf tbl fid = s)
    (hM : ModuleOk Γ M)
    {tf : Frontend.C0.TFlatFn} (htf_mem : tf.toFn ∈ M.fns) {fn0 : TFlatFn0}
    (hlk : lookupSymId? tbl tf.name = some fn0.name)
    (has : ty0ListToTy fn0.as = tf.as) (hrs : ty0ListToTy fn0.rs = tf.rs)
    (hbd : tflatToTFlat0 tbl tf.flat = .ok fn0.body)
    (hu32 : tflatIdxLtU32 tf.flat = true) :
    ∀ (args : Tup Val (ty0ListToTy fn0.as)) m Q X,
      Env.ofModule M Γ (symNameOf tbl fn0.name) (ty0ListToTy fn0.as) (ty0ListToTy fn0.rs)
        args m Q X →
      wp0 (Env.ofModule M Γ) (symNameOf tbl) fn0.rs (pushTup args []) [] Q X fn0.body m := by
  have hM' := ModuleOk.ofModule hM
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem htf_mem
  have hwp_tf := (hM'.fnsOk pre tf.toFn post hsp).2.2
  dsimp only [Frontend.C0.TFlatFn.toFn, Func.wp, denoteFunc] at hwp_tf
  have hname : symNameOf tbl fn0.name = tf.name := hsym _ _ hlk
  rw [hname]
  intro args m Q X hΓ
  have hpush_id : ∀ {as₁ as₂ : List Ty} (ha : as₁ = as₂) (a : Tup Val as₁),
      pushTup (ha ▸ a) [] = pushTup a [] := by
    intro _ _ ha _; subst ha; rfl
  have hq_id : ∀ {rs₁ rs₂ : List Ty} (hb : rs₁ = rs₂) (q : Post rs₁),
      (hb ▸ (hb ▸ q : Post rs₂) : Post rs₁) = q := by
    intro _ _ hb _; subst hb; rfl
  have hcast_env : ∀ {as₁ as₂ rs₁ rs₂ : List Ty} (ha : as₁ = as₂) (hb : rs₁ = rs₂)
      (a : Tup Val as₁) (q : Post rs₁),
      Env.ofModule M Γ tf.name as₁ rs₁ a m q X →
      Env.ofModule M Γ tf.name as₂ rs₂ (ha ▸ a) m (hb ▸ q : Post rs₂) X := by
    intro _ _ _ _ ha hb a q h
    subst ha; subst hb; exact h
  have hw := hwp_tf (has ▸ args : Tup Val tf.as) m (hrs ▸ Q : Post tf.rs) X
    (hcast_env has hrs args Q hΓ)
  have hw0 := bridge_tflatToTFlat0_wp hsym hrs tf.flat fn0.body hbd hu32
    (pushTup (has ▸ args : Tup Val tf.as) []) [] (hrs ▸ Q : Post tf.rs) X m hw
  rwa [hpush_id has args, hq_id hrs Q] at hw0

/-- End-to-end semantic soundness for `Bridge0.ofTFlatModule` + `leanqbe0Compile` on any host `h`
containing `toAmd64Program (symNameOf tbl) dirs` with unique labels. -/
theorem bridge_leanqbe0Compile_fnSpec {h : Host} {Γ : Env}
    (tfs : List Frontend.C0.TFlatFn) (externs : List Extern) (exits : List Sym)
    {mod : TFlatModule0} {tbl : List (Sym × Sym0)} {dirs : List Dir0} {maxSl : UInt32}
    {nX k₀ : Nat} {bound : Sym → Nat}
    (hof : ofTFlatModule tfs externs exits = .ok (mod, tbl))
    (hc : leanqbe0Compile mod = .ok dirs maxSl)
    (hg : mod.okGuardsFull = true)
    (hlt : tbl.length < 2 ^ 32)
    (hu32 : ∀ tf ∈ tfs, tflatIdxLtU32 tf.flat = true)
    (_hacyc : (Module.mk (tfs.map Frontend.C0.TFlatFn.toFn) externs exits []).checkAcyclic = true)
    (hM : ModuleOk Γ
      { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits })
    (hinf : (toAmd64Program (symNameOf tbl) dirs).IsInfixAt (x64ScalarMach.prog h) k₀)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hmod_bd : ModBoundsOk0 mod nX (fun id => bound (symNameOf tbl id)))
    (hext : ∀ ex ∈ externs,
      x64ScalarTarget.Defined h ex.name ∧
      x64ScalarTarget.FnSpec h ex.name
        (Env.ofModule
          { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
          Γ ex.name ex.as ex.rs)
        (bound ex.name) nX)
    (hexits : ∀ g ∈ exits, x64ScalarTarget.Defined h g) :
    ∀ tf ∈ tfs,
      x64ScalarTarget.Defined h tf.name ∧
      x64ScalarTarget.FnSpec h tf.name
        (Env.ofModule
          { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
          Γ tf.name tf.as tf.rs)
        (bound tf.name) nX := by
  let M : Module := { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
  let Γ' := Env.ofModule M Γ
  obtain ⟨hsym, hf2, he2, hx2⟩ := ofTFlatModule_symTable_props tfs externs exits hof hlt
  have hext0 : ∀ ex0 ∈ mod.externs,
      x64ScalarTarget.Defined h (symNameOf tbl ex0.name) ∧
      x64ScalarTarget.FnSpec h (symNameOf tbl ex0.name)
        (Γ' (symNameOf tbl ex0.name) (ty0ListToTy ex0.as) (ty0ListToTy ex0.rs))
        (bound (symNameOf tbl ex0.name)) nX := by
    intro ex0 hex0_mem
    obtain ⟨ex, hex_mem, hlk, has, hrs⟩ := he2.exists_mem_right hex0_mem
    have hnm : symNameOf tbl ex0.name = ex.name := hsym _ _ hlk
    obtain ⟨hd, hs⟩ := hext ex hex_mem
    have hs' := fnSpec_congr_env Γ' rfl has.symm hrs.symm hs
    rw [hnm]; exact ⟨hd, hs'⟩
  have hexits0 : ∀ g0 ∈ mod.exits, x64ScalarTarget.Defined h (symNameOf tbl g0) := by
    intro g0 hg0_mem
    obtain ⟨g, hg_mem, hlk⟩ := hx2.exists_mem_right hg0_mem
    rw [hsym _ _ hlk]; exact hexits g hg_mem
  have hwp0 : ∀ fn0 ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn0.as)) m Q X,
      Γ' (symNameOf tbl fn0.name) (ty0ListToTy fn0.as) (ty0ListToTy fn0.rs) args m Q X →
      wp0 Γ' (symNameOf tbl) fn0.rs (pushTup args []) [] Q X fn0.body m := by
    intro fn0 hfn0_mem args m Q X hΓ'
    obtain ⟨tf, htf_mem, hlk, has, hrs, hbd⟩ := hf2.exists_mem_right hfn0_mem
    exact bridge_fn_wp0 hsym hM (List.mem_map_of_mem htf_mem) hlk has hrs hbd
      (hu32 tf htf_mem) args m Q X hΓ'
  have hres := leanqbe0Compile_fnSpec hc hg hinf hu hmod_bd hext0 hexits0 hwp0
  intro tf htf_mem
  obtain ⟨fn0, hfn0_mem, hlk, has, hrs, _⟩ := hf2.exists_mem_left htf_mem
  have hnm : symNameOf tbl fn0.name = tf.name := hsym _ _ hlk
  obtain ⟨hd, hs⟩ := hres fn0 hfn0_mem
  rw [← hnm]; exact ⟨hd, fnSpec_congr_env Γ' rfl has hrs hs⟩

/-- Linked concrete-host `Bridge0.ofTFlatModule` + `leanqbe0Compile` + `PrintAsm0` soundness
theorem building `h := x64ScalarLayout.layoutOf (code ++ exits ++ extProg)` so external callees
in `externs` are genuinely defined and verified inside `h`. -/
theorem bridge_leanqbe0Compile_linked_layout {Γ : Env}
    (tfs : List Frontend.C0.TFlatFn) (externs : List Extern) (exits : List Sym)
    (extProg : List Kraken.X64.Directive)
    {mod : TFlatModule0} {tbl : List (Sym × Sym0)} {dirs : List Dir0} {maxSl : UInt32}
    {extBounds modBounds : List (Sym0 × Nat)} {nX : Nat}
    (hof : ofTFlatModule tfs externs exits = .ok (mod, tbl))
    (hc : leanqbe0Compile mod = .ok dirs maxSl) (hg : mod.okGuardsFull = true)
    (hlt : tbl.length < 2 ^ 32)
    (hwf_chk : ∀ tf ∈ tfs, tf.flat.wfCheck (pushTypes tf.as []) [] = true)
    (hu32 : ∀ tf ∈ tfs, tflatIdxLtU32 tf.flat = true)
    (hacyc : (Module.mk (tfs.map Frontend.C0.TFlatFn.toFn) externs exits []).checkAcyclic = true)
    (hex_nd : (exits ++ dirLabels0 extProg).Nodup)
    (hex_disj : ∀ g ∈ exits ++ dirLabels0 extProg, ∀ fn ∈ tfs, fn.name ≠ g)
    (hfn_noloc : ∀ tf ∈ tfs, symNoLocPrefix0 tf.name = true)
    (hex_noloc : ∀ g ∈ exits, symNoLocPrefix0 g = true)
    (hext_noloc : ∀ l ∈ dirLabels0 extProg, symNoLocPrefix0 l = true)
    (hb : mod.computeBounds0 extBounds nX = some modBounds)
    (hext_disj : ∀ exName ∈ extBounds.map Prod.fst, exName ∉ mod.fns.map TFlatFn0.name)
    (hsmall : x64ScalarProgSmall
      (toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label ++ extProg) = true)
    (hM : ModuleOk Γ
      { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits })
    (hext : ∀ ex ∈ externs, ∀ ex0 ∈ mod.externs, symNameOf tbl ex0.name = ex.name →
      let h := x64ScalarLayout.layoutOf
        (toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label ++ extProg) hsmall
      x64ScalarTarget.LabelsUnique h →
      x64ScalarTarget.Defined h ex.name ∧
      x64ScalarTarget.FnSpec h ex.name
        (Env.ofModule
          { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
          Γ ex.name ex.as ex.rs)
        ((lookupBound0 modBounds ex0.name).getD 0) nX) :
    let h := x64ScalarLayout.layoutOf
      (toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label ++ extProg) hsmall
    x64ScalarTarget.LabelsUnique h ∧
    printAsm0 (toAmd64Program (symNameOf tbl) dirs) =
      Kraken.X64.toATT (toAmd64Program (symNameOf tbl) dirs) ∧
    ∀ tf ∈ tfs,
      x64ScalarTarget.Defined h tf.name ∧
      x64ScalarTarget.FnSpec h tf.name
        (Env.ofModule
          { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
          Γ tf.name tf.as tf.rs)
        ((lookupBound0 modBounds (lookupSymId? tbl tf.name).get!).getD 0) nX := by
  let M : Module := { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
  let Γ' := Env.ofModule M Γ
  obtain ⟨hl, hd_eq, _⟩ := legalMod0_eq_zero_of_leanqbe0Compile hc
  obtain ⟨hsym, hf2, he2, hx2⟩ := ofTFlatModule_symTable_props tfs externs exits hof hlt
  obtain ⟨hmod_nd, hmod_calls⟩ := bridge_checkCallsOk0 tfs externs exits hof hlt hwf_chk hacyc
  have hmod_bd := modBoundsOk0_of_parts hmod_nd hmod_calls hb hext_disj
  have hfn_names_nd : (tfs.map Frontend.C0.TFlatFn.name).Nodup := by
    have h1 := M.namesNodup_of_checkNamesNodup
      (by simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc; exact hacyc.1)
    simp only [M, Module.namesNodup, Module.names, List.map_map, Function.comp_def,
      Frontend.C0.TFlatFn.toFn] at h1
    exact (List.nodup_append.mp h1).1
  have hmap_names := forall2_map_sym tbl hsym Frontend.C0.TFlatFn.name TFlatFn0.name
    (fun _ _ h => h.1) hf2
  have hex_names : mod.exits.map (symNameOf tbl) = exits := by
    simpa only [id_eq, List.map_id] using forall2_map_sym tbl hsym id id (fun _ _ h => h) hx2
  have hnd_all : (mod.fns.map (fun fn => symNameOf tbl fn.name) ++
      mod.exits.map (symNameOf tbl) ++ dirLabels0 extProg).Nodup := by
    rw [hmap_names, hex_names, List.append_assoc, List.nodup_append]
    refine ⟨hfn_names_nd, hex_nd, fun x hx y hy he => ?_⟩
    rw [List.mem_map] at hx; obtain ⟨fn, hfn_mem, rfl⟩ := hx; exact hex_disj y hy fn hfn_mem he
  have hnoloc_fns : ∀ fn0 ∈ mod.fns, symNoLocPrefix0 (symNameOf tbl fn0.name) = true := by
    intro fn0 hfn0_mem; obtain ⟨tf, htf_mem, hlk, _⟩ := hf2.exists_mem_right hfn0_mem
    rw [hsym _ _ hlk]; exact hfn_noloc tf htf_mem
  have hnoloc_ex : ∀ g0 ∈ mod.exits, symNoLocPrefix0 (symNameOf tbl g0) = true := by
    intro g0 hg0_mem; obtain ⟨g, hg_mem, hlk⟩ := hx2.exists_mem_right hg0_mem
    rw [hsym _ _ hlk]; exact hex_noloc g hg_mem
  let prog := toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label ++ extProg
  let h := x64ScalarLayout.layoutOf prog hsmall
  have hl_prog := x64ScalarLayout.prog_layoutOf prog hsmall
  change x64ScalarMach.prog h = prog at hl_prog
  have hprog : x64ScalarMach.prog h =
      toAmd64Program (symNameOf tbl) (compileModuleLoop0 mod.fns 0 0 []).1 ++
        (mod.exits.map (symNameOf tbl)).map x64Frame.label ++ extProg := by
    rw [hl_prog]; dsimp only [prog]; rw [hd_eq, hex_names]; try rfl
  have hfns_g : ∀ fn ∈ mod.fns, fn.okGuardsFull = true := by
    simp only [TFlatModule0.okGuardsFull, Bool.and_eq_true, List.all_eq_true] at hg; exact hg.1.2
  have hfns_bd : (0 : UInt32).toNat + mod.fns.length < 2 ^ 32 := by
    have := TFlatModule0.okGuardsFull_fns_length hg; rw [UInt32.toNat_zero, Nat.zero_add]; omega
  obtain ⟨hu, hexits⟩ := compileModuleLoop0_host_labelsUnique_linked (symName := symNameOf tbl)
    (fns := mod.fns) (idx0 := 0) (maxSl := 0) (exitSyms := mod.exits.map (symNameOf tbl))
    (extProg := extProg) hprog hfns_bd hfns_g hnd_all hnoloc_fns (fun _ hm => by
      rw [List.mem_map] at hm; obtain ⟨g, hg_mem, rfl⟩ := hm; exact hnoloc_ex g hg_mem) hext_noloc
  have hinf : (toAmd64Program (symNameOf tbl) dirs).IsInfixAt (x64ScalarMach.prog h) 0 := by
    rw [hl_prog]; exact ⟨exits.map x64Frame.label ++ extProg, by simp [prog, List.append_assoc]⟩
  have hext0 : ∀ ex0 ∈ mod.externs,
      x64ScalarTarget.Defined h (symNameOf tbl ex0.name) ∧
      x64ScalarTarget.FnSpec h (symNameOf tbl ex0.name)
        (Γ' (symNameOf tbl ex0.name) (ty0ListToTy ex0.as) (ty0ListToTy ex0.rs))
        ((lookupBound0 modBounds ex0.name).getD 0) nX := by
    intro ex0 hex0_mem; obtain ⟨ex, hex_mem, hlk, has, hrs⟩ := he2.exists_mem_right hex0_mem
    have hnm : symNameOf tbl ex0.name = ex.name := hsym _ _ hlk
    obtain ⟨hd, hs⟩ := hext ex hex_mem ex0 hex0_mem hnm hu
    exact ⟨hnm ▸ hd, fnSpec_congr_env Γ' hnm.symm has.symm hrs.symm hs⟩
  have hwp0 : ∀ fn0 ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn0.as)) m Q X,
      Γ' (symNameOf tbl fn0.name) (ty0ListToTy fn0.as) (ty0ListToTy fn0.rs) args m Q X →
      wp0 Γ' (symNameOf tbl) fn0.rs (pushTup args []) [] Q X fn0.body m := by
    intro fn0 hfn0_mem args m Q X hΓ'
    obtain ⟨tf, htf_mem, hlk, has, hrs, hbd⟩ := hf2.exists_mem_right hfn0_mem
    exact bridge_fn_wp0 hsym hM (List.mem_map_of_mem htf_mem) hlk has hrs hbd
      (hu32 tf htf_mem) args m Q X hΓ'
  have hres := leanqbe0Compile_fnSpec hc hg hinf hu hmod_bd hext0
    (fun g0 hg0 => hexits _ (List.mem_map_of_mem hg0)) hwp0
  refine ⟨hu, leanqbe0Compile_printAsm0 hc, fun tf htf_mem => ?_⟩
  obtain ⟨fn0, hfn0_mem, hlk, has, hrs, _⟩ := hf2.exists_mem_left htf_mem
  have hnm : symNameOf tbl fn0.name = tf.name := hsym _ _ hlk
  have hget_id : (lookupSymId? tbl tf.name).get! = fn0.name := by rw [hlk]; rfl
  rw [hget_id]; obtain ⟨hd, hs⟩ := hres fn0 hfn0_mem
  rw [← hnm]; exact ⟨hd, fnSpec_congr_env Γ' rfl has hrs hs⟩

/-- Standalone closed-module concrete-host `Bridge0.ofTFlatModule` + `leanqbe0Compile` +
`PrintAsm0` soundness theorem (`externs = []`) building `h := x64ScalarLayout.layoutOf`. -/
theorem bridge_leanqbe0Compile_layout {Γ : Env}
    (tfs : List Frontend.C0.TFlatFn) (externs : List Extern) (exits : List Sym)
    {mod : TFlatModule0} {tbl : List (Sym × Sym0)} {dirs : List Dir0} {maxSl : UInt32}
    {extBounds modBounds : List (Sym0 × Nat)} {nX : Nat}
    (hof : ofTFlatModule tfs externs exits = .ok (mod, tbl))
    (hc : leanqbe0Compile mod = .ok dirs maxSl) (hg : mod.okGuardsFull = true)
    (hlt : tbl.length < 2 ^ 32)
    (hwf_chk : ∀ tf ∈ tfs, tf.flat.wfCheck (pushTypes tf.as []) [] = true)
    (hu32 : ∀ tf ∈ tfs, tflatIdxLtU32 tf.flat = true)
    (hacyc : (Module.mk (tfs.map Frontend.C0.TFlatFn.toFn) externs exits []).checkAcyclic = true)
    (hex_nd : exits.Nodup) (hex_disj : ∀ g ∈ exits, ∀ fn ∈ tfs, fn.name ≠ g)
    (hfn_noloc : ∀ tf ∈ tfs, symNoLocPrefix0 tf.name = true)
    (hex_noloc : ∀ g ∈ exits, symNoLocPrefix0 g = true)
    (hb : mod.computeBounds0 extBounds nX = some modBounds)
    (hext_disj : ∀ exName ∈ extBounds.map Prod.fst, exName ∉ mod.fns.map TFlatFn0.name)
    (hsmall : x64ScalarProgSmall
      (toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label) = true)
    (hM : ModuleOk Γ
      { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits })
    (hext_empty : externs = []) :
    let h := x64ScalarLayout.layoutOf
      (toAmd64Program (symNameOf tbl) dirs ++ exits.map x64Frame.label) hsmall
    x64ScalarTarget.LabelsUnique h ∧
    printAsm0 (toAmd64Program (symNameOf tbl) dirs) =
      Kraken.X64.toATT (toAmd64Program (symNameOf tbl) dirs) ∧
    ∀ tf ∈ tfs,
      x64ScalarTarget.Defined h tf.name ∧
      x64ScalarTarget.FnSpec h tf.name
        (Env.ofModule
          { fns := tfs.map Frontend.C0.TFlatFn.toFn, externs := externs, exits := exits }
          Γ tf.name tf.as tf.rs)
        ((lookupBound0 modBounds (lookupSymId? tbl tf.name).get!).getD 0) nX := by
  have hres := bridge_leanqbe0Compile_linked_layout (Γ := Γ) tfs externs exits []
    hof hc hg hlt hwf_chk hu32 hacyc
    (by simpa only [dirLabels0, List.filterMap_nil, List.append_nil] using hex_nd)
    (by simpa only [dirLabels0, List.filterMap_nil, List.append_nil] using hex_disj)
    hfn_noloc hex_noloc (fun _ h => nomatch h) hb hext_disj
    (by simpa only [List.append_nil] using hsmall) hM
    (fun _ hm => by rw [hext_empty] at hm; cases hm)
  have heq := layoutOf_congr (List.append_nil _) (by simpa only [List.append_nil] using hsmall)
    hsmall
  exact heq ▸ hres

end LeanQbe.T.Bootstrap0
