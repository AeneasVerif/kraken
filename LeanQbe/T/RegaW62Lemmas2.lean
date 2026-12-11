module

public import LeanQbe.T.RegaW62Lemmas

/-!
# Wave 6.2-A Checked Lowering Proofs Part 2 (`T.RegaW62Lemmas2`)

* Cross-block `.gprZ` entry/parameter checking (`LiveZOk.mono`, `LiveZOk.frame`, `holdsZLoc_ok`,
  `paramZVal_of_locZOk`, `entryZOk_ok`, `buildEntryBaseZ_ok`, `bindBlockParamsZ_ok`).
* Label-cleanliness helpers (`*_some`, `*_clean`).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem ite_opt_eq_some {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

/-! ## Cross-Block `.gprZ` / `.gprZ`-Slot Soundness (`OPT-10a`) -/

public theorem LocZOk.mono {G G' : VCtx} (hsub : ∀ p ∈ G, p ∈ G') {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {loc : T.toIsa.Loc}
    (h : LocZOk T.mach G' s σ sa loc) : LocZOk T.mach G s σ sa loc := by
  have hT : ∀ x, sa = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G → ⟨t, v, x⟩ ∈ G' :=
    fun _ _ _ _ hm => hsub _ hm
  cases loc with
  | gpr r => cases sa <;> first | exact h | exact SymZ.tr hT h
  | slot i w =>
    refine ⟨h.1, ?_⟩
    cases sa with
    | var x =>
      obtain ⟨w64, h1, h2⟩ := h.2
      exact ⟨w64, h1, SymZ.tr hT h2⟩
    | _ => exact h.2
  | vec _ | flag _ => exact h

public theorem LiveZOk.mono {G G' : VCtx} (hsub : ∀ p ∈ G, p ∈ G') {s : T.mach.MData}
    {σ : List (BitVec 64)} :
    ∀ {live : List (SymArg × T.toIsa.Loc)} {liveZ : List Bool},
    LiveZOk T.mach G' s σ live liveZ → LiveZOk T.mach G s σ live liveZ
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun hz => (h1 hz).mono hsub, LiveZOk.mono hsub h2⟩

public theorem LocZOk.frame {G : VCtx} {s s' : T.mach.MData} {σ : List (BitVec 64)} {sa : SymArg}
    {loc : T.toIsa.Loc} {g : List T.Reg} {v : List T.VReg} {f : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' g v f) (hok : LocZOk T.mach G s σ sa loc)
    (hg : ∀ r, loc = .gpr r → r ∉ g) : LocZOk T.mach G s' σ sa loc := by
  cases loc with
  | gpr r =>
    cases sa <;> first | exact hok | (dsimp only [LocZOk] at hok ⊢; rwa [hfr.1 r (hg r rfl)])
  | slot _ _ | vec _ | flag _ => exact hok

public theorem LiveZOk.frame {G : VCtx} {s s' : T.mach.MData} {σ : List (BitVec 64)}
    {g : List T.Reg} {v : List T.VReg} {f : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' g v f)
    (hg : ∀ (r : T.Reg), r ∉ g ∨ True) :
    ∀ {live : List (SymArg × T.toIsa.Loc)} {liveZ : List Bool},
    (∀ p ∈ live, ∀ r, p.2 = .gpr r → r ∉ g) →
    LiveZOk T.mach G s σ live liveZ → LiveZOk T.mach G s' σ live liveZ
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | (_, _loc) :: _, _ :: _, hloc, ⟨h1, h2⟩ =>
    ⟨fun hz => (h1 hz).frame hfr (hloc _ (List.mem_cons_self ..)),
     LiveZOk.frame hfr hg (fun p hp => hloc p (List.mem_cons_of_mem _ hp)) h2⟩

public theorem holdsZLoc_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {loc : T.toIsa.Loc}
    (hA : Agree T G nv st s σ) (hh : holdsZLoc T.toIsa st sa loc = true) :
    LocZOk T.mach G s σ sa loc := by
  cases loc with
  | gpr r =>
    cases sa with
    | var x => exact (holdsVarGprZ_ok hA hh).2
    | immBits w c =>
      dsimp only [holdsZLoc] at hh
      simp only [List.any_eq_true, Bool.and_eq_true] at hh
      obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := hh
      obtain rfl := symArgEq_eq he1
      have h0 := hA.regs _ hmem
      have hgs : GprSym G (T.mach.getGpr s r) (.immBits 64 c) := by
        cases rl' with
        | gpr r' =>
          dsimp only [regLocMatchesGpr] at he2; rw [beq_iff_eq] at he2; subst he2; exact h0
        | gprZ r' =>
          dsimp only [regLocMatchesGpr] at he2; rw [beq_iff_eq] at he2; subst he2; exact h0.1
        | _ => cases he2
      exact hgs.2
    | immBool b =>
      dsimp only [holdsZLoc] at hh
      simp only [List.any_eq_true, Bool.and_eq_true] at hh
      obtain ⟨⟨sa', rl'⟩, hmem, he1, he2⟩ := hh
      obtain rfl := symArgEq_eq he1
      have h0 := hA.regs _ hmem
      have hgs : GprSym G (T.mach.getGpr s r) (.immBits 64 (if b then 1#64 else 0#64)) := by
        cases rl' with
        | gpr r' =>
          dsimp only [regLocMatchesGpr] at he2; rw [beq_iff_eq] at he2; subst he2; exact h0
        | gprZ r' =>
          dsimp only [regLocMatchesGpr] at he2; rw [beq_iff_eq] at he2; subst he2; exact h0.1
        | _ => cases he2
      exact hgs.2
    | immVec _ _ => cases hh
  | slot i w =>
    dsimp only [holdsZLoc] at hh
    cases hsw : slotWidthEq w .w64 with
    | false => rw [hsw] at hh; cases hh
    | true =>
      rw [hsw] at hh; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh
      have hw : w = .w64 := slotWidthEq_eq hsw
      cases sa with
      | immBits _ _ | immBool _ | immVec _ _ => cases hh
      | var x =>
        cases hf : st.slots.find? i with
        | none => rw [hf] at hh; cases hh
        | some se =>
          rw [hf] at hh
          cases se with
          | gpr _ | vec _ _ => cases hh
          | gprZ sas =>
            dsimp only at hh
            simp only [List.any_eq_true, Bool.and_eq_true] at hh
            obtain ⟨⟨sa', z'⟩, hmem, rfl, heq⟩ := hh
            obtain rfl := symArgEq_eq heq
            obtain ⟨w64, hσ, hall⟩ := hA.slots i _ hf
            exact ⟨hw, w64, hσ, (hall _ hmem).2 rfl⟩
  | vec _ | flag _ => cases hh

public theorem paramZVal_of_locZOk {G : VCtx} {s : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {a₁ : Arg Val t} {a₂ : Arg VNat t} {sa : SymArg} {loc : T.toIsa.Loc}
    (hrel : ArgRel G t a₁ a₂) (hsa : toSymArg T.toIsa t a₂ = some sa)
    (hok : LocZOk T.mach G s σ sa loc) : ParamZVal T.mach s σ t a₁.val loc := by
  cases hrel with
  | var hm =>
    cases hsa
    cases loc with
    | gpr r => exact hok _ _ hm
    | slot i w =>
      obtain ⟨hw, w64, hσ, hsz⟩ := hok
      exact ⟨hw, w64, hσ, hsz _ _ hm⟩
    | vec _ | flag _ => exact hok
  | imm c =>
    cases t with
    | bool =>
      cases hsa
      cases loc with
      | gpr r => cases c <;> exact hok
      | slot i w => exact hok.2.elim
      | vec _ | flag _ => exact hok
    | bits k =>
      dsimp only [toSymArg] at hsa
      obtain ⟨hkb, rfl⟩ := ite_some_none_eq_some hsa
      have hk : k ≤ 64 := Nat.le_of_ble_eq_true hkb
      cases loc with
      | gpr r => exact ⟨hk, hok⟩
      | slot i w => exact hok.2.elim
      | vec _ | flag _ => exact hok
    | pair _ _ | float _ =>
      dsimp only [toSymArg] at hsa; rw [Option.map_eq_some_iff] at hsa
      obtain ⟨_, _, rfl⟩ := hsa
      cases loc with
      | gpr _ | vec _ | flag _ => exact hok
      | slot _ _ => exact hok.2.elim

public theorem entryZOk_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {en : Entry T.Reg T.VReg T.Cond}
    {ts : List Ty} {args₁ : Tup (Arg Val) ts} {args : Tup (Arg VNat) ts}
    {argTgts : List (SymArg × T.toIsa.Loc)}
    (hA : Agree T G nv st s σ) (hrel : TRel (ArgRel G) args₁ args)
    (hj : jumpTargets T.toIsa args en.ploc = some argTgts)
    (hz : entryZOk T.toIsa st en argTgts = true) :
    LiveZOk T.mach G s σ en.live en.liveZ ∧
    ParamsZOk T.mach s σ ts (vals args₁) en.ploc en.plocZ := by
  dsimp only [entryZOk] at hz; rw [Bool.and_eq_true] at hz
  have hLive : ∀ live liveZ, entryZOk.goLive T.toIsa st live liveZ = true →
      LiveZOk T.mach G s σ live liveZ := by
    intro live
    induction live with
    | nil => intro liveZ _; cases liveZ <;> trivial
    | cons p rest ih =>
      intro liveZ hg
      cases liveZ with
      | nil => trivial
      | cons z zs =>
        dsimp only [entryZOk.goLive] at hg
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg
        refine ⟨fun hz => holdsZLoc_ok hA ((hg.1).resolve_left (by simp [hz])), ih zs hg.2⟩
  have hArg : ∀ {ts'} {a₁ : Tup (Arg Val) ts'} {a : Tup (Arg VNat) ts'}
      {ploc : List T.toIsa.Loc} {plocZ : List Bool} {tgts : List (SymArg × T.toIsa.Loc)},
      TRel (ArgRel G) a₁ a → jumpTargets T.toIsa a ploc = some tgts →
      entryZOk.goArg T.toIsa st tgts plocZ = true →
      ParamsZOk T.mach s σ ts' (vals a₁) ploc plocZ := by
    intro ts' a₁ a ploc plocZ tgts hr
    induction hr generalizing ploc plocZ tgts with
    | nil =>
      intro hj' _
      cases ploc <;> cases plocZ <;> first | trivial | cases hj'
    | cons hr0 _ ih =>
      intro hj' hg
      cases ploc with
      | nil => cases hj'
      | cons loc locs =>
        dsimp only [jumpTargets] at hj'
        cases hsa : toSymArg T.toIsa _ _ with
        | none => rw [hsa] at hj'; cases hj'
        | some sa =>
          rw [hsa] at hj'
          cases hrest : jumpTargets T.toIsa _ locs with
          | none => rw [hrest] at hj'; cases hj'
          | some rest =>
            rw [hrest] at hj'; cases hj'
            cases plocZ with
            | nil => cases rest <;> trivial
            | cons z zs =>
              dsimp only [entryZOk.goArg] at hg
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg
              exact ⟨fun hz => paramZVal_of_locZOk hr0 hsa
                (holdsZLoc_ok hA ((hg.1).resolve_left (by simp [hz]))), ih hrest hg.2⟩
  exact ⟨hLive _ _ hz.1, hArg hrel hj hz.2⟩

private theorem addSlotZEntry_ok {G : VCtx} {nv : Nat} {σ : List (BitVec 64)}
    {vw : Trie SlotWidth} {sa : SymArg} {z : Bool} {i : Nat} {w : SlotWidth}
    {sl sl' : Trie SlotEntry} (ha : addSlotZEntry vw sa z i w sl = some sl')
    (hsl : SlotsOk G nv σ sl)
    (hloc : w = .w64 ∧ SlotOk G σ i (.gpr [sa]))
    (hlz : z = true → SymZ G (σ[i]?.getD 0#64) sa)
    (hsc : symArgScopeOk nv sa = true)
    (hi : i + w.slots ≤ σ.length) : SlotsOk G nv σ sl' := by
  have hm1 : sa ∈ [sa] := List.mem_singleton_self _
  dsimp only [addSlotZEntry] at ha
  cases hvw : symArgWidth vw sa with
  | some _ => rw [hvw] at ha; cases ha
  | none =>
    rw [hvw] at ha; dsimp only at ha
    obtain ⟨hw64b, ha⟩ := ite_none_eq_some ha
    have hw64' : w = .w64 := by
      cases hsw : slotWidthEq w .w64 with
      | false => rw [hsw] at hw64b; cases hw64b | true => exact slotWidthEq_eq hsw
    subst hw64'
    have hi' : i < σ.length := by simp [SlotWidth.slots] at hi; omega
    obtain ⟨_, w0, hσ, hgpr⟩ := hloc
    have hsz : z = true → SymZ G w0 sa := by
      intro hz; have h := hlz hz; rw [hσ] at h; exact h
    have hpair : GprSym G w0 sa ∧ (z = true → SymZ G w0 sa) := ⟨hgpr sa hm1, hsz⟩
    have hfresh : SlotOk G σ i (.gprZ [(sa, z)]) ∧
        ∀ sa' ∈ (SlotEntry.gprZ [(sa, z)]).sas, symArgScopeOk nv sa' = true :=
      ⟨⟨w0, hσ, fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact hpair⟩,
       by dsimp only [SlotEntry.sas]; simpa using hsc⟩
    cases hf : sl.find? i with
    | none => rw [hf] at ha; cases ha; exact (hsl.clear _ _).insert hfresh
    | some se =>
      rw [hf] at ha
      cases se with
      | gprZ sas =>
        cases ha
        obtain ⟨⟨w1, hσ1, hall⟩, hsc1⟩ := hsl i _ hf
        rw [hσ] at hσ1; cases hσ1
        refine hsl.insert ⟨⟨w0, hσ, fun p hp => ?_⟩, fun sa' hsa' => ?_⟩
        · exact (List.mem_cons.mp hp).elim (· ▸ hpair) (hall p)
        · dsimp only [SlotEntry.sas] at hsa'; simp only [List.map_cons, List.mem_cons] at hsa'
          exact hsa'.elim (· ▸ hsc) (hsc1 sa')
      | gpr sas =>
        cases ha
        obtain ⟨⟨w1, hσ1, hall⟩, hsc1⟩ := hsl i _ hf
        rw [hσ] at hσ1; cases hσ1
        refine hsl.insert ⟨⟨w0, hσ, fun p hp => ?_⟩, fun sa' hsa' => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hpair
          · obtain ⟨sa', hsa', rfl⟩ := List.mem_map.mp hp'
            exact ⟨hall sa' hsa', fun h => by cases h⟩
        · dsimp only [SlotEntry.sas] at hsa'
          simp only [List.map_cons, List.map_map, Function.comp_def, List.mem_cons] at hsa'
          rcases hsa' with rfl | hsa''
          · exact hsc
          · obtain ⟨sa0, hsa0, rfl⟩ := List.mem_map.mp hsa''
            exact hsc1 sa0 hsa0
      | vec _ _ => cases ha; exact (hsl.clear _ _).insert hfresh

private theorem subZextOk_addSlotZEntry {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hsz : SubZextOk T G nv st s σ)
    {vw : Trie SlotWidth} {sa : SymArg} {z : Bool} {i : Nat} {w : SlotWidth} {sl' : Trie SlotEntry}
    (ha : addSlotZEntry vw sa z i w st.slots = some sl')
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y) :
    SubZextOk T G nv { st with slots := sl' } s σ := by
  have cases_ha :
      (∃ sas, st.slots.find? i = some (.gprZ sas) ∧
        sl' = st.slots.insert i (.gprZ ((sa, z) :: sas))) ∨
      (∃ sas, st.slots.find? i = some (.gpr sas) ∧
        sl' = st.slots.insert i (.gprZ ((sa, z) :: sas.map (·, false)))) ∨
      (sl' = (clearSlotRange i 1 st.slots).insert i (.gprZ [(sa, z)])) := by
    dsimp only [addSlotZEntry] at ha
    cases hvw : symArgWidth vw sa with
    | some _ => rw [hvw] at ha; cases ha
    | none =>
      rw [hvw] at ha; dsimp only at ha
      obtain ⟨_, ha⟩ := ite_none_eq_some ha
      cases hf : st.slots.find? i with
      | none => rw [hf] at ha; cases ha; exact .inr (.inr rfl)
      | some se =>
        rw [hf] at ha
        cases se with
        | gprZ sas => cases ha; exact .inl ⟨sas, rfl, rfl⟩
        | gpr sas => cases ha; exact .inr (.inl ⟨sas, rfl, rfl⟩)
        | vec _ _ => cases ha; exact .inr (.inr rfl)
  intro y m c1 hsf
  obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hsz y m c1 hsf
  refine ⟨hy, hm, hnd, vx, hG, hR, fun j sas hfind hmem => ?_, fun j sas hfind ⟨z', hmem⟩ => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rcases cases_ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        (rw [Trie.find?_insert_self] at hfind; cases hfind)
    · rcases cases_ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        rw [Trie.find?_insert_ne _ _ hji] at hfind
      · exact hSg j sas hfind hmem
      · exact hSg j sas hfind hmem
      · exact hSg j sas (clearSlotRange_sub hfind) hmem
  · by_cases hji : j = i
    · subst hji
      rcases cases_ha with ⟨sas0, hprev, rfl⟩ | ⟨sas0, hprev, rfl⟩ | rfl
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact absurd rfl (hnsz y m c1 hsf)
        · exact hSz _ sas0 hprev ⟨z', htail⟩
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact absurd rfl (hnsz y m c1 hsf)
        · obtain ⟨sa0, hm1, hm2⟩ := List.mem_map.mp htail
          cases hm2; exact hSg _ sas0 hprev hm1
      · rw [Trie.find?_insert_self] at hfind; cases hfind
        rw [List.mem_singleton] at hmem; cases hmem; exact absurd rfl (hnsz y m c1 hsf)
    · rcases cases_ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        rw [Trie.find?_insert_ne _ _ hji] at hfind
      · exact hSz j sas hfind ⟨z', hmem⟩
      · exact hSz j sas hfind ⟨z', hmem⟩
      · exact hSz j sas (clearSlotRange_sub hfind) ⟨z', hmem⟩

private theorem buildEntryBaseZ_aux {G : VCtx} {nv : Nat} {vw : Trie SlotWidth} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hσ : σ.length = hints.nslots) :
    ∀ (live : List (SymArg × T.toIsa.Loc)) (liveZ : List Bool) (st st' : SymState T.toIsa),
    st.vecWidths = vw → st.subZext = .empty →
    buildEntryBaseZ T.toIsa hints.nslots vw live liveZ st = some st' →
    (∀ p ∈ live, LocOk T.mach G s σ p.1 p.2) →
    LiveZOk T.mach G s σ live liveZ →
    (∀ p ∈ live, symArgScopeOk nv p.1 = true) →
    Agree T G nv st s σ → Agree T G nv st' s σ
  | [], _, st, st', _, _, hb, _, _, _, hA => by
    dsimp only [buildEntryBaseZ] at hb; cases hb; exact hA
  | (sa, loc) :: rest, zs, st, st', hvw, hszE, hb, hl, hlz, hs, hA => by
    have hl0 := hl _ (List.mem_cons_self ..)
    have hs0 : symArgScopeOk nv sa = true := hs _ (List.mem_cons_self ..)
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y :=
      fun y _ _ h => by rw [hszE] at h; cases h
    have hlz0 : zs.headD false = true → LocZOk T.mach G s σ sa loc := by
      cases zs with
      | nil => intro h; cases h
      | cons z zs' => exact hlz.1
    have hlz' : LiveZOk T.mach G s σ rest zs.tail := by
      cases zs with
      | nil => cases rest <;> trivial
      | cons _ _ => exact hlz.2
    have IH := fun st1 (h1 : st1.vecWidths = vw) (h2 : st1.subZext = .empty) hb1 =>
      buildEntryBaseZ_aux hσ rest zs.tail st1 st' h1 h2 hb1
        (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hlz'
        (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    cases loc with
    | gpr r =>
      dsimp only [buildEntryBaseZ] at hb
      by_cases hnr : (!T.frame.scratch.contains r) = true
      · rw [ite_eq_left hnr] at hb
        cases sa with
        | immBits _ _ | immBool _ | immVec _ _ =>
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hb
          exact IH { st with regs := (_, .gpr r) :: st.regs } hvw hszE hb
            (hA.pushReg (rl := .gpr r) hl0 hs0 hnsz)
        | var x =>
          dsimp only at hb
          by_cases hisZ : (zs.headD false && true) = true
          · rw [ite_eq_left hisZ] at hb
            simp only [Bool.and_true] at hisZ
            have hsymZ : SymZ G (T.mach.getGpr s r) (.var x) := hlz0 hisZ
            exact IH { st with regs := (.var x, .gprZ r) :: st.regs } hvw hszE hb
              (hA.pushReg (rl := .gprZ r) ⟨hl0, hsymZ⟩ hs0 hnsz)
          · rw [ite_eq_right hisZ] at hb
            exact IH { st with regs := (.var x, .gpr r) :: st.regs } hvw hszE hb
              (hA.pushReg (rl := .gpr r) hl0 hs0 hnsz)
      · rw [ite_eq_right hnr] at hb; cases hb
    | vec v =>
      dsimp only [buildEntryBaseZ] at hb
      by_cases hnv : (!T.vec.vecScratch.contains v && (symArgWidth vw sa).isSome) = true
      · rw [ite_eq_left hnv] at hb
        exact IH { st with regs := (sa, .vec v) :: st.regs } hvw hszE hb
          (hA.pushReg (rl := .vec v) hl0 hs0 hnsz)
      · rw [ite_eq_right hnv] at hb; cases hb
    | flag c =>
      dsimp only [buildEntryBaseZ] at hb
      exact IH { st with regs := (sa, .flag c) :: st.regs } hvw hszE hb
        (hA.pushReg (rl := .flag c) hl0 hs0 hnsz)
    | slot i w =>
      dsimp only [buildEntryBaseZ] at hb
      obtain ⟨hi, hb⟩ := ite_none_eq_some hb
      obtain ⟨sl', ha, hb1⟩ := Option.bind_eq_some_iff.mp hb
      have hislot : i + w.slots ≤ σ.length := by rw [hσ]; simpa using hi
      have finishPlain : addSlotEntry vw sa i w st.slots = some sl' → Agree T G nv st' s σ :=
        fun ha' => IH { st with slots := sl' } hvw hszE hb1 (hA.setSlots (addSlotEntry_ok ha'
          (fun j se hj => ⟨hA.slots j se hj, hA.slots_lt j se hj⟩) hl0 hs0
          (fun x wx hx t v hm => (hA.vw x wx (hvw ▸ hx) t v hm).2)
          (fun x hx t v hm => hA.vt x t v hm (hvw ▸ hx)) hislot)
          (subZextOk_addSlotEntry hA.subZext_ok ha' hnsz))
      cases sa with
      | immBits _ _ | immBool _ | immVec _ _ =>
        simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ha
        exact finishPlain ha
      | var x =>
        dsimp only at ha
        by_cases hz : ((zs.headD false && true) && (symArgWidth vw (.var x)).isNone &&
            slotWidthEq w .w64) = true
        · rw [ite_eq_left hz] at ha
          simp only [Bool.and_eq_true, Bool.and_true] at hz
          obtain ⟨hw64, w0, hσw, hsymZ⟩ := hlz0 hz.1.1
          subst hw64
          have hslotGpr : SlotOk G σ i (.gpr [.var x]) := by
            rcases hl0 with ⟨_, hty⟩ | ⟨_, x0, h1, h2⟩
            · refine ⟨w0, hσw, fun sa' hsa' => ?_⟩
              rw [List.mem_singleton] at hsa'; subst hsa'
              intro t' v' hm'
              have hvb := hty t' v' hm'
              cases t' with
              | pair _ _ | float _ => exact (hsymZ _ v' hm').elim
              | bool | bits _ => exact hvb.elim
            · exact ⟨x0, h1, h2⟩
          have hsz : true = true → SymZ G (σ[i]?.getD 0#64) (.var x) := fun _ => by
            rw [hσw]; exact hsymZ
          exact IH { st with slots := sl' } hvw hszE hb1 (hA.setSlots (addSlotZEntry_ok ha
            (fun j se hj => ⟨hA.slots j se hj, hA.slots_lt j se hj⟩)
            ⟨rfl, hslotGpr⟩ hsz hs0 hislot)
            (subZextOk_addSlotZEntry hA.subZext_ok ha hnsz))
        · rw [ite_eq_right hz] at ha; exact finishPlain ha

public theorem buildEntryBaseZ_ok {G : VCtx} {nv : Nat} {vw : Trie SlotWidth} {defs : Trie DefFact}
    {live : List (SymArg × T.toIsa.Loc)} {liveZ : List Bool} {st' : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)}
    (hb : buildEntryBaseZ T.toIsa hints.nslots vw live liveZ
      { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some st')
    (hlive : ∀ p ∈ live, LocOk T.mach G s σ p.1 p.2)
    (hliveZ : LiveZOk T.mach G s σ live liveZ)
    (hlt : ∀ p ∈ live, symArgScopeOk nv p.1 = true) (hσ : σ.length = hints.nslots)
    (hA : Agree T G nv { regs := [], slots := .empty, defs := defs, vecWidths := vw } s σ) :
    Agree T G nv st' s σ :=
  buildEntryBaseZ_aux hσ live liveZ _ _ rfl rfl hb hlive hliveZ hlt hA

private theorem bindBlockParamsZ_aux {s : T.mach.MData} {σ : List (BitVec 64)}
    (hσ : σ.length = hints.nslots) :
    ∀ (ts : List Ty) (xs : Tup Val ts) (ploc : List T.toIsa.Loc) (plocZ : List Bool)
      (G : VCtx) (nv : Nat) (st st' : SymState T.toIsa),
    bindBlockParamsZ T.toIsa hints.nslots ts ploc plocZ nv st = some st' →
    ParamsOk T.mach s σ ts xs ploc → ParamsZOk T.mach s σ ts xs ploc plocZ →
    Agree T G nv st s σ →
    Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ
  | [], _, [], _, G, nv, st, st', hb, _, _, hA => by
    dsimp only [bindBlockParamsZ] at hb; cases hb; exact hA
  | [], _, _ :: _, _, _, _, _, _, hb, _, _, _
  | _ :: _, _, [], _, _, _, _, _, hb, _, _, _ => by
    cases hb
  | t :: ts, (x, xs), loc :: locs, zs, G, nv, st, st', hb, ⟨hp0, hp'⟩, hpz, hA => by
    have hpz0 : zs.headD false = true → ParamZVal T.mach s σ t x loc := by
      cases zs with
      | nil => intro h; cases h
      | cons z zs' => exact hpz.1
    have hpz' : ParamsZOk T.mach s σ ts xs locs zs.tail := by
      cases zs with
      | nil => cases ts <;> cases locs <;> trivial
      | cons _ _ => exact hpz.2
    have fin := fun st1 hb1 hA1 =>
      (bindBlockParamsZ_aux hσ ts xs locs zs.tail (⟨t, x, nv⟩ :: G) _ st1 st'
        hb1 hp' hpz' hA1).congrG
        (G' := Tup.zip (x, xs) (Tup.levels (t :: ts) nv) ++ G) (fun p => List.perm_middle.mem_iff)
        (show nv + 1 + ts.length = nv + (ts.length + 1) by omega)
    have hlt := hA.ctx_lt
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → SymArg.var nv ≠ .var y :=
      fun y m c1 hsf e => by
        have h := (hA.subZext_ok y m c1 hsf).1; cases e; exact Nat.lt_irrefl _ h
    cases loc with
    | gpr r =>
      dsimp only [bindBlockParamsZ] at hb
      by_cases hgb : (!T.frame.scratch.contains r && isGprTy T.toIsa t) = true
      · rw [ite_eq_left hgb] at hb
        have hg : r ∉ T.frame.scratch ∧ isGprTy T.toIsa t = true := by simpa using hgb
        let zExt := if zs.headD false && tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32
                    else killZeroExt [r] st.zeroExt32
        have hfrK : T.mach.Frame T.gpr.condReads s s [r] [] FlagMask.none :=
          Machine.Frame.refl _ _ _ _ _
        have hzExt : ∀ q ∈ zExt,
            T.mach.getGpr s q = ((T.mach.getGpr s q).setWidth 32).setWidth 64 := by
          intro q hq; dsimp only [zExt] at hq
          by_cases hcond : (zs.headD false && tyEq t (.bits 32)) = true
          · rw [ite_eq_left hcond] at hq
            simp only [Bool.and_eq_true] at hcond
            rcases List.mem_cons.mp hq with rfl | hq'
            · obtain rfl : t = .bits 32 := tyEq_iff.mp hcond.2
              have hab := hpz0 hcond.1
              rw [hab.2, setWidth_32_64_val]
            · exact zeroExt32_frame hA hfrK q hq'
          · rw [ite_eq_right hcond] at hq; exact zeroExt32_frame hA hfrK q hq
        have hreg : RegLocOk T.mach (⟨t, x, nv⟩ :: G) s (.var nv)
            (if zs.headD false then .gprZ r else .gpr r) := by
          by_cases hzh : zs.headD false = true
          · simp only [hzh, ↓reduceIte]
            exact ⟨fun t' v' hm => mem_head_cases hlt hm (fun t v => GprHolds (T.mach.getGpr s
              r) t v)
                hp0,
              fun t' v' hm => mem_head_cases hlt hm (fun t v => AbiGprHolds (T.mach.getGpr s r) t v)
                (hpz0 hzh)⟩
          · have hzf : zs.headD false = false := Bool.eq_false_iff.mpr hzh
            simp only [hzf, Bool.false_eq_true, ↓reduceIte]
            exact fun t' v' hm => mem_head_cases hlt hm (fun t v => GprHolds (T.mach.getGpr s
              r) t v)
              hp0
        exact fin _ hb ((hA.bindSame x (not_vecBank_of_isGprTy hg.2)).pushRegZ hreg
          (scope_nv nv) zExt hzExt hnsz)
      · rw [ite_eq_right hgb] at hb; cases hb
    | vec v =>
      dsimp only [bindBlockParamsZ] at hb
      obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp hb
      by_cases hvb : (!T.vec.vecScratch.contains v) = true
      · rw [ite_eq_left hvb] at hb
        exact fin _ hb ((hA.bindIns x hw).pushReg (rl := .vec v)
          (fun t' v' hm => mem_head_cases hlt hm
            (fun t0 v0 => t0.size ≤ SlotWidth.w512.bits ∧ VecHolds (T.mach.getVec s v) t0 v0)
            ⟨hp0.1, hp0⟩) (scope_nv nv) hnsz)
      · rw [ite_eq_right hvb] at hb; cases hb
    | flag c =>
      dsimp only [bindBlockParamsZ] at hb
      cases t with
      | bool =>
        exact fin _ hb ((hA.bindSame x id).pushReg (rl := .flag c)
          (fun t' v' hm =>
            mem_head_cases hlt hm (fun t v => FlagHolds (T.mach.evalCond s c) t v) hp0)
          (scope_nv nv) hnsz)
      | _ => cases hb
    | slot i w =>
      dsimp only [bindBlockParamsZ] at hb
      obtain ⟨hgb, hb⟩ := ite_none_eq_some hb
      have hg : i + w.slots ≤ hints.nslots ∧
          (isGprTy T.toIsa t = false → ¬vecWidth? T.toIsa t = none) := by
        simpa [Option.isSome_iff_ne_none] using hgb
      obtain ⟨sl', ha, hb1⟩ := Option.bind_eq_some_iff.mp hb
      have hA1 : Agree T (⟨t, x, nv⟩ :: G) (nv + 1)
          { st with vecWidths := match vecWidth? T.toIsa t with
            | some wt => st.vecWidths.insert nv wt | none => st.vecWidths } s σ := by
        cases hwt : vecWidth? T.toIsa t with
        | some wt => exact hA.bindIns x hwt
        | none =>
          refine hA.bindSame x ?_
          cases hgt : isGprTy T.toIsa t
          · exact (hg.2 hgt hwt).elim
          · exact not_vecBank_of_isGprTy hgt
      have hislot : i + w.slots ≤ σ.length := by rw [hσ]; exact hg.1
      by_cases hz : (zs.headD false && (vecWidth? T.toIsa t).isNone && slotWidthEq w .w64) = true
      · simp only [hz, ↓reduceIte] at ha
        simp only [Bool.and_eq_true] at hz
        have hlocZ : ParamZVal T.mach s σ t x (.slot i w) := hpz0 hz.1.1
        obtain ⟨hw64, w0, hσw, hab⟩ := hlocZ
        subst hw64
        have hslotGpr : SlotOk (⟨t, x, nv⟩ :: G) σ i (.gpr [.var nv]) := by
          refine ⟨w0, hσw, fun sa hm => ?_⟩
          rw [List.mem_singleton] at hm; subst hm
          intro t' v' hm'
          exact mem_head_cases hlt hm' (fun t v => GprHolds w0 t v) hab.toGprHolds
        have hsz : true = true → SymZ (⟨t, x, nv⟩ :: G) (σ[i]?.getD 0#64) (.var nv) :=
          fun _ => by
            rw [hσw]; exact fun t' v' hm' =>
              mem_head_cases hlt hm' (fun t v => AbiGprHolds w0 t v) hab
        exact fin _ hb1 (hA1.setSlots (addSlotZEntry_ok ha
          (fun j se hj => ⟨hA1.slots j se hj, hA1.slots_lt j se hj⟩) ⟨rfl, hslotGpr⟩ hsz
          (scope_nv nv) hislot)
          (subZextOk_addSlotZEntry hA1.subZext_ok ha hnsz))
      · have hzf : (zs.headD false && (vecWidth? T.toIsa t).isNone && slotWidthEq w .w64) = false :=
          Bool.eq_false_iff.mpr hz
        simp only [hzf, Bool.false_eq_true, ↓reduceIte] at ha
        refine fin _ hb1 (hA1.setSlots (addSlotEntry_ok ha
          (fun j se hj => ⟨hA1.slots j se hj, hA1.slots_lt j se hj⟩) ?_ (scope_nv nv)
          (fun y wy hy t' v' hm => (hA1.vw y wy hy t' v' hm).2)
          (fun y hy t' v' hm => hA1.vt y t' v' hm hy) hislot)
          (subZextOk_addSlotEntry hA1.subZext_ok ha hnsz))
        rcases hp0 with ⟨⟨bv, h1, h2, h3⟩, hpair⟩ | ⟨rfl, y, h1, h2⟩
        · refine Or.inl ⟨⟨bv, h1, fun sa hm => ?_⟩,
            fun t' v' hm => mem_head_cases hlt hm (fun t _ => IsVecBankTy t) hpair⟩
          rw [List.mem_singleton] at hm; subst hm
          exact fun t' v' hm =>
            mem_head_cases hlt hm (fun t v => t.size ≤ w.bits ∧ VecHolds bv t v) ⟨h2, h3⟩
        · refine Or.inr ⟨rfl, y, h1, fun sa hm => ?_⟩
          rw [List.mem_singleton] at hm; subst hm
          exact fun t' v' hm => mem_head_cases hlt hm (fun t v => GprHolds y t v) h2

public theorem bindBlockParamsZ_ok {G : VCtx} {nv : Nat} :
    ∀ {ts : List Ty} {xs : Tup Val ts} {ploc : List T.toIsa.Loc} {plocZ : List Bool}
      {st st' : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)},
    bindBlockParamsZ T.toIsa hints.nslots ts ploc plocZ nv st = some st' →
    ParamsOk T.mach s σ ts xs ploc → ParamsZOk T.mach s σ ts xs ploc plocZ →
    σ.length = hints.nslots → Agree T G nv st s σ →
    Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ :=
  fun hb hp hpz hσ hA => bindBlockParamsZ_aux hσ _ _ _ _ _ _ _ _ hb hp hpz hA

public theorem rmwFact_ok {G : VCtx} {y w : Nat} {df : DefFact} {vy : BitVec w} {op : RmwOp}
    {x : Nat} {rhs : Arg VNat (.bits w)} (hOk : DefOk G y df)
    (hmy : ⟨.bits w, vy, y⟩ ∈ G) (hf : rmwFact w df = some (op, x, rhs)) :
    ∃ (vx : BitVec w) (rhs₁ : Arg Val (.bits w)),
      ⟨.bits w, vx, x⟩ ∈ G ∧ ArgRel G (.bits w) rhs₁ rhs ∧ vy = op.eval vx rhs₁.val := by
  cases df with
  | addImm64 b d =>
    dsimp only [rmwFact] at hf
    obtain ⟨h64b, he⟩ := ite_some_none_eq_some hf
    obtain rfl : w = 64 := Nat.beq_eq.mp h64b
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨vb, hmb, rfl⟩ := hOk.2.1 vy hmy
    exact ⟨vb, .imm (d.setWidth 64), hmb, .imm _, by
      dsimp only [RmwOp.eval, Arg.val]; simp [BitVec.setWidth_eq]⟩
  | addrSum b i sh d =>
    dsimp only [rmwFact] at hf
    obtain ⟨hc, he⟩ := ite_some_none_eq_some hf
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨vb, vi, hmb, hmi, rfl⟩ := hOk.1 vy hmy
    exact ⟨vb, .var vi, hmb, .var hmi, by dsimp only [RmwOp.eval, Arg.val]; simp⟩
  | binVarVar w' op' a b =>
    dsimp only [rmwFact] at hf
    by_cases hw : w' = w
    · subst hw; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl, rfl⟩
      obtain ⟨va, vb, hma, hmb, rfl⟩ := hOk.2 vy hmy
      exact ⟨va, .var vb, hma, .var hmb, rfl⟩
    · rw [ite_eq_right (fun h => hw (Nat.beq_eq.mp h))] at hf; cases hf
  | binVarImm w' op' a c =>
    dsimp only [rmwFact] at hf
    by_cases hw : w' = w
    · subst hw; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl, rfl⟩
      obtain ⟨va, hma, rfl⟩ := hOk.2 vy hmy
      exact ⟨va, .imm (c.setWidth w'), hma, .imm _, rfl⟩
    · rw [ite_eq_right (fun h => hw (Nat.beq_eq.mp h))] at hf; cases hf
  | andVarVar w' a b =>
    dsimp only [rmwFact] at hf
    by_cases hw : w' = w
    · subst hw; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl, rfl⟩
      obtain ⟨va, vb, hma, hmb, rfl⟩ := hOk.2 vy hmy
      exact ⟨va, .var vb, hma, .var hmb, rfl⟩
    · rw [ite_eq_right (fun h => hw (Nat.beq_eq.mp h))] at hf; cases hf
  | andVarImm w' a c =>
    dsimp only [rmwFact] at hf
    by_cases hw : w' = w
    · subst hw; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl, rfl⟩
      obtain ⟨va, hma, rfl⟩ := hOk.2 vy hmy
      exact ⟨va, .imm (c.setWidth w'), hma, .imm _, rfl⟩
    · rw [ite_eq_right (fun h => hw (Nat.beq_eq.mp h))] at hf; cases hf
  | _ => cases hf

public theorem tryRmwHalf_ok {zl : Bool} {G : VCtx} {nv n' : Nat} {vh : VariantHint}
    {op : RmwOp} {x : Nat} {vx : BitVec n'} {otherVal : BitVec n'}
    {other : Arg VNat (.bits n')} {a₁ : Arg Val i64} {a : Arg VNat i64} {resVal : BitVec n'}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {k : Nat} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs)
    (hmx : ⟨.bits n', vx, x⟩ ∈ G)
    (harg : ∀ {α : Type} {k0 : PArg T.Reg T.VReg T.Cond (.bits n') → Option α} {res : α},
      tryArg T.toIsa st [] (.bits n') other k0 = some res →
      ∃ pb, k0 pb = some res ∧ (∀ r ∈ pb.gprs, r ∉ T.frame.scratch) ∧
        T.mach.PArgHolds s (.bits n') pb otherVal)
    (ha : ArgRel G i64 a₁ a) (hok : storeOk m (.bits n') a₁.val)
    (hres : resVal = op.eval vx otherVal)
    (h : tryRmwHalf T.toIsa st vh n' op x other a = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
      (fun s' => T.mach.mem s' = storeMem (T.mach.mem s) (.bits n') a₁.val resVal) post := by
  dsimp only [tryRmwHalf] at h
  cases hmd : st.memDefs.find? x with
  | none => rw [hmd] at h; cases h
  | some p =>
    rcases p with ⟨tm, loadAddr⟩
    cases tm with
    | bits m' =>
      rw [hmd] at h; dsimp only at h
      obtain ⟨hmeq, h⟩ := ite_opt_eq_some h
      have hm' : m' = n' := Nat.beq_eq.mp hmeq; subst hm'
      obtain ⟨-, hlv0⟩ := hM x (.bits m') loadAddr hmd
      obtain ⟨a_l, ha_l, hlv⟩ := hlv0 vx hmx
      obtain ⟨aa1, hk1, hreg1, hev1⟩ := tryAddr_ok hA ha_l h
      obtain ⟨aa2, hk2, _, hev2⟩ := tryAddr_ok hA ha hk1
      obtain ⟨haa, hk2'⟩ := ite_opt_eq_some hk2
      have haa' : aa1 = aa2 := beq_iff_eq.mp haa; subst haa'
      obtain ⟨pb, hk3, hpb, hphp⟩ := harg hk2'
      have hlm : loadVal (T.mach.mem s) (.bits m') (aa1.eval (T.mach.getGpr s)) =
          some vx := by rw [hev1]; exact loadVal_frame hI.2.2.2.1 hlv
      have hsok : storeOk (T.mach.mem s) (.bits m') (aa1.eval (T.mach.getGpr s)) := by
        rw [hev2]; exact storeOk_frame hI.2.2.2.1 hok
      refine fun hinf kont =>
        T.gprSpec.rmwMem_spec hk3
          (fun r hr => (List.mem_append.mp hr).elim (hreg1 r) (hpb r))
          hlm hsok hphp (P := fun rvs => rvs = (resVal, ()))
          (by rw [RmwOp.wp_eval, ← hres]) hinf fun s' ⟨rv, hrv, hms⟩ hfr => ?_
      cases hrv
      refine kont s' ?_ hfr
      rwa [← hev2]
    | _ => rw [hmd] at h; cases h

public theorem tryRmwStore_ok {zl : Bool} {G : VCtx} {nv : Nat} {vh : VariantHint}
    {t : Ty} {v₁ : Arg Val t} {v : Arg VNat t} {a₁ : Arg Val i64} {a : Arg VNat i64}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {k : Nat} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs)
    (hv : ArgRel G t v₁ v) (ha : ArgRel G i64 a₁ a)
    (hok : storeOk m t a₁.val) (h : tryRmwStore T.toIsa st vh t v a = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
      (fun s' => T.mach.mem s' = storeMem (T.mach.mem s) t a₁.val v₁.val) post := by
  cases t <;> cases v <;> try (cases h; done)
  rename_i n' y
  cases hv with | var hmy =>
  rename_i vy
  dsimp only [tryRmwStore] at h
  obtain ⟨_, h⟩ := ite_none_eq_some h
  cases hdef : st.defs.find? y with
  | none => rw [hdef] at h; cases h
  | some df0 =>
    rw [hdef] at h
    cases df0 with
    | truncVar wWide n'' b =>
      dsimp only at h
      obtain ⟨hcb, h⟩ := ite_none_eq_some h
      simp only [Bool.not_eq_false', Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcb
      obtain ⟨⟨rfl, hnw⟩, _⟩ := hcb
      cases hda : st.defs.find? b with
      | none => rw [hda] at h; cases h
      | some dfa =>
        rw [hda] at h; dsimp only at h
        obtain ⟨⟨op, x, rhs⟩, hrf, hk⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨va, hma, rfl⟩ := (hA.defs y _ hdef).2.2.2 vy hmy
        obtain ⟨vx, rhs₁, hmx, hrhs, hva⟩ := rmwFact_ok (hA.defs b dfa hda) hma hrf
        have tryZ_ok : ∀ {z : Nat} {vz : BitVec wWide} {other₁ : Arg Val (.bits wWide)}
            {other : Arg VNat (.bits wWide)},
            ⟨.bits wWide, vz, z⟩ ∈ G → ArgRel G (.bits wWide) other₁ other →
            va = op.eval vz other₁.val →
            (match st.defs.find? z with
             | some (.zextVar m w' u) =>
               if Nat.beq m n'' && Nat.beq w' wWide then
                 tryRmwHalf T.toIsa st vh n'' op u (truncArgBits n'' other) a
               else none
             | _ => none) = some (c, clob) →
            T.mach.FallsTo T.gpr.condReads host k c T.frame.scratch [] clob s
              (fun s' => T.mach.mem s' =
                storeMem (T.mach.mem s) (.bits n'') a₁.val (va.truncate n'')) post := by
          intro z vz other₁ other hmz hother hva_eq hz
          cases hdz : st.defs.find? z with
          | none => rw [hdz] at hz; cases hz
          | some dfz =>
            rw [hdz] at hz
            cases dfz with
            | zextVar mw w' u =>
              dsimp only at hz
              obtain ⟨hzw, hz⟩ := ite_opt_eq_some hz
              simp only [Bool.and_eq_true, Nat.beq_eq] at hzw
              obtain ⟨rfl, rfl⟩ := hzw
              obtain ⟨vu, hmu, rfl⟩ := (hA.defs z _ hdz).2.2.2 vz hmz
              exact tryRmwHalf_ok hA hI hM hmu
                (fun hta => tryArg_trunc_ok (Nat.le_of_lt hnw) hA hother hta) ha hok
                (by rw [hva_eq, rmwOp_eval_truncate (Nat.le_of_lt hnw)]) hz
            | _ => cases hz
        dsimp only [Arg.val]
        rcases orElse_eq_some hk with hk1 | hk2
        · exact tryZ_ok hmx hrhs hva hk1
        · obtain ⟨hcomm, hk2⟩ := ite_opt_eq_some hk2
          cases rhs with
          | imm _ => cases hk2
          | var z2 =>
            cases hrhs with | var hmz =>
            exact tryZ_ok hmz (.var hmx)
              (by dsimp only [Arg.val] at hva ⊢; rw [hva, RmwOp.eval_comm hcomm]) hk2
    | addImm64 _ _ | scaleOff _ _ _ | addrSum _ _ _ _ | imm64 _
    | andVarVar _ _ _ | andVarImm _ _ _ | binVarVar _ _ _ _ | binVarImm _ _ _ _
    | sextVar _ _ _ | zextVar _ _ _ | cmpZeroVar _ _ _ | testBitVar _ _ _ _
    | shlVarImm _ _ _ | shiftVarImm _ _ _ _ | negVar _ _ | mulVarVar _ _ _ | mulVarImm _ _ _
    | ofBoolVar _ _ | vecConst _ _ =>
      dsimp only at h
      obtain ⟨⟨op, x, rhs⟩, hrf, hk⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vx, rhs₁, hmx, hrhs, hvy⟩ := rmwFact_ok (hA.defs y _ hdef) hmy hrf
      rcases orElse_eq_some hk with hk1 | hk2
      · exact tryRmwHalf_ok hA hI hM hmx
          (fun hta => let ⟨pb, hk3, hpb, _, hphp⟩ := tryArg_ok hA hrhs hta; ⟨pb, hk3, hpb, hphp⟩)
          ha hok hvy hk1
      · obtain ⟨hcomm, hk2⟩ := ite_opt_eq_some hk2
        cases rhs with
        | imm _ => cases hk2
        | var z =>
          cases hrhs with | var hmz =>
          exact tryRmwHalf_ok hA hI hM hmz
            (fun hta => let ⟨pb, hk3, hpb, _, hphp⟩ := tryArg_ok hA (.var hmx) hta
              ⟨pb, hk3, hpb, hphp⟩)
            ha hok (by dsimp only [Arg.val] at hvy ⊢; rw [hvy, RmwOp.eval_comm hcomm]) hk2

private theorem mulLea1Scale32_ok {c : BitVec 32} {sc : AddrScale}
    (h : mulLea1Scale32? c = some sc) (vx : BitVec 32) :
    vx + (vx <<< sc.shift) = vx * c := by
  dsimp only [mulLea1Scale32?] at h
  by_cases hc3 : c = 3#32
  · subst hc3; cases h
    dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
  · rw [ite_eq_right (fun e => hc3 (beq_iff_eq.mp e))] at h
    by_cases hc5 : c = 5#32
    · subst hc5; cases h
      dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
    · rw [ite_eq_right (fun e => hc5 (beq_iff_eq.mp e))] at h
      obtain ⟨hc9, rfl⟩ := ite_some_none_eq_some h
      obtain rfl := beq_iff_eq.mp hc9
      dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega

private theorem mulLea2Scales_ok {w : Nat} {c64 : BitVec 64} {sc1 sc2 : AddrScale}
    (h : mulLea2Scales? w c64 = some (sc1, sc2)) (vx : BitVec w) :
    (vx + (vx <<< sc1.shift)) <<< sc2.shift = vx * c64.setWidth w := by
  dsimp only [mulLea2Scales?] at h
  by_cases hw32 : w = 32
  · subst hw32; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at h
    by_cases hc6 : c64.setWidth 32 = 6#32
    · rw [ite_eq_left (beq_iff_eq.mpr hc6)] at h; cases h; rw [hc6]
      dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
    · rw [ite_eq_right (fun e => hc6 (beq_iff_eq.mp e))] at h
      by_cases hc10 : c64.setWidth 32 = 10#32
      · rw [ite_eq_left (beq_iff_eq.mpr hc10)] at h; cases h; rw [hc10]
        dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
      · rw [ite_eq_right (fun e => hc10 (beq_iff_eq.mp e))] at h
        obtain ⟨hc12, he⟩ := ite_some_none_eq_some h
        rcases Prod.mk.inj he with ⟨rfl, rfl⟩; rw [beq_iff_eq.mp hc12]
        dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
  · rw [ite_eq_right (fun e => hw32 (Nat.beq_eq.mp e))] at h
    obtain ⟨hw64, h⟩ := ite_opt_eq_some h
    obtain rfl := Nat.beq_eq.mp hw64
    simp only [BitVec.setWidth_eq] at *
    by_cases hc6 : c64 = 6#64
    · subst hc6; cases h
      dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
    · rw [ite_eq_right (fun e => hc6 (beq_iff_eq.mp e))] at h
      by_cases hc10 : c64 = 10#64
      · subst hc10; cases h
        dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega
      · rw [ite_eq_right (fun e => hc10 (beq_iff_eq.mp e))] at h
        obtain ⟨hc12, he⟩ := ite_some_none_eq_some h
        rcases Prod.mk.inj he with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp hc12
        dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega

private theorem setWidth_signExtend_64_self {w : Nat} (hw : w = 32 ∨ w = 64) (v : BitVec w) :
    (v.signExtend 64).setWidth w = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : (i : Nat) < 64 := by rcases hw with rfl | rfl <;> omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi64,
    decide_true, Bool.true_and, ite_true]

private theorem asAddImmDisp_ok {G : VCtx} {defs : Trie DefFact} {w yVar bVar : Nat}
    {disp : Int64} {vy : BitVec w}
    (hdefs : ∀ z d, defs.find? z = some d → DefOk G z d)
    (hmy : ⟨.bits w, vy, yVar⟩ ∈ G)
    (h : asAddImmDisp? defs w yVar = some (bVar, disp)) :
    ∃ vb : BitVec w, ⟨.bits w, vb, bVar⟩ ∈ G ∧ vy = vb + disp.toBitVec.setWidth w := by
  dsimp only [asAddImmDisp?] at h
  by_cases hw64 : w = 64
  · subst hw64; rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at h
    cases hd : defs.find? yVar with
    | none => rw [hd] at h; cases h
    | some df =>
      rw [hd] at h
      cases df with
      | addImm64 b d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨vb, hmb, hvy⟩ := (hdefs yVar _ hd).2.1 vy hmy
        exact ⟨vb, hmb, by simp [hvy, Int64.toBitVec_ofBitVec]⟩
      | _ => cases h
  · rw [ite_eq_right (fun e => hw64 (Nat.beq_eq.mp e))] at h
    obtain ⟨hw32, h1⟩ := ite_opt_eq_some h
    obtain rfl := Nat.beq_eq.mp hw32
    cases hd : defs.find? yVar with
    | none => rw [hd] at h1; cases h1
    | some df =>
      rw [hd] at h1
      cases df with
      | binVarImm w' op b c =>
        by_cases hw32' : w' = 32
        · subst hw32'
          cases op with
          | add =>
            cases h1
            obtain ⟨vb, hmb, hvy⟩ := (hdefs yVar _ hd).2 vy hmy
            dsimp only [RmwOp.eval] at hvy
            exact ⟨vb, hmb,
              by rw [hvy, Int64.toBitVec_ofBitVec, setWidth_signExtend_64_self (.inl rfl)]⟩
          | sub =>
            cases h1
            obtain ⟨vb, hmb, hvy⟩ := (hdefs yVar _ hd).2 vy hmy
            dsimp only [RmwOp.eval] at hvy
            exact ⟨vb, hmb, by
              rw [hvy, Int64.toBitVec_ofBitVec, setWidth_signExtend_64_self (.inl rfl),
                BitVec.sub_eq_add_neg]⟩
          | and | or | xor => cases h1
        · iterate 33 (cases w' with
            | zero => (first | cases h1 | exact (hw32' rfl).elim)
            | succ w' => ?_)
          cases op <;> cases h1
      | _ => cases h1

private theorem frame_trans_or {s s1 s2 : T.mach.MData} {gClob : List T.Reg}
    {vClob : List T.VReg} {cl1 cl2 : FlagMask}
    (h1 : T.mach.Frame T.gpr.condReads s s1 gClob vClob cl1)
    (h2 : T.mach.Frame T.gpr.condReads s1 s2 gClob vClob cl2) :
    T.mach.Frame T.gpr.condReads s s2 gClob vClob (cl1 ||| cl2) := by
  refine ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr),
    fun v hv => (h2.2.1 v hv).trans (h1.2.1 v hv), fun cc hdisj => ?_⟩
  simp only [FlagMask.disjoint, beq_iff_eq] at hdisj
  have hd1 : FlagMask.disjoint (T.gpr.condReads cc) cl1 = true := by
    simp only [FlagMask.disjoint, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun z => z.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hi ⊢
    exact hi.imp id And.left
  have hd2 : FlagMask.disjoint (T.gpr.condReads cc) cl2 = true := by
    simp only [FlagMask.disjoint, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun z => z.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hi ⊢
    exact hi.imp id And.right
  exact (h2.2.2 cc hd2).trans (h1.2.2 cc hd1)

private theorem leaStep_finish {w k : Nat} {base? : Option T.Reg} {idx rd : T.Reg}
    {sc : AddrScale} {disp : Int64} {c : List T.Directive} {clob : FlagMask}
    {vb vi rv : BitVec w} {s : T.mach.MData}
    (hl : T.gpr.leaArith w base? idx sc disp rd = some (c, clob))
    (hbNS : ∀ r, base? = some r → r ∉ T.frame.scratch)
    (hiNS : idx ∉ T.frame.scratch) (hrdNS : rd ∉ T.frame.scratch)
    (hbH : ∀ r, base? = some r → GprHolds (T.mach.getGpr s r) (.bits w) vb)
    (hiH : GprHolds (T.mach.getGpr s idx) (.bits w) vi)
    (hrv : (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) +
      disp.toBitVec.setWidth w = rv)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (kont : ∀ s', GprHolds (T.mach.getGpr s' rd) (.bits w) rv →
      ((Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true →
        ∀ (ht : w = 32), T.mach.getGpr s' rd = (ht ▸ rv).setWidth 64) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
  · have hzb := hz; simp only [Bool.and_eq_true, Nat.beq_eq] at hzb
    obtain ⟨rfl, hzu⟩ := hzb
    refine T.gprSpec.leaArith_zero32 hzu hl hbNS hiNS hrdNS hbH hiH hinf
      fun s' ⟨hget, hm⟩ hfr => ?_
    rw [hrv] at hget
    have hgh : GprHolds (T.mach.getGpr s' rd) (.bits 32) rv :=
      (AbiGprHolds.toGprHolds ⟨by decide, hget⟩)
    exact kont s' hgh (fun _ ht => by cases ht; exact hget) hm hfr
  · refine T.gprSpec.leaArith_spec hl hbNS hiNS hrdNS hbH hiH hinf
      fun s' ⟨hgh, hm⟩ hfr => ?_
    rw [hrv] at hgh
    exact kont s' hgh (fun hz' => absurd hz' hz) hm hfr

private theorem emitLea2Mul_ok {w k : Nat} {rx : T.Reg} {sc1 sc2 : AddrScale}
    {rb? : Option T.Reg} {disp : Int64} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    {vx vb rv : BitVec w} {s : T.mach.MData} {P : Tup Val [Ty.bits w] → Prop}
    (hw : w = 32 ∨ w = 64)
    (hrxNS : rx ∉ T.frame.scratch) (hrxH : GprHolds (T.mach.getGpr s rx) (.bits w) vx)
    (hrbNS : ∀ r, rb? = some r → r ∉ T.frame.scratch)
    (hrbH : ∀ r, rb? = some r → GprHolds (T.mach.getGpr s r) (.bits w) vb)
    (hrdNS : rd ∉ T.frame.scratch)
    (hrv : (if rb?.isSome then vb else 0#w) + ((vx + (vx <<< sc1.shift)) <<< sc2.shift) +
      disp.toBitVec.setWidth w = rv)
    (hP : P (rv, ()))
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (hem : emitLea2Mul T.toIsa w rx sc1 sc2 rb? disp rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') (PDst.gpr rd, ()) rvs) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (ht : w = 32) s' (rvw : BitVec w), P (rvw, ()) →
      T.mach.getGpr s' rd = (ht ▸ rvw : BitVec 32).setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  dsimp only [emitLea2Mul] at hem
  obtain ⟨hokF, hem⟩ := ite_none_eq_some hem
  obtain ⟨⟨c1, cl1⟩, hl1, hem⟩ := Option.bind_eq_some_iff.mp hem
  dsimp only at hem
  obtain ⟨-, hem⟩ := ite_none_eq_some hem
  obtain ⟨⟨c2, cl2⟩, hl2, hem⟩ := Option.bind_eq_some_iff.mp hem
  dsimp only at hem
  obtain ⟨-, hem⟩ := ite_none_eq_some hem
  simp only [Option.some.injEq, Prod.mk.injEq] at hem
  rcases hem with ⟨rfl, rfl, rfl⟩
  obtain ⟨hc1, hc2⟩ := List.IsInfixAt.append hinf
  have hz0 : (0 : Int64).toBitVec.setWidth w = 0#w := by
    rcases hw with rfl | rfl <;> decide
  refine T.gprSpec.leaArith_spec (vb := vx) hl1
    (fun _ hr => by cases hr; exact hrxNS) hrxNS hrdNS
    (fun _ hr => by cases hr; exact hrxH) hrxH hc1
    fun s1 ⟨htH, hm1⟩ hfr1 => ?_
  simp only [Option.isSome_some, ↓reduceIte, hz0, BitVec.add_zero] at htH
  let vt : BitVec w := vx + (vx <<< sc1.shift)
  have hdone : ∀ s2, GprHolds (T.mach.getGpr s2 rd) (.bits w) rv →
      ((Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true →
        ∀ (ht : w = 32), T.mach.getGpr s2 rd = (ht ▸ rv).setWidth 64) →
      T.mach.mem s2 = T.mach.mem s1 →
      T.mach.Frame T.gpr.condReads s1 s2 (rd :: T.frame.scratch) [] cl2 →
      T.mach.Run host (k + c1.length + c2.length) s2 post := by
    intro s2 hrdH hz32 hm2 hfr2
    have hfr := frame_trans_or hfr1 hfr2
    have hm := hm2.trans hm1
    have hlen : k + (c1 ++ c2).length = k + c1.length + c2.length := by
      rw [List.length_append, Nat.add_assoc]
    rw [← hlen]
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
    · have hw32 : w = 32 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hz).1
      exact fin32 hz hw32 s2 rv hP (hz32 hz hw32) hm hfr
    · have hzf : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = false :=
        Bool.eq_false_iff.mpr hz
      exact fin hzf s2 ⟨(rv, ()), hP, .cons hrdH .nil⟩ hm hfr
  cases rb? with
  | some rb =>
    have hne : rd ≠ rb := by simpa [bne_iff_ne] using hokF
    have hrbNotClob : rb ∉ rd :: T.frame.scratch := by
      simp only [List.mem_cons]
      rintro (rfl | hs)
      · exact hne rfl
      · exact hrbNS rb rfl hs
    have hrbH1 : GprHolds (T.mach.getGpr s1 rb) (.bits w) vb := by
      rw [hfr1.1 rb hrbNotClob]; exact hrbH rb rfl
    exact leaStep_finish hl2
      (fun _ hr => by cases hr; exact hrbNS rb rfl) hrdNS hrdNS
      (fun _ hr => by cases hr; exact hrbH1) htH hrv hc2 hdone
  | none =>
    by_cases hs2 : sc2 == AddrScale.s2
    · have hsc2 : sc2 = .s2 := beq_iff_eq.mp hs2
      subst hsc2
      simp only [beq_self_eq_true, ↓reduceIte] at hl2
      have h2 : vt + (vt <<< AddrScale.s1.shift) = vt <<< AddrScale.s2.shift := by
        rcases hw with rfl | rfl <;>
          (dsimp only [AddrScale.shift]; simp only [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega)
      have hrv' : (if (some rd).isSome then vt else 0#w) + (vt <<< AddrScale.s1.shift) +
          disp.toBitVec.setWidth w = rv := by
        simp only [Option.isSome_some, ↓reduceIte, h2]
        simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] using hrv
      exact leaStep_finish hl2
        (fun _ hr => by cases hr; exact hrdNS) hrdNS hrdNS
        (fun _ hr => by cases hr; exact htH) htH hrv' hc2 hdone
    · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hl2
      exact leaStep_finish (vb := 0#w) hl2
        (fun _ hr => by cases hr) hrdNS hrdNS
        (fun _ hr => by cases hr) htH hrv hc2 hdone

private theorem tryMulLea_ok {G : VCtx} {nv w k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig : List Ty}
    {code : OpCode sig [Ty.bits w]} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {rd : T.Reg} {P : Tup Val [Ty.bits w] → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hw : w = 32 ∨ w = 64)
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hrdNS : rd ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryMulLea T.toIsa st w code args rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') (PDst.gpr rd, ()) rvs) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (ht : w = 32) s' (rvw : BitVec w), P (rvw, ()) →
      T.mach.getGpr s' rd = (ht ▸ rvw : BitVec 32).setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have runVV : ∀ (mVar yVar : Nat) (vm vy : BitVec w),
      ⟨.bits w, vm, mVar⟩ ∈ G → ⟨.bits w, vy, yVar⟩ ∈ G →
      P (vm + vy, ()) →
      (match st.defs.find? mVar with
       | some (.mulVarImm w' x c64) =>
         if !Nat.beq w' w then none
         else if (findGprFor T.toIsa true st.regs (.var mVar)).isSome then none
         else
           (mulLea2Scales? w c64).bind fun (sc1, sc2) =>
             (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
               ((findGprFor T.toIsa true st.regs (.var yVar)).bind fun ry =>
                 emitLea2Mul T.toIsa w rx sc1 sc2 (some ry) 0 rd) <|>
               ((asAddImmDisp? st.defs w yVar).bind fun (bVar, disp) =>
                 (findGprFor T.toIsa true st.regs (.var bVar)).bind fun rb =>
                   emitLea2Mul T.toIsa w rx sc1 sc2 (some rb) disp rd)
       | _ => none) = some (c, clob, z32) →
      T.mach.Run host k s post := by
    intro mVar yVar vm vy hmmG hmyG hP hgo
    cases hdef : st.defs.find? mVar with
    | none => rw [hdef] at hgo; cases hgo
    | some df =>
      rw [hdef] at hgo
      cases df with
      | mulVarImm w' x c64 =>
        dsimp only at hgo
        obtain ⟨hnweq, hgo⟩ := ite_none_eq_some hgo
        have hweq : w' = w := by simpa [Nat.beq_eq] using hnweq
        subst hweq
        obtain ⟨_, hgo⟩ := ite_none_eq_some hgo
        obtain ⟨⟨sc1, sc2⟩, hsc, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨rx, hrx, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨-, hfun⟩ := hA.defs mVar _ hdef
        obtain ⟨vx, hmx, hvmEq⟩ := hfun vm hmmG
        obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
        have hrxH := hgx _ _ hmx
        have hmul := mulLea2Scales_ok hsc vx
        have hz0 : (0 : Int64).toBitVec.setWidth w' = 0#w' := by
          rcases hw with rfl | rfl <;> decide
        rcases orElse_eq_some hgo with h1 | h2
        · obtain ⟨ry, hry, hem⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨hryNS, hgy⟩ := findGprFor_ok hA hry
          have hryH := hgy _ _ hmyG
          refine emitLea2Mul_ok hw hrxNS hrxH
            (fun _ hr => by cases hr; exact hryNS)
            (fun _ hr => by cases hr; exact hryH)
            hrdNS ?_ hP hinf hem fin fin32
          simp only [Option.isSome_some, ↓reduceIte, hmul, hz0, BitVec.add_zero, hvmEq]
          exact BitVec.add_comm vy _
        · obtain ⟨⟨bVar, disp⟩, had, h2⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨rb, hrb, hem⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨vb, hmb, hvyEq⟩ := asAddImmDisp_ok hA.defs hmyG had
          obtain ⟨hrbNS, hgb⟩ := findGprFor_ok hA hrb
          have hrbH := hgb _ _ hmb
          refine emitLea2Mul_ok hw hrxNS hrxH
            (fun _ hr => by cases hr; exact hrbNS)
            (fun _ hr => by cases hr; exact hrbH)
            hrdNS ?_ hP hinf hem fin fin32
          simp only [Option.isSome_some, ↓reduceIte, hmul, hvmEq, hvyEq]
          ac_rfl
      | _ => cases hgo
  have runVI : ∀ (mVar : Nat) (vm vc : BitVec w) (disp : Int64),
      ⟨.bits w, vm, mVar⟩ ∈ G → disp = Int64.ofBitVec (vc.signExtend 64) →
      P (vm + vc, ()) →
      (match st.defs.find? mVar with
       | some (.mulVarImm w' x c64) =>
         if !Nat.beq w' w then none
         else if (findGprFor T.toIsa true st.regs (.var mVar)).isSome then none
         else
           (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
             (if Nat.beq w 32 then
               (mulLea1Scale32? (c64.setWidth 32)).bind fun sc =>
                 (T.toIsa.gpr.leaArith 32 (some rx) rx sc disp rd).bind fun (c, cl) =>
                   if Nat.beq c.length 1 then some (c, cl, T.toIsa.gpr.zeroUpper32LeaArith)
                   else none
              else none) <|>
             ((mulLea2Scales? w c64).bind fun (sc1, sc2) =>
               emitLea2Mul T.toIsa w rx sc1 sc2 none disp rd)
       | _ => none) = some (c, clob, z32) →
      T.mach.Run host k s post := by
    intro mVar vm vc disp hmmG hdisp hP hgo
    have hdispW : disp.toBitVec.setWidth w = vc := by
      rw [hdisp, Int64.toBitVec_ofBitVec, setWidth_signExtend_64_self hw]
    cases hdef : st.defs.find? mVar with
    | none => rw [hdef] at hgo; cases hgo
    | some df =>
      rw [hdef] at hgo
      cases df with
      | mulVarImm w' x c64 =>
        dsimp only at hgo
        obtain ⟨hnweq, hgo⟩ := ite_none_eq_some hgo
        have hweq : w' = w := by simpa [Nat.beq_eq] using hnweq
        subst hweq
        obtain ⟨_, hgo⟩ := ite_none_eq_some hgo
        obtain ⟨rx, hrx, hgo⟩ := Option.bind_eq_some_iff.mp hgo
        obtain ⟨-, hfun⟩ := hA.defs mVar _ hdef
        obtain ⟨vx, hmx, hvmEq⟩ := hfun vm hmmG
        obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
        have hrxH := hgx _ _ hmx
        rcases orElse_eq_some hgo with h1 | h2
        · obtain ⟨hw32b, h1⟩ := ite_opt_eq_some h1
          have hw32 : w' = 32 := Nat.beq_eq.mp hw32b
          subst hw32
          obtain ⟨sc, hsc, h1⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨⟨c0, cl0⟩, hl, h1⟩ := Option.bind_eq_some_iff.mp h1
          dsimp only at h1
          obtain ⟨_, h1⟩ := ite_some_none_eq_some h1
          simp only [Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          have hmul := mulLea1Scale32_ok hsc vx
          have hrv1 : (if (some rx).isSome then vx else 0#32) + (vx <<< sc.shift) +
              disp.toBitVec.setWidth 32 = vm + vc := by
            simp only [Option.isSome_some, ↓reduceIte, hmul, hvmEq, hdispW]
          refine leaStep_finish hl
            (fun _ hr => by cases hr; exact hrxNS) hrxNS hrdNS
            (fun _ hr => by cases hr; exact hrxH) hrxH hrv1 hinf
            fun s' hrdH hz32 hm hfr => ?_
          by_cases hz : T.toIsa.gpr.zeroUpper32LeaArith = true
          · exact fin32 hz rfl s' (vm + vc) hP (hz32 (by simp [hz]) rfl) hm hfr
          · have hzf : T.toIsa.gpr.zeroUpper32LeaArith = false := Bool.eq_false_iff.mpr hz
            exact fin hzf s' ⟨(vm + vc, ()), hP, .cons hrdH .nil⟩ hm hfr
        · obtain ⟨⟨sc1, sc2⟩, hsc, hem⟩ := Option.bind_eq_some_iff.mp h2
          have hmul := mulLea2Scales_ok hsc vx
          refine emitLea2Mul_ok (vb := 0#w') hw hrxNS hrxH
            (fun _ hr => by cases hr) (fun _ hr => by cases hr)
            hrdNS ?_ hP hinf hem fin fin32
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add,
            hmul, hvmEq, hdispW]
      | _ => cases hgo
  dsimp only [tryMulLea] at h
  cases code with
  | add _ =>
    rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    dsimp only [vals, Arg.val] at hwp; rw [OpCode.wp_add] at hwp; dsimp only [lift2] at hwp
    cases ha with
    | var hmaG =>
      cases hb with
      | var hmbG =>
        rcases orElse_eq_some h with h1 | h2
        · exact runVV _ _ _ _ hmaG hmbG hwp h1
        · exact runVV _ _ _ _ hmbG hmaG (by rw [BitVec.add_comm]; exact hwp) h2
      | imm cb =>
        exact runVI _ _ cb _ hmaG rfl hwp h
    | imm ca =>
      cases hb with
      | var hmbG =>
        exact runVI _ _ ca _ hmbG rfl (by rw [BitVec.add_comm]; exact hwp) h
      | imm _ => cases h
  | sub _ =>
    rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    dsimp only [vals, Arg.val] at hwp; rw [OpCode.wp_sub] at hwp; dsimp only [lift2] at hwp
    cases ha with
    | var hmaG =>
      cases hb with
      | imm cb =>
        exact runVI _ _ (-cb) _ hmaG rfl (by rw [← BitVec.sub_eq_add_neg]; exact hwp) h
      | var _ => cases h
    | imm _ => cases h
  | _ => cases h

public theorem tryMulAdd_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryMulAdd T.toIsa st code args dsts = some (c, clob, z32))
    (fin : z32 = false → ∀ s', (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  dsimp only [tryMulAdd] at h
  cases code with
  | add t =>
    cases t with
    | bits w =>
      rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with | vec _ => dsimp only at h; cases h | gpr rd =>
      dsimp only at h; obtain ⟨hnw, h⟩ := ite_none_eq_some h
      have hw : w = 32 ∨ w = 64 := by
        cases hb32 : Nat.beq w 32
        · refine .inr ?_; simp [hb32, Nat.beq_eq] at hnw; exact hnw
        · exact .inl (Nat.beq_eq.mp hb32)
      have hrdNS : rd ∉ T.frame.scratch :=
        hdg rd (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simp)
      rcases orElse_eq_some h with hreg | hlea
      · cases hma : T.gpr.mulAdd? with
        | none => rw [hma] at hreg; cases hreg
        | some mulAddFn =>
          rw [hma] at hreg
          rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
          cases aa with | imm _ => dsimp only at hreg; cases hreg | var a =>
          cases ba with | imm _ => dsimp only at hreg; cases hreg | var b =>
          rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
          cases ha with | var hmaG => cases hb with | var hmbG =>
          rename_i va vb
          dsimp only [vals, Arg.val] at hwp; rw [OpCode.wp_add] at hwp; dsimp only [lift2] at hwp
          have runAdd : ∀ (mVar accVar : Nat) (vm va' : BitVec w),
              ⟨.bits w, vm, mVar⟩ ∈ G → ⟨.bits w, va', accVar⟩ ∈ G →
              P (va' + vm, ()) →
              (match st.defs.find? mVar with
               | some (.mulVarVar w' x y) =>
                 if Nat.beq w' w then
                   (findGprFor T.toIsa true st.regs (.var x)).bind fun rx =>
                     (findGprFor T.toIsa true st.regs (.var y)).bind fun ry =>
                       (findGprFor T.toIsa true st.regs (.var accVar)).bind fun ra =>
                         (mulAddFn w false rx ry ra rd).map fun (c, cl) =>
                           (c, cl, Nat.beq w 32 && T.toIsa.gpr.zeroUpper32MulAdd)
                 else none
               | _ => none) = some (c, clob, z32) →
              T.mach.Run host k s post := by
            intro mVar accVar vm va' hmmG hmaG' hP hgo
            cases hdef : st.defs.find? mVar with
            | none => rw [hdef] at hgo; cases hgo
            | some df =>
              rw [hdef] at hgo
              cases df with
              | mulVarVar w' x y =>
                dsimp only at hgo
                obtain ⟨hweq, hgo⟩ := ite_opt_eq_some hgo
                obtain rfl : w' = w := Nat.beq_eq.mp hweq
                obtain ⟨rx, hrx, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨ry, hry, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨ra, hra, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hgo
                simp only [Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl⟩
                obtain ⟨-, hfun⟩ := hA.defs mVar _ hdef
                obtain ⟨vx, vy, hmx, hmy, hvmEq⟩ := hfun vm hmmG
                obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
                obtain ⟨hryNS, hgy⟩ := findGprFor_ok hA hry
                obtain ⟨hraNS, hga⟩ := findGprFor_ok hA hra
                have hrxH := hgx _ _ hmx
                have hryH := hgy _ _ hmy
                have hraH := hga _ _ hmaG'
                rw [hvmEq] at hP
                refine T.gprSpecExt.mulAdd_spec hma hfn hrxNS hryNS hraNS hrdNS
                  hrxH hryH hraH hinf fun s' ⟨hrdH, hz32, hm⟩ hfr => ?_
                by_cases hz : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = true
                · have hzb := hz; simp only [Bool.and_eq_true] at hzb
                  obtain ⟨hw32, hzu⟩ := hzb
                  obtain rfl := Nat.beq_eq.mp hw32
                  exact fin32 hz rfl rfl s' _ hP (hz32 rfl hzu) hm hfr
                · have hzf : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = false :=
                    Bool.eq_false_iff.mpr hz
                  exact fin hzf s' ⟨(_, ()), hP, .cons hrdH .nil⟩ hm
                    (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simpa using hfr)
              | _ => cases hgo
          rcases orElse_eq_some hreg with h1 | h2
          · exact runAdd a b va vb hmaG hmbG (by rw [BitVec.add_comm]; exact hwp) h1
          · exact runAdd b a vb va hmbG hmaG hwp h2
      · refine tryMulLea_ok hw hA hargs hrdNS hwp hinf hlea
          (fun hz s' h1 hm hfr => fin hz s' h1 hm
            (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simpa using hfr))
          (fun hz ht s' rvw hP hget hm hfr => by
            subst ht; exact fin32 hz rfl rfl s' rvw hP hget hm hfr)
    | _ => dsimp only at h; cases h
  | sub t =>
    cases t with
    | bits w =>
      rcases dsts with ⟨d0, ⟨⟩⟩
      cases d0 with | vec _ => dsimp only at h; cases h | gpr rd =>
      dsimp only at h; obtain ⟨hnw, h⟩ := ite_none_eq_some h
      have hw : w = 32 ∨ w = 64 := by
        cases hb32 : Nat.beq w 32
        · refine .inr ?_; simp [hb32, Nat.beq_eq] at hnw; exact hnw
        · exact .inl (Nat.beq_eq.mp hb32)
      have hrdNS : rd ∉ T.frame.scratch :=
        hdg rd (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simp)
      rcases orElse_eq_some h with hreg | hlea
      · cases hma : T.gpr.mulAdd? with
        | none => rw [hma] at hreg; cases hreg
        | some mulAddFn =>
          rw [hma] at hreg
          rcases args with ⟨aa, ba, ⟨⟩⟩; rcases args₁ with ⟨aa₁, ba₁, ⟨⟩⟩
          cases aa with | imm _ => dsimp only at hreg; cases hreg | var a =>
          cases ba with | imm _ => dsimp only at hreg; cases hreg | var b =>
          rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
          cases ha with | var hmaG => cases hb with | var hmbG =>
          rename_i va vb
          dsimp only [vals, Arg.val] at hwp; rw [OpCode.wp_sub] at hwp; dsimp only [lift2] at hwp
          dsimp only at hreg
          cases hdef : st.defs.find? b with
          | none => rw [hdef] at hreg; cases hreg
          | some df =>
            rw [hdef] at hreg
            cases df with
            | mulVarVar w' x y =>
              dsimp only at hreg
              obtain ⟨hweq, hreg⟩ := ite_opt_eq_some hreg
              obtain rfl : w' = w := Nat.beq_eq.mp hweq
              obtain ⟨rx, hrx, hreg⟩ := Option.bind_eq_some_iff.mp hreg
              obtain ⟨ry, hry, hreg⟩ := Option.bind_eq_some_iff.mp hreg
              obtain ⟨ra, hra, hreg⟩ := Option.bind_eq_some_iff.mp hreg
              obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hreg
              simp only [Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              obtain ⟨-, hfun⟩ := hA.defs b _ hdef
              obtain ⟨vx, vy, hmx, hmy, hvmEq⟩ := hfun vb hmbG
              obtain ⟨hrxNS, hgx⟩ := findGprFor_ok hA hrx
              obtain ⟨hryNS, hgy⟩ := findGprFor_ok hA hry
              obtain ⟨hraNS, hga⟩ := findGprFor_ok hA hra
              have hrxH := hgx _ _ hmx
              have hryH := hgy _ _ hmy
              have hraH := hga _ _ hmaG
              rw [hvmEq] at hwp
              refine T.gprSpecExt.mulAdd_spec hma hfn hrxNS hryNS hraNS hrdNS
                hrxH hryH hraH hinf fun s' ⟨hrdH, hz32, hm⟩ hfr => ?_
              by_cases hz : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = true
              · have hzb := hz; simp only [Bool.and_eq_true] at hzb
                obtain ⟨hw32, hzu⟩ := hzb
                obtain rfl := Nat.beq_eq.mp hw32
                exact fin32 hz rfl rfl s' _ hwp (hz32 rfl hzu) hm hfr
              · have hzf : (Nat.beq w' 32 && T.toIsa.gpr.zeroUpper32MulAdd) = false :=
                  Bool.eq_false_iff.mpr hz
                exact fin hzf s' ⟨(_, ()), hwp, .cons hrdH .nil⟩ hm
                  (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simpa using hfr)
            | _ => cases hreg
      · refine tryMulLea_ok hw hA hargs hrdNS hwp hinf hlea
          (fun hz s' h1 hm hfr => fin hz s' h1 hm
            (by dsimp only [tupDstGprs, tupFlatMap, PDst.gprs]; simpa using hfr))
          (fun hz ht s' rvw hP hget hm hfr => by
            subst ht; exact fin32 hz rfl rfl s' rvw hP hget hm hfr)
    | _ => dsimp only at h; cases h
  | _ => cases h

end Lemmas

/-! ## Structural Label-Cleanliness Helpers (`*_some`, `*_clean`) -/

section Clean
variable {I : Isa}

public theorem tryArgPref_some {st : SymState I} {pref : List I.Cond} {preferReg : Bool}
    {α : Type} {t : Ty} {a : Arg VNat t} {k : PArg I.Reg I.VReg I.Cond t → Option α} {res : α}
    (h : tryArgPref I st pref preferReg t a k = some res) : ∃ pa, k pa = some res := by
  have fs : ∀ {β γ : Type} {l : List β} {g : β → Option α} {f : γ → PArg I.Reg I.VReg I.Cond t},
      (∀ b, g b = some res → ∃ x, k (f x) = some res) → l.findSome? g = some res →
      ∃ pa, k pa = some res := fun hg h => by
    obtain ⟨b, -, hb⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨x, hx⟩ := hg b hb; exact ⟨_, hx⟩
  have gpr : ∀ {sa}, tryGpr I st.regs sa (fun r => k (.gpr r)) = some res →
      ∃ pa, k pa = some res :=
    fs (f := PArg.gpr) fun ⟨_, rl⟩ hb => by
      cases rl <;> first | cases hb | (dsimp only at hb; exact ⟨_, (ite_opt_eq_some hb).2⟩)
  have vec : ∀ {sa}, tryVec I st.regs sa (fun v => k (.vec v)) = some res →
      ∃ pa, k pa = some res :=
    fs (f := PArg.vec) fun ⟨_, rl⟩ hb => by
      cases rl <;> first | cases hb | (dsimp only at hb; exact ⟨_, (ite_opt_eq_some hb).2⟩)
  cases t with
  | bool =>
    have flag : ∀ {sa}, tryFlag I st.regs pref sa (fun c => k (.flag c)) = some res →
        ∃ pa, k pa = some res := by
      intro sa h; rcases orElse_eq_some h with h | h
      · obtain ⟨c, -, hb⟩ := List.exists_of_findSome?_eq_some h
        exact ⟨_, (ite_opt_eq_some hb).2⟩
      · exact fs (f := PArg.flag) (fun ⟨_, rl⟩ hb => by
          cases rl <;> first | cases hb | (dsimp only at hb; exact ⟨_, (ite_opt_eq_some hb).2⟩)) h
    cases a with
    | var x => rcases orElse_eq_some h with h | h <;> first | exact flag h | exact gpr h
    | imm b =>
      rcases orElse_eq_some h with h | h
      · exact flag h
      rcases orElse_eq_some h with h | h <;> first | exact ⟨_, h⟩ | exact gpr h
  | bits w =>
    cases a with
    | var x => exact gpr h
    | imm b =>
      dsimp only [tryArgPref] at h
      by_cases hp : (Nat.ble w 64 && preferReg) = true
      · rw [ite_eq_left hp] at h
        rcases orElse_eq_some h with h | h <;> first | exact gpr h | exact ⟨_, h⟩
      · rw [ite_eq_right hp] at h
        rcases orElse_eq_some h with h | h
        · exact ⟨_, h⟩
        · exact gpr (ite_opt_eq_some h).2
  | pair ta tb =>
    cases a with
    | var x =>
      dsimp only [tryArgPref] at h
      rcases orElse_eq_some h with h | h
      · exact vec h
      · cases hdf : st.defs.find? x with
        | none => rw [hdf] at h; cases h
        | some df =>
          rw [hdf] at h
          cases df with
          | vecConst wc cc =>
            cases hvw : vecWidth? I (ta.pair tb) with
            | none => rw [hvw] at h; cases h
            | some wt => rw [hvw] at h; dsimp only at h; exact vec (ite_opt_eq_some h).2
          | _ => cases h
    | imm b =>
      dsimp only [tryArgPref] at h
      rcases orElse_eq_some h with h | h
      · exact ⟨_, h⟩
      · cases hvw : vecWidth? I (ta.pair tb) with
        | none => rw [hvw] at h; cases h
        | some wt => rw [hvw] at h; exact vec h
  | float f =>
    cases a with
    | var x => exact vec h
    | imm b =>
      dsimp only [tryArgPref] at h
      rcases orElse_eq_some h with h | h
      · exact ⟨_, h⟩
      · cases hvw : vecWidth? I (.float f) with
        | none => rw [hvw] at h; cases h
        | some wt => rw [hvw] at h; exact vec h

public theorem tryArg_some {st : SymState I} {pref : List I.Cond} {α : Type} {t : Ty}
    {a : Arg VNat t} {k : PArg I.Reg I.VReg I.Cond t → Option α} {res : α}
    (h : tryArg I st pref t a k = some res) : ∃ pa, k pa = some res :=
  tryArgPref_some h

public theorem pickPArgsCode_some {st : SymState I} {pref : List I.Cond} {sig₀ rs₀ : List Ty}
    {code : OpCode sig₀ rs₀} {α : Type} :
    ∀ {idx : Nat} {sig : List Ty} {args : Tup (Arg VNat) sig}
      {k : Tup (PArg I.Reg I.VReg I.Cond) sig → Option α} {res : α},
    pickPArgsCode I st pref code idx args k = some res → ∃ pas, k pas = some res
  | _, [], (), _, _, h => ⟨(), h⟩
  | _, _ :: _, (_, _), _, _, h => by
    obtain ⟨pa, h⟩ := tryArgPref_some h
    obtain ⟨pas, h⟩ := pickPArgsCode_some h
    exact ⟨_, h⟩

public theorem pickPArgs_some {st : SymState I} {pref : List I.Cond} {α : Type} :
    ∀ {sig : List Ty} {args : Tup (Arg VNat) sig}
      {k : Tup (PArg I.Reg I.VReg I.Cond) sig → Option α} {res : α},
    pickPArgs I st pref args k = some res → ∃ pas, k pas = some res
  | [], (), _, _, h => ⟨(), h⟩
  | _ :: _, (_, _), _, _, h => by
    obtain ⟨pa, h⟩ := tryArg_some h
    obtain ⟨pas, h⟩ := pickPArgs_some h
    exact ⟨_, h⟩

public theorem tryAddr_some {st : SymState I} {vh : VariantHint} {α : Type} {a : Arg VNat i64}
    {k : AddrArg I.Reg → Option α} {res : α} (h : tryAddr I st vh a k = some res) :
    ∃ aa, k aa = some res := by
  cases a with
  | imm c =>
    rcases orElse_eq_some h with h | h
    · exact ⟨_, h⟩
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, h⟩
  | var x =>
    dsimp only [tryAddr] at h
    rcases orElse_eq_some h with h | h
    · cases vh with
      | disp off =>
        cases hdf : st.defs.find? x with
        | none => rw [hdf] at h; cases h
        | some df =>
          rw [hdf] at h
          cases df with
          | addImm64 base d =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp (ite_opt_eq_some h).2
            exact ⟨_, h⟩
          | _ => cases h
      | _ => cases h
    rcases orElse_eq_some h with h | h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, h⟩
    rcases orElse_eq_some h with h | h
    · cases hdf : st.defs.find? x with
      | none => rw [hdf] at h; cases h
      | some df =>
        rw [hdf] at h
        cases df with
        | addImm64 base d =>
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, h⟩
        | addrSum base idx sh d =>
          rcases orElse_eq_some h with h1 | h1
          · obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1; exact ⟨_, h1⟩
          · obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
            exact ⟨_, h1⟩
        | imm64 c => exact ⟨_, h⟩
        | _ => cases h
    · cases had : addrDefOf I.gpr.addrCse st.defs x with
      | none => rw [had] at h; cases h
      | some df =>
        rw [had] at h
        cases df with
        | addrSum base idx sh d =>
          rcases orElse_eq_some h with h1 | h1
          · obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1; exact ⟨_, h1⟩
          · obtain ⟨_, -, r0⟩ := Option.bind_eq_some_iff.mp h1
            rcases orElse_eq_some r0 with r1 | h2
            · obtain ⟨_, -, r1⟩ := Option.bind_eq_some_iff.mp r1
              obtain ⟨_, -, r1⟩ := Option.bind_eq_some_iff.mp r1
              exact ⟨_, r1⟩
            · obtain ⟨_, h2⟩ := ite_none_eq_some h2
              obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h2
              obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h2
              obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h2
              exact ⟨_, h2⟩
        | _ => cases h

public theorem tryAddrZext_some {st : SymState I} {α : Type} {a : Arg VNat i64}
    {k : I.Reg → I.Reg → AddrScale → Int64 → Option α} {res : α}
    (h : tryAddrZext I st a k = some res) :
    ∃ rb ri sc disp, k rb ri sc disp = some res := by
  cases a with
  | imm _ => cases h
  | var x =>
    dsimp only [tryAddrZext] at h
    cases hdef : addrDefOf I.gpr.addrCse st.defs x with
    | none => rw [hdef] at h; cases h
    | some df =>
      rw [hdef] at h
      cases df with
      | addrSum base idx sh d =>
        dsimp only at h
        cases hz : zextAddrSumVar? st.defs base idx sh with
        | none => rw [hz] at h; cases h
        | some _ =>
          rw [hz] at h; dsimp only at h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact ⟨_, _, _, _, h⟩
      | _ => cases h

public theorem lowerLoadAddrScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {t : Ty} {d : I.Reg} {a : Arg VNat i64} {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : lowerLoadAddrScr I st vh t d a = some (c, cl, scrOut, saOut)) : NoLab I c := by
  dsimp only [lowerLoadAddrScr] at h
  rcases orElse_eq_some h with h1 | h
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk⟩ := tryAddr_some hta
    exact hcl.loadAddrScr fn _ _ _ _ _ _ _ _ _ hfn hk
  rcases orElse_eq_some h with h2 | h3
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, hk⟩ := tryAddrZext_some htz
    exact hcl.loadZextIdxAddrScr fn _ _ _ _ _ _ _ _ _ _ _ _ hfn hk
  · obtain ⟨⟨c', cl', scr'⟩, hfb, heq⟩ := Option.map_eq_some_iff.mp h3
    cases heq
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk⟩ := tryAddr_some hta
      exact hcl.loadScr fn _ t d aa _ _ _ hfn hk
    rcases orElse_eq_some hfb with h2 | hfb
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, hk⟩ := tryAddrZext_some htz
      exact hcl.loadZextIdxScr fn _ t d rb ri sc disp _ _ _ hfn hk
    · obtain ⟨⟨c'', cl''⟩, hta, heq'⟩ := Option.map_eq_some_iff.mp hfb
      cases heq'
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨_, hk⟩ := tryAddr_some hta; exact hcl.load _ _ _ _ _ hk
      · obtain ⟨_, _, _, _, hk⟩ := tryAddrZext_some htz; exact hcl.loadZextIdx _ _ _ _ _ _ _ _ hk

public theorem lowerLoadScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {t : Ty} {d : I.Reg} {a : Arg VNat i64} {c : List I.Directive} {cl : FlagMask}
    {scrOut : List (I.Reg × BitVec 64)}
    (h : lowerLoadScr I st vh t d a = some (c, cl, scrOut)) : NoLab I c := by
  obtain ⟨⟨_, _, _, sa⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
  cases he; exact lowerLoadAddrScr_clean hcl hl

public theorem lowerStoreAddrScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {t : Ty} {pa : PArg I.Reg I.VReg I.Cond t} {a : Arg VNat i64}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    {saOut : Option (ScrAddr I.Reg)}
    (h : lowerStoreAddrScr I st vh t pa a = some (c, cl, scrOut, saOut)) : NoLab I c := by
  dsimp only [lowerStoreAddrScr] at h
  rcases orElse_eq_some h with h1 | h
  · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨aa, hk⟩ := tryAddr_some hta
    exact hcl.storeAddrScr fn _ _ _ _ _ _ _ _ _ hfn hk
  rcases orElse_eq_some h with h2 | h3
  · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rb, ri, sc, disp, hk⟩ := tryAddrZext_some htz
    exact hcl.storeZextIdxAddrScr fn _ _ _ _ _ _ _ _ _ _ _ _ hfn hk
  · obtain ⟨⟨c', cl', scr'⟩, hfb, heq⟩ := Option.map_eq_some_iff.mp h3
    cases heq
    rcases orElse_eq_some hfb with h1 | hfb
    · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨aa, hk⟩ := tryAddr_some hta
      exact hcl.storeScr fn _ t pa aa _ _ _ hfn hk
    rcases orElse_eq_some hfb with h2 | hfb
    · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨rb, ri, sc, disp, hk⟩ := tryAddrZext_some htz
      exact hcl.storeZextIdxScr fn _ t pa rb ri sc disp _ _ _ hfn hk
    · obtain ⟨⟨c'', cl''⟩, hta, heq'⟩ := Option.map_eq_some_iff.mp hfb
      cases heq'
      rcases orElse_eq_some hta with hta | htz
      · obtain ⟨_, hk⟩ := tryAddr_some hta; exact hcl.store _ _ _ _ _ hk
      · obtain ⟨_, _, _, _, hk⟩ := tryAddrZext_some htz; exact hcl.storeZextIdx _ _ _ _ _ _ _ _ hk

public theorem lowerStoreScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {t : Ty} {pa : PArg I.Reg I.VReg I.Cond t} {a : Arg VNat i64}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : lowerStoreScr I st vh t pa a = some (c, cl, scrOut)) : NoLab I c := by
  obtain ⟨⟨_, _, _, sa⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
  cases he; exact lowerStoreAddrScr_clean hcl hl

public theorem lowerOpAddrScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg I.Reg I.VReg I.Cond) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) rs}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    {saOut : Option (ScrAddr I.Reg)}
    (h : lowerOpAddrScr I st vh code pas dsts = some (c, cl, scrOut, saOut)) : NoLab I c := by
  dsimp only [lowerOpAddrScr] at h
  by_cases hp : usePlainOp I code pas dsts = true
  · rw [ite_eq_left hp] at h
    obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
    cases he; exact hcl.op _ _ _ _ _ _ hop
  · rw [ite_eq_right hp] at h
    cases hfn : I.gpr.opAddrScr? with
    | some fn =>
      rw [hfn] at h; dsimp only at h
      exact hcl.opAddrScr fn _ _ code pas dsts vh c cl scrOut saOut hfn h
    | none =>
      rw [hfn] at h; dsimp only at h
      cases hfn' : I.gpr.opScr? with
      | some fn =>
        rw [hfn'] at h; dsimp only at h
        obtain ⟨⟨c, cl, scrOut⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
        cases he; exact hcl.opScr fn _ code pas dsts vh c cl scrOut hfn' hop
      | none =>
        rw [hfn'] at h; dsimp only at h
        obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp h
        cases he; exact hcl.op _ _ _ _ _ _ hop

public theorem lowerOpScr_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg I.Reg I.VReg I.Cond) sig} {dsts : Tup (PDst I.Reg I.VReg I.Cond) rs}
    {c : List I.Directive} {cl : FlagMask} {scrOut : List (I.Reg × BitVec 64)}
    (h : lowerOpScr I st vh code pas dsts = some (c, cl, scrOut)) : NoLab I c := by
  obtain ⟨⟨_, _, _, sa⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
  cases he; exact lowerOpAddrScr_clean hcl hl

public theorem tryLoadTrunc_clean (hcl : LabelClean I) {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {isZ z32 : Bool} {scrOut : List (I.Reg × BitVec 64)} {saOut : Option (ScrAddr I.Reg)}
    (h : tryLoadTrunc I st vh code args dsts = some (c, cl, isZ, z32, scrOut, saOut)) :
    NoLab I c := by
  cases code <;> try (cases h; done)
  rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
  cases a with
  | imm _ => cases h
  | var x =>
    cases d0 with
    | vec _ => cases h
    | gpr rd =>
      dsimp only [tryLoadTrunc] at h
      obtain ⟨_, h⟩ := ite_none_eq_some h
      cases hmd : st.memDefs.find? x with
      | none => rw [hmd] at h; cases h
      | some p =>
        rw [hmd] at h
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bool | float _ | pair _ _ => cases h
        | bits _ =>
          dsimp only at h
          obtain ⟨_, h⟩ := ite_opt_eq_some h
          obtain ⟨⟨c0, cl0, scr0, sa0⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact lowerLoadAddrScr_clean hcl hl

public theorem tryMulHi_clean (hcl : LabelClean I) {h : I.Hints} {st : SymState I} {nv : Nat}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {c : List I.Directive} {cl : FlagMask} {dhi : I.Reg}
    (hm : tryMulHi I h st nv code args = some (c, cl, dhi)) : NoLab I c := by
  dsimp only [tryMulHi] at hm
  cases hmh : I.gpr.mulHi? with
  | none => rw [hmh] at hm; cases hm
  | some fn =>
    rw [hmh] at hm
    cases code <;> try (cases hm; done)
    all_goals
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only at hm
      cases hd : h.dest.find? (nv + 1) with
      | none => rw [hd] at hm; cases hm
      | some loc =>
        rw [hd] at hm
        cases loc with
        | gpr _ =>
          dsimp only at hm
          obtain ⟨_, hm⟩ := ite_opt_eq_some hm
          obtain ⟨pa, hka⟩ := tryArg_some hm
          obtain ⟨pb, hkb⟩ := tryArg_some hka
          obtain ⟨⟨c0, cl0⟩, hml, he⟩ := Option.map_eq_some_iff.mp hkb
          simp only [Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl, he⟩; subst he
          exact hcl.mulHi fn _ _ pa pb _ c0 cl0 hmh hml
        | _ => cases hm

end Clean

end Rega
end LeanQbe.T
