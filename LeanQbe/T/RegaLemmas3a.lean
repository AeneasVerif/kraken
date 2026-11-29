module

public import LeanQbe.T.RegaW62Lemmas2

/-!
# `RegaLemmas` Part 3a: Loads/Stores, Fused Compares, and LEA Sub-Lemmas

`lowerLoad_ok`, `lowerStore_ok`, `bindDsts_ok`, `tryFuseCmp_ok`, `tryLoadSext_ok`,
`normCmpOp_ok`, `recordBoolDef_ok`, `tryLeaArith_ok`, and `tryReuseFlagCmp_ok`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

/-! ## `Agree`/`Inv` plumbing -/

theorem Agree.consReg {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {rl : RegLoc T.Reg T.VReg T.Cond}
    (hA : Agree T G nv st s σ) (h : RegLocOk T.mach G s sa rl) (hlt : symArgScopeOk nv sa = true)
    (hsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y := by
      intro y m c1 hsf he; cases he; exact absurd (hA.subZext_ok y m c1 hsf).1 (by omega)) :
    Agree T G nv { st with regs := (sa, rl) :: st.regs } s σ :=
  { hA with
    regs := fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ h) (hA.regs p)
    regs_lt := fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ hlt) (hA.regs_lt p)
    subZext_ok := fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      exact ⟨hy, hm, hnd, vx, hG, fun p hp he => (List.mem_cons.mp hp).elim
        (fun hpe => absurd ((congrArg Prod.fst hpe).symm.trans he) (hsz y m c1 hsf))
        (fun hp' => hR p hp' he), hSg, hSz⟩ }

theorem Agree.consRegZ {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {sa : SymArg} {r : T.Reg}
    (hA : Agree T G nv st s σ) (h : RegLocOk T.mach G s sa (.gprZ r))
    (hlt : symArgScopeOk nv sa = true)
    (hz : T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64)
    (hsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → sa ≠ .var y := by
      intro y m c1 hsf he; cases he; exact absurd (hA.subZext_ok y m c1 hsf).1 (by omega)) :
    Agree T G nv { st with regs := (sa, .gprZ r) :: st.regs, zeroExt32 := r :: st.zeroExt32 } s σ :=
  { hA with
    regs := fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ h) (hA.regs p)
    regs_lt := fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ hlt) (hA.regs_lt p)
    zeroExt32_ok := fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ hz) (hA.zeroExt32_ok q)
    subZext_ok := fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      exact ⟨hy, hm, hnd, vx, hG, fun p hp he => (List.mem_cons.mp hp).elim
        (fun hpe => absurd ((congrArg Prod.fst hpe).symm.trans he) (hsz y m c1 hsf))
        (fun hp' => hR p hp' he), hSg, hSz⟩ }

theorem isGprTy_ne_pair {I : Isa} {t : Ty} (h : isGprTy I t = true) : ∀ a b, t ≠ .pair a b := by
  rintro a b rfl; simp [isGprTy] at h

/-- One new binder `⟨t, v, nv⟩`, with the vector-width trie possibly gaining an entry at `nv`. -/
theorem Agree.push {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) (t : Ty) (v : Val t) (vw' : Trie SlotWidth)
    (hvw0 : ∀ x < nv, vw'.find? x = st.vecWidths.find? x)
    (hvw : ∀ w, vw'.find? nv = some w → t.size ≤ w.bits ∧ ∃ a b, t = .pair a b)
    (hvw1 : ∀ x, nv < x → vw'.find? x = none)
    (hty : vw'.find? nv = none → ∀ a b, t ≠ .pair a b) :
    Agree T (⟨t, v, nv⟩ :: G) (nv + 1) { st with vecWidths := vw' } s σ := by
  have top : ∀ {t' : Ty} {v' : Val t'} {x}, ⟨t', v', x⟩ ∈ (⟨t, v, nv⟩ :: G : VCtx) → nv ≤ x →
      x = nv ∧ (⟨t', v'⟩ : Sigma Val) = ⟨t, v⟩ := fun hm hx => by
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨rfl, rfl⟩
    · exact absurd (hA.ctx_lt _ hm) (Nat.not_lt.mpr hx)
  refine hA.extend (Nat.le_succ nv) (fun p hp => ?_) (fun p hp => ?_) (fun _ hp =>
    List.mem_cons_of_mem _ hp) (ctx_uniq_cons hA.ctx_lt hA.ctx_uniq)
    hvw0 (fun x w hx hle => ?_) (fun p hp hle hn => ?_)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (Nat.le_refl _)
    · exact Or.inl hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hA.ctx_lt p hp)
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨Nat.lt_succ_self _, fun t' v' hm => by
        obtain ⟨-, he⟩ := top hm (Nat.le_refl _); cases he; exact hvw w hx⟩
    · simp [hvw1 x hlt] at hx
  · obtain ⟨h1, he⟩ := top (x := p.2.2) hp hle
    rw [show p.1 = t from congrArg Sigma.fst he]; exact hty (h1 ▸ hn)

theorem Inv.store {zl : Bool} {m : Mem 64} {s s' : T.mach.MData} {σ : List (BitVec 64)} {t : Ty}
    {a : BitVec 64} {v : Val t} (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hk : T.mach.KeepsGpr s s' T.frame.scratch) (hok : storeOk m t a)
    (hm : T.mach.mem s' = storeMem (T.mach.mem s) t a v) :
    Inv T hints s₀ ra n Rf (storeMem m t a v) s' σ zl := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  exact ⟨h1, by rw [hk _ T.frameSpec.sp_disj.1]; exact h2,
    fun r hr hns => by
      rw [hk r (fun h => (T.frameSpec.scratch_disj r h).2.1 hr)]; exact h3 r hr hns,
    by rw [hm]; exact storeMem_frame h4 hok v, h5, h6,
    fun h => ⟨(h7 h).1, T.frameSpec.raReg_of_raRegs s s' ra
      (fun r hr => hk r (T.frameSpec.ra_disj r hr).2.1) (h7 h).2⟩⟩

/-! ## Loads and stores -/

theorem lowerLoad_ok {zl : Bool} (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv ip : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {t : Ty} {a₁ : Arg Val i64} {a : Arg VNat i64}
    {fz : Bool} (hrel : ArgRel G i64 a₁ a)
    (hl : lowerLoad T.toIsa hints nv ip st t a fz = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    {v : Val t} (hv : loadVal m t a₁.val = some v)
    (kont : ∀ s', Agree T (⟨t, v, nv⟩ :: G) (nv + 1) st' s' σ →
      MemDefsOk (⟨t, v, nv⟩ :: G) m (nv + 1) st'.memDefs → Inv T hints s₀ ra n Rf m s' σ zl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hspE := hspE
  have hload : ∀ (aa : AddrArg T.Reg), aa.eval (T.mach.getGpr s) = a₁.val →
      loadVal (T.mach.mem s) t (aa.eval (T.mach.getGpr s)) = some v :=
    fun aa hev => by rw [hev]; exact loadVal_frame hI.2.2.2.1 hv
  have hMgrow : MemDefsOk (⟨t, v, nv⟩ :: G) m (nv + 1) st.memDefs :=
    hM.grow (Nat.le_succ _)
      (fun p hp => (List.mem_cons.mp hp).elim (fun h => Or.inr (h ▸ Nat.le_refl _)) Or.inl)
      (fun _ h => List.mem_cons_of_mem _ h)
  unfold lowerLoad at hl
  split at hl
  · split at hl
    · rename_i hgt
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hpush := hA.push t v st.vecWidths (fun _ _ => rfl)
        (fun w h => absurd (hA.vw_lt _ _ h) (Nat.lt_irrefl _))
        (fun x hx => Option.eq_none_iff_forall_ne_some.mpr fun w h =>
          absurd (hA.vw_lt _ _ h) (Nat.not_lt.mpr (Nat.le_of_lt hx)))
        (fun _ => isGprTy_ne_pair hgt)
      simpa using kont s { hpush with } (hM.insert hA.ctx_lt hrel hv) hI
    · simp at hl
  split at hl
  · next d _ =>
    split at hl
    · simp at hl
    · next hcond =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcond
      obtain ⟨⟨c', clob, scrOut, saOut⟩, hta, heq⟩ := Option.map_eq_some_iff.mp hl
      cases heq
      have hpushK : ∀ {s'}, T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] clob →
          ScrOk T.mach T.frame.scratch scrOut s' →
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s' →
          Agree T (⟨t, v, nv⟩ :: G) (nv + 1)
            { st with
              regs := killRegs T.toIsa (d :: T.frame.scratch) [] clob st.regs
              zeroExt32 := killZeroExt (d :: T.frame.scratch) st.zeroExt32
              flags := killFlags T.toIsa clob st.flags
              scrConsts := scrOut
              scrAddr := killScrAddr [d] saOut } s' σ :=
        fun {s'} hfr hscr hsa => by
          have hk : Agree T G nv
              { st with
                regs := killRegs T.toIsa (d :: T.frame.scratch) [] clob st.regs
                zeroExt32 := killZeroExt (d :: T.frame.scratch) st.zeroExt32
                flags := killFlags T.toIsa clob st.flags
                scrConsts := scrOut
                scrAddr := killScrAddr [d] saOut } s' σ :=
            { hA.kill hfr with scrConsts_ok := hscr, scrAddr_ok := hsa }
          exact hk.push t v _ (fun _ _ => rfl)
            (fun w h => absurd (hk.vw_lt _ _ h) (Nat.lt_irrefl _))
            (fun x hx => Option.eq_none_iff_forall_ne_some.mpr fun w h =>
              absurd (hk.vw_lt _ _ h) (Nat.not_lt.mpr (Nat.le_of_lt hx)))
            (fun _ => isGprTy_ne_pair hcond.2)
      have hkeepI : ∀ {s'}, T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] clob →
          T.mach.mem s' = T.mach.mem s → Inv T hints s₀ ra n Rf m s' σ zl :=
        fun hfr hm => hI.keep hm (keep_of_frame (gs := [d]) hfr.1 (by simpa using hcond.1))
      have finZero32 : T.toIsa.gpr.zeroUpper32Load = true → (ht32 : t = .bits 32) →
          ∀ {s'}, T.mach.getGpr s' d = (ht32 ▸ v).setWidth 64 → T.mach.mem s' = T.mach.mem s →
          ScrOk T.mach T.frame.scratch scrOut s' →
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s' →
          T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] clob →
          T.mach.Run host (k + c.length) s' post := by
        intro hzu1 ht32 s' hg hm hscr hsa hfr
        subst ht32
        have hzk : T.mach.getGpr s' d = ((T.mach.getGpr s' d).setWidth 32).setWidth 64 := by
          rw [hg, setWidth_32_64_val]
        have hr1 := (hpushK hfr hscr hsa).consRegZ (sa := .var nv) (r := d)
          ⟨fun t' v' hm' => by
            cases mem_cons_top hA.ctx_lt hm'
            exact ⟨by decide, by rw [hg, BitVec.setWidth_setWidth_of_le _ (by decide),
              BitVec.setWidth_eq]⟩,
            fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨by decide, hg⟩⟩
          (by simp [symArgScopeOk]) hzk
          (fun w0 m c1 hsf he => by
            have := (hA.subZext_ok w0 m c1 hsf).1; cases he; exact absurd this (Nat.lt_irrefl _))
        exact kont s' (by simpa [hzu1, tyEq] using hr1) hMgrow (hkeepI hfr hm)
      have finZext : T.toIsa.gpr.zeroExtLoad = true →
          (T.toIsa.gpr.zeroUpper32Load && tyEq t (.bits 32)) = false →
          ∀ {s'}, AbiGprHolds (T.mach.getGpr s' d) t v → T.mach.mem s' = T.mach.mem s →
          ScrOk T.mach T.frame.scratch scrOut s' →
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s' →
          T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] clob →
          T.mach.Run host (k + c.length) s' post := by
        intro hze hzuf s' hg hm hscr hsa hfr
        have hr1 := (hpushK hfr hscr hsa).consReg (sa := .var nv) (rl := .gprZ d)
          ⟨fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hg.toGprHolds,
            fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hg⟩
          (by simp [symArgScopeOk])
          (fun w0 m c1 hsf he => by
            have := (hA.subZext_ok w0 m c1 hsf).1; cases he; exact absurd this (Nat.lt_irrefl _))
        exact kont s' (by simpa [hze, hzuf] using hr1) hMgrow (hkeepI hfr hm)
      have finPlain : T.toIsa.gpr.zeroExtLoad = false →
          (T.toIsa.gpr.zeroUpper32Load && tyEq t (.bits 32)) = false →
          ∀ {s'}, GprHolds (T.mach.getGpr s' d) t v → T.mach.mem s' = T.mach.mem s →
          ScrOk T.mach T.frame.scratch scrOut s' →
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [d] saOut) s' →
          T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] clob →
          T.mach.Run host (k + c.length) s' post := by
        intro hzef hzuf s' hg hm hscr hsa hfr
        have hr1 := (hpushK hfr hscr hsa).consReg (sa := .var nv) (rl := .gpr d)
          (fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact hg)
          (by simp [symArgScopeOk])
          (fun w0 m c1 hsf he => by
            have := (hA.subZext_ok w0 m c1 hsf).1; cases he; exact absurd this (Nat.lt_irrefl _))
        exact kont s' (by simpa [hzef, hzuf] using hr1) hMgrow (hkeepI hfr hm)
      refine lowerLoadAddrScr_ok hA hrel (not_scratch_of_isAllocGpr hsv hcond.1)
        (loadVal_frame hI.2.2.2.1 hv) hta hc fun s' ⟨hgr, hzu, hm, hscr, hsa⟩ hfr => ?_
      by_cases hzu0 : T.toIsa.gpr.zeroUpper32Load && tyEq t (.bits 32) = true
      · simp only [Bool.and_eq_true] at hzu0
        have ht32 : t = .bits 32 := by
          cases t <;> simp [tyEq] at hzu0; exact congrArg Ty.bits hzu0.2
        subst ht32
        exact finZero32 hzu0.1 rfl (hzu hzu0.1 rfl) hm hscr hsa hfr
      · have hzuf : (T.toIsa.gpr.zeroUpper32Load && tyEq t (.bits 32)) = false :=
          Bool.eq_false_iff.mpr hzu0
        by_cases hze : T.toIsa.gpr.zeroExtLoad = true
        · simp only [hze, ↓reduceIte] at hgr
          exact finZext hze hzuf hgr hm hscr hsa hfr
        · have hzef : T.toIsa.gpr.zeroExtLoad = false := Bool.eq_false_iff.mpr hze
          simp only [hzef, Bool.false_eq_true, ↓reduceIte] at hgr
          exact finPlain hzef hzuf hgr hm hscr hsa hfr
  · next vd _ =>
    obtain ⟨w, hw, hl⟩ := Option.bind_eq_some_iff.mp hl
    split at hl
    · simp at hl
    · next hcond =>
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcond
      obtain ⟨⟨c', clob⟩, hta, heq⟩ := Option.map_eq_some_iff.mp hl
      cases heq
      obtain ⟨aa, hk, hreg, hev⟩ := tryAddr_ok hA hrel hta
      refine T.vecSpec.vload_spec hk (not_vecScratch_of_isAllocVec hcond) hreg (hload aa hev) hc
        fun s' ⟨hg, hm⟩ hfr => kont s' ?_ hMgrow ?_
      · have hk := hA.kill hfr
        refine (hk.push t v _ (fun x hx => Trie.find?_insert_ne _ _ (Nat.ne_of_lt hx))
          (fun w' h => ?_) (fun x hx => ?_) (fun h =>
            by simp [Trie.find?_insert_self] at h)).consReg (sa := .var nv)
          (rl := .vec vd) (fun t' v' hm' => by cases mem_cons_top hA.ctx_lt hm'; exact ⟨hg.1, hg⟩)
          (by simp [symArgScopeOk])
          (fun w0 m c1 hsf he => by
            have := (hk.subZext_ok w0 m c1 hsf).1; cases he; exact absurd this (Nat.lt_irrefl _))
        · simp only [Trie.find?_insert_self,
            Option.some.injEq] at h; subst h; exact vecWidth?_spec hw
        · rw [Trie.find?_insert_ne _ _ (Nat.ne_of_gt hx)]
          exact Option.eq_none_iff_forall_ne_some.mpr fun w h =>
            absurd (hk.vw_lt _ _ h) (Nat.not_lt.mpr (Nat.le_of_lt hx))
      · exact hI.keep hm (keep_of_frame (gs := []) hfr.1 (by simp))
  · simp at hl

theorem lowerStore_ok {zl : Bool} (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    {G : VCtx} {nv : Nat} {vh : VariantHint}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {t : Ty} {v₁ : Arg Val t} {v : Arg VNat t}
    {a₁ : Arg Val i64} {a : Arg VNat i64} (hv : ArgRel G t v₁ v) (ha : ArgRel G i64 a₁ a)
    (hl : lowerStore T.toIsa st vh t v a = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl) (hok : storeOk m t a₁.val)
    (kont : ∀ s', Agree T G nv st' s' σ →
      MemDefsOk G (storeMem m t a₁.val v₁.val) nv st'.memDefs →
      Inv T hints s₀ ra n Rf (storeMem m t a₁.val v₁.val) s' σ zl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hspE := hspE
  have hsok : ∀ (aa : AddrArg T.Reg), aa.eval (T.mach.getGpr s) = a₁.val →
      storeOk (T.mach.mem s) t (aa.eval (T.mach.getGpr s)) :=
    fun aa hev => by rw [hev]; exact storeOk_frame hI.2.2.2.1 hok
  cases t with
  | pair x y =>
    simp only [lowerStore] at hl
    obtain ⟨⟨c', clob⟩, hta, heq⟩ := Option.map_eq_some_iff.mp hl
    cases heq
    obtain ⟨pa, hk, -, hpv, hp⟩ := tryArg_ok hA hv hta
    cases pa with
    | vec vs =>
      obtain ⟨aa, hk', hreg, hev⟩ := tryAddr_ok hA ha hk
      refine T.vecSpec.vstore_spec hk' hreg (hpv vs rfl) hp (hsok aa hev) hc
        fun s' hm hfr => kont s' { hA.kill hfr with } (MemDefsOk.empty _ _ _) ?_
      rw [hev] at hm
      exact hI.store hfr.1 hok hm
    | gpr _ | imm _ => simp at hk
  | bool | bits _ | float _ =>
    simp only [lowerStore] at hl
    split at hl
    · simp at hl
    · obtain ⟨⟨c', clob, scrOut, saOut⟩, hta, heq⟩ := Option.map_eq_some_iff.mp hl
      cases heq
      rcases orElse_eq_some hta with hta | hrmw
      · obtain ⟨pa, hk, hpg, -, hp⟩ := tryArgPref_ok hA hv hta
        refine lowerStoreAddrScr_ok hA ha hpg hp (storeOk_frame hI.2.2.2.1 hok) hk hc
          fun s' ⟨hm, hscr, hsa⟩ hfr =>
            kont s' { hA.kill hfr with scrConsts_ok := hscr, scrAddr_ok := hsa }
              (MemDefsOk.empty _ _ _) (hI.store hfr.1 hok hm)
      · cases hrmw2 : tryRmwStore T.toIsa st vh _ v a with
        | none => simp [hrmw2] at hrmw
        | some p =>
          rw [hrmw2] at hrmw
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrmw
          rcases hrmw with ⟨rfl, rfl, rfl, rfl⟩
          refine tryRmwStore_ok hA hI hM hv ha hok hrmw2 hc fun s' hm hfr =>
            kont s' { hA.kill hfr with } (MemDefsOk.empty _ _ _) (hI.store hfr.1 hok hm)

/-! ## Operations -/

/-- Per-destination typing facts checked by `resolveDsts`. -/
@[expose]
def DstsOk (I : Isa) : {ts : List Ty} → Tup (PDst I.Reg I.VReg I.Cond) ts → Prop
  | [], () => True
  | t :: _, (.gpr _, ds) => isGprTy I t = true ∧ DstsOk I ds
  | t :: _, (.vec _, ds) => (vecWidth? I t).isSome = true ∧ DstsOk I ds
  | _ :: _, (.flag _, ds) => DstsOk I ds

theorem resolveDsts_spec {I : Isa} {h : I.Hints} :
    ∀ {ts : List Ty} {nv : Nat} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts},
    resolveDsts I h ts nv = some dsts →
    (∀ r ∈ tupDstGprs dsts, isAllocGpr I h.saved r = true) ∧
      (∀ v ∈ tupDstVecs dsts, isAllocVec I v = true) ∧ DstsOk I dsts
  | [], _, _, _ => by simp [tupDstGprs, tupDstVecs, DstsOk]
  | t :: ts, nv, dsts, hr => by
    simp only [resolveDsts] at hr
    split at hr <;> (try split at hr) <;> (try (simp at hr; done))
    all_goals
      cases hr; have := resolveDsts_spec ‹resolveDsts _ _ _ _ = _›
      simp_all [tupDstGprs, tupDstVecs, DstsOk]

/-- Conclusion of `bindDsts_ok` for new binders `[nv, nv + len)`, old state `(regs, vw)`,
  result `r`. -/
@[expose]
def BindOk (T : Target) (G' : VCtx) (s' : T.mach.MData) (nv len : Nat)
    (regs : List (SymArg × RegLoc T.Reg T.VReg T.Cond)) (vw : Trie SlotWidth)
    (r : List (SymArg × RegLoc T.Reg T.VReg T.Cond) × Trie SlotWidth) : Prop :=
  (∀ p ∈ r.1, p ∈ regs ∨ (RegLocOk T.mach G' s' p.1 p.2 ∧ symArgScopeOk (nv + len) p.1 = true)) ∧
  (∀ x < nv, r.2.find? x = vw.find? x) ∧
  (∀ x w, r.2.find? x = some w → nv ≤ x → vw.find? x = some w ∨
    (x < nv + len ∧ ∀ t v, ⟨t, v, x⟩ ∈ G' → t.size ≤ w.bits ∧ ∃ a b, t = .pair a b)) ∧
  (∀ t v x, ⟨t, v, x⟩ ∈ G' → nv ≤ x → r.2.find? x = none → ∀ a b, t ≠ .pair a b)

theorem bindDsts_ok {G' : VCtx} {s' : T.mach.MData} :
    ∀ {ts : List Ty} (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) (rvs : Tup Val ts) (nv : Nat)
      (regs : List (SymArg × RegLoc T.Reg T.VReg T.Cond)) (vw : Trie SlotWidth),
    TRel (T.mach.PDstHolds s') dsts rvs → DstsOk T.toIsa dsts →
    (∀ t v x, ⟨t, v, x⟩ ∈ G' → nv ≤ x → ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts nv) : VCtx)) →
    BindOk T G' s' nv ts.length regs vw (bindDsts T.toIsa dsts nv (regs, vw))
  | [], _, _, _, _, _, _, _, hG =>
    ⟨fun _ hp => Or.inl hp, fun _ _ => rfl, fun _ _ hx _ => Or.inl hx, fun t v x hm hx _ =>
      absurd (hG t v x hm hx) (by simp [Tup.zip])⟩
  | t :: ts, (d, ds), (rv, rvs), nv, regs, vw, .cons hd hds, hdo, hG => by
    have hG' : ∀ t v x, ⟨t, v, x⟩ ∈ G' → nv + 1 ≤ x →
        ⟨t, v, x⟩ ∈ (Tup.zip rvs (Tup.levels ts (nv + 1)) : VCtx) := fun t' v' x hm hx => by
      rcases List.mem_cons.mp (hG t' v' x hm (Nat.le_of_succ_le hx)) with he | he
      · cases he; exact absurd hx (Nat.lt_irrefl _)
      · exact he
    have top : ∀ t' v', ⟨t', v', nv⟩ ∈ G' → (⟨t', v'⟩ : Sigma Val) = ⟨t, rv⟩ := fun t' v' hm => by
      rcases List.mem_cons.mp (hG t' v' nv hm (Nat.le_refl _)) with he | he
      · cases he; rfl
      · have := (zip_levels_mem (G := []) (List.mem_append_left [] he)).resolve_left (by simp)
        exact absurd this.1 (Nat.not_succ_le_self _)
    have hsc : symArgScopeOk (nv + (ts.length + 1)) (.var nv) = true := by simp [symArgScopeOk]
    have hlen : nv + 1 + ts.length = nv + (ts.length + 1) := by omega
    have step : ∀ (rl : RegLoc T.Reg T.VReg T.Cond) (vw' : Trie SlotWidth), DstsOk T.toIsa ds →
        RegLocOk T.mach G' s' (.var nv) rl → (∀ x < nv, vw'.find? x = vw.find? x) →
        (∀ x w, vw'.find? x = some w → nv ≤ x → vw.find? x = some w ∨ (x < nv + (ts.length + 1) ∧
          ∀ t v, ⟨t, v, x⟩ ∈ G' → t.size ≤ w.bits ∧ ∃ a b, t = .pair a b)) →
        (vw'.find? nv = none → ∀ a b, t ≠ .pair a b) →
        BindOk T G' s' nv (ts.length + 1) regs vw
          (bindDsts T.toIsa ds (nv + 1) ((.var nv, rl) :: regs, vw')) := by
      intro rl vw' hdo' hrl h0 h1 h2
      obtain ⟨ih1, ih2, ih3, ih4⟩ :=
          bindDsts_ok ds rvs (nv + 1) ((.var nv, rl) :: regs) vw' hds hdo' hG'
      refine ⟨fun p hp => ?_, fun x hx => ?_, fun x w hx hle => ?_, fun t' v' x hm hle hn => ?_⟩
      · rcases ih1 p hp with hp | hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr ⟨hrl, hsc⟩
          · exact Or.inl hp
        · exact Or.inr ⟨hp.1, hlen ▸ hp.2⟩
      · rw [ih2 x (Nat.lt_succ_of_lt hx), h0 x hx]
      · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [ih2 _ (Nat.lt_succ_self _)] at hx; exact h1 _ _ hx (Nat.le_refl _)
        · rcases ih3 x w hx hlt with hx | hx
          · exact h1 x w hx (Nat.le_of_lt hlt)
          · exact Or.inr ⟨hlen ▸ hx.1, hx.2⟩
      · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [ih2 _ (Nat.lt_succ_self _)] at hn
          cases top t' v' hm; exact h2 hn
        · exact ih4 t' v' x hm hlt hn
    cases d with
    | gpr r =>
      exact step (.gpr r) vw hdo.2 (fun t' v' hm => by cases top t' v' hm; exact hd)
        (fun _ _ => rfl) (fun _ _ h _ => Or.inl h) (fun _ => isGprTy_ne_pair hdo.1)
    | vec vr =>
      obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hdo.1
      have e : (bindDsts T.toIsa (ts := t :: ts) (PDst.vec vr, ds) nv (regs, vw)) =
          bindDsts T.toIsa ds (nv + 1) ((.var nv, .vec vr) :: regs, vw.insert nv w0) := by
        simp [bindDsts, hw0]
      rw [e]
      refine step (.vec vr) _ hdo.2 (fun t' v' hm => by cases top t' v' hm; exact ⟨hd.1, hd⟩)
        (fun x hx => Trie.find?_insert_ne _ _ (Nat.ne_of_lt hx)) (fun x w hx hle => ?_)
        (fun h => by simp [Trie.find?_insert_self] at h)
      rw [Trie.find?_insert] at hx; split at hx
      · cases hx; subst_vars
        exact Or.inr ⟨by omega, fun t' v' hm => by cases top t' v' hm; exact vecWidth?_spec hw0⟩
      · exact Or.inl hx
    | flag c =>
      exact step (.flag c) vw hdo (fun t' v' hm => by cases top t' v' hm; exact hd.symm)
        (fun _ _ => rfl) (fun _ _ h _ => Or.inl h) (fun _ => by simp)

theorem cmpOp_evalBits_signExtend {m n : Nat} (_hm : 0 < m) (hmn : m < n)
    {co : CmpOp} (hco : cmpIsSignedOrEq co = true) (a : BitVec m) (c : BitVec n)
    (hc : (c.truncate m).signExtend n = c) :
    co.evalBits (a.signExtend n) c = co.evalBits a (c.truncate m) := by
  have hle : m ≤ n := Nat.le_of_lt hmn
  have ha : (a.signExtend n).toInt = a.toInt := BitVec.toInt_signExtend_of_le hle
  have hci : c.toInt = (c.truncate m).toInt :=
    calc c.toInt = ((c.truncate m).signExtend n).toInt := congrArg BitVec.toInt hc.symm
      _ = (c.truncate m).toInt := BitVec.toInt_signExtend_of_le hle
  have heq : (a.signExtend n = c) ↔ (a = c.truncate m) :=
    ⟨fun h => BitVec.eq_of_toInt_eq (by rw [← ha, h, hci]), fun h => by rw [h, hc]⟩
  cases co <;> simp only [cmpIsSignedOrEq] at hco <;> try (cases hco; done)
  all_goals simp only [CmpOp.evalBits, BitVec.slt, BitVec.sle, Ne, ha, hci, heq]

theorem cmpOp_evalBits_zeroExtend {m n : Nat} (hmn : m < n)
    {co : CmpOp} (hco : cmpIsUnsignedOrEq co = true) (a : BitVec m) (c : BitVec n)
    (hc : (c.truncate m).zeroExtend n = c) :
    co.evalBits (a.zeroExtend n) c = co.evalBits a (c.truncate m) := by
  have hle : m ≤ n := Nat.le_of_lt hmn
  have ha : (a.zeroExtend n).toNat = a.toNat := by
    change (a.setWidth n).toNat = a.toNat
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hle))]
  have hcn : c.toNat = (c.truncate m).toNat := by
    calc c.toNat = ((c.truncate m).setWidth n).toNat := congrArg BitVec.toNat hc.symm
      _ = (c.truncate m).toNat := by
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (c.truncate m).isLt
            (Nat.pow_le_pow_right (by decide) hle))]
  have heq : (a.zeroExtend n = c) ↔ (a = c.truncate m) :=
    ⟨fun h => BitVec.eq_of_toNat_eq (by rw [← ha, h, hcn]), fun h => by rw [h, hc]⟩
  cases co <;> simp only [cmpIsUnsignedOrEq] at hco <;> try (cases hco; done)
  all_goals simp only [CmpOp.evalBits, BitVec.ult, BitVec.ule, Ne, ha, hcn, heq]

theorem symArgScopeOk_of_argRel {G : VCtx} {nv w : Nat} {a₁ : Arg Val (.bits w)}
    {a : Arg VNat (.bits w)} {sa : SymArg}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hrel : ArgRel G (.bits w) a₁ a)
    (hsa : toSymArg T.toIsa (.bits w) a = some sa) :
    symArgScopeOk nv sa = true := by
  cases hrel with
  | var hm =>
    simp only [toSymArg, Option.some.injEq] at hsa; subst hsa
    simp [symArgScopeOk, Nat.ble_eq]; exact hlt _ hm
  | imm c =>
    simp only [toSymArg] at hsa; split at hsa
    · simp only [Option.some.injEq] at hsa; subst hsa; rfl
    · simp at hsa

private theorem tryAddr_unique {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {vh : VariantHint} {α : Type}
    {addr : Arg VNat i64} {k : AddrArg T.Reg → Option α} {res : α}
    (hA : Agree T G nv st s σ) (_hk : tryAddr T.toIsa st vh addr k = some res)
    {a₁ a₂ : Arg Val i64} (h1 : ArgRel G i64 a₁ addr) (h2 : ArgRel G i64 a₂ addr) :
    a₁.val = a₂.val := by
  cases addr with
  | imm c => cases h1; cases h2; rfl
  | var x =>
    cases h1 with | var hm1 => cases h2 with | var hm2 =>
    exact hA.ctx_uniq hm1 hm2

theorem memDefs_tryAddr_symBits {G : VCtx} {nv w x : Nat}
    {vh : VariantHint} {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {m : Mem 64} {α : Type} {k : AddrArg T.Reg → Option α} {res : α}
    {addr : Arg VNat i64} {vx : BitVec w}
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hmd : st.memDefs.find? x = some (.bits w, addr))
    (hmx : ⟨.bits w, vx, x⟩ ∈ G)
    (hk : tryAddr T.toIsa st vh addr k = some res) :
    SymBits G w vx (.var x) := by
  intro v hv
  obtain ⟨-, hlv0⟩ := hM x (.bits w) addr hmd
  obtain ⟨a₁, ha₁, hl₁⟩ := hlv0 vx hmx
  obtain ⟨a₂, ha₂, hl₂⟩ := hlv0 v hv
  rw [tryAddr_unique hA hk ha₂ ha₁, hl₁] at hl₂
  exact (Option.some.inj hl₂).symm

theorem tryArg_bits_det {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hA : Agree T G nv st s σ)
    {pref : List T.Cond} {α : Type} {w : Nat} (hw : w ≤ 64)
    {a₁ : Arg Val (.bits w)} {a : Arg VNat (.bits w)}
    {k : PArg T.Reg T.VReg T.Cond (.bits w) → Option α} {res : α} {sa : SymArg}
    (hrel : ArgRel G (.bits w) a₁ a)
    (hta : tryArg T.toIsa st pref (.bits w) a k = some res)
    (hsa : toSymArg T.toIsa (.bits w) a = some sa) :
    SymBits G w a₁.val sa := by
  cases hrel with
  | var hm =>
    simp only [toSymArg, Option.some.injEq] at hsa; subst hsa
    simp only [tryArg] at hta
    obtain ⟨r, -, -, hg⟩ := tryGpr_ok hA hta
    intro v hv
    rw [← (hg (.bits w) v hv).2, (hg (.bits w) _ hm).2]; rfl
  | imm c =>
    simp only [toSymArg] at hsa; split at hsa
    · simp only [Option.some.injEq] at hsa; subst hsa
      exact ⟨rfl, (BitVec.setWidth_setWidth_of_le c hw).trans (BitVec.setWidth_eq c)⟩
    · simp at hsa

private theorem symBits_arg_eq {G : VCtx} {w : Nat} (hw : w ≤ 64)
    {a₁ : Arg Val (.bits w)} {a : Arg VNat (.bits w)} {sa : SymArg} {v : BitVec w}
    (hrel : ArgRel G (.bits w) a₁ a) (hsa : toSymArg T.toIsa (.bits w) a = some sa)
    (hsb : SymBits G w v sa) : a₁.val = v := by
  cases hrel with
  | var hm =>
    simp only [toSymArg, Option.some.injEq] at hsa; subst hsa
    exact hsb _ hm
  | imm c =>
    simp only [toSymArg] at hsa; split at hsa
    · simp only [Option.some.injEq] at hsa; subst hsa
      rw [← hsb.2, BitVec.setWidth_setWidth_of_le c hw, BitVec.setWidth_eq]; rfl
    · simp at hsa

private theorem testOp_with_extra {k w : Nat} {neg : Bool}
    {pa pb : PArg T.Reg T.VReg T.Cond (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {c : List T.Directive} {clob : FlagMask} {va vb : BitVec w} {s : T.mach.MData}
    (hto : T.gpr.testOp w neg pa pb pd = some (c, clob))
    (hreg : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hpa : T.mach.PArgHolds s (.bits w) pa va)
    (hpb : T.mach.PArgHolds s (.bits w) pb vb) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        T.mach.PDstHolds s' .bool pd res ∧
        ((T.gpr.zeroExtBoolCmp && (testBoolExtra? T.toIsa neg clob pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        (∀ cc, testBoolExtra? T.toIsa neg clob pd = some cc → T.mach.evalCond s' cc = res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  by_cases hex : (testBoolExtra? T.toIsa neg clob pd).isSome
  · obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp hex
    have hhex := hcc
    unfold testBoolExtra? at hcc
    split at hcc
    · rename_i hgd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
      have htf : T.gpr.hasTestFlags = true := hgd.1
      have hcl : clob ≠ FlagMask.none := fun h => by subst h; simp at hgd
      have hco : T.gpr.condOfCmp? (if neg then .ne else .eq) = some cc := by
        cases pd <;> simp at hcc ⊢; exact hcc
      refine (T.gprSpec.testOp_boolFlag_spec htf hcl hco hto hreg hdg hpa hpb).conseq
        fun s' ⟨h1, h2, h3⟩ _ =>
          ⟨h1, fun hz => by simp [hhex] at hz,
            fun cc' hcc' => by rw [hhex, Option.some.injEq] at hcc'; subst hcc'; exact h2, h3⟩
    · simp at hcc
  · have hnone : testBoolExtra? T.toIsa neg clob pd = none := by
      cases h : testBoolExtra? T.toIsa neg clob pd <;> simp_all
    by_cases hz : T.gpr.zeroExtBoolCmp = true
    · cases pd with
      | flag _ | vec _ =>
        refine (T.gprSpec.testOp_spec hto hreg hdg hpa hpb).conseq fun s' ⟨h1, h2⟩ _ =>
          ⟨h1, (fun _ _ h => by cases h), (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩
      | gpr rd =>
        have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [PDst.gprs])
        refine (T.gprSpec.testOp_zext hz hto hreg hrd hpa hpb).conseq fun s' ⟨h1, h2⟩ _ =>
          ⟨h1.toGprHolds, fun _ _ h => by cases h; exact h1,
            (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩
    · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
      refine (T.gprSpec.testOp_spec hto hreg hdg hpa hpb).conseq fun s' ⟨h1, h2⟩ _ =>
        ⟨h1, fun hz' => by simp [hzf] at hz', (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩

theorem testMem_with_extra {k w : Nat} {neg : Bool} {a : AddrArg T.Reg}
    {pb : PArg T.Reg T.VReg T.Cond (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {c : List T.Directive} {clob : FlagMask} {va vb : BitVec w} {s : T.mach.MData}
    (htm : T.gpr.testMem w neg a pb pd = some (c, clob))
    (hreg : ∀ r ∈ a.regs ++ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hlm : loadVal (T.mach.mem s) (.bits w) (a.eval (T.mach.getGpr s)) = some va)
    (hpb : T.mach.PArgHolds s (.bits w) pb vb) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        T.mach.PDstHolds s' .bool pd res ∧
        ((T.gpr.zeroExtBoolCmp && (testBoolExtra? T.toIsa neg clob pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        (∀ cc, testBoolExtra? T.toIsa neg clob pd = some cc → T.mach.evalCond s' cc = res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  by_cases hex : (testBoolExtra? T.toIsa neg clob pd).isSome
  · obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp hex
    have hhex := hcc
    unfold testBoolExtra? at hcc
    split at hcc
    · rename_i hgd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
      have htf : T.gpr.hasTestFlags = true := hgd.1
      have hcl : clob ≠ FlagMask.none := fun h => by subst h; simp at hgd
      have hco : T.gpr.condOfCmp? (if neg then .ne else .eq) = some cc := by
        cases pd <;> simp at hcc ⊢; exact hcc
      refine (T.gprSpec.testMem_boolFlag_spec htf hcl hco htm hreg hdg hlm hpb).conseq
        fun s' ⟨h1, h2, h3⟩ _ =>
          ⟨h1, fun hz => by simp [hhex] at hz,
            fun cc' hcc' => by rw [hhex, Option.some.injEq] at hcc'; subst hcc'; exact h2, h3⟩
    · simp at hcc
  · have hnone : testBoolExtra? T.toIsa neg clob pd = none := by
      cases h : testBoolExtra? T.toIsa neg clob pd <;> simp_all
    by_cases hz : T.gpr.zeroExtBoolCmp = true
    · cases pd with
      | flag _ | vec _ =>
        refine (T.gprSpec.testMem_spec htm hreg hdg hlm hpb).conseq fun s' ⟨h1, h2⟩ _ =>
          ⟨h1, (fun _ _ h => by cases h), (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩
      | gpr rd =>
        have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [PDst.gprs])
        refine (T.gprSpec.testMem_zext hz htm hreg hrd hlm hpb).conseq fun s' ⟨h1, h2⟩ _ =>
          ⟨h1.toGprHolds, fun _ _ h => by cases h; exact h1,
            (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩
    · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
      refine (T.gprSpec.testMem_spec htm hreg hdg hlm hpb).conseq fun s' ⟨h1, h2⟩ _ =>
        ⟨h1, fun hz' => by simp [hzf] at hz', (fun cc hcc => by rw [hnone] at hcc; cases hcc), h2⟩

theorem cmpMem_with_ext {k w : Nat} {co : CmpOp} {a : AddrArg T.Reg}
    {pb : PArg T.Reg T.VReg T.Cond (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {c : List T.Directive} {clob : FlagMask} {va vb : BitVec w} {s : T.mach.MData}
    (hcm : T.gpr.cmpMem co w a pb pd = some (c, clob))
    (hreg : ∀ r ∈ a.regs ++ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hlm : loadVal (T.mach.mem s) (.bits w) (a.eval (T.mach.getGpr s)) = some va)
    (hpb : T.mach.PArgHolds s (.bits w) pb vb) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let ex := (extCmpMemRes T.toIsa co pd c clob).2.2
        T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits va vb) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  cases hcmo : T.gpr.cmpMemFlagsOut? co pd with
  | none =>
    by_cases hz : T.gpr.zeroExtBoolCmp = true
    · cases pd with
      | flag _ | vec _ =>
        refine (T.gprSpec.cmpMem_spec hcm hreg hdg hlm hpb).conseq fun s' ⟨hd, hm⟩ _ =>
          ⟨hd, (fun _ _ h => by cases h),
            (fun cc hcc => by simp [extCmpMemRes] at hcc), hm⟩
      | gpr rd =>
        have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [PDst.gprs])
        refine (T.gprSpec.cmpMem_zext hz hcm hreg hrd hlm hpb).conseq fun s' ⟨hd, hm⟩ _ =>
          ⟨hd.toGprHolds, fun _ _ h => by cases h; exact hd,
            fun cc hcc => by simp [extCmpMemRes, hcmo] at hcc, hm⟩
    · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
      refine (T.gprSpec.cmpMem_spec hcm hreg hdg hlm hpb).conseq fun s' ⟨hd, hm⟩ _ =>
        ⟨hd, fun hz' => by simp [hzf] at hz',
          (fun cc hcc => by
            cases pd with
            | flag _ | vec _ => cases hcc
            | gpr _ => simp [extCmpMemRes, hcmo] at hcc), hm⟩
  | some lf =>
    refine (T.gprSpec.cmpMem_flags_spec hcmo hcm hreg hdg hlm hpb).conseq
      fun s' ⟨hd, hfl, hm⟩ _ => ⟨hd, fun hz' => by simp at hz', fun cc hcc => ?_, hm⟩
    · cases pd <;> simp [extCmpMemRes, hcmo] at hcc
      have hf := hfl (if lf then co else co.swap) cc (by simp) hcc
      rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]

private theorem tryTestMemVar_ok {zl : Bool} {G : VCtx} {nv w x k : Nat} {neg : Bool}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {vx : BitVec w} {other₁ : Arg Val (.bits w)} {other : Arg VNat (.bits w)}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hmx : ⟨.bits w, vx, x⟩ ∈ G)
    (hrel : ArgRel G (.bits w) other₁ other) (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryTestMemVar T.toIsa st neg w x other pd = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& other₁.val) 0#w
        T.mach.PDstHolds s' .bool pd res ∧
        ((T.gpr.zeroExtBoolCmp && (testBoolExtra? T.toIsa neg clob pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        (∀ cc, testBoolExtra? T.toIsa neg clob pd = some cc → T.mach.evalCond s' cc = res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  unfold tryTestMemVar at h
  rcases orElse_eq_some h with h | h
  · cases hmd : st.memDefs.find? x with
    | none => simp [hmd] at h
    | some p =>
      rcases p with ⟨tm, addr⟩
      cases tm with
      | bits w' =>
        simp only [hmd] at h
        split at h
        · rename_i heq
          have hw : w' = w := Nat.beq_eq.mp heq; subst hw
          obtain ⟨-, hlv0⟩ := hM x (.bits w') addr hmd
          obtain ⟨a₁, ha₁, hlv⟩ := hlv0 vx hmx
          obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA ha₁ h
          obtain ⟨pb, hk2, hpb, -, hphp⟩ := tryArg_ok hA hrel hk1
          have hlm : loadVal (T.mach.mem s) (.bits w') (aa.eval (T.mach.getGpr s)) = some vx := by
            rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
          exact testMem_with_extra hk2
            (fun r hr => (List.mem_append.mp hr).elim (hreg r) (hpb r)) hdg hlm hphp
        · simp at h
      | _ => simp [hmd] at h
  · cases hdef : st.defs.find? x with
    | none => simp [hdef] at h
    | some df =>
      cases df with
      | zextVar mw n' u =>
        simp only [hdef] at h
        split at h
        · rename_i hgd
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hgd
          obtain ⟨⟨rfl, _⟩, hmn⟩ := hgd
          cases hmd : st.memDefs.find? u with
          | none => simp [hmd] at h
          | some p =>
            rcases p with ⟨tm, addr⟩
            cases tm with
            | bits m' =>
              simp only [hmd] at h
              split at h
              · rename_i heq
                obtain rfl : m' = mw := Nat.beq_eq.mp heq
                obtain ⟨-, -, -, hfun⟩ := hA.defs x _ hdef
                obtain ⟨vu, hmu, rfl⟩ := hfun vx hmx
                obtain ⟨-, hlv0⟩ := hM u (.bits m') addr hmd
                obtain ⟨a₁, ha₁, hlv⟩ := hlv0 vu hmu
                obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA ha₁ h
                obtain ⟨pb, hk2, hpb, hphp⟩ := tryArg_trunc_ok (Nat.le_of_lt hmn) hA hrel hk1
                have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                    some vu := by rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                have hev_eq : (if neg then CmpOp.ne else CmpOp.eq).evalBits
                      (vu &&& other₁.val.truncate m') 0#m' =
                    (if neg then CmpOp.ne else CmpOp.eq).evalBits
                      (vu.zeroExtend n' &&& other₁.val) 0#n' := by
                  cases neg <;> simp [CmpOp.evalBits, zext_and_eq_zero_iff (Nat.le_of_lt hmn)]
                refine (testMem_with_extra hk2
                  (fun r hr => (List.mem_append.mp hr).elim (hreg r) (hpb r)) hdg hlm hphp).conseq
                  fun s' hs _ => by simpa [hev_eq] using hs
              · simp at h
            | _ => simp [hmd] at h
        · simp at h
      | addImm64 _ _ | scaleOff _ _ _ | addrSum _ _ _ _ | imm64 _
      | andVarVar _ _ _ | andVarImm _ _ _ | binVarVar _ _ _ _ | binVarImm _ _ _ _
      | sextVar _ _ _ | truncVar _ _ _ | cmpZeroVar _ _ _ | testBitVar _ _ _ _
      | shlVarImm _ _ _ | shiftVarImm _ _ _ _ | negVar _ _ => simp [hdef] at h

private theorem tryTestGprZext_ok {G : VCtx} {nv w x k : Nat} {neg : Bool}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {vx : BitVec w} {other₁ : Arg Val (.bits w)} {other : Arg VNat (.bits w)}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hmx : ⟨.bits w, vx, x⟩ ∈ G)
    (hrel : ArgRel G (.bits w) other₁ other) (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryTestGprZext T.toIsa st neg w x other pd = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& other₁.val) 0#w
        T.mach.PDstHolds s' .bool pd res ∧
        ((T.gpr.zeroExtBoolCmp && (testBoolExtra? T.toIsa neg clob pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        (∀ cc, testBoolExtra? T.toIsa neg clob pd = some cc → T.mach.evalCond s' cc = res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  unfold tryTestGprZext at h
  cases hdef : st.defs.find? x with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | zextVar mw n' u =>
      simp only [hdef] at h
      split at h
      · rename_i hgd
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hgd
        obtain ⟨⟨⟨rfl, _⟩, hmn⟩, _⟩ := hgd
        obtain ⟨-, -, -, hfun⟩ := hA.defs x _ hdef
        obtain ⟨vu, hmu, rfl⟩ := hfun vx hmx
        obtain ⟨pa, hk1, hpa, -, hpaH⟩ := tryArg_ok hA (.var hmu) h
        obtain ⟨pb, hk2, hpb, hpbH⟩ := tryArg_trunc_ok (Nat.le_of_lt hmn) hA hrel hk1
        have hev_eq : (if neg then CmpOp.ne else CmpOp.eq).evalBits
              (vu &&& other₁.val.truncate mw) 0#mw =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits
              (vu.zeroExtend n' &&& other₁.val) 0#n' := by
          cases neg <;> simp [CmpOp.evalBits, zext_and_eq_zero_iff (Nat.le_of_lt hmn)]
        refine (testOp_with_extra hk2
          (fun r hr => (List.mem_append.mp hr).elim (hpa r) (hpb r)) hdg hpaH hpbH).conseq
          fun s' hs _ => by simpa [hev_eq] using hs
      · simp at h
    | addImm64 _ _ | scaleOff _ _ _ | addrSum _ _ _ _ | imm64 _
    | andVarVar _ _ _ | andVarImm _ _ _ | binVarVar _ _ _ _ | binVarImm _ _ _ _
    | sextVar _ _ _ | truncVar _ _ _ | cmpZeroVar _ _ _ | testBitVar _ _ _ _
    | shlVarImm _ _ _ | shiftVarImm _ _ _ _ | negVar _ _ => simp [hdef] at h

private theorem tryTestFuse_ok {zl : Bool} {G : VCtx} {nv w t k : Nat} {neg : Bool}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {vt : BitVec w} {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hmt : ⟨.bits w, vt, t⟩ ∈ G)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryTestFuse T.toIsa st neg w t pd = some (c, clob)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits vt 0#w
        T.mach.PDstHolds s' .bool pd res ∧
        ((T.gpr.zeroExtBoolCmp && (testBoolExtra? T.toIsa neg clob pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        (∀ cc, testBoolExtra? T.toIsa neg clob pd = some cc → T.mach.evalCond s' cc = res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  unfold tryTestFuse at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | andVarImm w' x ci =>
      simp only [hdef] at h
      split at h
      · simp at h
      · rename_i hne
        have hw : w' = w := Nat.beq_eq.mp (by simpa using hne)
        subst hw
        obtain ⟨-, hfun⟩ := hA.defs t _ hdef
        obtain ⟨vx, hmx, rfl⟩ := hfun vt hmt
        rcases orElse_eq_some h with h1 | h
        · have hmem := tryTestMemVar_ok (host := host) (k := k) (post := post)
            hA hI hM hmx (other₁ := .imm (ci.setWidth w')) (.imm _) hdg h1
          exact hmem.conseq fun s' hs _ => by dsimp only [Arg.val] at hs; exact hs
        rcases orElse_eq_some h with h1b | h2
        · have hgpr := tryTestGprZext_ok (host := host) (k := k) (post := post)
            hA hmx (other₁ := .imm (ci.setWidth w')) (.imm _) hdg h1b
          exact hgpr.conseq fun s' hs _ => by dsimp only [Arg.val] at hs; exact hs
        · obtain ⟨pa, hk, hpa, -, hphp⟩ := tryArg_ok hA (.var hmx) h2
          exact testOp_with_extra hk (by simpa [PArg.gprs] using hpa) hdg hphp rfl
    | andVarVar w' x y =>
      simp only [hdef] at h
      split at h
      · simp at h
      · rename_i hne
        have hw : w' = w := Nat.beq_eq.mp (by simpa using hne)
        subst hw
        obtain ⟨-, hfun⟩ := hA.defs t _ hdef
        obtain ⟨vx, vy, hmx, hmy, rfl⟩ := hfun vt hmt
        rcases orElse_eq_some h with h1 | h
        · exact tryTestMemVar_ok hA hI hM hmx (.var hmy) hdg h1
        rcases orElse_eq_some h with h2 | h
        · have hmem := tryTestMemVar_ok (host := host) (k := k) (post := post)
            hA hI hM hmy (other₁ := .var vx) (.var hmx) hdg h2
          exact hmem.conseq fun s' hs _ => by
            dsimp only [Arg.val] at hs; rwa [BitVec.and_comm vy vx] at hs
        rcases orElse_eq_some h with h3 | h
        · exact tryTestGprZext_ok hA hmx (.var hmy) hdg h3
        rcases orElse_eq_some h with h4 | h5
        · have hgpr := tryTestGprZext_ok (host := host) (k := k) (post := post)
            hA hmy (other₁ := .var vx) (.var hmx) hdg h4
          exact hgpr.conseq fun s' hs _ => by
            dsimp only [Arg.val] at hs; rwa [BitVec.and_comm vy vx] at hs
        · obtain ⟨pa, hk1, hpa, -, hpaH⟩ := tryArg_ok hA (.var hmx) h5
          obtain ⟨pb, hk2, hpb, -, hpbH⟩ := tryArg_ok hA (.var hmy) hk1
          exact testOp_with_extra hk2
            (fun r hr => (List.mem_append.mp hr).elim (hpa r) (hpb r)) hdg hpaH hpbH
    | _ => simp [hdef] at h

private theorem symBits_imm64 {G : VCtx} {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    SymBits G w v (.immBits w (v.setWidth 64)) :=
  ⟨rfl, BitVec.eq_of_getLsbD_eq fun j hj => by
    simp [hj, show j < 64 by omega]⟩

theorem cmpOp_evalBits_zeroExtend_both {m n : Nat} (hmn : m < n)
    {co : CmpOp} (hco : cmpIsUnsignedOrEq co = true) (a b : BitVec m) :
    co.evalBits (a.zeroExtend n) (b.zeroExtend n) = co.evalBits a b := by
  have hle : m ≤ n := Nat.le_of_lt hmn
  have ha : (a.zeroExtend n).toNat = a.toNat := by
    change (a.setWidth n).toNat = a.toNat
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hle))]
  have hb : (b.zeroExtend n).toNat = b.toNat := by
    change (b.setWidth n).toNat = b.toNat
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hle))]
  have heq : (a.zeroExtend n = b.zeroExtend n) ↔ (a = b) :=
    ⟨fun h => BitVec.eq_of_toNat_eq (by rw [← ha, ← hb, h]), fun h => by rw [h]⟩
  cases co <;> simp only [cmpIsUnsignedOrEq] at hco <;> try (cases hco; done)
  all_goals simp only [CmpOp.evalBits, BitVec.ult, BitVec.ule, Ne, ha, hb, heq]

theorem cmpOp_evalBits_signExtend_both {m n : Nat} (_hm : 0 < m) (hmn : m < n)
    {co : CmpOp} (hco : cmpIsSignedOrEq co = true) (a b : BitVec m) :
    co.evalBits (a.signExtend n) (b.signExtend n) = co.evalBits a b := by
  have hle : m ≤ n := Nat.le_of_lt hmn
  have ha : (a.signExtend n).toInt = a.toInt := BitVec.toInt_signExtend_of_le hle
  have hb : (b.signExtend n).toInt = b.toInt := BitVec.toInt_signExtend_of_le hle
  have heq : (a.signExtend n = b.signExtend n) ↔ (a = b) :=
    ⟨fun h => BitVec.eq_of_toInt_eq (by rw [← ha, ← hb, h]), fun h => by rw [h]⟩
  cases co <;> simp only [cmpIsSignedOrEq] at hco <;> try (cases hco; done)
  all_goals simp only [CmpOp.evalBits, BitVec.slt, BitVec.sle, Ne, ha, hb, heq]

private theorem tryGprZ_ok {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) {α : Type} {x : Nat}
    {k : T.Reg → Option α} {res : α} (h : tryGprZ T.toIsa st.regs x k = some res) :
    ∃ r, k r = some res ∧ r ∉ T.frame.scratch ∧ GprSym G (T.mach.getGpr s r) (.var x) ∧
      SymZ G (T.mach.getGpr s r) (.var x) := by
  obtain ⟨⟨sa', rl⟩, hmem, hk⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gprZ r =>
    simp only at hk; split at hk
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain rfl := symArgEq_eq hc.2
      have hr := hA.regs _ hmem
      exact ⟨r, hk, by simpa using hc.1, hr.1, hr.2⟩
    · simp at hk
  | _ => simp at hk

theorem widenZextArg32_ok {G : VCtx} {nv w : Nat} (_hw : w < 32) {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hA : Agree T G nv st s σ)
    {a₁ : Arg Val (.bits w)} {a : Arg VNat (.bits w)} {pa : PArg T.Reg T.VReg T.Cond (.bits 32)}
    (hrel : ArgRel G (.bits w) a₁ a) (h : widenZextArg32 T.toIsa st.regs a = some pa) :
    (∀ r ∈ pa.gprs, r ∉ T.frame.scratch) ∧
      T.mach.PArgHolds s (.bits 32) pa (BitVec.zeroExtend 32 a₁.val) := by
  cases hrel with
  | imm c =>
    simp only [widenZextArg32, Option.some.injEq] at h; subst h
    exact ⟨by simp [PArg.gprs], rfl⟩
  | var hm =>
    rename_i v _
    simp only [widenZextArg32] at h
    obtain ⟨r, hk, hrs, _, hsz⟩ := tryGprZ_ok hA h
    cases hk
    have habi := (hsz (.bits w) _ hm).2
    refine ⟨by simpa [PArg.gprs] using hrs, by decide, ?_⟩
    change (T.mach.getGpr s r).setWidth 32 = v.setWidth 32
    rw [habi, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

private theorem trel_singleton {α β : Ty → Type} {R : ∀ t, α t → β t → Prop}
    {t : Ty} {a : α t} {b : β t} (h : TRel R (as := [t]) (a, ()) (b, ())) : R t a b := by
  cases h with | cons h _ => exact h

private theorem cmpOpEmptyScr_ok {vh : VariantHint} {co : CmpOp} {w k : Nat}
    {pa pb : PArg T.Reg T.VReg T.Cond (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {c : List T.Directive} {clob : FlagMask} {va vb : BitVec w} {s : T.mach.MData}
    (hcmp : cmpOpEmptyScr T.toIsa vh co w pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hpa : T.mach.PArgHolds s (.bits w) pa va) (hpb : T.mach.PArgHolds s (.bits w) pb vb) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (zeroExtCmpEff T.toIsa co w pa pb pd = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, T.gpr.cmpFlagsOut? co w pa pb pd = some lf →
          FlagCmpOk T.mach T.gpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  have hP : (OpCode.cmp co (.bits w) .bool rfl).wp (va, vb, ())
      (fun r => r = (co.evalBits va vb, ())) := by simp [OpCode.wp_cmp, liftCmp]
  have hpg : ∀ r ∈ tupArgGprs (ts := [.bits w, .bits w]) (pa, pb, ()), r ∉ T.frame.scratch :=
    fun r hr => hargs r (by simpa [tupArgGprs] using hr)
  have hdg' : ∀ r ∈ tupDstGprs (ts := [.bool]) (pd, ()), r ∉ T.frame.scratch :=
    fun r hr => hdg r (by simpa [tupDstGprs] using hr)
  unfold cmpOpEmptyScr at hcmp
  cases hfn : T.gpr.opScr? with
  | some fn =>
    rw [hfn] at hcmp; dsimp only at hcmp
    obtain ⟨⟨c', cl', scr'⟩, hop, he⟩ := Option.map_eq_some_iff.mp hcmp
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hopS := T.gprSpec.opScr_spec (h := host) (k := k) (post := post)
      hfn hop hpg hdg' (scrOk_nil _ _ _) (.cons hpa (.cons hpb .nil)) hP
    simp only [tupDstGprs, tupFlatMap, List.append_nil] at hopS
    refine hopS.conseq fun s' ⟨⟨rvs, hp, htr, hz, hfc⟩, hm, _⟩ _ => ?_
    cases hp
    refine ⟨trel_singleton htr, fun hze rd hpd' => ?_, fun lf hcmo => ?_, hm⟩
    · subst hpd'
      exact hz (ht := rfl) rfl (Bool.and_eq_true _ _ |>.mp hze).1
    · exact hfc (h1 := rfl) (h2 := trivial) (_he := rfl) rfl rfl hcmo
  | none =>
    rw [hfn] at hcmp; dsimp only at hcmp
    cases hcmo : T.gpr.cmpFlagsOut? co w pa pb pd with
    | some lf =>
      refine (T.gprSpec.op_cmpFlags_spec hcmo hcmp hargs hdg hpa hpb).conseq
        fun s' ⟨hd, hfl, hm⟩ _ => ⟨hd, fun hze => by simp [zeroExtCmpEff, hfn, hcmo] at hze,
          fun lf' he => by cases he; exact hfl, hm⟩
    | none =>
      by_cases hz : T.gpr.zeroExtOp (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) = true
      · cases pd with
        | flag _ | vec _ =>
          have hopS := T.gprSpec.op_spec (h := host) (k := k) (post := post)
            hcmp hpg hdg' (.cons hpa (.cons hpb .nil)) hP
          simp only [tupDstGprs, tupFlatMap, List.append_nil] at hopS
          refine hopS.conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ => by
            cases hp
            exact ⟨trel_singleton htr, (fun _ _ h => by cases h), (fun _ h => by simp at h), hm⟩
        | gpr rd =>
          have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [PDst.gprs])
          refine (T.gprSpec.op_zext hz hcmp hpg hrd (.cons hpa (.cons hpb .nil)) hP).conseq
            fun s' ⟨⟨rv, hp, hab⟩, hm⟩ _ => by
              cases hp
              exact ⟨hab.toGprHolds, (fun _ _ h => by cases h; exact hab),
                (fun _ h => by simp at h), hm⟩
      · have hzf : T.gpr.zeroExtOp (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) = false :=
          Bool.eq_false_iff.mpr hz
        have hopS := T.gprSpec.op_spec (h := host) (k := k) (post := post)
          hcmp hpg hdg' (.cons hpa (.cons hpb .nil)) hP
        simp only [tupDstGprs, tupFlatMap, List.append_nil] at hopS
        refine hopS.conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ => by
          cases hp
          exact ⟨trel_singleton htr, (fun hze => by simp [zeroExtCmpEff, hzf] at hze),
            (fun _ h => by simp at h), hm⟩

private theorem tryWidenZextCmp_ok {G : VCtx} {nv w k : Nat} {vh : VariantHint}
    {co : CmpOp} {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {a₁ b₁ : Arg Val (.bits w)} {a b : Arg VNat (.bits w)}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    (hA : Agree T G nv st s σ) (ha : ArgRel G (.bits w) a₁ a) (hb : ArgRel G (.bits w) b₁ b)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryWidenZextCmp T.toIsa st vh co w a b pd = some (c, clob, flPost, ex, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits a₁.val b₁.val) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits a₁.val b₁.val)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits a₁.val b₁.val) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  unfold tryWidenZextCmp at h
  split at h; · simp at h
  rename_i hcond
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.blt_eq] at hcond
  obtain ⟨⟨_, hw⟩, hco⟩ := hcond
  obtain ⟨⟨pa, pb⟩, hpair, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c0, cl0⟩, hop, hex⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hex
  rcases hex with ⟨rfl, rfl, rfl, hexEq, rfl⟩
  have hp_ok : (∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch) ∧
      ∃ va32 vb32 : BitVec 32, T.mach.PArgHolds s (.bits 32) pa va32 ∧
        T.mach.PArgHolds s (.bits 32) pb vb32 ∧
        co.evalBits va32 vb32 = co.evalBits a₁.val b₁.val := by
    rcases orElse_eq_some hpair with h1 | h2
    · obtain ⟨pa', hpa, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨pb', hpb, he⟩ := Option.map_eq_some_iff.mp h1
      cases he
      obtain ⟨hra, hpaH⟩ := widenZextArg32_ok hw hA ha hpa
      obtain ⟨hrb, hpbH⟩ := widenZextArg32_ok hw hA hb hpb
      exact ⟨fun r hr => (List.mem_append.mp hr).elim (hra r) (hrb r),
        _, _, hpaH, hpbH, cmpOp_evalBits_zeroExtend_both hw hco a₁.val b₁.val⟩
    · exact widenSubZextPair_ok hco hA ha hb h2
  obtain ⟨hargs32, va32, vb32, hpaH, hpbH, hev⟩ := hp_ok
  rw [← hev]
  refine (cmpOpEmptyScr_ok hop hargs32 hdg hpaH hpbH).conseq fun s' ⟨hd, hzb, hfl, hm⟩ hfr => ?_
  refine ⟨hd, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, fun cc hcc => ?_, hm⟩
  rw [← hexEq] at hcc
  cases pd with
  | flag _ | vec _ => simp at hcc
  | gpr rd =>
    cases hcmo : T.gpr.cmpFlagsOut? co 32 pa pb (.gpr rd) with
    | none => simp [hcmo] at hcc
    | some lf =>
      rw [hcmo] at hcc; dsimp only at hcc
      have hf := hfl lf hcmo (if lf then co else co.swap) cc (by simp) hcc
      rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]

private theorem cmpMemAnyRes_scr_with_flags {G : VCtx} {nv k w : Nat} (hw : w ≤ 64)
    {st : SymState T.toIsa} {co : CmpOp} {lhs rhs : SymArg}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    {va vb : BitVec w} {s : T.mach.MData}
    (hA_fl : FlagFactOk T G s st.flags) (hA_flt : FlagFactScope nv st.flags)
    (hlhs : SymBits G w va lhs) (hrhs : SymBits G w vb rhs)
    (hlhsAt : SymValAt G w va lhs) (hrhsAt : SymValAt G w vb rhs)
    (hsl : symArgScopeOk nv lhs = true) (hsr : symArgScopeOk nv rhs = true)
    (hres : cmpMemRes T.toIsa st co w lhs rhs pd c clob = (c, clob, flPost, ex))
    (hrun : T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (T.gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, T.gpr.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk T.mach T.gpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits va vb) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
      post := by
  unfold cmpMemRes at hres
  cases hcmo : T.gpr.cmpMemFlagsOut? co pd with
  | none =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨-, -, rfl, rfl⟩
    refine hrun.conseq fun s' ⟨hd, hzx, _, hm, hscr, hsa⟩ hfr => ?_
    refine ⟨hd, (fun hz rd hdr => hzx (Bool.and_eq_true _ _ |>.mp hz).1 rd hdr),
      hA_fl.kill hfr, hA_flt.kill, (fun _ h => nomatch h), hm, hscr, hsa⟩
  | some lf =>
    rw [hcmo] at hres; simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨-, -, rfl, rfl⟩
    refine hrun.conseq fun s' ⟨hd, _, hfl0, hm, hscr, hsa⟩ _ => ?_
    have hfl := hfl0 lf hcmo
    refine ⟨hd, (fun hz' => by simp at hz'),
      ⟨hw, if lf then va else vb, if lf then vb else va, ?_, ?_, ?_, ?_, hfl⟩,
      ⟨?_, ?_⟩, fun cc hcc => ?_, hm, hscr, hsa⟩
    · cases lf <;> simp [hlhsAt, hrhsAt]
    · cases lf <;> simp [hlhs, hrhs]
    · cases lf <;> simp [hlhsAt, hrhsAt]
    · cases lf <;> simp [hlhs, hrhs]
    · cases lf <;> simp [hsl, hsr]
    · cases lf <;> simp [hsl, hsr]
    · cases pd <;> simp at hcc
      have hf := hfl (if lf then co else co.swap) cc (by simp) hcc
      rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]

private theorem tryExtCmp_ok {zl : Bool} {G : VCtx} {nv w t k : Nat} {vh : VariantHint}
    {co : CmpOp} (hw : w ≤ 64) {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {vt ci : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive}
    {clob : FlagMask} {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hmt : ⟨.bits w, vt, t⟩ ∈ G)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryExtCmp T.toIsa st vh co w t ci pd = some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits vt ci) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vt ci)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vt ci) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
        post := by
  have run_ok : ∀ {mw x} (hmw : mw < w) (va : BitVec mw)
      (hev : co.evalBits vt ci = co.evalBits va (ci.truncate mw))
      (hmx : ⟨.bits mw, va, x⟩ ∈ G),
      ((match st.memDefs.find? x with
       | some (.bits m', addr) =>
         if Nat.beq m' mw then
           ((T.gpr.cmpMemAddrScr?.bind fun fn =>
               tryAddr T.toIsa st .default addr fun aa =>
                 fn st.scrConsts st.scrAddr co mw aa (.imm (ci.truncate mw)) pd) <|>
             (T.gpr.cmpMemZextIdxAddrScr?.bind fun fn =>
               tryAddrZext T.toIsa st addr fun rb ri sc d =>
                 fn st.scrConsts st.scrAddr co mw rb ri sc d (.imm (ci.truncate mw)) pd) <|>
             ((tryAddr T.toIsa st .default addr (fun aa =>
                 T.gpr.cmpMem co mw aa (.imm (ci.truncate mw)) pd) <|>
               tryAddrZext T.toIsa st addr (fun rb ri sc d =>
                 T.gpr.cmpMemZextIdx co mw rb ri sc d (.imm (ci.truncate mw)) pd) :
                 Option (List T.Directive × FlagMask)).map
               fun p => (p.1, p.2, ([] : List (T.Reg × BitVec 64)),
                 (none : Option (ScrAddr T.Reg))))).map fun (d, cl, _scr, _sa) =>
             let r := cmpMemRes T.toIsa st co mw (.var x)
               (.immBits mw ((ci.truncate mw).setWidth 64)) pd d cl
             (r.1, r.2.1, r.2.2.1, r.2.2.2,
               T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co pd).isNone, _scr, _sa)
         else none
       | _ => none) <|>
      (if T.toIsa.supportsTestFuse then
        (tryWidenZextCmp T.toIsa st vh co mw (.var x) (.imm (ci.truncate mw)) pd).map (fun r =>
          (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, [], none)) <|>
        tryGpr T.toIsa st.regs (.var x) fun rx =>
          (cmpOpEmptyScr T.toIsa vh co mw (.gpr rx) (.imm (ci.truncate mw)) pd).map fun p =>
            let lf? := T.gpr.cmpFlagsOut? co mw (.gpr rx) (.imm (ci.truncate mw)) pd
            let immS : SymArg := .immBits mw ((ci.truncate mw).setWidth 64)
            let fl := match lf? with
              | some lf =>
                some (.cmp mw (if lf then .var x else immS)
                              (if lf then immS else .var x) false)
              | none => killFlags T.toIsa p.2 st.flags
            let ex := match pd with
              | .gpr _ => lf?.bind fun lf => T.gpr.condOfCmp? (if lf then co else co.swap)
              | _ => none
            (p.1, p.2, fl, ex, zeroExtCmpEff T.toIsa co mw (.gpr rx) (.imm (ci.truncate mw)) pd,
              [], none)
       else none)) = some (c, clob, flPost, ex, isZ, scrOut, saOut) →
      T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
        (fun s' =>
          T.mach.PDstHolds s' .bool pd (co.evalBits vt ci) ∧
          (isZ = true → ∀ rd, pd = .gpr rd →
            AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vt ci)) ∧
          FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
          (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vt ci) ∧
          T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
        post := by
    intro mw x hmw va hev hmx hr
    have hmw64 : mw ≤ 64 := Nat.le_of_lt (Nat.lt_of_lt_of_le hmw hw)
    have himmOk : SymBits G mw (ci.truncate mw) (.immBits mw ((ci.truncate mw).setWidth 64)) :=
      symBits_imm64 hmw64 (ci.truncate mw)
    have hvarLt : symArgScopeOk nv (.var x) = true := by
      simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmx
    have himmLt : symArgScopeOk nv (.immBits mw ((ci.truncate mw).setWidth 64)) = true := by
      simp [symArgScopeOk]
    rcases orElse_eq_some hr with h1 | h2
    · cases hmd : st.memDefs.find? x with
      | none => simp [hmd] at h1
      | some p =>
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bits m' =>
          simp only [hmd] at h1
          split at h1
          · rename_i hmeq
            have hm' : m' = mw := Nat.beq_eq.mp hmeq
            subst hm'
            obtain ⟨-, hlv0⟩ := hM x (.bits m') addr hmd
            obtain ⟨a₁, ha₁, hlv⟩ := hlv0 va hmx
            obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcm, hex⟩ := Option.map_eq_some_iff.mp h1
            have hsx : SymBits G m' va (.var x) := fun v hv => hA.ctx_uniq hv hmx
            simp only [Prod.mk.injEq] at hex
            rcases hex with ⟨hcEq, hclEq, hflEq, hexEq, rfl, rfl, rfl⟩
            have hce : c0 = c ∧ cl0 = clob := by
              cases hcmo : T.gpr.cmpMemFlagsOut? co pd <;>
                simp only [cmpMemRes, hcmo] at hcEq hclEq <;>
                exact ⟨hcEq, hclEq⟩
            have hres : cmpMemRes T.toIsa st co m' (.var x)
                (.immBits m' ((ci.truncate m').setWidth 64)) pd c0 cl0 =
                (c, clob, flPost, ex) := by
              cases hcmo : T.gpr.cmpMemFlagsOut? co pd <;>
                simp only [cmpMemRes, hcmo] at hcEq hclEq hflEq hexEq ⊢ <;>
                simp only [← hcEq, ← hclEq, ← hflEq, ← hexEq]
            rcases hce with ⟨rfl, rfl⟩
            rw [hev]
            rcases orElse_eq_some hcm with ha | hcm
            · obtain ⟨fn, hfn, ha⟩ := Option.bind_eq_some_iff.mp ha
              obtain ⟨aa, hk, hreg, haev⟩ := tryAddr_ok hA ha₁ ha
              have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                  some va := by rw [haev]; exact loadVal_frame hI.2.2.2.1 hlv
              exact cmpMemAnyRes_scr_with_flags hmw64 hA.flags_ok hA.flags_lt hsx himmOk hmx himmOk
                hvarLt himmLt hres (T.gprSpecExt.cmpMemAddrScr_spec hfn hk
                  (by simpa [PArg.gprs] using hreg) hdg hA.scrConsts_ok hA.scrAddr_ok hlm rfl)
            rcases orElse_eq_some hcm with hz | hfb
            · obtain ⟨fn, hfn, hz⟩ := Option.bind_eq_some_iff.mp hz
              obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, haev⟩ :=
                tryAddrZext_ok hA ha₁ hz
              have hlm : loadVal (T.mach.mem s) (.bits m')
                  (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va := by
                rw [haev]; exact loadVal_frame hI.2.2.2.1 hlv
              exact cmpMemAnyRes_scr_with_flags hmw64 hA.flags_ok hA.flags_lt hsx himmOk hmx himmOk
                hvarLt himmLt hres (T.gprSpecExt.cmpMemZextIdxAddrScr_spec hfn hk hrb hri
                  (by simp [PArg.gprs]) hdg hA.scrConsts_ok hA.scrAddr_ok hvb hvi hlm rfl)
            · obtain ⟨⟨c', cl'⟩, hfb', rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfb
              rcases orElse_eq_some hfb' with ha | hz
              · obtain ⟨aa, hk, hreg, haev⟩ := tryAddr_ok hA ha₁ ha
                have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                    some va := by rw [haev]; exact loadVal_frame hI.2.2.2.1 hlv
                exact (cmpMemRes_with_flags hmw64 hA.flags_ok hA.flags_lt hsx himmOk hmx himmOk
                  hvarLt himmLt hres hk (by simpa [PArg.gprs] using hreg) hdg hlm rfl).conseq
                  fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                    ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
              · obtain ⟨rb, ri, sc, disp, vb, vi, hk, hrb, hri, hvb, hvi, haev⟩ :=
                  tryAddrZext_ok hA ha₁ hz
                have hlm : loadVal (T.mach.mem s) (.bits m')
                    (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va := by
                  rw [haev]; exact loadVal_frame hI.2.2.2.1 hlv
                exact (cmpMemZextIdxRes_with_flags hmw64 hA.flags_ok hA.flags_lt hsx himmOk hmx
                  himmOk hvarLt himmLt hres hk hrb hri (by simp [PArg.gprs]) hdg hvb hvi hlm
                  rfl).conseq fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                    ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
          · simp at h1
        | _ => simp [hmd] at h1
    · split at h2
      · rcases orElse_eq_some h2 with hwz | h2
        · obtain ⟨⟨c', cl', fl', ex', iz'⟩, hwz', heq⟩ := Option.map_eq_some_iff.mp hwz
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [hev]
          exact (tryWidenZextCmp_ok hA (.var hmx) (.imm (ci.truncate mw)) hdg hwz').conseq
            fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
              ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
        · obtain ⟨rx, hk, hrx, hgx⟩ := tryGpr_ok hA h2
          obtain ⟨⟨c0, cl0⟩, hop, hex⟩ := Option.map_eq_some_iff.mp hk
          simp only [Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, hflEq, hexEq, rfl, rfl, rfl⟩
          rw [hev]
          refine (cmpOpEmptyScr_ok hop (by simpa [PArg.gprs] using hrx) hdg
            (hgx _ _ hmx) rfl).conseq fun s' ⟨hd, hzb, hflC, hm⟩ hfr => ?_
          cases hcmo : T.gpr.cmpFlagsOut? co mw (.gpr rx) (.imm (ci.truncate mw)) pd with
          | none =>
            rw [hcmo] at hflEq hexEq; dsimp only at hflEq hexEq
            subst hflEq
            have hexNone : ex = none := by cases pd <;> simpa using hexEq.symm
            subst hexNone
            exact ⟨hd, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ hh => nomatch hh), hm,
              scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
          | some lf =>
            rw [hcmo] at hflEq hexEq; dsimp only at hflEq hexEq
            rw [← hflEq, ← hexEq]
            have hfl := hflC lf hcmo
            refine ⟨hd, hzb, ⟨hmw64, if lf then va else ci.truncate mw,
              if lf then ci.truncate mw else va, ?_, ?_, ?_, ?_, hfl⟩, ⟨?_, ?_⟩,
              fun cc hcc => ?_, hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
            · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact himmOk
              · exact hmx
            · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact himmOk
              · exact fun v hv => by rw [← (hgx (.bits mw) v hv).2, (hgx (.bits mw) _ hmx).2]
            · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hmx
              · exact himmOk
            · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact fun v hv => by rw [← (hgx (.bits mw) v hv).2, (hgx (.bits mw) _ hmx).2]
              · exact himmOk
            · cases lf <;> simp [hvarLt, himmLt]
            · cases lf <;> simp [hvarLt, himmLt]
            · cases pd <;> simp at hcc
              have hf := hfl (if lf then co else co.swap) cc (by simp) hcc
              rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]
      · simp at h2
  unfold tryExtCmp at h
  cases hdef : st.defs.find? t with
  | none => simp [hdef] at h
  | some df =>
    cases df with
    | sextVar mw nw x =>
      simp only [hdef] at h
      split at h
      · simp at h
      · rename_i hgd
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq,
          beq_iff_eq] at hgd
        obtain ⟨⟨⟨⟨rfl, hm0⟩, hmn⟩, hco⟩, hci⟩ := hgd
        obtain ⟨-, -, -, hfun⟩ := hA.defs t _ hdef
        obtain ⟨va, hmx, rfl⟩ := hfun vt hmt
        exact run_ok hmn va (cmpOp_evalBits_signExtend hm0 hmn hco va ci hci) hmx
          (by
            cases pd <;> cases hmd : st.memDefs.find? x
            all_goals (try rw [hmd] at h); dsimp only at h ⊢; exact h)
    | zextVar mw nw x =>
      simp only [hdef] at h
      split at h
      · simp at h
      · rename_i hgd
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq,
          beq_iff_eq] at hgd
        obtain ⟨⟨⟨⟨rfl, _⟩, hmn⟩, hco⟩, hci⟩ := hgd
        obtain ⟨-, -, -, hfun⟩ := hA.defs t _ hdef
        obtain ⟨va, hmx, rfl⟩ := hfun vt hmt
        exact run_ok hmn va (cmpOp_evalBits_zeroExtend hmn hco va ci hci) hmx
          (by
            cases pd <;> cases hmd : st.memDefs.find? x
            all_goals (try rw [hmd] at h); dsimp only at h ⊢; exact h)
    | _ => simp [hdef] at h

private theorem tryCmpMemVarAddrScr_with_flags {zl : Bool} {G : VCtx} {nv w x k : Nat} {co : CmpOp}
    (hw : w ≤ 64) {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {vx : BitVec w} {other₁ : Arg Val (.bits w)} {other : Arg VNat (.bits w)}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hmx : ⟨.bits w, vx, x⟩ ∈ G)
    (hrel : ArgRel G (.bits w) other₁ other) (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : ((tryCmpMemVarAddrScr T.toIsa st co w x other pd).map fun p =>
      let r := match toSymArg T.toIsa (.bits w) other with
        | some sb => cmpMemRes T.toIsa st co w (.var x) sb pd p.1 p.2.1
        | none => (p.1, p.2.1, killFlags T.toIsa p.2.1 st.flags, none)
      (r.1, r.2.1, r.2.2.1, r.2.2.2, p.2.2.1, p.2.2.2)) =
      some (c, clob, flPost, ex, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
        ((T.gpr.zeroExtBoolCmp && match toSymArg T.toIsa (.bits w) other with
          | some _ => (T.gpr.cmpMemFlagsOut? co pd).isNone
          | none => true) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits
            vx other₁.val)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vx other₁.val) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
      post := by
  obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hmap
  rcases hmap with ⟨hc0, hcl0, hfl0, hex0, hscr0, hsa0⟩
  rw [hscr0, hsa0] at hcmv
  have hmap4 : (match toSymArg T.toIsa (.bits w) other with
      | some sb => cmpMemRes T.toIsa st co w (.var x) sb pd c0 cl0
      | none => (c0, cl0, killFlags T.toIsa cl0 st.flags, none)) = (c, clob, flPost, ex) :=
    Prod.ext hc0 (Prod.ext hcl0 (Prod.ext hfl0 hex0))
  unfold tryCmpMemVarAddrScr at hcmv
  cases hmd : st.memDefs.find? x with
  | none => simp [hmd] at hcmv
  | some p =>
    rcases p with ⟨tm, addr⟩
    cases tm with
    | bits w' =>
      simp only [hmd] at hcmv
      split at hcmv
      · rename_i heq
        have hw' : w' = w := Nat.beq_eq.mp heq
        subst hw'
        obtain ⟨-, hlv0⟩ := hM x (.bits w') addr hmd
        obtain ⟨a₁, ha₁, hlv⟩ := hlv0 vx hmx
        obtain ⟨pb, hk2, hpb, -, hphp⟩ := tryArg_ok hA hrel hcmv
        have hsx : SymBits G w' vx (.var x) := fun v hv => hA.ctx_uniq hv hmx
        have hsx_lt : symArgScopeOk nv (.var x) = true := by
          simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmx
        have runScr :
            T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
              (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
                (T.gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
                  AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vx other₁.val)) ∧
                (∀ lf, T.gpr.cmpMemFlagsOut? co pd = some lf →
                  FlagCmpOk T.mach T.gpr s' (if lf then vx else other₁.val)
                    (if lf then other₁.val else vx) false) ∧
                T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
                ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
              post →
            T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
              (fun s' =>
                T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
                ((T.gpr.zeroExtBoolCmp && match toSymArg T.toIsa (.bits w') other with
                  | some _ => (T.gpr.cmpMemFlagsOut? co pd).isNone
                  | none => true) = true →
                  ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits
                    vx other₁.val)) ∧
                FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
                (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vx other₁.val) ∧
                T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
                ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
              post := by
          intro hAll
          cases hsb : toSymArg T.toIsa (.bits w') other with
          | none =>
            rw [hsb] at hmap4; dsimp only at hmap4
            simp only [Prod.mk.injEq] at hmap4; rcases hmap4 with ⟨rfl, rfl, rfl, rfl⟩
            refine hAll.conseq fun s' ⟨hd, hzx, _, hm, hscr, hsa⟩ hfr => ?_
            refine ⟨hd, (fun hz rd hdr => hzx (Bool.and_eq_true _ _ |>.mp hz).1 rd hdr),
              hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ h => nomatch h), hm, hscr, hsa⟩
          | some sb =>
            rw [hsb] at hmap4; dsimp only at hmap4 ⊢
            have hsb_ok := tryArg_bits_det hA hw hrel hcmv hsb
            have hsb_lt := symArgScopeOk_of_argRel hA.ctx_lt hrel hsb
            have hcm_eq : c0 = c ∧ cl0 = clob := by
              unfold cmpMemRes at hmap4; split at hmap4 <;> simp only [Prod.mk.injEq] at hmap4 <;>
                exact ⟨hmap4.1, hmap4.2.1⟩
            rcases hcm_eq with ⟨rfl, rfl⟩
            have hsb_at := symValAt_of_toSymArg (T := T) hw hrel hsb
            exact cmpMemAnyRes_scr_with_flags hw hA.flags_ok hA.flags_lt hsx hsb_ok hmx hsb_at
              hsx_lt hsb_lt hmap4 hAll
        have runPlain : scrOut = [] → saOut = none →
            T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
              (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
                T.mach.mem s' = T.mach.mem s) post →
            (T.gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
              T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
                (fun s' => AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vx other₁.val) ∧
                  T.mach.mem s' = T.mach.mem s) post) →
            (∀ lf, T.gpr.cmpMemFlagsOut? co pd = some lf →
              T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
                (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
                  FlagCmpOk T.mach T.gpr s' (if lf then vx else other₁.val)
                    (if lf then other₁.val else vx) false ∧
                  T.mach.mem s' = T.mach.mem s) post) →
            T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
              (fun s' =>
                T.mach.PDstHolds s' .bool pd (co.evalBits vx other₁.val) ∧
                ((T.gpr.zeroExtBoolCmp && match toSymArg T.toIsa (.bits w') other with
                  | some _ => (T.gpr.cmpMemFlagsOut? co pd).isNone
                  | none => true) = true →
                  ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits
                    vx other₁.val)) ∧
                FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
                (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vx other₁.val) ∧
                T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
                ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
              post := by
          rintro rfl rfl hPl hZx hFl
          cases hsb : toSymArg T.toIsa (.bits w') other with
          | none =>
            rw [hsb] at hmap4; dsimp only at hmap4
            simp only [Prod.mk.injEq] at hmap4; rcases hmap4 with ⟨rfl, rfl, rfl, rfl⟩
            by_cases hz : T.gpr.zeroExtBoolCmp = true
            · cases pd with
              | flag _ | vec _ =>
                refine hPl.conseq fun s' ⟨hd, hm⟩ hfr =>
                  ⟨hd, (fun _ _ h => by cases h),
                    hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ h => nomatch h), hm,
                    scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
              | gpr rd =>
                refine (hZx hz rd rfl).conseq fun s' ⟨hd, hm⟩ hfr =>
                  ⟨hd.toGprHolds, (fun _ _ h => by cases h; exact hd),
                    hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ h => nomatch h), hm,
                    scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
            · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
              refine hPl.conseq fun s' ⟨hd, hm⟩ hfr =>
                ⟨hd, (fun hz' => by simp [hzf] at hz'),
                  hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ h => nomatch h), hm,
                  scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
          | some sb =>
            rw [hsb] at hmap4; dsimp only at hmap4 ⊢
            have hsb_ok := tryArg_bits_det hA hw hrel hcmv hsb
            have hsb_lt := symArgScopeOk_of_argRel hA.ctx_lt hrel hsb
            have hcm_eq : c0 = c ∧ cl0 = clob := by
              unfold cmpMemRes at hmap4; split at hmap4 <;> simp only [Prod.mk.injEq] at hmap4 <;>
                exact ⟨hmap4.1, hmap4.2.1⟩
            rcases hcm_eq with ⟨rfl, rfl⟩
            have hsb_at := symValAt_of_toSymArg (T := T) hw hrel hsb
            exact (cmpMemAnyRes_with_flags hw hA.flags_ok hA.flags_lt hsx hsb_ok hmx hsb_at
              hsx_lt hsb_lt hmap4 hPl hZx hFl).conseq fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
        rcases orElse_eq_some hk2 with hk2a | hk2
        · obtain ⟨fn, hfn, hk2a⟩ := Option.bind_eq_some_iff.mp hk2a
          obtain ⟨aa, hk3, hreg, hev⟩ := tryAddr_ok hA ha₁ hk2a
          have hlm : loadVal (T.mach.mem s) (.bits w') (aa.eval (T.mach.getGpr s)) = some vx := by
            rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
          have harg := fun r hr => (List.mem_append.mp hr).elim (hreg r) (hpb r)
          exact runScr (T.gprSpecExt.cmpMemAddrScr_spec hfn hk3 harg hdg
            hA.scrConsts_ok hA.scrAddr_ok hlm hphp)
        rcases orElse_eq_some hk2 with hk2z | hfb
        · obtain ⟨fn, hfn, hk2z⟩ := Option.bind_eq_some_iff.mp hk2z
          obtain ⟨rb, ri, sc, disp, vb, vi, hk3, hrb, hri, hvb, hvi, hev⟩ :=
            tryAddrZext_ok hA ha₁ hk2z
          have hlm : loadVal (T.mach.mem s) (.bits w')
              (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
            rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
          exact runScr (T.gprSpecExt.cmpMemZextIdxAddrScr_spec hfn hk3 hrb hri hpb hdg
            hA.scrConsts_ok hA.scrAddr_ok hvb hvi hlm hphp)
        · obtain ⟨⟨c', cl'⟩, hfb', rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfb
          rcases orElse_eq_some hfb' with hk2a | hk2z
          · obtain ⟨aa, hk3, hreg, hev⟩ := tryAddr_ok hA ha₁ hk2a
            have hlm : loadVal (T.mach.mem s) (.bits w') (aa.eval (T.mach.getGpr s)) = some vx := by
              rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
            have harg := fun r hr => (List.mem_append.mp hr).elim (hreg r) (hpb r)
            exact runPlain rfl rfl (T.gprSpec.cmpMem_spec hk3 harg hdg hlm hphp)
              (fun hz rd hdr => by
                subst hdr
                exact T.gprSpec.cmpMem_zext hz hk3 harg (hdg rd (by simp [PDst.gprs])) hlm hphp)
              (fun lf hcmo => T.gprSpec.cmpMem_flags_spec hcmo hk3 harg hdg hlm hphp)
          · obtain ⟨rb, ri, sc, disp, vb, vi, hk3, hrb, hri, hvb, hvi, hev⟩ :=
              tryAddrZext_ok hA ha₁ hk2z
            have hlm : loadVal (T.mach.mem s) (.bits w')
                (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
              rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
            exact runPlain rfl rfl
              (T.gprSpecExt.cmpMemZextIdx_spec hk3 hrb hri hpb hdg hvb hvi hlm hphp)
              (fun hz rd hdr => by
                subst hdr
                exact T.gprSpecExt.cmpMemZextIdx_zext hz hk3 hrb hri hpb
                  (hdg rd (by simp [PDst.gprs])) hvb hvi hlm hphp)
              (fun lf hcmo =>
                T.gprSpecExt.cmpMemZextIdx_flags_spec hcmo hk3 hrb hri hpb hdg hvb hvi hlm hphp)
      · simp at hcmv
    | _ => simp [hmd] at hcmv

private theorem tryExtCmp2_ok {zl : Bool} {G : VCtx} {nv w tx ty k : Nat} {vh : VariantHint}
    {co : CmpOp} (hw : w ≤ 64) {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {vtx vty : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive}
    {clob : FlagMask} {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs)
    (hmtx : ⟨.bits w, vtx, tx⟩ ∈ G) (hmty : ⟨.bits w, vty, ty⟩ ∈ G)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryExtCmp2 T.toIsa st vh co w tx ty pd =
      some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' =>
        T.mach.PDstHolds s' .bool pd (co.evalBits vtx vty) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vtx vty)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vtx vty) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
        post := by
  have run_ok : ∀ {mw x y} (hmw : mw < w) (vx vy : BitVec mw)
      (hev : co.evalBits vtx vty = co.evalBits vx vy)
      (hmx : ⟨.bits mw, vx, x⟩ ∈ G) (hmy : ⟨.bits mw, vy, y⟩ ∈ G),
      let cmpGprMem : CmpOp → Nat → Nat →
          Option (List T.Directive × FlagMask × Option FlagFact × Option T.Cond × Bool ×
            List (T.Reg × BitVec 64) × Option (ScrAddr T.Reg)) := fun co' a b =>
        (tryCmpMemVarAddrScr T.toIsa st co' mw a (.var b) pd).map fun p =>
          let r := cmpMemRes T.toIsa st co' mw (.var a) (.var b) pd p.1 p.2.1
          (r.1, r.2.1, r.2.2.1, r.2.2.2,
            T.gpr.zeroExtBoolCmp && (T.gpr.cmpMemFlagsOut? co' pd).isNone, p.2.2.1, p.2.2.2)
      (cmpGprMem co x y <|> cmpGprMem co.swap y x <|>
       (if T.toIsa.supportsTestFuse then
         (tryWidenZextCmp T.toIsa st vh co mw (.var x) (.var y) pd).map (fun r =>
           (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, [], none)) <|>
         tryGpr T.toIsa st.regs (.var x) fun rx =>
           tryGpr T.toIsa st.regs (.var y) fun ry =>
             (cmpOpEmptyScr T.toIsa vh co mw (.gpr rx) (.gpr ry) pd).map fun p =>
               let lf? := T.gpr.cmpFlagsOut? co mw (.gpr rx) (.gpr ry) pd
               let fl := match lf? with
                 | some lf =>
                   some (.cmp mw (if lf then .var x else .var y)
                                 (if lf then .var y else .var x) false)
                 | none => killFlags T.toIsa p.2 st.flags
               let ex := match pd with
                 | .gpr _ => lf?.bind fun lf => T.gpr.condOfCmp? (if lf then co else co.swap)
                 | _ => none
               (p.1, p.2, fl, ex, zeroExtCmpEff T.toIsa co mw (.gpr rx) (.gpr ry) pd,
                 [], none)
        else none)) = some (c, clob, flPost, ex, isZ, scrOut, saOut) →
      T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
        (fun s' =>
          T.mach.PDstHolds s' .bool pd (co.evalBits vtx vty) ∧
          (isZ = true → ∀ rd, pd = .gpr rd →
            AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vtx vty)) ∧
          FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
          (∀ cc, ex = some cc → T.mach.evalCond s' cc = co.evalBits vtx vty) ∧
          T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
          ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s')
        post := by
    intro mw x y hmw vx vy hev hmx hmy cmpGprMem hr
    have hmw64 : mw ≤ 64 := Nat.le_of_lt (Nat.lt_of_lt_of_le hmw hw)
    have hvarLtX : symArgScopeOk nv (.var x) = true := by
      simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmx
    have hvarLtY : symArgScopeOk nv (.var y) = true := by
      simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmy
    rcases orElse_eq_some hr with h1 | h12
    · obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp h1
      simp only [Prod.mk.injEq] at hmap
      rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, rfl, rfl⟩
      rw [hev]
      exact tryCmpMemVarAddrScr_with_flags hmw64 hA hI hM hmx (.var hmy) hdg
        (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
          Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
            (Prod.ext hexEq (Prod.ext rfl rfl))))⟩)
    rcases orElse_eq_some h12 with h2 | h3
    · obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp h2
      simp only [Prod.mk.injEq] at hmap
      rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, rfl, rfl⟩
      rw [hev, ← CmpOp.swap_evalBits]
      exact tryCmpMemVarAddrScr_with_flags hmw64 hA hI hM hmy (.var hmx) hdg
        (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
          Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
            (Prod.ext hexEq (Prod.ext rfl rfl))))⟩)
    · split at h3; · cases orElse_eq_some h3 with
      | inl hwz =>
        obtain ⟨⟨c', cl', fl', ex', iz'⟩, hwz', heq⟩ := Option.map_eq_some_iff.mp hwz
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hev]
        exact (tryWidenZextCmp_ok hA (.var hmx) (.var hmy) hdg hwz').conseq
          fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
            ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
      | inr hgp =>
        obtain ⟨rx, hk1, hrx, hgx⟩ := tryGpr_ok hA hgp
        obtain ⟨ry, hk2, hry, hgy⟩ := tryGpr_ok hA hk1
        obtain ⟨⟨c0, cl0⟩, hop, hex⟩ := Option.map_eq_some_iff.mp hk2
        simp only [Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl, hflEq, hexEq, rfl, rfl, rfl⟩
        rw [hev]
        have hxy : ∀ r ∈ (PArg.gpr rx : PArg T.Reg T.VReg T.Cond (.bits mw)).gprs ++
            (PArg.gpr ry : PArg T.Reg T.VReg T.Cond (.bits mw)).gprs,
            r ∉ T.frame.scratch := fun r hr => by
          simp only [PArg.gprs, List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
        refine (cmpOpEmptyScr_ok hop hxy hdg (hgx _ _ hmx) (hgy _ _ hmy)).conseq
          fun s' ⟨hd, hzb, hflC, hm⟩ hfr => ?_
        cases hcmo : T.gpr.cmpFlagsOut? co mw (.gpr rx) (.gpr ry) pd with
        | none =>
          rw [hcmo] at hflEq hexEq; dsimp only at hflEq hexEq
          subst hflEq
          have hexNone : ex = none := by cases pd <;> simpa using hexEq.symm
          subst hexNone
          exact ⟨hd, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ hh => nomatch hh),
            hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
        | some lf =>
          rw [hcmo] at hflEq hexEq; dsimp only at hflEq hexEq
          rw [← hflEq, ← hexEq]
          have hfl := hflC lf hcmo
          refine ⟨hd, hzb, ⟨hmw64, if lf then vx else vy, if lf then vy else vx, ?_, ?_, ?_, ?_,
            hfl⟩, ⟨?_, ?_⟩, fun cc hcc => ?_, hm, scrOk_nil _ _ _,
            by simp [killScrAddr, ScrAddrOk]⟩
          · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact hmy
            · exact hmx
          · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact fun v hv => by rw [← (hgy (.bits mw) v hv).2, (hgy (.bits mw) _ hmy).2]
            · exact fun v hv => by rw [← (hgx (.bits mw) v hv).2, (hgx (.bits mw) _ hmx).2]
          · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact hmx
            · exact hmy
          · cases lf <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact fun v hv => by rw [← (hgx (.bits mw) v hv).2, (hgx (.bits mw) _ hmx).2]
            · exact fun v hv => by rw [← (hgy (.bits mw) v hv).2, (hgy (.bits mw) _ hmy).2]
          · cases lf <;> simp [hvarLtX, hvarLtY]
          · cases lf <;> simp [hvarLtX, hvarLtY]
          · cases pd <;> simp at hcc
            have hf := hfl (if lf then co else co.swap) cc (by simp) hcc
            rw [hf]; cases lf <;> simp [CmpOp.swap_evalBits]
      · simp at h3
  unfold tryExtCmp2 at h
  cases hdx : st.defs.find? tx with
  | none => simp [hdx] at h
  | some dfx =>
    cases hdy : st.defs.find? ty with
    | none => simp [hdx, hdy] at h
    | some dfy =>
      rw [hdx, hdy] at h
      cases dfx <;> cases dfy <;> try (simp at h; done)
      · dsimp only at h; split at h; · simp at h
        rename_i hgd
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq,
          Nat.blt_eq] at hgd
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hm0⟩, hmn⟩, hco⟩ := hgd
        obtain ⟨-, -, -, hfx⟩ := hA.defs tx _ hdx
        obtain ⟨-, -, -, hfy⟩ := hA.defs ty _ hdy
        obtain ⟨vx, hmx, rfl⟩ := hfx vtx hmtx
        obtain ⟨vy, hmy, rfl⟩ := hfy vty hmty
        exact run_ok hmn vx vy (cmpOp_evalBits_signExtend_both hm0 hmn hco vx vy) hmx hmy
          (by cases pd <;> dsimp only at h ⊢ <;> exact h)
      · dsimp only at h; split at h; · simp at h
        rename_i hgd
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq,
          Nat.blt_eq] at hgd
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hmn⟩, hco⟩ := hgd
        obtain ⟨-, -, -, hfx⟩ := hA.defs tx _ hdx
        obtain ⟨-, -, -, hfy⟩ := hA.defs ty _ hdy
        obtain ⟨vx, hmx, rfl⟩ := hfx vtx hmtx
        obtain ⟨vy, hmy, rfl⟩ := hfy vty hmty
        exact run_ok hmn vx vy (cmpOp_evalBits_zeroExtend_both hmn hco vx vy) hmx hmy
          (by cases pd <;> dsimp only at h ⊢ <;> exact h)

/-- `asShiftOf?` soundness: `t` is `sh.eval src k` for the recorded source `src`. -/
theorem asShiftOf?_ok {G : VCtx} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {w t src k : Nat} {sh : AluShift}
    (h : asShiftOf? defs w t = some (src, sh, k)) {vt : BitVec w} (ht : ⟨.bits w, vt, t⟩ ∈ G) :
    ∃ vs : BitVec w, ⟨.bits w, vs, src⟩ ∈ G ∧ vt = sh.eval vs k := by
  unfold asShiftOf? at h
  cases hd : defs.find? t with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h
    have hok := hdefs t d hd
    cases d with
    | scaleOff x k0 d0 =>
      dsimp only at h; split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨vi, hi, hv⟩ := hok vt ht
        exact ⟨vi, hi, by simp [hv, AluShift.eval]⟩
      · cases h
    | shlVarImm w' x k0 =>
      dsimp only at h; split at h
      · rename_i hc; obtain rfl := Nat.beq_eq.mp hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨vi, hi, hv⟩ := hok.2.2 vt ht
        exact ⟨vi, hi, hv⟩
      · cases h
    | shiftVarImm w' sh0 x k0 =>
      dsimp only at h; split at h
      · rename_i hc; obtain rfl := Nat.beq_eq.mp hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact hok.2.2 vt ht
      · cases h
    | _ => simp at h

private theorem shiftCmpGo_ok {G : VCtx} {nv w k : Nat} {co : CmpOp}
    (hw : w ≤ 64) {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {x y : Nat} {vx vy : BitVec w} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {c0 : List T.Directive} {cl0 : FlagMask} {lhsShift : Bool}
    (hA : Agree T G nv st s σ) (hmx : ⟨.bits w, vx, x⟩ ∈ G) (hmy : ⟨.bits w, vy, y⟩ ∈ G)
    (hdg : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (hgo : shiftCmpGo T.toIsa st co w x y pd = some (c0, cl0, lhsShift)) :
    T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits vx vy) ∧
        ((T.gpr.zeroExtBoolCmp && (T.gpr.shiftCmpFlagsOut? co w lhsShift pd).isNone) = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vx vy)) ∧
        FlagFactOk T G s' (match T.gpr.shiftCmpFlagsOut? co w lhsShift pd with
          | some lf => some (.cmp w (if lf then .var x else .var y)
              (if lf then .var y else .var x) false)
          | none => killFlags T.toIsa cl0 st.flags) ∧
        FlagFactScope nv (match T.gpr.shiftCmpFlagsOut? co w lhsShift pd with
          | some lf => some (.cmp w (if lf then .var x else .var y)
              (if lf then .var y else .var x) false)
          | none => killFlags T.toIsa cl0 st.flags) ∧
        (∀ cc, (match pd with
            | .gpr _ => (T.gpr.shiftCmpFlagsOut? co w lhsShift pd).bind fun lf =>
                T.gpr.condOfCmp? (if lf then co else co.swap)
            | _ => none) = some cc → T.mach.evalCond s' cc = co.evalBits vx vy) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  have hrun : ∀ {ls : Bool} {ra rb : T.Reg} {sh : AluShift} {n : Nat} {va vb : BitVec w},
      ra ∉ T.frame.scratch → rb ∉ T.frame.scratch →
      GprHolds (T.mach.getGpr s ra) (.bits w) va →
      GprHolds (T.mach.getGpr s rb) (.bits w) vb →
      (if ls then sh.eval va n else va) = vx →
      (if ls then vb else sh.eval vb n) = vy →
      T.gpr.shiftCmp co w ra rb sh n ls pd = some (c0, cl0) →
      T.mach.FallsTo T.gpr.condReads host k c0 (pd.gprs ++ T.frame.scratch) [] cl0 s
        (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits vx vy) ∧
          ((T.gpr.zeroExtBoolCmp && (T.gpr.shiftCmpFlagsOut? co w ls pd).isNone) = true →
            ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits vx vy)) ∧
          FlagFactOk T G s' (match T.gpr.shiftCmpFlagsOut? co w ls pd with
            | some lf => some (.cmp w (if lf then .var x else .var y)
                (if lf then .var y else .var x) false)
            | none => killFlags T.toIsa cl0 st.flags) ∧
          FlagFactScope nv (match T.gpr.shiftCmpFlagsOut? co w ls pd with
            | some lf => some (.cmp w (if lf then .var x else .var y)
                (if lf then .var y else .var x) false)
            | none => killFlags T.toIsa cl0 st.flags) ∧
          (∀ cc, (match pd with
              | .gpr _ => (T.gpr.shiftCmpFlagsOut? co w ls pd).bind fun lf =>
                  T.gpr.condOfCmp? (if lf then co else co.swap)
              | _ => none) = some cc → T.mach.evalCond s' cc = co.evalBits vx vy) ∧
          T.mach.mem s' = T.mach.mem s) post := by
    intro ls ra rb sh n va vb hra hrb hva hvb hlhs hrhs hsc
    cases hfl : T.gpr.shiftCmpFlagsOut? co w ls pd with
    | none =>
      by_cases hz : T.gpr.zeroExtBoolCmp = true
      · cases pd with
        | flag _ | vec _ =>
          refine (T.gprSpec.shiftCmp_spec hsc hra hrb hdg hva hvb).conseq
            fun s' ⟨hd, hm⟩ hfr => ?_
          rw [hlhs, hrhs] at hd
          refine ⟨hd, (fun _ _ h => by cases h), hA.flags_ok.kill hfr, hA.flags_lt.kill,
            (fun cc hcc => by cases hcc), hm⟩
        | gpr rd =>
          have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [PDst.gprs])
          refine (T.gprSpec.shiftCmp_zext hz hsc hra hrb hrd hva hvb).conseq
            fun s' ⟨hd, hm⟩ hfr => ?_
          rw [hlhs, hrhs] at hd
          refine ⟨hd.toGprHolds, (fun _ _ h => by cases h; exact hd),
            hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun cc hcc => by simp at hcc), hm⟩
      · have hzf : T.gpr.zeroExtBoolCmp = false := Bool.eq_false_iff.mpr hz
        refine (T.gprSpec.shiftCmp_spec hsc hra hrb hdg hva hvb).conseq fun s' ⟨hd, hm⟩ hfr => ?_
        rw [hlhs, hrhs] at hd
        refine ⟨hd, fun hz' => by simp [hzf] at hz', hA.flags_ok.kill hfr, hA.flags_lt.kill,
          fun cc hcc => by cases pd <;> simp at hcc, hm⟩
    | some lf =>
      refine (T.gprSpec.shiftCmp_flags_spec hfl hsc hra hrb hdg hva hvb).conseq
        fun s' ⟨hd, hfc, hm⟩ _ => ?_
      rw [hlhs, hrhs] at hd hfc
      have hsx : SymBits G w vx (.var x) := fun _ hv => hA.ctx_uniq hv hmx
      have hsy : SymBits G w vy (.var y) := fun _ hv => hA.ctx_uniq hv hmy
      have hltx : symArgScopeOk nv (.var x) = true := by
        simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmx
      have hlty : symArgScopeOk nv (.var y) = true := by
        simp [symArgScopeOk, Nat.ble_eq]; exact hA.ctx_lt _ hmy
      refine ⟨hd, (fun hz' => by simp at hz'),
        ⟨hw, if lf then vx else vy, if lf then vy else vx, ?_, ?_, ?_, ?_, hfc⟩,
        ⟨?_, ?_⟩, fun cc hcc => ?_, hm⟩
      · cases lf <;> first | exact hmy | exact hmx
      · cases lf <;> first | exact hsy | exact hsx
      · cases lf <;> first | exact hmx | exact hmy
      · cases lf <;> first | exact hsx | exact hsy
      · cases lf <;> assumption
      · cases lf <;> assumption
      · cases pd <;> simp at hcc
        have hcc' := hfc (if lf then co else co.swap) cc (by simp) hcc
        rw [hcc']; cases lf <;> simp [CmpOp.swap_evalBits]
  unfold shiftCmpGo at hgo
  rcases orElse_eq_some hgo with h1 | h2
  · obtain ⟨⟨src, sh, n⟩, hsh, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨ra, hra, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨rs, hrs, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨⟨d', cl'⟩, hsc, heq⟩ := Option.map_eq_some_iff.mp h1
    rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨vs, hs, hvy⟩ := asShiftOf?_ok hA.defs hsh hmy
    obtain ⟨hra_s, hra_g⟩ := findGprFor_ok hA hra
    obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
    exact hrun (ls := false) hra_s hrs_s (hra_g _ _ hmx) (hrs_g _ _ hs) rfl hvy.symm hsc
  · obtain ⟨⟨src, sh, n⟩, hsh, h2⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨ra, hra, h2⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rs, hrs, h2⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨⟨d', cl'⟩, hsc, heq⟩ := Option.map_eq_some_iff.mp h2
    rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨vs, hs, hvx⟩ := asShiftOf?_ok hA.defs hsh hmx
    obtain ⟨hra_s, hra_g⟩ := findGprFor_ok hA hra
    obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
    exact hrun (ls := true) hrs_s hra_s (hrs_g _ _ hs) (hra_g _ _ hmy) hvx.symm rfl hsc

theorem tryFuseCmp_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryFuseCmp T.toIsa st vh code args dsts =
      some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases code with
  | cmp co ty mty hm =>
    cases ty with
    | bits w =>
      cases mty with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩
        rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases dsts with ⟨pd, ⟨⟩⟩
        cases hargs with | cons ha hb => cases hb with | cons hb _ =>
        have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
          hdg r (by simpa [tupDstGprs] using hr)
        have hP : P (co.evalBits a₁.val b₁.val, ()) := by
          simpa [OpCode.wp_cmp, vals, liftCmp] using hwp
        have wrap : ∀ {bval : Bool}, bval = co.evalBits a₁.val b₁.val →
            T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
              (fun s' => T.mach.PDstHolds s' .bool pd bval ∧
                (isZ = true → ∀ rd, pd = .gpr rd →
                  AbiGprHolds (T.mach.getGpr s' rd) .bool bval) ∧
                FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
                (∀ cc, ex = some cc → T.mach.evalCond s' cc = bval) ∧
                T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
                ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
                  (killScrAddr pd.gprs saOut) s') post →
            T.mach.FallsTo T.gpr.condReads host k c
              (tupDstGprs (ts := [.bool]) (pd, ()) ++ T.frame.scratch) [] clob s
              (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') (as := [.bool]) (pd, ()) rvs ∧
                  (isZ = true → ∀ {t0} {ht : [Ty.bool] = [t0]} {rd},
                    @Eq (Tup (PDst T.Reg T.VReg T.Cond) [Ty.bool]) (pd, ()) (ht ▸ (.gpr rd, ())) →
                    AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
                  (∀ cc, ex = some cc → ∃ (ht : [Ty.bool] = [.bool]) (b : Bool),
                    rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
                FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
                T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
                ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
                  (killScrAddr (tupDstGprs (ts := [.bool]) (pd, ())) saOut) s') post := by
          intro bval heq hft hc hkont
          refine hft hc fun s' ⟨hd, hzb, hfo, hfl, hex, hms, hscr, hsa⟩ hfr =>
            hkont s' ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP, .cons (heq ▸ hd) .nil,
              (fun hiz {t0} ht {rd} hrd => by
                obtain rfl : Ty.bool = t0 := (List.cons.inj ht).1
                have hpd : pd = .gpr rd := (Prod.mk.inj hrd).1
                exact heq ▸ hzb hiz rd hpd),
              fun cc hcc => ⟨rfl, _, rfl, heq ▸ hex cc hcc⟩⟩, hfo, hfl, hms, hscr, by
                simpa [tupDstGprs] using hsa⟩
              (by simpa [tupDstGprs] using hfr)
        unfold tryFuseCmp at h
        dsimp only at h
        split at h
        · simp at h
        rename_i hwn
        have hw : w ≤ 64 := Nat.ble_eq.mp (by simpa using hwn)
        rcases orElse_eq_some h with ht | h
        · split at ht
          · rename_i hco
            have hcoEq : (if co == .ne then CmpOp.ne else CmpOp.eq) = co := by
              cases co <;> simp at hco ⊢
            obtain ⟨⟨c0, cl0⟩, ht', he⟩ := Option.map_eq_some_iff.mp ht
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases a with
            | var t =>
              cases b with
              | imm c0 =>
                dsimp only at ht'
                split at ht'
                · rename_i hc0
                  have hc0' : c0 = 0#w := beq_iff_eq.mp hc0
                  cases ha with | var hmt => cases hb with | imm =>
                  refine wrap ?_
                    ((tryTestFuse_ok hA hI hM hmt hdg1 ht').conseq
                      fun s' ⟨h1, hzb, h2, h3⟩ hfr =>
                        ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                          scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩)
                  rw [hcoEq, hc0']; rfl
                · simp at ht'
              | var _ => simp at ht'
            | imm c0 =>
              cases b with
              | var t =>
                dsimp only at ht'
                split at ht'
                · rename_i hc0
                  have hc0' : c0 = 0#w := beq_iff_eq.mp hc0
                  cases ha with | imm => cases hb with | var hmt =>
                  refine wrap ?_
                    ((tryTestFuse_ok hA hI hM hmt hdg1 ht').conseq
                      fun s' ⟨h1, hzb, h2, h3⟩ hfr =>
                        ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                          scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩)
                  rw [hcoEq, ← CmpOp.swap_evalBits]
                  cases co <;> simp [CmpOp.swap, hc0'] at hco ⊢
                · simp at ht'
              | imm _ => simp at ht'
          · simp at ht
        rcases orElse_eq_some h with he | hm'
        · cases a with
          | var t =>
            cases b with
            | imm ci =>
              cases ha with | var hmt => cases hb with | imm =>
              exact wrap rfl (tryExtCmp_ok hw hA hI hM hmt hdg1 he)
            | var t2 =>
              cases ha with | var hmt1 => cases hb with | var hmt2 =>
              exact wrap rfl (tryExtCmp2_ok hw hA hI hM hmt1 hmt2 hdg1 he)
          | imm ci =>
            cases b with
            | var t =>
              cases ha with | imm => cases hb with | var hmt =>
              exact wrap (CmpOp.swap_evalBits co _ _) (tryExtCmp_ok hw hA hI hM hmt hdg1 he)
            | imm _ => simp at he
        · rcases orElse_eq_some hm' with hm | hsw
          · rcases orElse_eq_some hm with hm1 | hm2
            · cases a with
              | var x =>
                cases ha with | var hmx =>
                obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp hm1
                simp only [Prod.mk.injEq] at hmap
                rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, hscrEq, hsaEq⟩
                exact wrap rfl (tryCmpMemVarAddrScr_with_flags hw hA hI hM hmx hb hdg1
                  (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
                    Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
                      (Prod.ext hexEq (Prod.ext hscrEq hsaEq))))⟩))
              | imm _ => simp at hm1
            · cases b with
              | var y =>
                cases hb with | var hmy =>
                obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp hm2
                simp only [Prod.mk.injEq] at hmap
                rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, hscrEq, hsaEq⟩
                exact wrap (CmpOp.swap_evalBits co _ _)
                  (tryCmpMemVarAddrScr_with_flags hw hA hI hM hmy ha hdg1
                    (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
                      Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
                        (Prod.ext hexEq (Prod.ext hscrEq hsaEq))))⟩))
              | imm _ => simp at hm2
          · rcases orElse_eq_some hsw with hs | hwz
            · cases a with
              | var x =>
                cases b with
                | var y =>
                  cases ha with | var hmx => cases hb with | var hmy =>
                  obtain ⟨⟨c0, cl0, lhsShift⟩, hgo, hmap⟩ := Option.map_eq_some_iff.mp hs
                  simp only [Prod.mk.injEq] at hmap
                  rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  refine wrap rfl ?_
                  dsimp only [Arg.val]
                  cases pd <;> exact (shiftCmpGo_ok hw hA hmx hmy hdg1 hgo).conseq
                    fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                      ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
                | imm _ => simp at hs
              | imm _ => simp at hs
            · obtain ⟨⟨c', cl', fl', ex', iz'⟩, hwz', heq⟩ := Option.map_eq_some_iff.mp hwz
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact wrap rfl ((tryWidenZextCmp_ok hA ha hb hdg1 hwz').conseq
                fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                  ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩)
      | _ => simp [tryFuseCmp] at h
    | _ => simp [tryFuseCmp] at h
  | _ => simp [tryFuseCmp] at h

theorem signExtend_setWidth_le {w n : Nat} (x : BitVec w) (hn : n ≤ 64) :
    (x.signExtend 64).setWidth n = x.signExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

theorem tryLoadSext_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryLoadSext T.toIsa st vh code args dsts = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases code <;> try (simp [tryLoadSext] at h; done)
  rename_i m0 n0
  rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
  cases a with
  | imm _ => simp [tryLoadSext] at h
  | var x =>
    cases d0 with
    | vec _ => simp [tryLoadSext] at h
    | gpr rd =>
      simp only [tryLoadSext] at h
      cases hmd : st.memDefs.find? x with
      | none => simp [hmd] at h
      | some p =>
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bits m' =>
          simp only [hmd] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
            obtain ⟨rfl, hn⟩ := hcond
            rcases args₁ with ⟨a₁, ⟨⟩⟩
            cases hargs with
            | cons ha₁ _ =>
              cases ha₁ with
              | var hmx =>
                rename_i vx
                obtain ⟨-, hlv0⟩ := hM x (.bits m') addr hmd
                obtain ⟨b₁, hb₁, hlv⟩ := hlv0 vx hmx
                have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
                simp only [OpCode.wp, vals, Arg.val] at hwp
                rcases orElse_eq_some h with hta | h
                · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp hta
                  obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA hb₁ hta
                  have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                      some vx := by rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                  refine fun hinf kont => T.gprSpecExt.loadSextAddrScr_spec hfn hk1 hrd hreg
                    hA.scrConsts_ok hA.scrAddr_ok hlm hinf fun s' ⟨hg, hm, hscr, hsa⟩ hfr =>
                    kont s' ⟨⟨(vx.signExtend n0, ()), hwp.2,
                      TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                      hm, hscr, by simpa [tupDstGprs] using hsa⟩ ?_
                  simpa [tupDstGprs] using hfr
                rcases orElse_eq_some h with htz | hfb
                · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp htz
                  obtain ⟨rb, ri, sc, disp, vb, vi, hk1, hrb, hri, hvb, hvi, hev⟩ :=
                    tryAddrZext_ok hA hb₁ htz
                  have hlm : loadVal (T.mach.mem s) (.bits m')
                      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
                    rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                  refine fun hinf kont => T.gprSpecExt.loadSextZextIdxAddrScr_spec hfn hk1 hrd
                    hrb hri hA.scrConsts_ok hA.scrAddr_ok hvb hvi hlm hinf
                    fun s' ⟨hg, hm, hscr, hsa⟩ hfr =>
                    kont s' ⟨⟨(vx.signExtend n0, ()), hwp.2,
                      TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                      hm, hscr, by simpa [tupDstGprs] using hsa⟩ ?_
                  simpa [tupDstGprs] using hfr
                · obtain ⟨⟨c', cl'⟩, hfb', rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfb
                  rcases orElse_eq_some hfb' with hta | htz
                  · obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA hb₁ hta
                    have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                        some vx := by rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                    refine fun hinf kont => T.gprSpec.loadSext_spec hk1 hrd hreg hlm hinf
                      fun s' ⟨hg, hm⟩ hfr => kont s' ⟨⟨(vx.signExtend n0, ()), hwp.2,
                        TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                        hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩ ?_
                    simpa [tupDstGprs] using hfr
                  · obtain ⟨rb, ri, sc, disp, vb, vi, hk1, hrb, hri, hvb, hvi, hev⟩ :=
                      tryAddrZext_ok hA hb₁ htz
                    have hlm : loadVal (T.mach.mem s) (.bits m')
                        (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
                      rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                    refine fun hinf kont => T.gprSpec.loadSextZextIdx_spec hk1 hrd hrb hri hvb hvi
                      hlm hinf fun s' ⟨hg, hm⟩ hfr => kont s' ⟨⟨(vx.signExtend n0, ()), hwp.2,
                        TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                        hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩ ?_
                    simpa [tupDstGprs] using hfr
          · simp at h
        | _ => simp [hmd] at h

private theorem normCmpOp_cmp (I : Isa) (co : CmpOp) (n : Nat) (hpf : Ty.bool = (Ty.bits n).mask)
    (a b : Arg VNat (Ty.bits n)) (pd : PDst I.Reg I.VReg I.Cond Ty.bool) :
    normCmpOp (I := I) { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } (pd, ()) =
    let (co', a', b') := normCmpExpr co n a b
    let ok := match pd with
      | .gpr _ => true
      | .flag cd => I.gpr.condOfCmp? co' == some cd
      | .vec _ => false
    if ok then { code := .cmp co' (.bits n) .bool hpf, args := (a', b', ()) }
    else { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } := rfl

theorem normCmpOp_ok {G : VCtx} {ts sig : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hargs : TRel (ArgRel G) args₁ args) (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) :
    ∃ op₁N : Op Val ts,
      OpRel G op₁N (normCmpOp (I := T.toIsa) { code := code, args := args } dsts) ∧
      ∀ Q : Tup Val ts → Prop, code.wp (vals args₁) Q → op₁N.wp Q := by
  cases ts with
  | nil => exact ⟨{ code := code, args := args₁ }, OpRel.mk code hargs, fun _ h => h⟩
  | cons t0 ts0 =>
    cases ts0 with
    | cons _ _ =>
      cases t0 <;>
        exact ⟨{ code := code, args := args₁ }, OpRel.mk code hargs, fun _ h => h⟩
    | nil =>
      cases t0 with
      | bits _ | float _ | pair _ _ =>
        exact ⟨{ code := code, args := args₁ }, OpRel.mk code hargs, fun _ h => h⟩
      | bool =>
        cases code
        case cmp co ty hpf =>
          cases ty with
          | float _ | bool | pair _ _ =>
            exact ⟨{ code := .cmp co _ .bool hpf, args := args₁ }, OpRel.mk _ hargs, fun _ h => h⟩
          | bits n =>
            rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
            rcases dsts with ⟨pd, ⟨⟩⟩
            cases hargs with | cons ha hb => cases hb with | cons hb _ =>
            have keepCmp : ∃ op₁N : Op Val [.bool],
                OpRel G op₁N { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } ∧
                ∀ Q : Tup Val [.bool] → Prop,
                  (OpCode.cmp co (.bits n) .bool hpf).wp (vals (a₁, b₁, ())) Q → op₁N.wp Q :=
              ⟨{ code := .cmp co (.bits n) .bool hpf, args := (a₁, b₁, ()) },
                .mk (.cmp co (.bits n) .bool hpf) (.cons ha (.cons hb .nil)), fun _ h => h⟩
            cases a with
            | var t =>
              cases b with
              | var y =>
                cases pd with
                | gpr _ | vec _ => rw [normCmpOp_cmp]; exact keepCmp
                | flag cd =>
                  rw [normCmpOp_cmp]
                  dsimp only [normCmpExpr]
                  by_cases hcd : (T.gpr.condOfCmp? co == some cd) = true
                  · simp [hcd]; exact keepCmp
                  · simp [hcd]; exact keepCmp
              | imm c =>
                cases ha with | var hm => cases hb with | imm =>
                rename_i vt
                let mkNorm : ∃ op₁N : Op Val [.bool],
                    OpRel G op₁N { code := .cmp (normCmpZero1 co c).1 (.bits n) .bool hpf,
                                   args := (.var t, .imm (normCmpZero1 co c).2, ()) } ∧
                    ∀ Q : Tup Val [.bool] → Prop,
                      (OpCode.cmp co (.bits n) .bool hpf).wp
                        (vals ((.var vt, .imm c, ()) : Tup (Arg Val) [.bits n, .bits n])) Q →
                      op₁N.wp Q :=
                  ⟨{ code := .cmp (normCmpZero1 co c).1 (.bits n) .bool hpf,
                     args := (.var vt, .imm (normCmpZero1 co c).2, ()) },
                    .mk (.cmp _ (.bits n) .bool hpf) (.cons (.var hm) (.cons (.imm _) .nil)),
                    fun Q hQ => by
                      simpa [Op.wp, OpCode.wp_cmp, vals, liftCmp, Arg.val,
                        normCmpZero1_evalBits co vt c] using hQ⟩
                cases pd with
                | gpr _ => rw [normCmpOp_cmp]; exact mkNorm
                | vec _ => rw [normCmpOp_cmp]; exact keepCmp
                | flag cd =>
                  rw [normCmpOp_cmp]
                  dsimp only [normCmpExpr]
                  by_cases hcd : (T.gpr.condOfCmp? (normCmpZero1 co c).1 == some cd) = true
                  · simp [hcd]; exact mkNorm
                  · simp [hcd]; exact keepCmp
            | imm c =>
              cases b with
              | imm d =>
                cases pd with
                | gpr _ | vec _ => rw [normCmpOp_cmp]; exact keepCmp
                | flag cd =>
                  rw [normCmpOp_cmp]
                  dsimp only [normCmpExpr]
                  by_cases hcd : (T.gpr.condOfCmp? co == some cd) = true
                  · simp [hcd]; exact keepCmp
                  · simp [hcd]; exact keepCmp
              | var t =>
                cases ha with | imm => cases hb with | var hm =>
                rename_i vt
                by_cases hc0 : ((normCmpZero1 co.swap c).2 == 0#n) = true
                · have hc0eq : (normCmpZero1 co.swap c).2 = 0#n := beq_iff_eq.mp hc0
                  let mkNorm : ∃ op₁N : Op Val [.bool],
                      OpRel G op₁N { code := .cmp (normCmpZero1 co.swap c).1 (.bits n) .bool hpf,
                                     args := (.var t, .imm 0#n, ()) } ∧
                      ∀ Q : Tup Val [.bool] → Prop,
                        (OpCode.cmp co (.bits n) .bool hpf).wp
                          (vals ((.imm c, .var vt, ()) : Tup (Arg Val) [.bits n, .bits n])) Q →
                        op₁N.wp Q :=
                    ⟨{ code := .cmp (normCmpZero1 co.swap c).1 (.bits n) .bool hpf,
                       args := (.var vt, .imm 0#n, ()) },
                      .mk (.cmp _ (.bits n) .bool hpf) (.cons (.var hm) (.cons (.imm _) .nil)),
                      fun Q hQ => by
                        simp only [Op.wp, OpCode.wp_cmp, vals, liftCmp, Arg.val] at hQ ⊢
                        rwa [← CmpOp.swap_evalBits, ← normCmpZero1_evalBits co.swap vt c,
                          hc0eq] at hQ⟩
                  cases pd with
                  | gpr _ => rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]; exact mkNorm
                  | vec _ => rw [normCmpOp_cmp]; dsimp only; exact keepCmp
                  | flag cd =>
                    rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]
                    split
                    · exact mkNorm
                    · exact keepCmp
                · cases pd with
                  | gpr _ | flag _ =>
                    rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]; exact keepCmp
                  | vec _ => rw [normCmpOp_cmp]; dsimp only; exact keepCmp
        all_goals
          exact ⟨{ code := _, args := args₁ }, OpRel.mk _ hargs, fun _ h => h⟩

private theorem deferBoolDef_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {co : CmpOp} {n : Nat}
    {a₁ b₁ : Arg Val (.bits n)} {a b : Arg VNat (.bits n)}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hn : n ≤ 64) {co0 : CmpOp} {t : Nat}
    (hpair : (match a, b with
      | .var t, .imm c =>
        let (co0, c0) := normCmpZero1 co c
        if c0 == 0#n then some (co0, t) else none
      | .imm c, .var t =>
        let (co0, c0) := normCmpZero1 co.swap c
        if c0 == 0#n then some (co0, t) else none
      | _, _ => none) = some (co0, t))
    (h1 : ArgRel G (.bits n) a₁ a) (h2 : ArgRel G (.bits n) b₁ b) :
    let res := co.evalBits a₁.val b₁.val
    let df := match defs.find? t with
      | some (.andVarImm w x mask) =>
        if (co0 == .eq || co0 == .ne) && Nat.beq w n then
          match defs.find? x with
          | some (.zextVar m n' u) =>
            if Nat.beq n' w && Nat.blt 0 m && Nat.blt m w then
              DefFact.testBitVar (co0 == .ne) m u mask
            else .testBitVar (co0 == .ne) w x mask
          | _ => .testBitVar (co0 == .ne) w x mask
        else .cmpZeroVar co0 n t
      | some (.sextVar m n' x) =>
        if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co0 then
          .cmpZeroVar co0 m x
        else .cmpZeroVar co0 n t
      | some (.zextVar m n' x) =>
        if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co0 then
          .cmpZeroVar co0 m x
        else .cmpZeroVar co0 n t
      | _ => .cmpZeroVar co0 n t
    DefOk (⟨Ty.bool, res, nv⟩ :: G) nv df := by
  intro res df
  have hbase : ∃ vt : BitVec n, ⟨.bits n, vt, t⟩ ∈ G ∧ res = co0.evalBits vt 0#n := by
    cases a <;> cases b <;> simp only at hpair
    · cases hpair
    · split at hpair
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        cases h1 with | var hm => cases h2 with | imm =>
        exact ⟨_, hm, by
          dsimp [res]; rw [← normCmpZero1_evalBits co _ _, beq_iff_eq.mp hc]⟩
      · simp at hpair
    · split at hpair
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        cases h1 with | imm => cases h2 with | var hm =>
        exact ⟨_, hm, by
          dsimp [res]
          rw [← CmpOp.swap_evalBits, ← normCmpZero1_evalBits co.swap _ _, beq_iff_eq.mp hc]⟩
      · simp at hpair
    · cases hpair
  obtain ⟨vt, hmt, hres⟩ := hbase
  have hCmpT : DefOk (⟨Ty.bool, res, nv⟩ :: G) nv (.cmpZeroVar co0 n t) := by
    refine ⟨hn, fun cv hcv => ?_⟩
    cases mem_cons_top hlt hcv
    exact ⟨vt, List.mem_cons_of_mem _ hmt, hres⟩
  dsimp only [df]
  cases hdx : defs.find? t with
  | none => exact hCmpT
  | some d =>
    have hdok := hdefs t d hdx
    cases d with
    | andVarImm w x mask =>
      dsimp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at hc
        obtain ⟨hco, rfl⟩ := hc
        obtain ⟨hw, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        have hbaseBit : DefOk (⟨Ty.bool, res, nv⟩ :: G) nv
            (.testBitVar (co0 == .ne) w x mask) := by
          refine ⟨hw, fun cv hcv => ?_⟩
          cases mem_cons_top hlt hcv
          refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
          rw [hres]; rcases hco with rfl | rfl <;> simp
        cases hzx : defs.find? x with
        | none => exact hbaseBit
        | some dx =>
          cases dx with
          | zextVar m n' u =>
            dsimp only; split
            · rename_i hzc
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hzc
              obtain ⟨⟨rfl, _⟩, hmw⟩ := hzc
              obtain ⟨_, _, _, hux⟩ := hdefs x _ hzx
              obtain ⟨vu, hmu, rfl⟩ := hux vx hmx
              refine ⟨by omega, fun cv hcv => ?_⟩
              cases mem_cons_top hlt hcv
              refine ⟨vu, List.mem_cons_of_mem _ hmu, ?_⟩
              have htr : (mask.setWidth n').truncate m = mask.setWidth m := by
                change (mask.setWidth n').setWidth m = mask.setWidth m
                exact BitVec.setWidth_setWidth_of_le mask (Nat.le_of_lt hmw)
              have hiff := zext_and_eq_zero_iff (Nat.le_of_lt hmw) vu (mask.setWidth n')
              rw [htr] at hiff
              rw [hres]; rcases hco with rfl | rfl <;> simp [CmpOp.evalBits, hiff]
            · exact hbaseBit
          | addImm64 _ _ | scaleOff _ _ _ | addrSum _ _ _ _ | imm64 _
          | andVarVar _ _ _ | andVarImm _ _ _ | binVarVar _ _ _ _ | binVarImm _ _ _ _
          | sextVar _ _ _ | truncVar _ _ _ | cmpZeroVar _ _ _ | testBitVar _ _ _ _
          | shlVarImm _ _ _ | shiftVarImm _ _ _ _ | negVar _ _ => exact hbaseBit
      · exact hCmpT
    | sextVar m n' x =>
      dsimp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        obtain ⟨⟨⟨rfl, hm0⟩, hmn⟩, hco⟩ := hc
        obtain ⟨_, _, _, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        refine ⟨by omega, fun cv hcv => ?_⟩
        cases mem_cons_top hlt hcv
        refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
        have htr : ((0#n').truncate m).signExtend n' = 0#n' := by
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_signExtend_of_le (Nat.le_of_lt hmn)]
          simp [BitVec.truncate]
        have hev := cmpOp_evalBits_signExtend hm0 hmn hco vx 0#n' htr
        have h0m : (0#n').truncate m = 0#m := BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
        rw [hres, hev, h0m]
      · exact hCmpT
    | zextVar m n' x =>
      dsimp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
        obtain ⟨⟨⟨rfl, hm0⟩, hmn⟩, hco⟩ := hc
        obtain ⟨_, _, _, hx⟩ := hdok
        obtain ⟨vx, hmx, rfl⟩ := hx vt hmt
        refine ⟨by omega, fun cv hcv => ?_⟩
        cases mem_cons_top hlt hcv
        refine ⟨vx, List.mem_cons_of_mem _ hmx, ?_⟩
        have htr : ((0#n').truncate m).zeroExtend n' = 0#n' := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hev := cmpOp_evalBits_zeroExtend hmn hco vx 0#n' htr
        have h0m : (0#n').truncate m = 0#m := BitVec.eq_of_toNat_eq (by simp [BitVec.truncate])
        rw [hres, hev, h0m]
      · exact hCmpT
    | _ => exact hCmpT

theorem recordBoolDef_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {sig rs : List Ty}
    {code : OpCode sig rs} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact}
    (hd : recordBoolDef defs code args = some df) :
    ∃ (_h : rs = [.bool]) (rvs : Tup Val rs), P rvs ∧
      DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df := by
  cases code with
  | cmp co ty mty hty =>
    cases ty with
    | bits n =>
      cases mty with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases hrel with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        dsimp only [recordBoolDef] at hd
        split at hd; · simp at hd
        rename_i hn
        have hnle : n ≤ 64 := Nat.ble_eq.mp (by cases hb : n.ble 64 <;> simp_all)
        obtain ⟨⟨co0, t⟩, hpair, hd⟩ := Option.map_eq_some_iff.mp hd
        subst hd
        simp only [OpCode.wp, liftCmp, vals] at hwp
        exact ⟨rfl, (co.evalBits a₁.val b₁.val, ()), hwp,
          deferBoolDef_ok hdefs hlt hnle hpair ha hb⟩
      | _ => simp [recordBoolDef] at hd
    | _ => simp [recordBoolDef] at hd
  | _ => simp [recordBoolDef] at hd


/-- `rmwVarVar?` soundness: both operands are variables and `P` holds of `op.eval`. -/
theorem rmwVarVar?_ok {G : VCtx} {w : Nat} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {op : RmwOp} {x y : Nat} (hargs : TRel (ArgRel G) args₁ args) (hwp : code.wp (vals args₁) P)
    (h : rmwVarVar? code args = some (op, x, y)) :
    ∃ vx vy : BitVec w, ⟨.bits w, vx, x⟩ ∈ G ∧ ⟨.bits w, vy, y⟩ ∈ G ∧ P (op.eval vx vy, ()) := by
  cases code with
  | add t | sub t | and t | or t | xor t =>
    rcases args with ⟨a, b, ⟨⟩⟩
    cases a <;> cases b <;> simp only [rmwVarVar?, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rcases hargs with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    cases h1 with | var hmx => cases h2 with | var hmy =>
    exact ⟨_, _, hmx, hmy, (RmwOp.wp_eval _ _ _ P).mp hwp⟩
  | _ => simp [rmwVarVar?] at h

theorem shiftAluGo_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {P : Tup Val [.bits w] → Prop} {rd : T.Reg}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool} {op : RmwOp} {a t : Nat}
    {va vt : BitVec w} (hA : Agree T G nv st s σ) (hrd : rd ∉ T.frame.scratch)
    (hinf : c.IsInfixAt (T.mach.prog host) k) (ha : ⟨.bits w, va, a⟩ ∈ G)
    (ht : ⟨.bits w, vt, t⟩ ∈ G) (hP : P (op.eval va vt, ()))
    (h : shiftAluGo T.toIsa st w op rd a t = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  unfold shiftAluGo at h
  obtain ⟨⟨src, sh, n⟩, hsh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ra, hra, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c', cl'⟩, hsa, heq⟩ := Option.map_eq_some_iff.mp h
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨vs, hs, rfl⟩ := asShiftOf?_ok hA.defs hsh ht
  obtain ⟨hra_s, hra_g⟩ := findGprFor_ok hA hra
  obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
  have hva : GprHolds (T.mach.getGpr s ra) (.bits w) va := hra_g _ _ ha
  have hvs : GprHolds (T.mach.getGpr s rs) (.bits w) vs := hrs_g _ _ hs
  cases hsr : T.gpr.scrAddrReg? with
  | none =>
    have hkNone : ∀ s', ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
        (killScrAddr [rd] st.scrAddr) s' := fun _ => by
      cases hst : st.scrAddr with
      | none => simp [killScrAddr, ScrAddrOk]
      | some _ => have h0 := hA.scrAddr_ok; rw [hst, hsr] at h0; obtain ⟨_, ⟨⟩, _⟩ := h0
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32ShiftAlu) = true
    · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32ShiftAlu = true := by
        simpa [Bool.and_eq_true, Nat.beq_eq] using hz
      refine T.gprSpec.shiftAlu_zero32 hz32 hsa hra_s hrs_s hrd hva hvs hinf
        fun s' ⟨hg, hm⟩ hfr => fin32 hz rfl s' _ hP ((RmwOp.wp_eval _ _ _ _).mp hg) hm
          (hkNone s') hfr
    · refine T.gprSpec.shiftAlu_spec hsa hra_s hrs_s hrd hva hvs hinf
        fun s' ⟨hg, hm⟩ hfr => fin (Bool.eq_false_iff.mpr hz) s' _ hP
          ((RmwOp.wp_eval _ _ _ _).mp hg) hm (hkNone s') hfr
  | some sr =>
    refine T.gprSpecExt.shiftAlu_scrReg_spec hsr hsa hra_s hrs_s hrd hva hvs hinf
      fun s' ⟨hwpS, hm, hsrEq⟩ hfr => ?_
    have hsa_ok := scrAddrOk_kill_reg_gen hrd hA.scrAddr_ok
      (fun _ _ _ he => by rw [hsr] at he; cases he; exact hsrEq)
      (fun r hr hne => hfr.1 r (by simpa [List.mem_cons] using ⟨hne, hr⟩))
    obtain ⟨hg, hzu32⟩ := by
      simpa [OpCode.wp, RmwOp.toOpCode] using (RmwOp.wp_eval _ _ _ _).mp hwpS
    by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32ShiftAlu) = true
    · obtain ⟨rfl, hzu⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32ShiftAlu = true := by
        simpa [Bool.and_eq_true, Nat.beq_eq] using hz
      exact fin32 hz rfl s' _ hP (hzu32 rfl hzu) hm hsa_ok hfr
    · exact fin (Bool.eq_false_iff.mpr hz) s' _ hP hg hm hsa_ok hfr

/-- `tryShiftAlu` soundness (`a op t`, or `t op a` for commutative `op`). -/
theorem tryShiftAlu_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig : List Ty} {code : OpCode sig [.bits w]}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig} {P : Tup Val [.bits w] → Prop}
    {rd : T.Reg} {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hrd : rd ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryShiftAlu T.toIsa st w code args rd = some (c, clob, z32))
    (fin : z32 = false → ∀ s' (rv : BitVec w), P (rv, ()) →
      GprHolds (T.mach.getGpr s' rd) (.bits w) rv → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ (_ : w = 32) s' (rv : BitVec w), P (rv, ()) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] st.scrAddr) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  unfold tryShiftAlu at h
  obtain ⟨⟨op, x, y⟩, hrv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vx, vy, hx, hy, hP⟩ := rmwVarVar?_ok hargs hwp hrv
  dsimp only at h
  rcases orElse_eq_some h with h | h
  · exact shiftAluGo_ok hA hrd hinf hx hy hP h fin fin32
  · split at h
    · rename_i hcomm
      rw [RmwOp.eval_comm hcomm] at hP
      exact shiftAluGo_ok hA hrd hinf hy hx hP h fin fin32
    · cases h

theorem tryLeaArith_ok {zl : Bool} {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hargs : TRel (ArgRel G) args₁ args) (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryLeaArith T.toIsa st code args dsts = some (c, clob, z32, saOut))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s' →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr [rd] saOut) s' →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have _hI := hI
  cases ts with
  | nil => simp [tryLeaArith] at h
  | cons t0 ts0 =>
    cases ts0 with
    | cons _ _ => simp [tryLeaArith] at h
    | nil =>
      cases t0 with
      | bool | float _ | pair _ _ => simp [tryLeaArith] at h
      | bits w =>
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with
        | vec _ => simp [tryLeaArith] at h
        | gpr rd =>
          unfold tryLeaArith at h; dsimp only at h
          have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
          rcases orElse_eq_some h with h | hsa
          case inr =>
            obtain ⟨⟨c', cl', z'⟩, hsh, heq⟩ := Option.map_eq_some_iff.mp hsa
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            exact tryShiftAlu_ok hA hargs hrd hwp hinf hsh
              (fun hz s' _ hP hg hm hsa' hfr => fin hz s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr))
              (fun hz hw s' _ hP hg hm hsa' hfr => by
                subst hw; exact fin32 hz rfl rfl s' _ hP hg hm hsa' hfr)
          rcases orElse_eq_some h with h | hzext
          · obtain ⟨⟨base?, idx, sc, disp⟩, he1, hbind⟩ := Option.bind_eq_some_iff.mp h
            have hext : ∃ (rv : BitVec w) (vi : BitVec w), P (rv, ()) ∧ ⟨.bits w, vi, idx⟩ ∈ G ∧
                ∃ vb : BitVec w, (∀ b, base? = some b → ⟨.bits w, vb, b⟩ ∈ G) ∧
                rv = (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) +
                  disp.toBitVec.setWidth w := by
              by_cases h64 : w = 64
              · subst h64
                have h64b : Nat.beq 64 64 = true := rfl
                simp only [h64b, ↓reduceIte] at he1
                simpa [BitVec.setWidth_eq] using extractLea64_ok hA.defs hargs hwp he1
              · by_cases h32 : w = 32
                · subst h32
                  have h32b : Nat.beq 32 32 = true := rfl
                  have h64b : Nat.beq 32 64 = false := rfl
                  simp only [h64b, h32b, Bool.false_eq_true, ↓reduceIte] at he1
                  exact extractLea32_ok hA.defs hargs hwp he1
                · have h64b : Nat.beq w 64 = false :=
                    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h64)
                  have h32b : Nat.beq w 32 = false :=
                    Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h32)
                  simp [h64b, h32b] at he1
            obtain ⟨rv, vi, hP, hi, vb, hvb, rfl⟩ := hext
            obtain ⟨rb?, hrb, hbind⟩ := Option.bind_eq_some_iff.mp hbind
            obtain ⟨ri, hri, hbind⟩ := Option.bind_eq_some_iff.mp hbind
            obtain ⟨hri_s, hri_g⟩ := findGprFor_ok hA hri
            have hvi : GprHolds (T.mach.getGpr s ri) (.bits w) vi := hri_g _ _ hi
            have hrb_ok : (∀ r, rb? = some r → r ∉ T.frame.scratch) ∧
                (∀ r, rb? = some r → GprHolds (T.mach.getGpr s r) (.bits w) vb) ∧
                rb?.isSome = base?.isSome := by
              cases base? with
              | none =>
                cases hrb; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
              | some b =>
                obtain ⟨rb, hfb, he⟩ := Option.map_eq_some_iff.mp hrb; subst he
                obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hfb
                exact ⟨fun _ he => by cases he; exact hsb,
                  fun _ he => by cases he; exact hgb _ _ (hvb b rfl), rfl⟩
            cases hfn : T.gpr.leaArithScr? with
            | some fn =>
              rw [hfn] at hbind; dsimp only at hbind
              obtain ⟨⟨c', cl', sa'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
              rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
              · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32LeaArith = true := by
                  simpa [Bool.and_eq_true, Nat.beq_eq] using hz
                refine T.gprSpecExt.leaArithScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨_, h32, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at h32
                exact fin32 hz rfl rfl s' _ hP (h32 rfl hz32) hm hsa' hfr
              · refine T.gprSpecExt.leaArithScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨hg, _, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin (Bool.eq_false_iff.mpr hz) s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr)
            | none =>
              rw [hfn] at hbind; dsimp only at hbind
              obtain ⟨⟨c', cl'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
              rcases heq with ⟨rfl, rfl, rfl, rfl⟩
              have hkN : ∀ s', ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
                  (killScrAddr [rd] none) s' := fun _ => by simp [killScrAddr, ScrAddrOk]
              by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32LeaArith) = true
              · obtain ⟨rfl, hz32⟩ : w = 32 ∧ T.toIsa.gpr.zeroUpper32LeaArith = true := by
                  simpa [Bool.and_eq_true, Nat.beq_eq] using hz
                refine T.gprSpec.leaArith_zero32 hz32 hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin32 hz rfl rfl s' _ hP hg hm (hkN s') hfr
              · refine T.gprSpec.leaArith_spec hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin (Bool.eq_false_iff.mpr hz) s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hkN s') (by simpa [tupDstGprs] using hfr)
          · by_cases h64 : w = 64
            · subst h64; dsimp only [tryLeaArithZext] at hzext
              obtain ⟨⟨base?, idx, sh, disp⟩, he1, hbind⟩ := Option.bind_eq_some_iff.mp hzext
              obtain ⟨rv, vi, hP, hi, vb, hvb, rfl⟩ :=
                extractLeaZext64_ok hA.defs hargs hwp he1
              obtain ⟨rb?, hrb, hbind⟩ := Option.bind_eq_some_iff.mp hbind
              obtain ⟨ri, hri, hbind⟩ := Option.bind_eq_some_iff.mp hbind
              obtain ⟨hri_s, hri_g⟩ := findGprFor_ok hA hri
              have hvi : GprHolds (T.mach.getGpr s ri) (.bits 32) vi := hri_g _ _ hi
              have hrb_ok : (∀ r, rb? = some r → r ∉ T.frame.scratch) ∧
                  (∀ r, rb? = some r → GprHolds (T.mach.getGpr s r) (.bits 64) vb) ∧
                  rb?.isSome = base?.isSome := by
                cases base? with
                | none =>
                  cases hrb; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
                | some b =>
                  obtain ⟨rb, hfb, he⟩ := Option.map_eq_some_iff.mp hrb; subst he
                  obtain ⟨hsb, hgb⟩ := findGprFor_ok hA hfb
                  exact ⟨fun _ he => by cases he; exact hsb,
                    fun _ he => by cases he; exact hgb _ _ (hvb b rfl), rfl⟩
              cases hfn : T.gpr.leaArithZextScr? with
              | some fn =>
                rw [hfn] at hbind; dsimp only at hbind
                obtain ⟨⟨c', cl', sa'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
                rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                refine T.gprSpecExt.leaArithZextScr_spec hfn hlea hrb_ok.1 hri_s hrd hA.scrAddr_ok
                  hrb_ok.2.1 hvi hinf fun s' ⟨hg, hm, hsa'⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin rfl s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simpa [tupDstGprs] using hsa') (by simpa [tupDstGprs] using hfr)
              | none =>
                rw [hfn] at hbind; dsimp only at hbind
                obtain ⟨⟨c', cl'⟩, hlea, heq⟩ := Option.map_eq_some_iff.mp hbind
                rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                refine T.gprSpec.leaArithZext_spec hlea hrb_ok.1 hri_s hrd hrb_ok.2.1 hvi hinf
                  fun s' ⟨hg, hm⟩ hfr => ?_
                rw [hrb_ok.2.2] at hg
                exact fin rfl s' ⟨_, hP, TRel.cons hg .nil⟩ hm
                  (by simp [killScrAddr, ScrAddrOk]) (by simpa [tupDstGprs] using hfr)
            · simp only [tryLeaArithZext] at hzext
              split at hzext
              · exfalso; apply h64; simp_all
              · simp at hzext

theorem tryReuseFlagCmp_ok {G : VCtx} {nv k : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond}
    {isZ : Bool} {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ)
    (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryReuseFlagCmp T.toIsa st code args dsts =
      some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases hfl : st.flags with
  | none => simp [tryReuseFlagCmp, hfl] at h
  | some fl =>
    cases fl with
    | cmp w lhs rhs eqNe =>
      cases code with
      | cmp co ty mty hmty =>
        cases ty with
        | bits n =>
          cases mty with
          | bool =>
            rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
            rcases dsts with ⟨pd, ⟨⟩⟩
            cases hargs with | cons ha hb => cases hb with | cons hb _ =>
            have hP : P (co.evalBits a₁.val b₁.val, ()) := by
              simpa [OpCode.wp_cmp, vals, liftCmp] using hwp
            unfold tryReuseFlagCmp at h; rw [hfl] at h; dsimp only at h
            obtain ⟨⟨coBase, sa, sb⟩, hpair, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨coUsed, hcoU, hbind⟩ := Option.bind_eq_some_iff.mp h
            split at hbind; · simp at hbind
            rename_i hgd
            have heqNe : (!eqNe || coUsed == .eq || coUsed == .ne) = true := by
              cases eqNe <;> cases coUsed <;> simp_all
            obtain ⟨cc, hcc, hpd⟩ := Option.bind_eq_some_iff.mp hbind
            have hflOk := hA.flags_ok; have hflLt := hA.flags_lt
            rw [hfl] at hflOk hflLt
            obtain ⟨hw, va, vb, hlhsAt, hlhs, hrhsAt, hrhs, hcmp⟩ := hflOk
            obtain ⟨va', vb', hsa, hsb, hbase⟩ :=
              reuseCmpPair_ok hw hA.defs hA.ctx_uniq hlhsAt hrhsAt ha hb hpair
            have heval : T.mach.evalCond s cc = co.evalBits a₁.val b₁.val := by
              rw [hbase]
              split at hcoU
              · next hc =>
                simp only [Bool.and_eq_true, symArgEq_iff] at hc
                obtain ⟨rfl, rfl⟩ := hc
                simp only [Option.some.injEq] at hcoU; subst hcoU
                rw [hcmp coBase cc heqNe hcc,
                  symValAt_eq_symBits hsa hlhs, symValAt_eq_symBits hsb hrhs]
              · split at hcoU
                · next hc =>
                  simp only [Bool.and_eq_true, symArgEq_iff] at hc
                  obtain ⟨rfl, rfl⟩ := hc
                  simp only [Option.some.injEq] at hcoU; subst hcoU
                  rw [hcmp coBase.swap cc heqNe hcc, CmpOp.swap_evalBits,
                    symValAt_eq_symBits hsa hrhs, symValAt_eq_symBits hsb hlhs]
                · simp at hcoU
            cases pd with
            | vec _ => simp at hpd
            | flag cd =>
              dsimp only at hpd; split at hpd
              · next hc =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hpd
                rcases hpd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                rw [beq_iff_eq] at hc; subst hc
                intro hc' kont
                refine kont s ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP,
                  .cons heval .nil, (fun h _ => by cases h), (fun _ hh => nomatch hh)⟩,
                  ?_, hflLt, rfl, hA.scrConsts_ok, by
                    cases hst : st.scrAddr with
                    | none =>
                      simpa [killScrAddr, tupDstGprs, tupFlatMap, PDst.gprs, hst] using
                        hA.scrAddr_ok
                    | some v =>
                      cases v <;>
                        simpa [killScrAddr, tupDstGprs, tupFlatMap, PDst.gprs, hst] using
                          hA.scrAddr_ok⟩
                  ⟨(fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl)⟩
                exact ⟨hw, va, vb, hlhsAt, hlhs, hrhsAt, hrhs, hcmp⟩
              · simp at hpd
            | gpr rd =>
              obtain ⟨⟨c0, cl0, scr0, sa0⟩, hop, hmap⟩ := Option.map_eq_some_iff.mp hpd
              simp only [Prod.mk.injEq] at hmap
              rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              refine (lowerOpAddrScr_ok hA (by simp [tupArgGprs, PArg.gprs]) hdg
                (.cons (by rfl : T.mach.PArgHolds s .bool (.flag cc) (T.mach.evalCond s cc)) .nil)
                (by simp [OpCode.wp] : OpCode.wp (.copy .bool) (T.mach.evalCond s cc, ())
                  (fun r => r = (T.mach.evalCond s cc, ()))) hop).conseq
                fun s' ⟨⟨⟨b', ⟨⟩⟩, hb', hpd', hz', _, _, _, _⟩, hm, hscr, hsa⟩ hfr => ?_
              cases hb'; cases hpd' with | cons hd _ =>
              refine ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP, .cons (heval ▸ hd) .nil,
                fun hiz {t0} ht0 {rd'} hrd' => ?_, fun cc' hcc' => ?_⟩,
                ?_, hflLt.kill, hm, hscr, hsa⟩
              · obtain rfl : Ty.bool = t0 := (List.cons.inj ht0).1
                cases hrd'
                simp only [Bool.and_eq_true] at hiz
                exact heval ▸ hz' (ht := rfl) rfl hiz.1.1
                  (fun {h1} hrd1 => by cases h1; exact (Option.isNone_iff_eq_none.mp hiz.2))
                  (fun {w h1} => by cases h1) (Or.inr fun {co w pa pb pd h1} => by cases h1)
              · split at hcc'
                · next hdis =>
                  simp only [Option.some.injEq] at hcc'; subst hcc'
                  exact ⟨rfl, _, rfl, (hfr.2.2 cc hdis).trans heval⟩
                · simp at hcc'
              · rw [← hfl]; exact hA.flags_ok.kill hfr
          | _ => simp [tryReuseFlagCmp, hfl] at h
        | _ => simp [tryReuseFlagCmp, hfl] at h
      | _ => simp [tryReuseFlagCmp, hfl] at h


end Lemmas

/-- `tryShiftAlu` emits label-free code. -/
theorem tryShiftAlu_clean {I : Isa} (hcl : LabelClean I) {st : SymState I} {sig ts : List Ty}
    {w : Nat} {code : OpCode sig ts} {args : Tup (Arg VNat) sig} {rd : I.Reg}
    {c : List I.Directive} {cl : FlagMask} {z : Bool}
    (h : tryShiftAlu I st w code args rd = some (c, cl, z)) : NoLab I c := by
  have hgo : ∀ op a t, shiftAluGo I st w op rd a t = some (c, cl, z) → NoLab I c := by
    intro op a t h
    unfold shiftAluGo at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, hsa, heq⟩ := Option.map_eq_some_iff.mp h; cases heq
    exact hcl.shiftAlu _ _ _ _ _ _ _ _ _ hsa
  unfold tryShiftAlu at h
  obtain ⟨⟨op, x, y⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  rcases orElse_eq_some h with h | h
  · exact hgo _ _ _ h
  · split at h
    · exact hgo _ _ _ h
    · cases h

end Rega
end LeanQbe.T
