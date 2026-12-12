/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RegaLemmas4Base

/-!
# `RegaLemmas` Indirect-Call & Function-Pointer Verification (`RegaLemmas4CallInd`)

Correctness proofs for `.fnAddr` and `.callInd` lowering under `wpRoInd`:
* `lowerFnAddr_ok`: symbol-address materialization via `T.frameSpec.fnAddr_spec`.
* `callInd_ok`: register-indirect call via `T.frameSpec.callInd_spec` and `call_post_ok`.
* `lowerExpr_fnAddr_step`, `lowerExpr_callInd_ok`: `Motive` steps plugged into
  `RegaLemmas4.lowerExpr_correct`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Rega

open Std Std.ExtHashMap

section Main
variable {T : Target} {host : T.mach.Host} {hints : T.toIsa.Hints} {E : Ext}
  {tables : List CallTable} {ro : RoState} {usesYmm : Bool} {Γ : Env} {Ψ : CodeSpecEnv}
  {fn : Sym} {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX : Nat} {Rf : Mem 64 → Prop}
  {bound : Sym → Nat} {rs : List Ty} {Q : Post rs} {X : XPost}

/-- Correctness of `lowerFnAddr` via `T.frameSpec.fnAddr_spec`. -/
theorem lowerFnAddr_ok {zl : Bool}
    (hsv : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) {G : VCtx} {nv : Nat}
    {st st' : SymState T.toIsa} {c : List T.Directive} {k : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {sym : Sym} {p : BitVec 64}
    {post : T.mach.State → Prop}
    (hca : T.mach.addrBits (T.mach.labelAddr host sym) = p)
    (hl : lowerFnAddr T.toIsa hints nv st sym = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hM : MemDefsOk G m nv st.memDefs)
    (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : ∀ s', Agree T (⟨i64, p, nv⟩ :: G) (nv + 1) st' s' σ →
      MemDefsOk (⟨i64, p, nv⟩ :: G) m (nv + 1) st'.memDefs → Inv T hints s₀ ra n Rf m s' σ zl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  unfold lowerFnAddr lowerSymAddr at hl
  cases hfn : T.frame.fnAddr? with
  | none => simp [hfn] at hl
  | some emit =>
    rw [hfn] at hl; dsimp only at hl
    cases hd : hints.dest.find? nv with
    | none => simp [hd] at hl
    | some loc =>
      rw [hd] at hl
      cases loc with
      | gpr d =>
        simp only at hl
        split at hl
        · simp at hl
        · rename_i hcond
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          rcases hl with ⟨rfl, rfl⟩
          have hd_ns : d ∉ T.frame.scratch := not_scratch_of_isAllocGpr hsv hcond.1
          have hd_nsp : d ≠ T.frame.sp := by
            intro hr; subst hr
            have sd := T.frameSpec.sp_disj
            have ha := hcond.1
            simp only [isAllocGpr, Bool.or_eq_true, List.contains_iff_mem] at ha
            rcases ha with ((ha | ha) | ha) | ha
            · exact sd.2.1 ha
            · exact sd.2.2.1 (hsv _ ha)
            · exact sd.2.2.2.1 ha
            · exact sd.2.2.2.2.1 ha
          have hMgrow : MemDefsOk (⟨i64, p, nv⟩ :: G) m (nv + 1) st.memDefs :=
            hM.grow (Nat.le_succ _)
              (fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inr (h ▸ Nat.le_refl _)) Or.inl)
              (fun _ h => List.mem_cons_of_mem _ h)
          refine T.frameSpec.fnAddr_spec hfn hd_ns hd_nsp hc fun s' ⟨hgr, hm⟩ hfr => ?_
          have hk : Agree T G nv
              { st with
                regs := killRegs T.toIsa (d :: T.frame.scratch) [] FlagMask.none st.regs
                zeroExt32 := killZeroExt (d :: T.frame.scratch) st.zeroExt32
                flags := killFlags T.toIsa FlagMask.none st.flags
                scrConsts := []
                scrAddr := none } s' σ :=
            { hA.kill hfr with scrConsts_ok := scrOk_nil _ _ _, scrAddr_ok := trivial }
          have hpush := hk.push i64 p _ (fun _ _ => rfl)
            (fun w h => absurd (hk.vw_lt _ _ h) (Nat.lt_irrefl _))
            (fun x hx => Option.eq_none_iff_forall_ne_some.mpr fun w h =>
              absurd (hk.vw_lt _ _ h) (Nat.not_lt.mpr (Nat.le_of_lt hx)))
            (fun _ => not_vecBank_of_isGprTy hcond.2)
          have hA' := hpush.consReg (sa := .var nv) (rl := .gpr d)
            (fun t' v' hm' => by
              cases mem_cons_top hA.ctx_lt hm'
              show GprHolds (T.mach.getGpr s' d) i64 p
              rw [hgr, hca]; exact ⟨by decide, BitVec.setWidth_eq _⟩)
            (by simp [symArgScopeOk])
            (fun w0 m c1 hsf he => by
              have := (hA.subZext_ok w0 m c1 hsf).1; cases he; exact absurd this (Nat.lt_irrefl _))
          have hI' : Inv T hints s₀ ra n Rf m s' σ zl :=
            hI.keep hm (keep_of_frame (gs := [d]) hfr.1 (by simpa using hcond.1))
          exact kont s' hA' hMgrow hI'
      | _ => simp at hl

/-- Indirect-call execution & post-call state restoration via `T.frameSpec.callInd_spec` and
`call_post_ok`. -/
theorem callInd_ok {RfInv : Mem 64 → Prop} {indBound : Nat}
    (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {nv : Nat} {as bs : List Ty}
    {fn₁ : Arg Val i64} {fn₂ : Arg VNat i64}
    {args₁ : Tup (Arg Val) as} {args : Tup (Arg VNat) as}
    (hfnRel : ArgRel G i64 fn₁ fn₂) (hrel : TRel (ArgRel G) args₁ args)
    {fnReg : T.Reg} {callFn : T.Reg → List T.Directive}
    (hfnReg : T.frame.callIndReg? = some fnReg) (hcallFn : T.frame.callInd? = some callFn)
    (hhasInd : E.hasCallInd = true)
    {argLocs : Tup (AbiReg T.Reg T.VReg) as} (hal : T.toIsa.assignArgs as = some argLocs)
    {retLocs : Tup (AbiReg T.Reg T.VReg) bs} (hrl : T.toIsa.assignRets bs = some retLocs)
    {fnSa : SymArg} (hsa : toSymArg T.toIsa i64 fn₂ = some fnSa)
    {tgts : List (SymArg × T.toIsa.Loc)} (htg : abiTargets T.toIsa args argLocs = some tgts)
    {st st' : SymState T.toIsa}
    (hb : bindAbiParams T.toIsa retLocs nv (afterCallState T.toIsa hints.saved st) = some st')
    {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    (hc : (canonAbiCode T.toIsa argLocs (abiSkips T.toIsa st.regs st.zeroExt32 args argLocs) ++
      T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
      callFn fnReg).IsInfixAt (T.mach.prog host) k)
    (hok : ∀ p ∈ (fnSa, .gpr fnReg) :: tgts, LocOk T.mach G s σ p.1 p.2)
    (hA : Agree T G nv st s σ)
    (hI : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s σ (isZeroLeaf T.toIsa hints E tables))
    {P : Post bs} {X' : XPost} (hspec : Ψ fn₁.val as bs (vals args₁) m P X')
    (hf : T.FnSpecGen host (some ro) (T.mach.ofBits fn₁.val) (Ψ fn₁.val as bs) indBound nX)
    (hbd : effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n)
    (hX : ∀ g cs xs m', X' g cs xs m' → ∃ m_fn, X g cs xs m_fn ∧
      ∀ M, (Eq m' ⋆ RfInv) M → (Eq m_fn ⋆ (slabRegion T hints s₀ ⋆ Rf)) M)
    (kont : ∀ (rets : Tup Val bs) (m' : Mem 64) s' σ', P rets m' →
      Agree T (Tup.zip rets (Tup.levels bs nv) ++ G) (nv + bs.length) st' s' σ' →
      Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m' s' σ' (isZeroLeaf T.toIsa hints E tables) →
      T.mach.Run host (k +
        (canonAbiCode T.toIsa argLocs (abiSkips T.toIsa st.regs st.zeroExt32 args argLocs) ++
        T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
        callFn fnReg).length) s'
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)) :
    T.mach.Run host k s (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := by
  have hzl : isZeroLeaf T.toIsa hints E tables = false := by simp [isZeroLeaf, hhasInd]
  rw [hzl] at hI
  simp only [effFrame, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  obtain ⟨_, hfn_narg, hfn_nscr, _, _, _⟩ := T.frameSpec.callIndReg_disj hfnReg
  have hn := hy.stack_bound
  obtain ⟨hc1v, hc2⟩ := hc.append
  obtain ⟨hc1, hcVz⟩ := hc1v.append
  simp only [List.length_append, ← Nat.add_assoc] at hc2
  refine canon_ok hal T.frameSpec.argRegs_nodup (fun r hr => IsAbi.not_scratch (Or.inl hr))
    (pre_of_targets hrel htg fun p hp => hok p (List.mem_cons_of_mem _ hp))
    (skipOk_of_abiSkips hA hrel) hc1 fun s10 hab0 hk10 _ hm10 => ?_
  have hcs10 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s10 r = T.mach.getGpr s r := fun r hr =>
    hk10 r (by
      simp only [List.mem_append, not_or]
      exact ⟨fun h => IsAbi.not_cs (Or.inl h) hr, cs_not_scratch hr⟩)
  have hI10 : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s10 σ false :=
    Inv.keep hI hm10 fun r hr =>
      let ⟨h1, h2⟩ := isMoveGpr_abi hr
      hk10 r (by simp only [List.mem_append, not_or]; exact ⟨fun h => h1 (Or.inl h), h2⟩)
  have hfnKeep0 : T.mach.getGpr s10 fnReg = T.mach.getGpr s fnReg :=
    hk10 fnReg (by simp only [List.mem_append, not_or]; exact ⟨hfn_narg, hfn_nscr⟩)
  have hfnVal0 : T.mach.getGpr s10 fnReg = fn₁.val := by
    have hgh : GprHolds (T.mach.getGpr s fnReg) i64 fn₁.val :=
      locVal_of_locOk hfnRel hsa (hok _ List.mem_cons_self)
    rw [hfnKeep0]
    simpa [GprHolds, i64, BitVec.setWidth_eq] using hgh.2
  refine vzero_abi_ok hcVz hab0 fun s1 hab hkg1 hm1' => ?_
  have hcs1 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1 r = T.mach.getGpr s r :=
    fun r hr => (hkg1 r).trans (hcs10 r hr)
  have hI1 : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s1 σ false :=
    hI10.keep hm1' fun r _ => hkg1 r
  have hfnVal1 : T.mach.getGpr s1 fnReg = fn₁.val := (hkg1 fnReg).trans hfnVal0
  have hsp1' : T.mach.getGpr s1 T.frame.sp = base T hints s₀ := hI1.2.1
  have hmem1' : T.mach.mem s1 =⋆ Eq m ⋆
      (array64 (base T hints s₀) σ ⋆ Fr T hints s₀ ra n (Eq ro.mem ⋆ RfInv)) := hI1.2.2.2.1
  unfold Fr at hmem1'; rw [callee_split hbd (by omega)] at hmem1'
  have hm1 : T.mach.mem s1 =⋆
      region (T.mach.getGpr s1 T.frame.sp - BitVec.ofNat 64 T.frame.raBytes) T.frame.raBytes ⋆
      (Eq m ⋆ region (base T hints s₀ - BitVec.ofNat 64 T.frame.raBytes -
          BitVec.ofNat 64 indBound) indBound ⋆
        ((array64 (base T hints s₀) σ ⋆ csSaved T hints s₀ ra ⋆
          region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
            (n - frame T hints - (indBound + T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv))) := by
    rw [hsp1']; exact sep_cast hmem1' (by ac_rfl)
  refine T.frameSpec.callInd_spec hfnReg hcallFn hc2 hm1 fun s2 hsp2 hfr2 hra2 hm2 => ?_
  rw [hsp1'] at hsp2; have hk2 := hfr2.1
  have hab2 : TRel (T.mach.AbiHolds s2) argLocs (vals args₁) :=
    trel_keep abiHolds_keep (fun r hr => by
      have ha : IsAbi T r := .inl (abiGprs_sub hal r hr)
      exact hk2 r (by
        simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨⟨ha.ne_sp, ha.not_ra⟩, ha.not_scratch⟩))
      (fun v => hfr2.2.1 v List.not_mem_nil) hab
  have hcs2 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s2 r = T.mach.getGpr s1 r := fun r hr =>
    hk2 r (by
      simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨⟨cs_ne_sp hr, cs_not_ra hr⟩, cs_not_scratch hr⟩)
  rw [hfnVal1]
  exact call_post_ok hy hal hrl hb hzl hf hbd hA hcs1 hI1 hsp2 hcs2 hab2 hra2 hm2 hspec hX
    fun rets m' s' σ' hP hA' hI' => by
      have := kont rets m' s' σ' hP hA' hI'
      rwa [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc] at this

/-- `Motive` step for `.fnAddr sym k`. -/
theorem lowerExpr_fnAddr_step (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    (hca : T.CodeAddrOk host ro)
    {G : VCtx} {D : Ctx Cont LNat} {sym : Sym}
    {k₁ : Val i64 → Expr Val Cont rs} {k₂ : VNat i64 → Expr VNat LNat rs}
    (ih : ∀ x₁ x₂, Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
      (⟨i64, x₁, x₂⟩ :: G) D (k₁ x₁) (k₂ x₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.fnAddr sym k₁) (.fnAddr sym k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  simp only [lowerExpr] at hl
  cases hp : stepPre T.toIsa hints ip st with
  | none => simp [hp] at hl
  | some p1 =>
    obtain ⟨mc, st1⟩ := p1
    cases hlf : lowerFnAddr T.toIsa hints nv st1 sym with
    | none => simp [hp, hlf] at hl
    | some p2 =>
      obtain ⟨co, st2⟩ := p2
      simp only [hp, hlf] at hl
      obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
      obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
      obtain ⟨hmc, hco⟩ := List.IsInfixAt.append hc1
      simp only [wpRoInd] at hwp
      obtain ⟨p, hpAddr, hwk⟩ := hwp
      have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
      refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
      obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
      refine lowerFnAddr_ok hy.saved_cs (hca sym p hpAddr) hlf hco hA1 hM1 hI1'
        fun s2 hA2 hM2 hI2 => ?_
      refine run_congr (by simp [Nat.add_assoc]) ((ih p nv) (nv + 1) nl (ip + 1) st2 ft
        fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
        (FT_congr (by simp [Nat.add_assoc]) hft)
        hFb hSc hRec (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2
        (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)

/-- `Motive` step for `.callInd fnArg args k`. -/
theorem lowerExpr_callInd_ok {indBound : Nat}
    (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    (hind : ∀ p as bs args m P X', E.hasCallInd = true → Ψ p as bs args m P X' →
      T.FnSpecGen host (some ro) (T.mach.ofBits p) (Ψ p as bs) indBound nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n)
    {G : VCtx} {D : Ctx Cont LNat} {as bs : List Ty}
    {fn₁ : Arg Val i64} {fn₂ : Arg VNat i64}
    {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as}
    {k₁ : Tup Val bs → Expr Val Cont rs} {k₂ : Tup VNat bs → Expr VNat LNat rs}
    (hfn : ArgRel G i64 fn₁ fn₂) (hargs : TRel (ArgRel G) args₁ args₂)
    (ih : ∀ (xs₁ : Tup Val bs) (xs₂ : Tup VNat bs),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
        (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.callInd (as := as) (bs := bs) fn₁ args₁ k₁)
      (.callInd (as := as) (bs := bs) fn₂ args₂ k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  simp only [lowerExpr] at hl
  cases hp : stepPre T.toIsa hints ip st with
  | none => simp [hp] at hl
  | some p1 =>
    obtain ⟨mc, st1⟩ := p1
    simp only [hp] at hl
    cases hci : lowerCallIndStep (bs := bs) T.toIsa hints E nv ip st1 fn₂ args₂ usesYmm with
    | error _ => simp [hci] at hl
    | ok p2 =>
      obtain ⟨cCall, st4⟩ := p2
      simp only [hci] at hl
      obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
      unfold lowerCallIndStep at hci
      cases hfnR : T.frame.callIndReg? with
      | none => simp [hfnR] at hci
      | some fnReg =>
        cases hcallF : T.frame.callInd? with
        | none => simp [hfnR, hcallF] at hci
        | some callFn =>
          simp only [hfnR, hcallF] at hci
          split at hci; · simp at hci
          rename_i hchk
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
          obtain ⟨hhasInd, _⟩ := hchk
          cases hal : T.toIsa.assignArgs as with
          | none => simp [hal] at hci
          | some argLocs =>
            cases hrl : T.toIsa.assignRets bs with
            | none => simp [hal, hrl] at hci
            | some retLocs =>
              cases hsa : toSymArg T.toIsa i64 fn₂ with
              | none => simp [hal, hrl, hsa] at hci
              | some fnSa =>
                simp only [hal, hrl, hsa] at hci
                cases htg : abiTargets T.toIsa args₂ argLocs with
                | none => simp [htg] at hci
                | some tgts =>
                  cases hsh : shuffle T.toIsa hints.nslots hints.saved st1
                      ((fnSa, .gpr fnReg) :: tgts) (hints.deadFlags.getD ip false) with
                  | none => simp [htg, hsh] at hci
                  | some p3 =>
                    obtain ⟨sc, st2⟩ := p3
                    cases hb : bindAbiParams T.toIsa retLocs nv
                        (afterCallState T.toIsa hints.saved st2) with
                    | none => simp [htg, hsh, hb] at hci
                    | some st4' =>
                      simp only [htg, hsh, hb, Except.ok.injEq, Prod.mk.injEq] at hci
                      obtain ⟨rfl, rfl⟩ := hci
                      obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
                      simp only [List.append_assoc] at hc1
                      obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc1
                      obtain ⟨hsc, hcc⟩ := List.IsInfixAt.append hc2
                      simp only [wpRoInd] at hwp
                      obtain ⟨P, X', hspec, hk, hX⟩ := hwp
                      obtain ⟨hfnSpec, hbd⟩ := hind fn₁.val as bs (vals args₁) m P X' hhasInd hspec
                      have hzl : isZeroLeaf T.toIsa hints E tables = false := by
                        simp [isZeroLeaf, hhasInd]
                      have hmd4 : st4'.memDefs = .empty := bindAbiParams_memDefs hb
                      refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
                      refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
                      refine callInd_ok hy hfn hargs hfnR hcallF hhasInd hal hrl hsa htg hb
                        (by simpa only [List.append_assoc] using hcc) hok hA2 hI2 hspec hfnSpec hbd
                        (fun g cs xs m' hX' => by
                          have h := hRec.reclaimX g cs xs m' (hX g cs xs m' hX')
                          simpa [RfTop, hzl] using h)
                        fun rets m' s3 σ3 hP hA3 hI3 => ?_
                      refine run_congr (by simp; omega)
                        ((ih rets (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4' ft fwd
                          fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s3 σ3 m' hlk hck
                          (FT_congr (by simp; omega) hft) hFb hSc hRec
                          (hD.weaken fun _ hp => List.mem_append_right _ hp) hA3
                          (hmd4 ▸ MemDefsOk.empty _ _ _) hI3 (hk rets m' hP))

end Main

end Rega
end LeanQbe.T
