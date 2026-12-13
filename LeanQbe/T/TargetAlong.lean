module

public import LeanQbe.T.Target

/-!
# Generic Machine Simulation & `Target.along` Transport

ISA-independent transport of `GprTarget`, `GprTargetExt`, `VecTarget`, `FrameSpec`, and
`Target` along a step-simulating machine `M'` sharing `T`'s `(Reg, VReg, Cond, Directive)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Simulation / refinement witness transporting every specification on `T.mach` (`GprTarget`,
`VecTarget`, `FrameSpec`, `GprTargetExt`) onto a wrapped machine `M'` sharing `T`'s ISA (`Reg`,
`VReg`, `Cond`, `Directive`), e.g. non-stuttering `stepStrict` or IO/trace-carrying semantics. -/
structure MachineAlong (T : Target) (M' : Machine T.Reg T.VReg T.Cond T.Directive) where
  πHost : M'.Host → T.mach.Host
  πData : M'.MData → T.mach.MData
  πAddr : M'.Addr → T.mach.Addr
  πState : M'.State → T.mach.State
  πAddr_inj : ∀ {a b}, πAddr a = πAddr b → a = b
  πState_mk : ∀ s a, πState (M'.mkState s a) = T.mach.mkState (πData s) (πAddr a)
  getGpr_eq : ∀ s r, M'.getGpr s r = T.mach.getGpr (πData s) r
  getVec_eq : ∀ s v, M'.getVec s v = T.mach.getVec (πData s) v
  evalCond_eq : ∀ s c, M'.evalCond s c = T.mach.evalCond (πData s) c
  mem_eq : ∀ s, M'.mem s = T.mach.mem (πData s)
  prog_eq : ∀ h, M'.prog h = T.mach.prog (πHost h)
  addrOf_eq : ∀ h k, πAddr (M'.addrOf h k) = T.mach.addrOf (πHost h) k
  labelAddr_eq : ∀ h l, πAddr (M'.labelAddr h l) = T.mach.labelAddr (πHost h) l
  addrBits_eq : ∀ {r}, T.frame.callIdxReg? = some r →
    ∀ a, M'.addrBits a = T.mach.addrBits (πAddr a) := by intros; first | rfl | contradiction
  ofBits_eq : ∀ {r}, T.frame.callIdxReg? = some r →
    ∀ bv, πAddr (M'.ofBits bv) = T.mach.ofBits bv := by intros; first | rfl | contradiction
  addrBits_ro_eq : ∀ {fn}, T.frame.roAddr? = some fn →
    ∀ a, M'.addrBits a = T.mach.addrBits (πAddr a) := by intros; first | rfl | contradiction
  ofBits_ind_eq : ∀ {r}, T.frame.callIndReg? = some r →
    ∀ bv, πAddr (M'.ofBits bv) = T.mach.ofBits bv := by intros; first | rfl | contradiction
  addrBits_fn_eq : ∀ {fn}, T.frame.fnAddr? = some fn →
    ∀ a, M'.addrBits a = T.mach.addrBits (πAddr a) := by intros; first | rfl | contradiction
  label_spec : ∀ {h : M'.Host} {k : Nat} {l : Sym} {s : M'.MData} {post : M'.State → Prop},
    (M'.prog h)[k]? = some (T.frame.label l) → M'.Run h (k + 1) s post → M'.Run h k s post
  sim : ∀ {h : M'.Host} {P : T.mach.State → Prop} {st : M'.State},
    Eventually (T.mach.step (πHost h)) P (πState st) →
    Eventually (M'.step h) (fun st' => P (πState st')) st

namespace MachineAlong
variable {T : Target} {M' : Machine T.Reg T.VReg T.Cond T.Directive} (L : MachineAlong T M')
include L

theorem pc_eq (st : M'.State) : T.mach.pc (L.πState st) = L.πAddr (M'.pc st) := by
  have h := congrArg T.mach.pc (L.πState_mk (M'.data st) (M'.pc st))
  rwa [M'.mk_eta, T.mach.pc_mk] at h

theorem data_eq (st : M'.State) : T.mach.data (L.πState st) = L.πData (M'.data st) := by
  have h := congrArg T.mach.data (L.πState_mk (M'.data st) (M'.pc st))
  rwa [M'.mk_eta, T.mach.data_mk] at h

theorem getGpr_fun (s : M'.MData) : M'.getGpr s = T.mach.getGpr (L.πData s) :=
  funext (L.getGpr_eq s)

theorem keepsGpr_of {s s' : M'.MData} {rs : List T.Reg}
    (h : T.mach.KeepsGpr (L.πData s) (L.πData s') rs) : M'.KeepsGpr s s' rs :=
  fun r hr => by rw [L.getGpr_eq, L.getGpr_eq]; exact h r hr

theorem keepsVec_of {s s' : M'.MData} {vs : List T.VReg}
    (h : T.mach.KeepsVec (L.πData s) (L.πData s') vs) : M'.KeepsVec s s' vs :=
  fun v hv => by rw [L.getVec_eq, L.getVec_eq]; exact h v hv

theorem frame_of {cr : T.Cond → FlagMask} {s s' : M'.MData} {gClob : List T.Reg}
    {vClob : List T.VReg} {fClob : FlagMask}
    (h : T.mach.Frame cr (L.πData s) (L.πData s') gClob vClob fClob) :
    M'.Frame cr s s' gClob vClob fClob :=
  ⟨L.keepsGpr_of h.1, L.keepsVec_of h.2.1,
   fun c hc => by rw [L.evalCond_eq, L.evalCond_eq]; exact h.2.2 c hc⟩

theorem pargHolds1_to {s : M'.MData} {t : Ty} {pa : PArg T.Reg T.VReg T.Cond t} {v : Val t}
    (h : M'.PArgHolds s t pa v) : T.mach.PArgHolds (L.πData s) t pa v := by
  cases pa <;> simpa [Machine.PArgHolds, L.getGpr_eq, L.getVec_eq, L.evalCond_eq] using h

theorem pargHolds1Z_to {isZ : T.Reg → Bool} {s : M'.MData} {t : Ty}
    {pa : PArg T.Reg T.VReg T.Cond t} {v : Val t}
    (h : M'.PArgHoldsZ isZ s t pa v) : T.mach.PArgHoldsZ isZ (L.πData s) t pa v := by
  cases pa <;> simpa [Machine.PArgHoldsZ, L.getGpr_eq, L.getVec_eq, L.evalCond_eq] using h

theorem pdstHolds1_of {s' : M'.MData} {t : Ty} {pd : PDst T.Reg T.VReg T.Cond t} {v : Val t}
    (h : T.mach.PDstHolds (L.πData s') t pd v) : M'.PDstHolds s' t pd v := by
  cases pd <;> simpa [Machine.PDstHolds, L.getGpr_eq, L.getVec_eq, L.evalCond_eq] using h

theorem pdstHolds1Z_of {s' : M'.MData} {t : Ty} {pd : PDst T.Reg T.VReg T.Cond t} {v : Val t}
    (h : T.mach.PDstHoldsZ (L.πData s') t pd v) : M'.PDstHoldsZ s' t pd v := by
  cases pd <;>
    simpa [Machine.PDstHoldsZ, Machine.PDstHolds, L.getGpr_eq, L.getVec_eq,
      L.evalCond_eq] using h

theorem pargHolds_to {s : M'.MData} {sig : List Ty} {pas : Tup (PArg T.Reg T.VReg T.Cond) sig}
    {vs : Tup Val sig} (h : TRel (M'.PArgHolds s) pas vs) :
    TRel (T.mach.PArgHolds (L.πData s)) pas vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (L.pargHolds1_to h1) ih

theorem pargHoldsZ_to {isZ : T.Reg → Bool} {s : M'.MData} {sig : List Ty}
    {pas : Tup (PArg T.Reg T.VReg T.Cond) sig} {vs : Tup Val sig}
    (h : TRel (M'.PArgHoldsZ isZ s) pas vs) :
    TRel (T.mach.PArgHoldsZ isZ (L.πData s)) pas vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (L.pargHolds1Z_to h1) ih

theorem pdstHolds_of {s' : M'.MData} {rs : List Ty} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {rvs : Tup Val rs} (h : TRel (T.mach.PDstHolds (L.πData s')) dsts rvs) :
    TRel (M'.PDstHolds s') dsts rvs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (L.pdstHolds1_of h1) ih

theorem pdstHoldsZ_of {s' : M'.MData} {rs : List Ty} {dsts : Tup (PDst T.Reg T.VReg T.Cond) rs}
    {rvs : Tup Val rs} (h : TRel (T.mach.PDstHoldsZ (L.πData s')) dsts rvs) :
    TRel (M'.PDstHoldsZ s') dsts rvs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (L.pdstHolds1Z_of h1) ih

theorem flagCmpOk_of {s' : M'.MData} {w : Nat} {va vb : BitVec w} {eqNe : Bool}
    (h : FlagCmpOk T.mach T.gpr (L.πData s') va vb eqNe) : FlagCmpOk M' T.gpr s' va vb eqNe :=
  fun co cc hco hcc => by rw [L.evalCond_eq]; exact h co cc hco hcc

theorem scrOk_to {scr : List (T.Reg × BitVec 64)} {s : M'.MData}
    (h : ScrOk M' T.frame.scratch scr s) : ScrOk T.mach T.frame.scratch scr (L.πData s) :=
  fun p hp => ⟨(h p hp).1, by rw [← L.getGpr_eq]; exact (h p hp).2⟩

theorem scrOk_of {scr : List (T.Reg × BitVec 64)} {s' : M'.MData}
    (h : ScrOk T.mach T.frame.scratch scr (L.πData s')) : ScrOk M' T.frame.scratch scr s' :=
  fun p hp => ⟨(h p hp).1, by rw [L.getGpr_eq]; exact (h p hp).2⟩

theorem scrAddrOk_to {sa : Option (ScrAddr T.Reg)} {s : M'.MData}
    (h : ScrAddrOk M' T.frame.scratch T.gpr.scrAddrReg? sa s) :
    ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa (L.πData s) := by
  cases sa with
  | none => trivial
  | some a =>
    rcases h with ⟨sr, hsr, hm, har, hev⟩
    refine ⟨sr, hsr, hm, har, ?_⟩
    simpa [L.getGpr_fun] using hev

theorem scrAddrOk_of {sa : Option (ScrAddr T.Reg)} {s' : M'.MData}
    (h : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa (L.πData s')) :
    ScrAddrOk M' T.frame.scratch T.gpr.scrAddrReg? sa s' := by
  cases sa with
  | none => trivial
  | some a =>
    rcases h with ⟨sr, hsr, hm, har, hev⟩
    refine ⟨sr, hsr, hm, har, ?_⟩
    simpa [← L.getGpr_fun] using hev

theorem fallsTo {cr : T.Cond → FlagMask} {h : M'.Host} {k : Nat} {c : List T.Directive}
    {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    {s : M'.MData} {Q₁ : T.mach.MData → Prop} {Q₂ : M'.MData → Prop} {post : M'.State → Prop}
    (hft : ∀ {post₁ : T.mach.State → Prop},
      T.mach.FallsTo cr (L.πHost h) k c gClob vClob fClob (L.πData s) Q₁ post₁)
    (hmap : ∀ s', Q₁ (L.πData s') → M'.Frame cr s s' gClob vClob fClob → Q₂ s') :
    M'.FallsTo cr h k c gClob vClob fClob s Q₂ post := by
  intro hc hk
  let hr : T.mach.Run (L.πHost h) k (L.πData s)
      (fun st₁ => T.mach.pc st₁ = T.mach.addrOf (L.πHost h) (k + c.length) ∧
        Q₁ (T.mach.data st₁) ∧
        T.mach.Frame cr (L.πData s) (T.mach.data st₁) gClob vClob fClob) :=
    hft (L.prog_eq h ▸ hc) fun s₁ hq₁ hfr₁ => Eventually.done _
      ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
  have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
    simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr)
  refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hq, hfr⟩ => ?_
  rw [L.pc_eq, ← L.addrOf_eq] at hpc
  rw [L.data_eq] at hq hfr
  have hfr' := L.frame_of hfr
  have hr' := hk (M'.data st') (hmap (M'.data st') hq hfr') hfr'
  rwa [Machine.Run, ← L.πAddr_inj hpc, M'.mk_eta] at hr'

theorem jump1 {cr : T.Cond → FlagMask} {h : M'.Host} {k : Nat} {a₂ : M'.Addr}
    {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    {s : M'.MData} {post : M'.State → Prop}
    (hrun : ∀ {post₁ : T.mach.State → Prop},
      (∀ s₁, T.mach.Frame cr (L.πData s) s₁ gClob vClob fClob →
        T.mach.mem s₁ = T.mach.mem (L.πData s) →
        Eventually (T.mach.step (L.πHost h)) post₁ (T.mach.mkState s₁ (L.πAddr a₂))) →
      T.mach.Run (L.πHost h) k (L.πData s) post₁)
    (hk : ∀ s', M'.Frame cr s s' gClob vClob fClob → M'.mem s' = M'.mem s →
      Eventually (M'.step h) post (M'.mkState s' a₂)) :
    M'.Run h k s post := by
  let hr : T.mach.Run (L.πHost h) k (L.πData s)
      (fun st₁ => T.mach.pc st₁ = L.πAddr a₂ ∧
        T.mach.Frame cr (L.πData s) (T.mach.data st₁) gClob vClob fClob ∧
        T.mach.mem (T.mach.data st₁) = T.mach.mem (L.πData s)) :=
    hrun fun s₁ hfr₁ hm₁ => Eventually.done _
      ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
  have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
    simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr)
  refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hfr, hm⟩ => ?_
  rw [L.pc_eq] at hpc
  rw [L.data_eq] at hfr hm
  have hr' := hk (M'.data st') (L.frame_of hfr) (by rwa [L.mem_eq, L.mem_eq])
  rwa [← L.πAddr_inj hpc, M'.mk_eta] at hr'

theorem branch2 {cr : T.Cond → FlagMask} {h : M'.Host} {k : Nat} {aT aF : M'.Addr}
    {cond : Bool} {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    {s : M'.MData} {post : M'.State → Prop}
    (hrun : ∀ {post₁ : T.mach.State → Prop},
      (∀ s₁, T.mach.Frame cr (L.πData s) s₁ gClob vClob fClob →
        T.mach.mem s₁ = T.mach.mem (L.πData s) →
        (cond = true →
          Eventually (T.mach.step (L.πHost h)) post₁ (T.mach.mkState s₁ (L.πAddr aT))) ∧
        (cond = false →
          Eventually (T.mach.step (L.πHost h)) post₁ (T.mach.mkState s₁ (L.πAddr aF)))) →
      T.mach.Run (L.πHost h) k (L.πData s) post₁)
    (hk : ∀ s', M'.Frame cr s s' gClob vClob fClob → M'.mem s' = M'.mem s →
      (cond = true → Eventually (M'.step h) post (M'.mkState s' aT)) ∧
      (cond = false → Eventually (M'.step h) post (M'.mkState s' aF))) :
    M'.Run h k s post := by
  let hr : T.mach.Run (L.πHost h) k (L.πData s)
      (fun st₁ =>
        ((cond = true ∧ T.mach.pc st₁ = L.πAddr aT) ∨
         (cond = false ∧ T.mach.pc st₁ = L.πAddr aF)) ∧
        T.mach.Frame cr (L.πData s) (T.mach.data st₁) gClob vClob fClob ∧
        T.mach.mem (T.mach.data st₁) = T.mach.mem (L.πData s)) :=
    hrun fun s₁ hfr₁ hm₁ =>
      ⟨fun ht => Eventually.done _ ⟨Or.inl ⟨ht, T.mach.pc_mk _ _⟩,
        by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩,
       fun hf => Eventually.done _ ⟨Or.inr ⟨hf, T.mach.pc_mk _ _⟩,
        by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩⟩
  have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
    simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr)
  refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hfr, hm⟩ => ?_
  rw [L.pc_eq] at hpc
  rw [L.data_eq] at hfr hm
  have hcont := hk (M'.data st') (L.frame_of hfr) (by rwa [L.mem_eq, L.mem_eq])
  rcases hpc with ⟨ht, hpc⟩ | ⟨hf, hpc⟩
  · have hr' := hcont.1 ht; rwa [← L.πAddr_inj hpc, M'.mk_eta] at hr'
  · have hr' := hcont.2 hf; rwa [← L.πAddr_inj hpc, M'.mk_eta] at hr'

@[expose, reducible] def framePreds (P : FramePreds T.mach) : FramePreds M' where
  RetAddr a ra m := P.RetAddr a (L.πAddr ra) m
  raReg s ra := P.raReg (L.πData s) (L.πAddr ra)
  spEntry := P.spEntry
  spOk := P.spOk
  Saved sp ra ns m := P.Saved sp (L.πAddr ra) ns m
  CsFrame sp ra ns vals m := P.CsFrame sp (L.πAddr ra) ns vals m

theorem gprCore_along : GprTargetCore M' T.gpr T.frame.scratch where
  negCond_reads := T.gprSpec.negCond_reads
  negCond_eval s c := by rw [L.evalCond_eq, L.evalCond_eq]; exact T.gprSpec.negCond_eval _ c
  clearFlags_spec := L.fallsTo T.gprSpec.clearFlags_spec fun s' h _ =>
    ⟨fun c hc => by rw [L.evalCond_eq]; exact h.1 c hc,
     by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  mov_spec := L.fallsTo T.gprSpec.mov_spec fun s' h _ =>
    ⟨by rw [L.getGpr_eq, L.getGpr_eq]; exact h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  movi_spec := L.fallsTo T.gprSpec.movi_spec fun s' h _ =>
    ⟨by rw [L.getGpr_eq]; exact h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  setcc_spec hr := L.fallsTo (T.gprSpec.setcc_spec hr) fun s' h _ =>
    ⟨by simpa [L.getGpr_eq, L.evalCond_eq] using h.1,
     by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  jmp_spec {h k j l s post} hc ha hk :=
    L.jump1 (fun {_} hrun => T.gprSpec.jmp_spec (L.prog_eq h ▸ hc)
      (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) fun s₁ hfr₁ hm₁ => by
        simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁)
      hk
  jcc_spec {h k j c l s post} hc ha hk :=
    L.branch2 (cond := M'.evalCond s c) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + (T.gpr.jcc c l).length))
      (fun {_} hrun => T.gprSpec.jcc_spec (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq])
        (fun s₁ hfr₁ hm₁ => by
          simpa [Machine.Run, L.evalCond_eq, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  jnzGpr_spec {h k j r l b s post} hc ha hr hb hk :=
    L.branch2 (cond := b) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + (T.gpr.jnzGpr r l).1.length))
      (fun {_} hrun => T.gprSpec.jnzGpr_spec (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hr (by simpa [L.getGpr_eq] using hb)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  op_spec hop harg hdst hvs hwp :=
    L.fallsTo (T.gprSpec.op_spec hop harg hdst (L.pargHolds_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds_of h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  load_spec hld hrd hreg hv :=
    L.fallsTo (T.gprSpec.load_spec hld hrd hreg (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  store_spec hst hreg hva hok :=
    L.fallsTo (T.gprSpec.store_spec hst hreg (L.pargHolds1_to hva)
      (by simpa [L.mem_eq, L.getGpr_fun] using hok))
      fun s' h _ => by simpa [L.mem_eq, L.getGpr_fun] using h

theorem gprHooks_along : GprTargetHooks M' T.gpr T.frame.scratch where
  opZ_spec hfn hop harg hdst hvs hwp :=
    L.fallsTo (T.gprSpec.opZ_spec hfn hop harg hdst (L.pargHoldsZ_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds_of h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  load_zero32 hz := fun hld hrd hreg hv =>
    L.fallsTo (T.gprSpec.load_zero32 hz hld hrd hreg (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  load_zext hz := fun hld hrd hreg hv =>
    L.fallsTo (T.gprSpec.load_zext hz hld hrd hreg (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  op_zero32 hzu hop hdst harg hrd hvs hwp :=
    L.fallsTo (T.gprSpec.op_zero32 hzu hop hdst harg hrd (L.pargHolds_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1,
        by simpa [L.getGpr_eq] using h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testOp_spec htp harg hdst hva hvb :=
    L.fallsTo (T.gprSpec.testOp_spec htp harg hdst (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  cmpMem_spec hcm harg hdst hva hvb :=
    L.fallsTo (T.gprSpec.cmpMem_spec hcm harg hdst
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testMem_spec htm harg hdst hva hvb :=
    L.fallsTo (T.gprSpec.testMem_spec htm harg hdst
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  loadSext_spec hls hrd hreg hv :=
    L.fallsTo (T.gprSpec.loadSext_spec hls hrd hreg (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  cmpZeroJcc_spec {h k j co w r l c clob v s post} hcz hc ha hr hv hk :=
    L.branch2 (cond := co.evalBits v 0#w) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.gprSpec.cmpZeroJcc_spec hcz (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hr (by simpa [L.getGpr_eq] using hv)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  testJcc_spec {h k j neg w r mask l c clob v s post} htj hc ha hr hv hk :=
    L.branch2 (cond := (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w)
      (aT := M'.addrOf h j) (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.gprSpec.testJcc_spec htj (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hr (by simpa [L.getGpr_eq] using hv)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  aluMem_spec hal harg hrd hva hvb hwp :=
    L.fallsTo (T.gprSpec.aluMem_spec hal harg hrd
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1,
        by simpa [L.getGpr_eq] using h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  aluMem_zero32 hz := fun hal harg hrd hva hvb hwp =>
    L.fallsTo (T.gprSpec.aluMem_zero32 hz hal harg hrd
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1,
        by simpa [L.getGpr_eq] using h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  jnzMem_spec {h k j a inv l c clob v8 b s post} hjm hc ha hreg hv hb hk :=
    L.branch2 (cond := if inv then !b else b) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.gprSpec.jnzMem_spec hjm (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hreg
        (by simpa [L.mem_eq, L.getGpr_fun] using hv) hb
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  rmwMem_spec hrm harg hva hok hvb hwp :=
    L.fallsTo (T.gprSpec.rmwMem_spec hrm harg (by simpa [L.mem_eq, L.getGpr_fun] using hva)
      (by simpa [L.mem_eq, L.getGpr_fun] using hok) (L.pargHolds1_to hvb) hwp)
      fun s' h _ => ⟨h.choose, h.choose_spec.1,
        by simpa [L.mem_eq, L.getGpr_fun] using h.choose_spec.2⟩
  leaArith_spec hl hrb hidx hrd hvb hvi :=
    L.fallsTo (T.gprSpec.leaArith_spec hl hrb hidx hrd
      (fun r hr => by simpa [L.getGpr_eq] using hvb r hr)
      (by simpa [L.getGpr_eq] using hvi))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  leaArith_zero32 hz := fun hl hrb hidx hrd hvb hvi =>
    L.fallsTo (T.gprSpec.leaArith_zero32 hz hl hrb hidx hrd
      (fun r hr => by simpa [L.getGpr_eq] using hvb r hr)
      (by simpa [L.getGpr_eq] using hvi))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  jnzGprInv_spec {fn h k j r inv l b s post} hfn hc ha hr hb hk :=
    L.branch2 (cond := if inv then !b else b) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + (fn r inv l).1.length))
      (fun {_} hrun => T.gprSpec.jnzGprInv_spec hfn (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hr (by simpa [L.getGpr_eq] using hb)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  op_boolFlag_spec hbf hop harg hdst hvs hwp :=
    L.fallsTo (T.gprSpec.op_boolFlag_spec hbf hop harg hdst (L.pargHolds_to hvs) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds1_of h.1.choose_spec.2.1,
        by rw [L.evalCond_eq]; exact h.1.choose_spec.2.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  op_cmpFlags_spec hcmo hop harg hdst hva hvb :=
    L.fallsTo (T.gprSpec.op_cmpFlags_spec hcmo hop harg hdst
      (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, L.flagCmpOk_of h.2.1,
       by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  op_aluZero_spec halu hcl hop harg hdst hvs hwp :=
    L.fallsTo (T.gprSpec.op_aluZero_spec halu hcl hop harg hdst (L.pargHolds_to hvs) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds1_of h.1.choose_spec.2.1,
        fun rd hw hpd hzu => by simpa [L.getGpr_eq] using h.1.choose_spec.2.2.1 rd hw hpd hzu,
        L.flagCmpOk_of h.1.choose_spec.2.2.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testOp_boolFlag_spec ht := fun hcl hcc htp harg hdst hva hvb =>
    L.fallsTo (T.gprSpec.testOp_boolFlag_spec ht hcl hcc htp harg hdst
      (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.evalCond_eq]; exact h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  testMem_boolFlag_spec ht := fun hcl hcc htm harg hdst hva hvb =>
    L.fallsTo (T.gprSpec.testMem_boolFlag_spec ht hcl hcc htm harg hdst
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.evalCond_eq]; exact h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  cmpMem_flags_spec hcmo hcm harg hdst hva hvb :=
    L.fallsTo (T.gprSpec.cmpMem_flags_spec hcmo hcm harg hdst
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, L.flagCmpOk_of h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩

theorem gprHooksExt_along : GprTargetHooksExt M' T.gpr T.frame.scratch where
  loadZextIdx_spec hld hrd hrb hri hvb hvi hva :=
    L.fallsTo (T.gprSpec.loadZextIdx_spec hld hrd hrb hri
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  loadZextIdx_zero32 hz := fun hld hrd hrb hri hvb hvi hva =>
    L.fallsTo (T.gprSpec.loadZextIdx_zero32 hz hld hrd hrb hri
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  loadZextIdx_zext hz := fun hld hrd hrb hri hvb hvi hva =>
    L.fallsTo (T.gprSpec.loadZextIdx_zext hz hld hrd hrb hri
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  loadSextZextIdx_spec hld hrd hrb hri hvb hvi hva :=
    L.fallsTo (T.gprSpec.loadSextZextIdx_spec hld hrd hrb hri
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  storeZextIdx_spec hst harg hrb hri hva hvb hvi hok :=
    L.fallsTo (T.gprSpec.storeZextIdx_spec hst harg hrb hri (L.pargHolds1_to hva)
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hok))
      fun s' h _ => by simpa [L.mem_eq] using h
  leaArithZext_spec hl hrb hidx hrd hvb hvi :=
    L.fallsTo (T.gprSpec.leaArithZext_spec hl hrb hidx hrd
      (fun r hr => by simpa [L.getGpr_eq] using hvb r hr)
      (by simpa [L.getGpr_eq] using hvi))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  moviDeadFlags?_spec hfn :=
    L.fallsTo (T.gprSpec.moviDeadFlags?_spec hfn) fun s' h _ =>
      ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftAlu_spec hsa hra hrb hrd hva hvb :=
    L.fallsTo (T.gprSpec.shiftAlu_spec hsa hra hrb hrd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftAlu_zero32 hz := fun hsa hra hrb hrd hva hvb =>
    L.fallsTo (T.gprSpec.shiftAlu_zero32 hz hsa hra hrb hrd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftCmp_spec hsc hra hrb hpd hva hvb :=
    L.fallsTo (T.gprSpec.shiftCmp_spec hsc hra hrb hpd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftCmp_flags_spec hfl hsc hra hrb hpd hva hvb :=
    L.fallsTo (T.gprSpec.shiftCmp_flags_spec hfl hsc hra hrb hpd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, L.flagCmpOk_of h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  setcc_zext hz := fun hr =>
    L.fallsTo (T.gprSpec.setcc_zext hz hr) fun s' h _ =>
      ⟨by simpa [L.getGpr_eq, L.evalCond_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  op_zext hze hop harg hrd hvs hwp :=
    L.fallsTo (T.gprSpec.op_zext hze hop harg hrd (L.pargHolds_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1, by simpa [L.getGpr_eq] using h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testOp_zext hz := fun htp harg hrd hva hvb =>
    L.fallsTo (T.gprSpec.testOp_zext hz htp harg hrd (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  cmpMem_zext hz := fun hcm harg hrd hva hvb =>
    L.fallsTo (T.gprSpec.cmpMem_zext hz hcm harg hrd
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testMem_zext hz := fun htm harg hrd hva hvb =>
    L.fallsTo (T.gprSpec.testMem_zext hz htm harg hrd
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftCmp_zext hz := fun hsc hra hrb hrd hva hvb =>
    L.fallsTo (T.gprSpec.shiftCmp_zext hz hsc hra hrb hrd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  mulHi_spec hfn hm harg hrd hva hvb :=
    L.fallsTo (T.gprSpec.mulHi_spec hfn hm harg hrd (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  storeScr_spec hfn hst harg hscr hva hok :=
    L.fallsTo (T.gprSpec.storeScr_spec hfn hst harg (L.scrOk_to hscr) (L.pargHolds1_to hva)
      (by simpa [L.mem_eq, L.getGpr_fun] using hok))
      fun s' h _ => ⟨by simpa [L.mem_eq, L.getGpr_fun] using h.1, L.scrOk_of h.2⟩
  storeZextIdxScr_spec hfn hst harg hrb hri hscr hva hvb hvi hok :=
    L.fallsTo (T.gprSpec.storeZextIdxScr_spec hfn hst harg hrb hri (L.scrOk_to hscr)
      (L.pargHolds1_to hva) (by simpa [L.getGpr_eq] using hvb)
      (by simpa [L.getGpr_eq] using hvi) (by simpa [L.mem_eq] using hok))
      fun s' h _ => ⟨by simpa [L.mem_eq] using h.1, L.scrOk_of h.2⟩
  loadScr_spec hfn hld hrd hreg hscr hv :=
    L.fallsTo (T.gprSpec.loadScr_spec hfn hld hrd hreg (L.scrOk_to hscr)
      (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hz ht => by simpa [L.getGpr_eq] using h.2.1 hz ht,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.1, L.scrOk_of h.2.2.2⟩
  loadZextIdxScr_spec hfn hld hrd hrb hri hscr hvb hvi hva :=
    L.fallsTo (T.gprSpec.loadZextIdxScr_spec hfn hld hrd hrb hri (L.scrOk_to hscr)
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hz ht => by simpa [L.getGpr_eq] using h.2.1 hz ht,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.1, L.scrOk_of h.2.2.2⟩
  opScr_spec hfn hop harg hdst hscr hvs hwp :=
    L.fallsTo (T.gprSpec.opScr_spec hfn hop harg hdst (L.scrOk_to hscr) (L.pargHolds_to hvs) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds_of h.1.choose_spec.2.1,
        fun hdr hze => by simpa [L.getGpr_eq] using h.1.choose_spec.2.2.1 hdr hze,
        fun {co w pa pb pd lf h1 h2 _he} hpa hpd hcmo =>
          L.flagCmpOk_of (h.1.choose_spec.2.2.2 (h2 := h2) (_he := _he) hpa hpd hcmo)⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2.1, L.scrOk_of h.2.2⟩
  ccmp_spec hfn hcc harg hva hvb :=
    L.fallsTo (T.gprSpec.ccmp_spec hfn hcc harg (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨by simpa [L.evalCond_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  selectNeg_spec hfn hsn hpc hrx hrd hvc hvx :=
    L.fallsTo (T.gprSpec.selectNeg_spec hfn hsn hpc hrx hrd (L.pargHolds1_to hvc)
      (by simpa [L.getGpr_eq] using hvx))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hn hz => by simpa [L.getGpr_eq] using h.2.1 hn hz,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  cmpZeroMemJcc_spec {fn h k j co w a l c clob va s post} hfn hcz hc ha hreg hva hk :=
    L.branch2 (cond := co.evalBits va 0#w) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.gprSpec.cmpZeroMemJcc_spec hfn hcz (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hreg
        (by simpa [L.mem_eq, L.getGpr_fun] using hva)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  cmpZeroMemZextIdxJcc_spec {fn h k j co w rb ri sc disp l c clob va vb vi s post}
      hfn hcz hc ha hrb hri hvb hvi hva hk :=
    L.branch2 (cond := co.evalBits va 0#w) (aT := M'.addrOf h j)
      (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.gprSpec.cmpZeroMemZextIdxJcc_spec hfn hcz (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hrb hri
        (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
        (by simpa [L.mem_eq] using hva)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk
  opZ_zext hze hfn hop harg hdst hvs hwp :=
    L.fallsTo (T.gprSpec.opZ_zext hze hfn hop harg hdst (L.pargHoldsZ_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHoldsZ_of h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  bitfield_spec hfn hbf hrn hrd hvx :=
    L.fallsTo (T.gprSpec.bitfield_spec hfn hbf hrn hrd (by simpa [L.getGpr_eq] using hvx))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hw hz => by simpa [L.getGpr_eq] using h.2.1 hw hz,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  selectExt_spec hfn hse hpc hra hrb hrd hvc hva hvb :=
    L.fallsTo (T.gprSpec.selectExt_spec hfn hse hpc hra hrb hrd (L.pargHolds1_to hvc)
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hn hz => by simpa [L.getGpr_eq] using h.2.1 hn hz,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  shiftInvAlu_spec hfn hsi hra hrb hrd hva hvb :=
    L.fallsTo (T.gprSpec.shiftInvAlu_spec hfn hsi hra hrb hrd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  shiftTest_spec hfn hst hra hrb hpd hva hvb :=
    L.fallsTo (T.gprSpec.shiftTest_spec hfn hst hra hrb hpd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hprd => by simpa [L.getGpr_eq] using h.2.1 hz rd hprd,
        L.flagCmpOk_of h.2.2.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2⟩
  shiftCmnZero_spec hfn hsc hra hrb hpd hva hvb :=
    L.fallsTo (T.gprSpec.shiftCmnZero_spec hfn hsc hra hrb hpd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hprd => by simpa [L.getGpr_eq] using h.2.1 hz rd hprd,
        L.flagCmpOk_of h.2.2.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2⟩
  cmnImmZero_spec hfn hcm hra hpd hva :=
    L.fallsTo (T.gprSpec.cmnImmZero_spec hfn hcm hra hpd (by simpa [L.getGpr_eq] using hva))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hprd => by simpa [L.getGpr_eq] using h.2.1 hz rd hprd,
        L.flagCmpOk_of h.2.2.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2⟩
  shiftCmnNegEqNe_spec ho hfn hsc hra hrb hpd hva hvb :=
    L.fallsTo (T.gprSpec.shiftCmnNegEqNe_spec ho hfn hsc hra hrb hpd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hprd => by simpa [L.getGpr_eq] using h.2.1 hz rd hprd,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩

theorem gpr_along : GprTarget M' T.gpr T.frame.scratch :=
  { toGprTargetCore := L.gprCore_along
    toGprTargetHooks := L.gprHooks_along
    toGprTargetHooksExt := L.gprHooksExt_along }

theorem gprExt_along : GprTargetExt M' T.gpr T.frame.scratch where
  cmpMemZextIdx_spec hcm hrb hri hpb hpd hvb hvi hva hpbv :=
    L.fallsTo (T.gprSpecExt.cmpMemZextIdx_spec hcm hrb hri hpb hpd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  cmpMemZextIdx_flags_spec hcmo hcm hrb hri hpb hpd hvb hvi hva hpbv :=
    L.fallsTo (T.gprSpecExt.cmpMemZextIdx_flags_spec hcmo hcm hrb hri hpb hpd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, L.flagCmpOk_of h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  cmpMemZextIdx_zext hz := fun hcm hrb hri hpb hrd hvb hvi hva hpbv =>
    L.fallsTo (T.gprSpecExt.cmpMemZextIdx_zext hz hcm hrb hri hpb hrd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  widenZextCmp_aluMem_none := T.gprSpecExt.widenZextCmp_aluMem_none
  op_sub_zext32 hw := fun hm hc hrx hrd hop hv =>
    L.fallsTo (T.gprSpecExt.op_sub_zext32 hw hm hc hrx hrd hop (by simpa [L.getGpr_eq] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  opScr_sub_zext32 hw := fun hfn hm hc hrx hrd hop hscr hv =>
    L.fallsTo (T.gprSpecExt.opScr_sub_zext32 hw hfn hm hc hrx hrd hop (L.scrOk_to hscr)
      (by simpa [L.getGpr_eq] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.1,
        L.scrOk_of h.2.2⟩
  opAddrScr_sub_zext32 hw := fun hfn hm hc hrx hrd hop hscr hsa hv =>
    L.fallsTo (T.gprSpecExt.opAddrScr_sub_zext32 hw hfn hm hc hrx hrd hop (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.getGpr_eq] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.1,
        L.scrOk_of h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  storeAddrScr_spec hfn hst harg hscr hsa hva hok :=
    L.fallsTo (T.gprSpecExt.storeAddrScr_spec hfn hst harg (L.scrOk_to hscr) (L.scrAddrOk_to hsa)
      (L.pargHolds1_to hva) (by simpa [L.mem_eq, L.getGpr_fun] using hok))
      fun s' h _ => ⟨by simpa [L.mem_eq, L.getGpr_fun] using h.1,
        L.scrOk_of h.2.1, L.scrAddrOk_of h.2.2⟩
  storeZextIdxAddrScr_spec hfn hst harg hrb hri hscr hsa hva hvb hvi hok :=
    L.fallsTo (T.gprSpecExt.storeZextIdxAddrScr_spec hfn hst harg hrb hri (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (L.pargHolds1_to hva) (by simpa [L.getGpr_eq] using hvb)
      (by simpa [L.getGpr_eq] using hvi) (by simpa [L.mem_eq] using hok))
      fun s' h _ => ⟨by simpa [L.mem_eq] using h.1, L.scrOk_of h.2.1, L.scrAddrOk_of h.2.2⟩
  loadAddrScr_spec hfn hld hrd hreg hscr hsa hv :=
    L.fallsTo (T.gprSpecExt.loadAddrScr_spec hfn hld hrd hreg (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hz ht => by simpa [L.getGpr_eq] using h.2.1 hz ht,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.1, L.scrOk_of h.2.2.2.1,
        L.scrAddrOk_of h.2.2.2.2⟩
  loadZextIdxAddrScr_spec hfn hld hrd hrb hri hscr hsa hvb hvi hva :=
    L.fallsTo (T.gprSpecExt.loadZextIdxAddrScr_spec hfn hld hrd hrb hri (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hz ht => by simpa [L.getGpr_eq] using h.2.1 hz ht,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.1, L.scrOk_of h.2.2.2.1,
        L.scrAddrOk_of h.2.2.2.2⟩
  opAddrScr_spec hfn hop harg hdst hscr hsa hvs hwp :=
    L.fallsTo (T.gprSpecExt.opAddrScr_spec hfn hop harg hdst (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (L.pargHolds_to hvs) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds_of h.1.choose_spec.2.1,
        fun hdr hze => by simpa [L.getGpr_eq] using h.1.choose_spec.2.2.1 hdr hze,
        fun {co w pa pb pd lf h1 h2 _he} hpa hpd hcmo =>
          L.flagCmpOk_of (h.1.choose_spec.2.2.2 (h2 := h2) (_he := _he) hpa hpd hcmo)⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2.1, L.scrOk_of h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  leaArithScr_spec hfn hl hrb hidx hrd hsa hvb hvi :=
    L.fallsTo (T.gprSpecExt.leaArithScr_spec hfn hl hrb hidx hrd (L.scrAddrOk_to hsa)
      (fun r hr => by simpa [L.getGpr_eq] using hvb r hr)
      (by simpa [L.getGpr_eq] using hvi))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hw hz => by simpa [L.getGpr_eq] using h.2.1 hw hz,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  leaArithZextScr_spec hfn hl hrb hidx hrd hsa hvb hvi :=
    L.fallsTo (T.gprSpecExt.leaArithZextScr_spec hfn hl hrb hidx hrd (L.scrAddrOk_to hsa)
      (fun r hr => by simpa [L.getGpr_eq] using hvb r hr)
      (by simpa [L.getGpr_eq] using hvi))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.1, L.scrAddrOk_of h.2.2⟩
  shiftAlu_scrReg_spec hsr hsa hra hrb hrd hva hvb :=
    L.fallsTo (T.gprSpecExt.shiftAlu_scrReg_spec hsr hsa hra hrb hrd
      (by simpa [L.getGpr_eq] using hva) (by simpa [L.getGpr_eq] using hvb))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.1,
        by rw [L.getGpr_eq, L.getGpr_eq]; exact h.2.2⟩
  opAddrScr_aluZero_spec hfn halu hcl hop harg hdst hscr hsa hvs hwp :=
    L.fallsTo (T.gprSpecExt.opAddrScr_aluZero_spec hfn halu hcl hop harg hdst (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (L.pargHolds_to hvs) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds1_of h.1.choose_spec.2.1,
        fun rd hw hpd hzu => by simpa [L.getGpr_eq] using h.1.choose_spec.2.2.1 rd hw hpd hzu,
        L.flagCmpOk_of h.1.choose_spec.2.2.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2.1, L.scrOk_of h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  cmpMemAddrScr_spec hfn hcm harg hpd hscr hsa hva hvb :=
    L.fallsTo (T.gprSpecExt.cmpMemAddrScr_spec hfn hcm harg hpd (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hpd' => by simpa [L.getGpr_eq] using h.2.1 hz rd hpd',
        fun lf hfl => L.flagCmpOk_of (h.2.2.1 lf hfl),
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2.1,
        L.scrOk_of h.2.2.2.2.1, L.scrAddrOk_of h.2.2.2.2.2⟩
  cmpMemZextIdxAddrScr_spec hfn hcm hrb hri hpb hpd hscr hsa hvb hvi hva hpbv :=
    L.fallsTo (T.gprSpecExt.cmpMemZextIdxAddrScr_spec hfn hcm hrb hri hpb hpd (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun hz rd hpd' => by simpa [L.getGpr_eq] using h.2.1 hz rd hpd',
        fun lf hfl => L.flagCmpOk_of (h.2.2.1 lf hfl),
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2.1,
        L.scrOk_of h.2.2.2.2.1, L.scrAddrOk_of h.2.2.2.2.2⟩
  loadSextAddrScr_spec hfn hld hrd hreg hscr hsa hv :=
    L.fallsTo (T.gprSpecExt.loadSextAddrScr_spec hfn hld hrd hreg (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.1,
        L.scrOk_of h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  loadSextZextIdxAddrScr_spec hfn hld hrd hrb hri hscr hsa hvb hvi hva :=
    L.fallsTo (T.gprSpecExt.loadSextZextIdxAddrScr_spec hfn hld hrd hrb hri (L.scrOk_to hscr)
      (L.scrAddrOk_to hsa) (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2.1,
        L.scrOk_of h.2.2.1, L.scrAddrOk_of h.2.2.2⟩
  mulAdd_spec hfn hma hrn hrm hra hrd hvn hvm hva :=
    L.fallsTo (T.gprSpecExt.mulAdd_spec hfn hma hrn hrm hra hrd
      (by simpa [L.getGpr_eq] using hvn) (by simpa [L.getGpr_eq] using hvm)
      (by simpa [L.getGpr_eq] using hva))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1,
        fun hw hz => by simpa [L.getGpr_eq] using h.2.1 hw hz,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  testMemZextIdx_spec hfn htm hrb hri hpb hpd hvb hvi hva hpbv :=
    L.fallsTo (T.gprSpecExt.testMemZextIdx_spec hfn htm hrb hri hpb hpd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testMemZextIdx_boolFlag_spec ht := fun hfn hcl hcc htm hrb hri hpb hpd hvb hvi hva hpbv =>
    L.fallsTo (T.gprSpecExt.testMemZextIdx_boolFlag_spec ht hfn hcl hcc htm hrb hri hpb hpd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨L.pdstHolds1_of h.1, by rw [L.evalCond_eq]; exact h.2.1,
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2⟩
  testMemZextIdx_zext hz := fun hfn htm hrb hri hpb hrd hvb hvi hva hpbv =>
    L.fallsTo (T.gprSpecExt.testMemZextIdx_zext hz hfn htm hrb hri hpb hrd
      (by simpa [L.getGpr_eq] using hvb) (by simpa [L.getGpr_eq] using hvi)
      (by simpa [L.mem_eq] using hva) (L.pargHolds1_to hpbv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  testOpScr_spec hfn hto harg hpd hscr hva hvb :=
    L.fallsTo (T.gprSpecExt.testOpScr_spec hfn hto harg hpd (L.scrOk_to hscr)
      (L.pargHolds1_to hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun ht hcl cc hcc => by rw [L.evalCond_eq]; exact h.2.1 ht hcl cc hcc,
        fun hz rd hpd' => by simpa [L.getGpr_eq] using h.2.2.1 hz rd hpd',
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2.1, L.scrOk_of h.2.2.2.2⟩
  testMemScr_spec hfn htm harg hpd hscr hva hvb :=
    L.fallsTo (T.gprSpecExt.testMemScr_spec hfn htm harg hpd (L.scrOk_to hscr)
      (by simpa [L.mem_eq, L.getGpr_fun] using hva) (L.pargHolds1_to hvb))
      fun s' h _ => ⟨L.pdstHolds1_of h.1,
        fun ht hcl cc hcc => by rw [L.evalCond_eq]; exact h.2.1 ht hcl cc hcc,
        fun hz rd hpd' => by simpa [L.getGpr_eq] using h.2.2.1 hz rd hpd',
        by rw [L.mem_eq, L.mem_eq]; exact h.2.2.2.1, L.scrOk_of h.2.2.2.2⟩

theorem vec_along : VecTarget M' T.vec T.gpr.condReads T.frame.sp T.frame.scratch
    T.frameSpec.spOk where
  vecScratch_disj := T.vecSpec.vecScratch_disj
  vecArgRegs_nodup := T.vecSpec.vecArgRegs_nodup
  vecRetRegs_nodup := T.vecSpec.vecRetRegs_nodup
  abiVec_slot := T.vecSpec.abiVec_slot
  vmov_spec := L.fallsTo T.vecSpec.vmov_spec fun s' h _ =>
    ⟨by simpa [L.getVec_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vmovi_spec hm hv := L.fallsTo (T.vecSpec.vmovi_spec hm hv) fun s' h _ =>
    ⟨by simpa [L.getVec_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vslotSt_spec hv hsp hm :=
    L.fallsTo (T.vecSpec.vslotSt_spec hv (by simpa [L.getGpr_eq] using hsp)
      (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => by simpa [L.mem_eq, L.getGpr_eq, L.getVec_eq] using h
  vslotLd_spec hv hsp hm :=
    L.fallsTo (T.vecSpec.vslotLd_spec hv (by simpa [L.getGpr_eq] using hsp)
      (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getVec_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vop_spec hop hrg hrv hdg hdv hvs hwp :=
    L.fallsTo (T.vecSpec.vop_spec hop hrg hrv hdg hdv (L.pargHolds_to hvs) hwp) fun s' h _ =>
      ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds_of h.1.choose_spec.2⟩,
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vload_spec hld hvd hreg hv :=
    L.fallsTo (T.vecSpec.vload_spec hld hvd hreg (by simpa [L.mem_eq, L.getGpr_fun] using hv))
      fun s' h _ => ⟨by simpa [L.getVec_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vstore_spec hst hreg hvs hv hok :=
    L.fallsTo (T.vecSpec.vstore_spec hst hreg hvs (by simpa [L.getVec_eq] using hv)
      (by simpa [L.mem_eq, L.getGpr_fun] using hok))
      fun s' h _ => by simpa [L.mem_eq, L.getGpr_fun] using h
  vffmaMem_spec hfn hc haR hpaG hvd hpaV hha hload hhc hwp :=
    L.fallsTo (T.vecSpec.vffmaMem_spec hfn hc haR hpaG hvd hpaV (L.pargHolds1_to hha)
      (by simpa [L.mem_eq, L.getGpr_fun] using hload) (L.pargHolds1_to hhc) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds1_of h.1.choose_spec.2⟩,
        by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  vfcvtMem_spec hfn hc haR hvd hload hwp :=
    L.fallsTo (T.vecSpec.vfcvtMem_spec hfn hc haR hvd
      (by simpa [L.mem_eq, L.getGpr_fun] using hload) hwp)
      fun s' h _ => ⟨⟨h.1.choose, h.1.choose_spec.1, L.pdstHolds1_of h.1.choose_spec.2⟩,
        by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  fcmpJcc_spec {fn h k j o f pa pb inv l c clob va vb s post}
      hfn hfj hc ha hrg hrv hva hvb hk :=
    L.branch2 (cond := if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb)
      (aT := M'.addrOf h j) (aF := M'.addrOf h (k + c.length))
      (fun {_} hrun => T.vecSpec.fcmpJcc_spec hfn hfj (L.prog_eq h ▸ hc)
        (by rw [← L.labelAddr_eq, ha, L.addrOf_eq]) hrg hrv
        (L.pargHolds1_to hva) (L.pargHolds1_to hvb)
        (fun s₁ hfr₁ hm₁ => by simpa [Machine.Run, L.addrOf_eq] using hrun s₁ hfr₁ hm₁))
      hk

theorem frameSpec_along :
    FrameSpec M' T.frame T.gpr.condReads (L.framePreds T.frameSpec.toFramePreds) where
  sp_disj := T.frameSpec.spec.sp_disj
  scratch_disj := T.frameSpec.spec.scratch_disj
  cs_disj := T.frameSpec.spec.cs_disj
  ra_disj := T.frameSpec.spec.ra_disj
  argRegs_nodup := T.frameSpec.spec.argRegs_nodup
  retRegs_nodup := T.frameSpec.spec.retRegs_nodup
  retAddr_region a ra m h := T.frameSpec.spec.retAddr_region a (L.πAddr ra) m h
  raReg_of_raRegs s s' ra hr hra :=
    T.frameSpec.spec.raReg_of_raRegs (L.πData s) (L.πData s') (L.πAddr ra)
      (fun r hr' => by rw [← L.getGpr_eq, ← L.getGpr_eq]; exact hr r hr') hra
  slots_le_frameSize := T.frameSpec.spec.slots_le_frameSize
  spOk_frame := T.frameSpec.spec.spOk_frame
  spEntry_call := T.frameSpec.spec.spEntry_call
  labelAddr_eq {h k l} hk hf := L.πAddr_inj <| by
    rw [L.labelAddr_eq, L.addrOf_eq]
    exact T.frameSpec.spec.labelAddr_eq (L.prog_eq h ▸ hk) fun j hj => by
      simpa [L.prog_eq] using hf j hj
  label_spec := L.label_spec
  prologue_spec {h k ns s ra G post} hra hsp hsz hm :=
    L.fallsTo
      (T.frameSpec.spec.prologue_spec hra (by simpa [L.getGpr_eq] using hsp) hsz
        (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by simpa [L.mem_eq, L.getGpr_eq] using h.2⟩
  epilogue_spec {h k ns s ra G post} hsp hsz hm :=
    L.fallsTo
      (T.frameSpec.spec.epilogue_spec (by simpa [L.getGpr_eq] using hsp) hsz
        (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, h.2.1,
        by simpa [L.mem_eq, L.getGpr_eq] using h.2.2⟩
  slotSt_spec {h k i r s G post} hr hsp hm :=
    L.fallsTo
      (T.frameSpec.spec.slotSt_spec hr (by simpa [L.getGpr_eq] using hsp)
        (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => by simpa [L.mem_eq, L.getGpr_eq] using h
  slotLd_spec {h k i rd v s G post} hrd hsp hm :=
    L.fallsTo
      (T.frameSpec.spec.slotLd_spec hrd (by simpa [L.getGpr_eq] using hsp)
        (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  canonAbi_spec {h k t r v s post} ht hr hv :=
    L.fallsTo
      (T.frameSpec.spec.canonAbi_spec ht hr (by simpa [L.getGpr_eq] using hv))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  call_spec {h k sym s G post} hc hm hk := by
    let hr : T.mach.Run (L.πHost h) k (L.πData s)
        (fun st₁ =>
          T.mach.pc st₁ = T.mach.labelAddr (L.πHost h) sym ∧
          T.mach.getGpr (T.mach.data st₁) T.frame.sp =
            T.mach.getGpr (L.πData s) T.frame.sp - BitVec.ofNat 64 T.frame.raBytes ∧
          T.mach.Frame T.gpr.condReads (L.πData s) (T.mach.data st₁)
            (T.frame.sp :: T.frame.raRegs ++ T.frame.scratch) [] FlagMask.all ∧
          T.frameSpec.raReg (T.mach.data st₁)
            (T.mach.addrOf (L.πHost h) (k + (T.frame.call sym).length)) ∧
          (T.mach.mem (T.mach.data st₁) =⋆
            T.frameSpec.RetAddr (T.mach.getGpr (T.mach.data st₁) T.frame.sp)
              (T.mach.addrOf (L.πHost h) (k + (T.frame.call sym).length)) ⋆ G)) :=
      T.frameSpec.spec.call_spec (L.prog_eq h ▸ hc) (by simpa [L.mem_eq, L.getGpr_eq] using hm)
        fun s₁ hsp hfr hra hm₁ => Eventually.done _
          ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk],
           by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
    have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
      simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr)
    refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hsp, hfr, hra, hm'⟩ => ?_
    rw [L.pc_eq, ← L.labelAddr_eq] at hpc
    rw [L.data_eq] at hsp hfr hra hm'
    have hr' := hk (M'.data st') (by simpa [L.getGpr_eq] using hsp) (L.frame_of hfr)
      (by simpa [framePreds, L.addrOf_eq] using hra)
      (by simpa [framePreds, L.mem_eq, L.getGpr_eq, L.addrOf_eq] using hm')
    rwa [← L.πAddr_inj hpc, M'.mk_eta] at hr'
  preCallVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} => L.fallsTo hft fun s' h _ =>
      ⟨fun vr => by simpa [L.getVec_eq] using h.1 vr, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩⟩
  epilogueVzero_spec hvz :=
    let ⟨vClob, hft⟩ := T.frameSpec.spec.epilogueVzero_spec hvz
    ⟨vClob, fun {_ _ _ _} => L.fallsTo hft fun s' h _ =>
      ⟨fun vr => by simpa [L.getVec_eq] using h.1 vr, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩⟩
  exitJmp_spec {h k sym s post} hc hk :=
    L.jump1 (a₂ := M'.labelAddr h sym)
      (fun {_} hrun => T.frameSpec.spec.exitJmp_spec (L.prog_eq h ▸ hc) fun s₁ hfr₁ hm₁ => by
        simpa [Machine.Run, L.labelAddr_eq] using hrun s₁ hfr₁ hm₁)
      hk
  ret_spec {h k s ra R post} hc hra hm hk := by
    let hr : T.mach.Run (L.πHost h) k (L.πData s)
        (fun st₁ =>
          T.mach.pc st₁ = L.πAddr ra ∧
          T.mach.KeepsGpr (L.πData s) (T.mach.data st₁) (T.frame.sp :: T.frame.scratch) ∧
          T.mach.KeepsVec (L.πData s) (T.mach.data st₁) [] ∧
          T.mach.getGpr (T.mach.data st₁) T.frame.sp =
            T.mach.getGpr (L.πData s) T.frame.sp + BitVec.ofNat 64 T.frame.raBytes ∧
          T.mach.mem (T.mach.data st₁) = T.mach.mem (L.πData s)) :=
      T.frameSpec.spec.ret_spec (L.prog_eq h ▸ hc) hra (by simpa [L.mem_eq, L.getGpr_eq] using hm)
        fun s₁ hg hv hsp hm₁ => Eventually.done _
          ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk],
           by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
    have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
      simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr)
    refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hg, hv, hsp, hm'⟩ => ?_
    rw [L.pc_eq] at hpc
    rw [L.data_eq] at hg hv hsp hm'
    have hr' := hk (M'.data st') (L.keepsGpr_of hg) (L.keepsVec_of hv)
      (by simpa [L.getGpr_eq] using hsp) (by rw [L.mem_eq, L.mem_eq]; exact hm')
    rwa [← L.πAddr_inj hpc, M'.mk_eta] at hr'
  enterFn_spec {fn h k nslots saved s ra G post} hfn hra hsp hnd hcs hsz hm :=
    L.fallsTo
      (T.frameSpec.spec.enterFn_spec hfn hra (by simpa [L.getGpr_eq] using hsp) hnd hcs hsz
        (by simpa [L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, by
        have hmap : saved.map (M'.getGpr s) = saved.map (T.mach.getGpr (L.πData s)) :=
          List.map_congr_left fun r _ => L.getGpr_eq s r
        simpa [framePreds, hmap, L.mem_eq, L.getGpr_eq] using h.2⟩
  leaveFn_spec {fn h k nslots saved s₀ s ra G post} hfn hnd hcs hsp hsz hm :=
    L.fallsTo
      (T.frameSpec.spec.leaveFn_spec hfn hnd hcs (by simpa [L.getGpr_eq] using hsp) hsz (by
        have hmap : saved.map (M'.getGpr s₀) = saved.map (T.mach.getGpr (L.πData s₀)) :=
          List.map_congr_left fun r _ => L.getGpr_eq s₀ r
        simpa [framePreds, hmap, L.mem_eq, L.getGpr_eq] using hm))
      fun s' h _ => ⟨by simpa [L.getGpr_eq] using h.1, h.2.1,
        fun r hr => by simpa [L.getGpr_eq] using h.2.2.1 r hr,
        by simpa [framePreds, L.mem_eq, L.getGpr_eq] using h.2.2.2⟩
  callIdxReg_disj := T.frameSpec.spec.callIdxReg_disj
  callTable_spec {h k tblName r idx s G post} hr hc hidx hm hk := by
    let hr' : T.mach.Run (L.πHost h) k (L.πData s)
        (fun st₁ =>
          T.mach.pc st₁ = T.mach.ofBits
            (T.mach.addrBits (T.mach.labelAddr (L.πHost h) tblName) +
              BitVec.ofNat 64 (T.frame.tableStride * idx.toNat)) ∧
          T.mach.getGpr (T.mach.data st₁) T.frame.sp =
            T.mach.getGpr (L.πData s) T.frame.sp - BitVec.ofNat 64 T.frame.raBytes ∧
          T.mach.Frame T.gpr.condReads (L.πData s) (T.mach.data st₁)
            (T.frame.sp :: T.frame.raRegs ++ T.frame.scratch) [] FlagMask.all ∧
          T.frameSpec.raReg (T.mach.data st₁)
            (T.mach.addrOf (L.πHost h) (k + (T.frame.callTable tblName r).length)) ∧
          (T.mach.mem (T.mach.data st₁) =⋆
            T.frameSpec.RetAddr (T.mach.getGpr (T.mach.data st₁) T.frame.sp)
              (T.mach.addrOf (L.πHost h) (k + (T.frame.callTable tblName r).length)) ⋆ G)) :=
      T.frameSpec.spec.callTable_spec hr (L.prog_eq h ▸ hc)
        (by simpa [L.getGpr_eq] using hidx) (by simpa [L.mem_eq, L.getGpr_eq] using hm)
        fun s₁ hsp hfr hra hm₁ => Eventually.done _
          ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk],
           by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
    have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
      simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr')
    refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hsp, hfr, hra, hm'⟩ => ?_
    rw [L.pc_eq, ← L.labelAddr_eq, ← L.addrBits_eq hr, ← L.ofBits_eq hr] at hpc
    rw [L.data_eq] at hsp hfr hra hm'
    have hcont := hk (M'.data st') (by simpa [L.getGpr_eq] using hsp) (L.frame_of hfr)
      (by simpa [framePreds, L.addrOf_eq] using hra)
      (by simpa [framePreds, L.mem_eq, L.getGpr_eq, L.addrOf_eq] using hm')
    rwa [← L.πAddr_inj hpc, M'.mk_eta] at hcont
  roAddr_spec {fn h k rd sym s post} hfn hns hnsp :=
    L.fallsTo (T.frameSpec.spec.roAddr_spec hfn hns hnsp) fun s' h _ =>
      ⟨by rw [L.getGpr_eq, h.1, ← L.labelAddr_eq, ← L.addrBits_ro_eq hfn],
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  spOff_spec {fn h k rd off s post} hfn hrd hsp :=
    L.fallsTo (T.frameSpec.spec.spOff_spec hfn hrd hsp) fun s' h _ =>
      ⟨by simpa [L.getGpr_eq] using h.1, by rw [L.mem_eq, L.mem_eq]; exact h.2⟩
  spFrame_aligned := T.frameSpec.spec.spFrame_aligned
  callIndReg_disj := T.frameSpec.spec.callIndReg_disj
  callInd_spec {fn h k r s G post} hr hfn hc hm hk := by
    have hr' : T.mach.Run (L.πHost h) k (L.πData s)
        (fun st₁ =>
          T.mach.pc st₁ = T.mach.ofBits (T.mach.getGpr (L.πData s) r) ∧
          T.mach.getGpr (T.mach.data st₁) T.frame.sp =
            T.mach.getGpr (L.πData s) T.frame.sp - BitVec.ofNat 64 T.frame.raBytes ∧
          T.mach.Frame T.gpr.condReads (L.πData s) (T.mach.data st₁)
            (T.frame.sp :: T.frame.raRegs ++ T.frame.scratch) [] FlagMask.all ∧
          T.frameSpec.raReg (T.mach.data st₁)
            (T.mach.addrOf (L.πHost h) (k + (fn r).length)) ∧
          (T.mach.mem (T.mach.data st₁) =⋆
            T.frameSpec.RetAddr (T.mach.getGpr (T.mach.data st₁) T.frame.sp)
              (T.mach.addrOf (L.πHost h) (k + (fn r).length)) ⋆ G)) :=
      T.frameSpec.spec.callInd_spec hr hfn (L.prog_eq h ▸ hc)
        (by simpa [L.mem_eq, L.getGpr_eq] using hm)
        fun s₁ hsp hfr hra hm₁ => Eventually.done _
          ⟨T.mach.pc_mk _ _, by rwa [T.mach.data_mk], by rwa [T.mach.data_mk],
           by rwa [T.mach.data_mk], by rwa [T.mach.data_mk]⟩
    have hsim := L.sim (st := M'.mkState s (M'.addrOf h k)) (by
      simpa [Machine.Run, L.πState_mk, L.addrOf_eq] using hr')
    refine eventually_trans (M'.step h) _ post _ hsim fun st' ⟨hpc, hsp, hfr, hra, hm'⟩ => ?_
    rw [L.pc_eq, ← L.getGpr_eq, ← L.ofBits_ind_eq hr] at hpc
    rw [L.data_eq] at hsp hfr hra hm'
    have hcont := hk (M'.data st') (by simpa [L.getGpr_eq] using hsp) (L.frame_of hfr)
      (by simpa [framePreds, L.addrOf_eq] using hra)
      (by simpa [framePreds, L.mem_eq, L.getGpr_eq, L.addrOf_eq] using hm')
    rwa [← L.πAddr_inj hpc, M'.mk_eta] at hcont
  fnAddr_spec {fn h k rd sym s post} hfn hns hnsp :=
    L.fallsTo (T.frameSpec.spec.fnAddr_spec hfn hns hnsp) fun s' h _ =>
      ⟨by rw [L.getGpr_eq, h.1, ← L.labelAddr_eq, ← L.addrBits_fn_eq hfn],
       by rw [L.mem_eq, L.mem_eq]; exact h.2⟩

@[expose] def frameTarget_along : FrameTarget M' T.frame T.gpr.condReads where
  toFramePreds := L.framePreds T.frameSpec.toFramePreds
  spec := L.frameSpec_along

@[expose] def target_along : Target where
  Reg := T.Reg
  VReg := T.VReg
  Cond := T.Cond
  Directive := T.Directive
  mach := M'
  gpr := T.gpr
  vec := T.vec
  frame := T.frame
  gprSpec := L.gpr_along
  vecSpec := L.vec_along
  frameSpec := L.frameTarget_along
  gprSpecExt := L.gprExt_along

end MachineAlong

/-- Rebuild a full `Target` over a step-simulating `M'` sharing `T`'s ISA (`E2`). -/
@[expose] def Target.along (T : Target) {M' : Machine T.Reg T.VReg T.Cond T.Directive}
    (L : MachineAlong T M') : Target :=
  L.target_along

end LeanQbe.T
