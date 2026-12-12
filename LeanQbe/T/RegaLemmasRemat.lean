module

public import LeanQbe.T.RegaW62Lemmas2
import LeanQbe.T.RegaProofKit

/-!
# Soundness and Label-Cleanliness for `Base + ConstDisp` Rematerialization (`T.RegaLemmasRemat`)

Verifies:
* `rematAddImm64_ok`, `rematAddImm64_clean`
* `shuffle_ok`
* `tryRematDirect_ok`, `tryRematCmpEqImm_ok`, `tryRematAdd64SameDst_ok`
* `tryRematDirect_clean`, `tryRematCmpEqImm_clean`, `tryRematAdd64SameDst_clean`
* `findMissingRematArg_ok`, `rematTempCands_isAllocGpr`
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem rematAddImm64_spec {I : Isa} {rb rd : I.Reg} {disp : BitVec 64}
    {c : List I.Directive} (h : rematAddImm64 I rb rd disp = some c) :
    I.gpr.op (.add (.bits 64)) (.gpr rb, .imm disp, ()) (.gpr rd, ())
      (.disp (Int64.ofBitVec disp)) = some (c, FlagMask.none) := by
  delta rematAddImm64 at h
  cases hop : I.gpr.op (.add (.bits 64)) (.gpr rb, .imm disp, ()) (.gpr rd, ())
      (.disp (Int64.ofBitVec disp)) with
  | none => rw [hop] at h; rega_absurd h
  | some p =>
    rcases p with ⟨c', cl⟩
    rw [hop] at h; dsimp only at h
    rega_peelIf hcl at h
    cases h
    obtain rfl : cl = FlagMask.none := beq_iff_eq.mp hcl
    rfl

private theorem rematBaseOf?_spec {I : Isa} {st : SymState I} {x base : Nat}
    {disp : BitVec 64} {rb : I.Reg} (h : rematBaseOf? I st x = some (base, disp, rb)) :
    st.defs.find? x = some (.addImm64 base disp) ∧
    findGprFor I true st.regs (.var base) = some rb := by
  delta rematBaseOf? at h
  cases hdef : st.defs.find? x with
  | none => rw [hdef] at h; rega_absurd h
  | some df =>
    rw [hdef] at h
    cases df with
    | addImm64 b d =>
      dsimp only at h
      obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hr⟩
    | _ => rega_absurd h

private theorem symArgMatchesGpr_var {sa : SymArg} {x : Nat}
    (h : symArgMatchesGpr sa (.var x) = true) : sa = .var x := by
  delta symArgMatchesGpr symArgEq at h
  cases sa with
  | var y =>
    have h' : (if Nat.beq y x = true then true else false) = true := h
    cases hq : Nat.beq y x <;> rw [hq] at h'
    · rega_absurd h'
    · exact congrArg SymArg.var (Nat.beq_eq.mp hq)
  | _ => rega_absurd h

private theorem findGprFor_var_lt {G : VCtx} {nv x : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {noScr : Bool} {r : T.Reg}
    (hA : Agree T G nv st s σ) (h : findGprFor T.toIsa noScr st.regs (.var x) = some r) :
    x < nv := by
  obtain ⟨⟨sa', rl⟩, hmem, hb⟩ := List.exists_of_findSome?_eq_some h
  cases rl with
  | gpr r' | gprZ r' =>
    dsimp only at hb; rega_peelIf hc at hb
    obtain ⟨_, hc2⟩ := Bool.and_eq_true_iff.mp hc
    have hlt := hA.regs_lt _ hmem
    rw [symArgMatchesGpr_var hc2] at hlt
    exact Nat.lt_of_succ_le (by simpa [symArgScopeOk, Nat.ble_eq] using hlt)
  | _ => rega_absurd hb

public theorem rematAddImm64_ok {zl : Bool} {G : VCtx} {nv x base k : Nat} {disp : BitVec 64}
    {rb d : T.Reg} {st : SymState T.toIsa} {c : List T.Directive} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hd : isAllocGpr T.toIsa hints.saved d = true)
    (hdef : st.defs.find? x = some (.addImm64 base disp))
    (hrb : findGprFor T.toIsa true st.regs (.var base) = some rb)
    (hrm : rematAddImm64 T.toIsa rb d disp = some c)
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (kont : ∀ s',
      Agree T G nv
        { st with
          regs := (.var x, .gpr d) ::
            killRegs T.toIsa (d :: T.frame.scratch) [] FlagMask.none st.regs
          zeroExt32 := killZeroExt (d :: T.frame.scratch) st.zeroExt32
          scrConsts := []
          scrAddr := none } s' σ →
      Inv T hints s₀ ra n Rf m s' σ zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  have hop := rematAddImm64_spec hrm
  obtain ⟨hrb_ns, hgb⟩ := findGprFor_ok hA hrb
  have hd_ns : d ∉ T.frame.scratch := not_scratch_of_isAllocGpr hI.2.2.2.2.1 hd
  have hpa : ∀ r ∈ tupArgGprs (V := T.VReg) (C := T.Cond) (ts := [.bits 64, .bits 64])
      (PArg.gpr rb, PArg.imm disp, ()), r ∉ T.frame.scratch := by
    intro r hr; simp [tupArgGprs, tupFlatMap, PArg.gprs] at hr; subst hr; exact hrb_ns
  have hpd : ∀ r ∈ tupDstGprs (V := T.VReg) (C := T.Cond) (ts := [.bits 64])
      (PDst.gpr d, ()), r ∉ T.frame.scratch := by
    intro r hr; simp [tupDstGprs, tupFlatMap, PDst.gprs] at hr; subst hr; exact hd_ns
  have hrel : TRel (T.mach.PArgHolds s) (as := [.bits 64, .bits 64])
      (PArg.gpr rb, PArg.imm disp, ()) (T.mach.getGpr s rb, disp, ()) :=
    .cons ⟨by decide, BitVec.setWidth_eq _⟩ (.cons rfl .nil)
  have hwp : (OpCode.add (.bits 64)).wp (T.mach.getGpr s rb, disp, ())
      (fun rvs => rvs = (T.mach.getGpr s rb + disp, ())) := rfl
  refine T.gprSpec.op_spec hop hpa hpd hrel hwp hc fun s' ⟨⟨rvs, hrvs, hdh⟩, hm⟩ hfr => ?_
  subst hrvs
  rcases hdh with _ | ⟨hd0, -⟩
  have hrd : T.mach.getGpr s' d = T.mach.getGpr s rb + disp := by
    simpa [Machine.PDstHolds, GprHolds, BitVec.setWidth_eq] using hd0.2
  have hfr' : T.mach.Frame T.gpr.condReads s s' (d :: T.frame.scratch) [] FlagMask.none := by
    simpa [tupDstGprs, tupFlatMap, PDst.gprs] using hfr
  have hxGpr : GprSym G (T.mach.getGpr s' d) (.var x) := by
    intro t v hmx
    have hti : t = i64 := (hA.defs x _ hdef).1 t v hmx
    subst hti
    obtain ⟨vb, hmb, rfl⟩ := (hA.defs x _ hdef).2.1 v hmx
    have hvb : T.mach.getGpr s rb = vb := by
      simpa [GprHolds, BitVec.setWidth_eq] using (hgb i64 vb hmb).2
    exact ⟨by decide, by rw [hrd, hvb, BitVec.setWidth_eq]⟩
  have hxLt : symArgScopeOk nv (.var x) = true :=
    Nat.ble_eq.mpr (hA.defs_lt x _ hdef)
  have hA' := ((hA.kill hfr').withFlags st.flags (hA.flags_ok.frame hfr' rfl) hA.flags_lt).pushReg
    (sa := .var x) (rl := .gpr d) hxGpr hxLt fun _ m c1 hsf he => by
      cases he; exact absurd hdef ((hA.subZext_ok _ m c1 hsf).2.2.1 base disp)
  have hI' : Inv T hints s₀ ra n Rf m s' σ zl :=
    inv_of_frame hI hm hfr'.1 fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ isMoveGpr_of_alloc hd) isMoveGpr_scratch
  exact kont s' hA' hI'

private theorem execShufMove_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    {G : VCtx} {nv : Nat} {m : Mem 64} {mv : ShufMove T.Reg T.VReg T.Cond}
    {st st' : SymState T.toIsa} {deadHint : Bool} {c : List T.Directive} {k : Nat}
    {s : T.mach.MData} {σ : List (BitVec 64)}
    (he : execShufMove T.toIsa hints.nslots hints.saved mv st deadHint = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : ∀ s' σ', Agree T G nv st' s' σ' → Inv T hints s₀ ra n Rf m s' σ' zl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases mv with
  | base m' => exact execMove_ok hspE he hc hA hI kont
  | rematAdd x base disp d =>
    dsimp only [execShufMove] at he
    rega_peelIf hd' at he
    cases hdef : st.defs.find? x with
    | none => rw [hdef] at he; rega_absurd he
    | some df =>
      rw [hdef] at he
      cases df with
      | addImm64 base' disp' =>
        dsimp only at he
        rega_peelIf heq at he
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨rb, hrb, hrm⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨c0, hc0, hp⟩ := Option.map_eq_some_iff.mp hrm
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact rematAddImm64_ok hA hI hd' hdef hrb hc0 hc fun s' hA' hI' => kont s' σ hA' hI'
      | _ => rega_absurd he

private theorem execShufMoves_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp))
    {G : VCtx} {nv : Nat} {m : Mem 64} {deadHint : Bool} :
    ∀ (mvs : List (ShufMove T.Reg T.VReg T.Cond)) (st st' : SymState T.toIsa)
      (c : List T.Directive) (k : Nat) (s : T.mach.MData) (σ : List (BitVec 64)),
    execShufMoves T.toIsa hints.nslots hints.saved mvs st deadHint = some (c, st') →
    c.IsInfixAt (T.mach.prog host) k → Agree T G nv st s σ →
    Inv T hints s₀ ra n Rf m s σ zl →
    (∀ s' σ', Agree T G nv st' s' σ' → Inv T hints s₀ ra n Rf m s' σ' zl →
      T.mach.Run host (k + c.length) s' post) →
    T.mach.Run host k s post
  | [], st, st', c, k, s, σ, he, _, hA, hI, kont => by
    dsimp only [execShufMoves] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he; simpa using kont s σ hA hI
  | mv :: mvs, st, st', c, k, s, σ, he, hc, hA, hI, kont => by
    dsimp only [execShufMoves] at he
    obtain ⟨⟨c1, st1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp he
    dsimp only at h2
    obtain ⟨⟨c2, st2⟩, h2', heq⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have hc' := hc.append
    exact execShufMove_ok hspE h1 hc'.1 hA hI fun s1 σ1 hA1 hI1 =>
      execShufMoves_ok hspE mvs st1 st2 c2 (k + c1.length) s1 σ1 h2' hc'.2 hA1 hI1
        fun s2 σ2 hA2 hI2 => by simpa [Nat.add_assoc] using kont s2 σ2 hA2 hI2

public theorem shuffle_ok {zl : Bool}
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp)) {G : VCtx}
    {nv : Nat} {m : Mem 64} {st st' : SymState T.toIsa} {tgts : List (SymArg × T.toIsa.Loc)}
    {deadHint : Bool} {c : List T.Directive} {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)}
    (hs : shuffle T.toIsa hints.nslots hints.saved st tgts deadHint = some (c, st'))
    (hc : c.IsInfixAt (T.mach.prog host) k)
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (kont : ∀ s' σ', (∀ p ∈ tgts, LocOk T.mach G s' σ' p.1 p.2) → Agree T G nv st' s' σ' →
      Inv T hints s₀ ra n Rf m s' σ' zl → T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta shuffle at hs
  cases hall : (tgts.all fun (sa, loc) => holdsLoc T.toIsa st sa loc) <;>
    simp only [hall, Bool.false_eq_true, ↓reduceIte] at hs
  case true =>
    cases hs
    simpa using kont s σ (fun ⟨_, _⟩ hp => holdsLoc_ok hA (List.all_eq_true.mp hall _ hp)) hA hI
  case false =>
    cases he : execShufMoves T.toIsa hints.nslots hints.saved
        (pmoveAux T.toIsa hints.nslots hints.saved (shuffleFuel tgts.length) st tgts []) st
        deadHint with
    | none => rw [he] at hs; rega_absurd hs
    | some p =>
      rcases p with ⟨code, st''⟩
      rw [he] at hs; dsimp only at hs
      rega_peelIf hall2 at hs
      cases hs
      exact execShufMoves_ok hspE _ st _ c k s σ he hc hA hI fun s' σ' hA' hI' =>
        kont s' σ' (fun ⟨_, _⟩ hp => holdsLoc_ok hA' (List.all_eq_true.mp hall2 _ hp)) hA' hI'

private theorem tryRematDirect_elim {I : Isa} {st : SymState I} {df? : Option DefFact}
    {ts : List Ty} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive}
    {cl : FlagMask} (h : tryRematDirect I st df? dsts = some (c, cl)) :
    ∃ (hts : ts = [.bits 64]) (rd : I.Reg) (base : Nat) (disp : BitVec 64) (rb : I.Reg),
      df? = some (.addImm64 base disp) ∧
      dsts = (hts ▸ (PDst.gpr rd, ())) ∧
      findGprFor I true st.regs (.var base) = some rb ∧
      rematAddImm64 I rb rd disp = some c ∧ cl = FlagMask.none := by
  cases ts with
  | nil => rega_absurd h
  | cons t0 ts0 =>
    cases ts0 with
    | cons _ _ =>
      cases t0 with
      | bits w =>
        by_cases hw : w = 64
        · subst hw; rega_absurd h
        · delta tryRematDirect tryRematDirect.match_1 tryRematDirect._sparseCasesOn_1
            findMissingRematArg._sparseCasesOn_3 at h
          dsimp only at h; rw [dite_eq_right hw] at h; rega_absurd h
      | _ => rega_absurd h
    | nil =>
      cases t0 with
      | bits w =>
        by_cases hw : w = 64
        · subst hw
          rcases dsts with ⟨d0, ⟨⟩⟩
          cases d0 with
          | gpr rd =>
            cases df? with
            | none => rega_absurd h
            | some df =>
              cases df with
              | addImm64 base disp =>
                dsimp only [tryRematDirect] at h
                obtain ⟨rb, hrb, hrm⟩ := Option.bind_eq_some_iff.mp h
                obtain ⟨c0, hc0, hp⟩ := Option.map_eq_some_iff.mp hrm
                simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
                exact ⟨rfl, rd, base, disp, rb, rfl, rfl, hrb, hc0, rfl⟩
              | _ => rega_absurd h
          | _ => rega_absurd h
        · delta tryRematDirect tryRematDirect.match_1 tryRematDirect._sparseCasesOn_1
            findMissingRematArg._sparseCasesOn_3 at h
          dsimp only at h; rw [dite_eq_right hw] at h; rega_absurd h
      | _ => rega_absurd h

public theorem tryRematDirect_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {cl : FlagMask}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hc : c.IsInfixAt (T.mach.prog host) k)
    (h : tryRematDirect T.toIsa st
      (recordDefC T.toIsa.gpr.addrCse st.defs code args) dsts = some (c, cl))
    (kont : ∀ s', (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] cl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  obtain ⟨hts, rd, base, disp, rb, hd, hdsts, hrb, hc0, rfl⟩ := tryRematDirect_elim h
  subst hts; subst hdsts
  obtain ⟨w', hw', rvs, hP, hdef⟩ :=
    recordDefC_elide_ok hA.defs hargs hA.ctx_lt hwp hd
  have h64 : w' = 64 := by cases hw'; rfl
  subst h64
  rcases rvs with ⟨rv, ⟨⟩⟩
  obtain ⟨hrb_ns, hgb⟩ := findGprFor_ok hA hrb
  have hbase_lt : base < nv := findGprFor_var_lt hA hrb
  obtain ⟨vb, hmb', hrv⟩ := hdef.2.1 rv (by simp [Tup.zip, Tup.levels])
  have hmb : ⟨i64, vb, base⟩ ∈ G := by
    rcases List.mem_cons.mp hmb' with hm | hm
    · cases hm; exact absurd hbase_lt (Nat.lt_irrefl _)
    · exact hm
  have hvb : T.mach.getGpr s rb = vb := by
    simpa [GprHolds, BitVec.setWidth_eq] using (hgb i64 vb hmb).2
  have hop := rematAddImm64_spec hc0
  have hpa : ∀ r ∈ tupArgGprs (V := T.VReg) (C := T.Cond) (ts := [.bits 64, .bits 64])
      (PArg.gpr rb, PArg.imm disp, ()), r ∉ T.frame.scratch := by
    intro r hr; simp [tupArgGprs, tupFlatMap, PArg.gprs] at hr; subst hr; exact hrb_ns
  have hrel : TRel (T.mach.PArgHolds s) (as := [.bits 64, .bits 64])
      (PArg.gpr rb, PArg.imm disp, ()) (vb, disp, ()) :=
    .cons ⟨by decide, by rw [hvb, BitVec.setWidth_eq]⟩ (.cons rfl .nil)
  have hwp' : (OpCode.add (.bits 64)).wp (vb, disp, ())
      (fun rvs => rvs = (vb + disp, ())) := rfl
  refine T.gprSpec.op_spec hop hpa hdg hrel hwp' hc
    fun s' ⟨⟨rvs', hrvs', hdh'⟩, hm⟩ hfr => ?_
  subst hrvs'; rw [← hrv] at hdh'
  exact kont s' ⟨⟨(rv, ()), hP, hdh'⟩, hm⟩ hfr

private theorem evalBits_eq_ne_add_sub {co : CmpOp} (hco : co = .eq ∨ co = .ne)
    (vb disp c : BitVec 64) :
    co.evalBits (vb + disp) c = co.evalBits vb (c - disp) ∧
    co.evalBits c (vb + disp) = co.evalBits vb (c - disp) := by
  have heq : (vb + disp == c) = (vb == c - disp) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h; rw [← h]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega
    · intro h; rw [h, BitVec.sub_add_cancel]
  have heq2 : (c == vb + disp) = (vb == c - disp) := by
    rw [← heq]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm
  rcases hco with rfl | rfl
  · exact ⟨heq, heq2⟩
  · have h1 : CmpOp.ne.evalBits (vb + disp) c = !(vb + disp == c) := rfl
    have h2 : CmpOp.ne.evalBits c (vb + disp) = !(c == vb + disp) := rfl
    have h3 : CmpOp.ne.evalBits vb (c - disp) = !(vb == c - disp) := rfl
    rw [h1, h2, h3, heq, heq2]; exact ⟨rfl, rfl⟩

private theorem tryRematCmpEqImm_tag {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {res}
    (h : tryRematCmpEqImm I st vh code args dsts = some res) : opTag code = 12 := by
  revert h; cases code <;> intro h <;>
    first | rfl | rega_absurd h

private theorem tryRematCmpEqImm_elim {I : Isa} {st : SymState I} {vh : VariantHint}
    {co : CmpOp} {t m : Ty} {hpf : m = t.mask}
    {args : Tup (Arg VNat) [t, t]} {dsts : Tup (PDst I.Reg I.VReg I.Cond) [m]}
    {c : List I.Directive} {cl : FlagMask}
    (h : tryRematCmpEqImm I st vh (.cmp co t m hpf) args dsts = some (c, cl)) :
    ∃ (ht : t = .bits 64) (hm : m = .bool) (a b : Arg VNat (.bits 64))
      (pd : PDst I.Reg I.VReg I.Cond .bool),
      (co = .eq ∨ co = .ne) ∧
      args = (ht ▸ (a, b, ())) ∧
      dsts = (hm ▸ (pd, ())) ∧
      (let run (x : Nat) (imm : BitVec 64) :=
         if (findGprFor I true st.regs (.var x)).isSome then none
         else (rematBaseOf? I st x).bind fun (_, disp, rb) =>
           I.gpr.op (.cmp co (.bits 64)) (.gpr rb, .imm (imm - disp), ()) (pd, ()) vh
       (match a, b with
        | .var x, .imm imm | .imm imm, .var x => run x imm
        | _, _ => none) = some (c, cl)) := by
  cases t with
  | bits w =>
    by_cases hw : w = 64
    · subst hw
      cases m with
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩
        rcases dsts with ⟨pd, ⟨⟩⟩
        dsimp only [tryRematCmpEqImm] at h
        rega_peelIf hco_b at h
        have hco : co = .eq ∨ co = .ne := by cases co <;> simp at hco_b ⊢
        exact ⟨rfl, rfl, a, b, pd, hco, rfl, rfl, h⟩
      | _ => rega_absurd h
    · delta tryRematCmpEqImm tryRematCmpEqImm.match_4 tryRematCmpEqImm._sparseCasesOn_4
        findMissingRematArg._sparseCasesOn_3 at h
      dsimp only at h; rw [dite_eq_right hw] at h; rega_absurd h
  | _ => rega_absurd h

public theorem tryRematCmpEqImm_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {vh : VariantHint}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {cl : FlagMask}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hc : c.IsInfixAt (T.mach.prog host) k)
    (h : tryRematCmpEqImm T.toIsa st vh code args dsts = some (c, cl))
    (kont : ∀ s', (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] cl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases code using OpCode.cases_cmp with
  | other _ hne => rw [tryRematCmpEqImm_tag h] at hne; cases hne
  | cmp co t m hpf =>
    obtain ⟨ht, hm, a, b, pd, hco, hargsEq, hdstsEq, h'⟩ := tryRematCmpEqImm_elim h
    subst ht; subst hm; subst hargsEq; subst hdstsEq
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    have step : ∀ (x : Nat) (vx imm : BitVec 64) (hmx : ⟨i64, vx, x⟩ ∈ G)
        (hres : co.evalBits a₁.val b₁.val = co.evalBits vx imm →
          P (co.evalBits vx imm, ()))
        (hEq : co.evalBits a₁.val b₁.val = co.evalBits vx imm),
        (if (findGprFor T.toIsa true st.regs (.var x)).isSome then none
         else (rematBaseOf? T.toIsa st x).bind fun (_, disp, rb) =>
           T.gpr.op (.cmp co (.bits 64)) (.gpr rb, .imm (imm - disp), ()) (pd, ()) vh) =
        some (c, cl) → T.mach.Run host k s post := by
      intro x vx imm hmx hP_ev hEq hrun
      rega_peelIf _ at hrun
      obtain ⟨⟨base, disp, rb⟩, hrem, hop⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨hdef, hrb⟩ := rematBaseOf?_spec hrem
      obtain ⟨vb, hmb, hvx⟩ := (hA.defs x _ hdef).2.1 vx hmx
      obtain ⟨hrb_ns, hgb⟩ := findGprFor_ok hA hrb
      have hvb : T.mach.getGpr s rb = vb := by
        simpa [GprHolds, BitVec.setWidth_eq] using (hgb i64 vb hmb).2
      have hpa : ∀ r ∈ tupArgGprs (V := T.VReg) (C := T.Cond) (ts := [.bits 64, .bits 64])
          (PArg.gpr rb, PArg.imm (imm - disp), ()), r ∉ T.frame.scratch := by
        intro r hr; simp [tupArgGprs, tupFlatMap, PArg.gprs] at hr; subst hr; exact hrb_ns
      have hrel : TRel (T.mach.PArgHolds s) (as := [.bits 64, .bits 64])
          (PArg.gpr rb, PArg.imm (imm - disp), ()) (vb, imm - disp, ()) :=
        .cons ⟨by decide, by rw [hvb, BitVec.setWidth_eq]⟩ (.cons rfl .nil)
      have hP' : P (co.evalBits vb (imm - disp), ()) := by
        rw [← (evalBits_eq_ne_add_sub hco vb disp imm).1, ← hvx]; exact hP_ev hEq
      have hwp' : (OpCode.cmp co (.bits 64)).wp (vb, imm - disp, ()) P := hP'
      exact T.gprSpec.op_spec hop hpa hdg hrel hwp' hc kont
    simp only [OpCode.wp_cmp, vals, liftCmp, cast_eq] at hwp
    cases a with
    | var x =>
      cases b with
      | imm imm =>
        cases ha with | var hmx => cases hb with | imm =>
        rename_i vx
        exact step x vx imm hmx (fun _ => hwp) rfl h'
      | var _ => rega_absurd h'
    | imm imm =>
      cases b with
      | var x =>
        cases ha with | imm => cases hb with | var hmx =>
        rename_i vx
        have hcomm : co.evalBits imm vx = co.evalBits vx imm := by
          have heq : (imm == vx) = (vx == imm) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm
          rcases hco with rfl | rfl
          · exact heq
          · change (!(imm == vx)) = !(vx == imm); rw [heq]
        exact step x vx imm hmx (fun he => by rw [← he]; exact hwp) hcomm h'
      | imm _ => rega_absurd h'

private theorem tryRematAdd64SameDst_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {res}
    (h : tryRematAdd64SameDst I st code args dsts = some res) : opTag code = 2 := by
  revert h; cases code <;> intro h <;>
    first | rfl | rega_absurd h

private theorem tryRematAdd64SameDst_elim {I : Isa} {st : SymState I} {t : Ty}
    {args : Tup (Arg VNat) [t, t]} {dsts : Tup (PDst I.Reg I.VReg I.Cond) [t]}
    {c : List I.Directive} {cl : FlagMask}
    (h : tryRematAdd64SameDst I st (.add t) args dsts = some (c, cl)) :
    ∃ (ht : t = .bits 64) (x y : Nat) (rd : I.Reg),
      args = (ht ▸ (.var x, .var y, ())) ∧
      dsts = (ht ▸ (PDst.gpr rd, ())) ∧
      (let run (remVar otherVar : Nat) :=
         if (findGprFor I true st.regs (.var remVar)).isSome then none
         else (rematBaseOf? I st remVar).bind fun (_, disp, rb) =>
           (findGprFor I true st.regs (.var otherVar)).bind fun ry =>
             (I.gpr.op (.add (.bits 64)) (.gpr rb, .gpr ry, ()) (.gpr rd, ()) .default).bind
               fun (c1, cl1) =>
                 (rematAddImm64 I rd rd disp).map fun c2 => (c1 ++ c2, cl1)
       (run x y <|> run y x) = some (c, cl)) := by
  cases t with
  | bits w =>
    by_cases hw : w = 64
    · subst hw
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with
      | imm _ => rega_absurd h
      | var x =>
        cases b with
        | imm _ => rega_absurd h
        | var y =>
          cases d0 with
          | gpr rd => exact ⟨rfl, x, y, rd, rfl, rfl, h⟩
          | _ => rega_absurd h
    · delta tryRematAdd64SameDst tryRematAdd64SameDst.match_5 tryRematAdd64SameDst._sparseCasesOn_5
        findMissingRematArg._sparseCasesOn_3 at h
      dsimp only at h; rw [dite_eq_right hw] at h; rega_absurd h
  | _ => rega_absurd h

public theorem tryRematAdd64SameDst_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {cl : FlagMask}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hc : c.IsInfixAt (T.mach.prog host) k)
    (h : tryRematAdd64SameDst T.toIsa st code args dsts = some (c, cl))
    (kont : ∀ s', (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] cl →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases code using OpCode.cases_add with
  | other _ hne => rw [tryRematAdd64SameDst_tag h] at hne; cases hne
  | add t =>
    obtain ⟨ht, x, y, rd, hargsEq, hdstsEq, h'⟩ := tryRematAdd64SameDst_elim h
    subst ht; subst hargsEq; subst hdstsEq
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
    cases ha with | var hmx => cases hb with | var hmy =>
    rename_i vx vy
    simp only [OpCode.wp_add, vals, Arg.val, lift2] at hwp
    have run_ok : ∀ (remVar otherVar : Nat) (vrem voth : BitVec 64),
        ⟨i64, vrem, remVar⟩ ∈ G → ⟨i64, voth, otherVar⟩ ∈ G →
        vrem + voth = vx + vy →
        (if (findGprFor T.toIsa true st.regs (.var remVar)).isSome then none
         else (rematBaseOf? T.toIsa st remVar).bind fun (_, disp, rb) =>
           (findGprFor T.toIsa true st.regs (.var otherVar)).bind fun ry =>
             (T.gpr.op (.add (.bits 64)) (.gpr rb, .gpr ry, ())
                 (.gpr rd, ()) .default).bind
               fun (c1, cl1) =>
                 (rematAddImm64 T.toIsa rd rd disp).map fun c2 => (c1 ++ c2, cl1)) =
        some (c, cl) → T.mach.Run host k s post := by
      intro remVar otherVar vrem voth hmrem hmoth hsum hrun
      rega_peelIf _ at hrun
      obtain ⟨⟨base, disp, rb⟩, hrem, hrun⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨ry, hry, hrun⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨⟨c1, cl1⟩, hop1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨c2, hrm2, hp⟩ := Option.map_eq_some_iff.mp hrun
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hdef, hrb⟩ := rematBaseOf?_spec hrem
      obtain ⟨vb, hmb, hvrem⟩ := (hA.defs remVar _ hdef).2.1 vrem hmrem
      obtain ⟨hrb_ns, hgb⟩ := findGprFor_ok hA hrb
      obtain ⟨hry_ns, hgy⟩ := findGprFor_ok hA hry
      have hvb : T.mach.getGpr s rb = vb := by
        simpa [GprHolds, BitVec.setWidth_eq] using (hgb i64 vb hmb).2
      have hvoth : T.mach.getGpr s ry = voth := by
        simpa [GprHolds, BitVec.setWidth_eq] using (hgy i64 voth hmoth).2
      have hpa1 : ∀ r ∈ tupArgGprs (V := T.VReg) (C := T.Cond)
          (ts := [.bits 64, .bits 64]) (PArg.gpr rb, PArg.gpr ry, ()),
          r ∉ T.frame.scratch := by
        intro r hr; simp [tupArgGprs, tupFlatMap, PArg.gprs] at hr
        rcases hr with rfl | rfl <;> assumption
      have hrel1 : TRel (T.mach.PArgHolds s) (as := [.bits 64, .bits 64])
          (PArg.gpr rb, PArg.gpr ry, ()) (vb, voth, ()) :=
        .cons ⟨by decide, by rw [hvb, BitVec.setWidth_eq]⟩
          (.cons ⟨by decide, by rw [hvoth, BitVec.setWidth_eq]⟩ .nil)
      have hwp1 : (OpCode.add (.bits 64)).wp (vb, voth, ())
          (fun rvs => rvs = (vb + voth, ())) := rfl
      have hc' := hc.append
      refine T.gprSpec.op_spec hop1 hpa1 hdg hrel1 hwp1 hc'.1
        fun s1 ⟨⟨rvs1, hrvs1, hdh1⟩, hm1⟩ hfr1 => ?_
      subst hrvs1
      rcases hdh1 with _ | ⟨hd1, -⟩
      have hrd1 : T.mach.getGpr s1 rd = vb + voth := by
        simpa [Machine.PDstHolds, GprHolds, BitVec.setWidth_eq] using hd1.2
      have hop2 := rematAddImm64_spec hrm2
      have hrd_ns : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
      have hpa2 : ∀ r ∈ tupArgGprs (V := T.VReg) (C := T.Cond)
          (ts := [.bits 64, .bits 64]) (PArg.gpr rd, PArg.imm disp, ()),
          r ∉ T.frame.scratch := by
        intro r hr; simp [tupArgGprs, tupFlatMap, PArg.gprs] at hr
        subst hr; exact hrd_ns
      have hrel2 : TRel (T.mach.PArgHolds s1) (as := [.bits 64, .bits 64])
          (PArg.gpr rd, PArg.imm disp, ()) (vb + voth, disp, ()) :=
        .cons ⟨by decide, by rw [hrd1, BitVec.setWidth_eq]⟩ (.cons rfl .nil)
      have hwp2 : (OpCode.add (.bits 64)).wp (vb + voth, disp, ())
          (fun rvs => rvs = ((vb + voth) + disp, ())) := rfl
      refine T.gprSpec.op_spec hop2 hpa2 hdg hrel2 hwp2 hc'.2
        fun s2 ⟨⟨rvs2, hrvs2, hdh2⟩, hm2⟩ hfr2 => ?_
      subst hrvs2
      have hval : (vb + voth) + disp = vx + vy := by
        rw [← hsum, hvrem]; ac_rfl
      rw [hval] at hdh2
      have hfr12 : T.mach.Frame T.gpr.condReads s s2
          (tupDstGprs (V := T.VReg) (C := T.Cond) (ts := [.bits 64])
            (PDst.gpr rd, ()) ++ T.frame.scratch) [] cl1 :=
        ⟨fun r hr => (hfr2.1 r hr).trans (hfr1.1 r hr),
         fun v hv => (hfr2.2.1 v hv).trans (hfr1.2.1 v hv),
         fun cc hcc => (hfr2.2.2 cc (by simp [FlagMask.disjoint, FlagMask.none])).trans
           (hfr1.2.2 cc hcc)⟩
      simpa [List.length_append, Nat.add_assoc] using
        kont s2 ⟨⟨(vx + vy, ()), hwp, hdh2⟩, hm2.trans hm1⟩ hfr12
    rcases orElse_eq_some h' with h1 | h2
    · exact run_ok x y vx vy hmx hmy rfl h1
    · exact run_ok y x vy vx hmy hmx (BitVec.add_comm _ _) h2

public theorem findMissingRematArg_ok {I : Isa} {st : SymState I} {x base : Nat} {disp : BitVec 64}
    {rb : I.Reg} {sig : List Ty} {args : Tup (Arg VNat) sig}
    (h : findMissingRematArg I st args = some (x, base, disp, rb)) :
    st.defs.find? x = some (.addImm64 base disp) ∧
    findGprFor I true st.regs (.var base) = some rb := by
  induction sig with
  | nil => rcases args with ⟨⟩; rega_absurd h
  | cons t ts ih =>
    rcases args with ⟨a, as⟩
    cases t with
    | bits w =>
      by_cases hw : w = 64
      · subst hw
        cases a with
        | imm _ => exact ih h
        | var y =>
          change (if (findGprFor I true st.regs (.var y)).isNone then
              match rematBaseOf? I st y with
              | some (base, disp, rb) => some (y, base, disp, rb)
              | none => findMissingRematArg I st as
            else findMissingRematArg I st as) = some (x, base, disp, rb) at h
          cases hfg : (findGprFor I true st.regs (.var y)).isNone <;>
            simp only [hfg, Bool.false_eq_true, ↓reduceIte] at h
          · exact ih h
          · cases hrem : rematBaseOf? I st y with
            | some p =>
              rcases p with ⟨b', d', r'⟩
              rw [hrem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact rematBaseOf?_spec hrem
            | none => rw [hrem] at h; exact ih h
      · change findMissingRematArg.match_3 (fun _ _ => Option (Nat × Nat × BitVec 64 × I.Reg))
          (Ty.bits w) a _ _ = some (x, base, disp, rb) at h
        delta findMissingRematArg.match_3 findMissingRematArg._sparseCasesOn_3 at h
        dsimp only at h; rw [dite_eq_right hw] at h; exact ih h
    | _ => exact ih h

public theorem rematTempCands_isAllocGpr {I : Isa} {saved : List I.Reg} {st : SymState I}
    {ts : List Ty}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {tmp : I.Reg}
    (hdg : ∀ r ∈ tupDstGprs dsts, isAllocGpr I saved r = true)
    (hmem : tmp ∈ rematTempCands I saved st dsts) :
    isAllocGpr I saved tmp = true := by
  delta rematTempCands at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · cases ts with
    | nil => rega_absurd h1
    | cons t0 ts0 =>
      cases ts0 with
      | cons _ _ => rega_absurd h1
      | nil =>
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with
        | gpr rd =>
          simp only [List.mem_singleton] at h1; subst h1
          exact hdg tmp (by simp [tupDstGprs, tupFlatMap, PDst.gprs])
        | vec _ | flag _ => rega_absurd h1
  · simp only [List.mem_filter, List.mem_append] at h2
    rcases h2.1 with ha | hs
    · simp [isAllocGpr, ha]
    · simp [isAllocGpr, hs]

public theorem rematAddImm64_clean {I : Isa} (hcl : LabelClean I) {rb rd : I.Reg}
    {disp : BitVec 64} {c : List I.Directive}
    (h : rematAddImm64 I rb rd disp = some c) : NoLab I c :=
  hcl.op _ _ _ _ _ _ (rematAddImm64_spec h)

public theorem tryRematDirect_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {df? : Option DefFact} {ts : List Ty} {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {cl : FlagMask}
    (h : tryRematDirect I st df? dsts = some (c, cl)) : NoLab I c := by
  obtain ⟨_, _, _, _, _, -, -, -, hrm, -⟩ := tryRematDirect_elim h
  exact rematAddImm64_clean hcl hrm

public theorem tryRematCmpEqImm_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    (h : tryRematCmpEqImm I st vh code args dsts = some (c, cl)) : NoLab I c := by
  cases code using OpCode.cases_cmp with
  | other _ hne => rw [tryRematCmpEqImm_tag h] at hne; cases hne
  | cmp co t m hpf =>
    obtain ⟨_, _, a, b, pd, -, -, -, h⟩ := tryRematCmpEqImm_elim h
    have step : ∀ {x imm},
        (if (findGprFor I true st.regs (.var x)).isSome then none
         else (rematBaseOf? I st x).bind fun (_, disp, rb) =>
           I.gpr.op (.cmp co (.bits 64)) (.gpr rb, .imm (imm - disp), ()) (pd, ()) vh) =
        some (c, cl) → NoLab I c := by
      intro x imm hrun
      rega_peelIf _ at hrun
      obtain ⟨_, -, hop⟩ := Option.bind_eq_some_iff.mp hrun
      exact hcl.op _ _ _ _ _ _ hop
    cases a with
    | var x =>
      cases b with
      | imm imm => exact step h
      | var _ => rega_absurd h
    | imm imm =>
      cases b with
      | var x => exact step h
      | imm _ => rega_absurd h

public theorem tryRematAdd64SameDst_clean {I : Isa} (hcl : LabelClean I) {st : SymState I}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    (h : tryRematAdd64SameDst I st code args dsts = some (c, cl)) : NoLab I c := by
  cases code using OpCode.cases_add with
  | other _ hne => rw [tryRematAdd64SameDst_tag h] at hne; cases hne
  | add t =>
    obtain ⟨_, _, _, _, -, -, h⟩ := tryRematAdd64SameDst_elim h
    rcases orElse_eq_some h with h1 | h1 <;> (
      rega_peelIf _ at h1
      obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨⟨c1, cl1⟩, hop1, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨c2, hrm2, hp⟩ := Option.map_eq_some_iff.mp h1
      simp only [Prod.mk.injEq] at hp; rw [← hp.1]
      exact fun l hl => (List.mem_append.mp hl).elim
        (hcl.op _ _ _ _ _ _ hop1 l) (rematAddImm64_clean hcl hrm2 l))

end Lemmas
end Rega
end LeanQbe.T
