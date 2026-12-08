module

public import LeanQbe.T.RegaLemmas3a

/-!
# `RegaLemmas` Part 3d: `tryFuseCmp_ok`, `tryLoadSext_ok`, and `normCmpOp_ok`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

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
            obtain ⟨⟨c0, cl0, scr0⟩, ht', he⟩ := Option.map_eq_some_iff.mp ht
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
                      fun s' ⟨h1, hzb, h2, h3, hsc⟩ hfr =>
                        ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                          hsc, by simp [killScrAddr, ScrAddrOk]⟩)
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
                      fun s' ⟨h1, hzb, h2, h3, hsc⟩ hfr =>
                        ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                          hsc, by simp [killScrAddr, ScrAddrOk]⟩)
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
            · obtain ⟨⟨c', cl', fl', ex', iz', scr'⟩, hwz', heq⟩ := Option.map_eq_some_iff.mp hwz
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact wrap rfl ((tryWidenZextCmp_ok hA ha hb hdg1 hwz').conseq
                fun s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ _ =>
                  ⟨h1, h2, h3, h4, h5, h6, h7, by simp [killScrAddr, ScrAddrOk]⟩)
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



end Lemmas

end Rega
end LeanQbe.T
