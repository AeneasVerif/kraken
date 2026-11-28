module

public import LeanQbe.T.Arm64.IselScrLemmas4

/-!
# AArch64 Wave 6.2-A Scratch-Aware Lowering Spec & Label Freedom — Part 5

Verifies top-level `armOpScr_spec_aux` and `armOpScr_noLab` for `armOpScr`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

private theorem armOpScr_fallback {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (_hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P) (hop : armOp code pas dsts vh = some (c, clob))
    (hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
    (hso : (armKeepScr code pas = true ∧ scrOut = scr) ∨ scrOut = []) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  letI := h
  rcases hso with ⟨hk, rfl⟩ | rfl
  · exact (armOpScr_keep_fallsTo hk hop hdsts hscr hrel hwp).conseq
      fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ => ⟨⟨rvs, hp, htr, hz, fun {co w pa pb pd lf}
        {h1 h2 _he} => absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, hs⟩
  · by_cases hz : ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧
        armGpr.zeroExtOp code pas dsts = true
    · rcases hz with ⟨t0, ht, rd, rfl, hz0⟩; subst ht
      exact (@hopZext t0 rfl rd _ _ rfl hz0 hop).conseq fun s' ⟨⟨rv, hp, hab⟩, hm⟩ _ => by
        have htr : TRel (as := [t0]) (armMach.PDstHolds s') (.gpr rd, ()) (rv, ()) :=
          .cons hab.toGprHolds .nil
        refine ⟨⟨(rv, ()), hp, htr, fun {t0' ht' rd'} hrd' _ => ?_,
          fun {co w pa pb pd lf} {h1 h2 _he} =>
            absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, scrOk_nil s'⟩
        obtain rfl : t0 = t0' := (List.cons.inj ht').1; cases hrd'; exact hab
    · exact (hopSpec hop).conseq
        fun s' ⟨⟨rvs, hp, htr, hfc⟩, hm⟩ _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz0 =>
          absurd ⟨t0, ht, rd, hdr, hz0⟩ hz, fun {co w pa pb pd lf} {h1 h2 _he} hp' hd' hl' =>
            @hfc co w pa pb pd lf h1 h2 _he hp' hd' hl'⟩, hm, scrOk_nil s'⟩

private theorem armOpScr_inr {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P)
    (hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
    (hc : (armOp code pas dsts vh).map (fun (c, cl) => (c, cl, ([] : List (Reg × BitVec 64)))) =
      some (c, clob, scrOut)) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc; rcases hq with ⟨rfl, rfl, rfl⟩
  exact armOpScr_fallback hopSpec (fun {t0} {ht} {rd c' cl'} => @hopZext t0 ht rd c' cl')
    hargs hdsts hscr hrel hwp hop (fun {co w h1 h2} => @hnotCmp co w h1 h2) (.inr rfl)

theorem armOpScr_spec_aux {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hc : armOpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  letI := h
  have fb {c' cl' s'} (hop : armOp code pas dsts vh = some (c', cl'))
      (hnc : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
        code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
      (hso : (armKeepScr code pas = true ∧ s' = scr) ∨ s' = []) :=
    armOpScr_fallback (c := c') (clob := cl') (scrOut := s')
      hopSpec (fun {t0} {ht} {rd c'' cl''} => @hopZext t0 ht rd c'' cl'')
      hargs hdsts hscr hrel hwp hop (fun {co w h1 h2} => @hnc co w h1 h2) hso
  have inr'
      (hnc : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
        code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
      (hmap : (armOp code pas dsts vh).map
        (fun (c, cl) => (c, cl, ([] : List (Reg × BitVec 64)))) = some (c, clob, scrOut)) :=
    armOpScr_inr hopSpec (fun {t0} {ht} {rd c'' cl''} => @hopZext t0 ht rd c'' cl'')
      hargs hdsts hscr hrel hwp (fun {co w h1 h2} => @hnc co w h1 h2) hmap
  cases code
  case add t | sub t | mul t | «and» t | «or» t | xor t =>
    cases t <;> dsimp only [armOpScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        first
        | exact (armOpScr_bin_spec .add (code := .add (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
        | exact (armOpScr_bin_spec .sub (code := .sub (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
        | exact (armOpScr_bin_spec .mul (code := .mul (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
        | exact (armOpScr_bin_spec .and (code := .and (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
        | exact (armOpScr_bin_spec .or  (code := .or  (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
        | exact (armOpScr_bin_spec .xor (code := .xor (.bits n)) d hc hargs hd hscr hpa hpb
            hwp).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, _⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs⟩
      · exact inr' (fun {_ _ _ h2} _ => by cases h2) hc
      · exact vr.elim
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case cmp o t m hm =>
    subst hm
    cases t <;> dsimp only [armOpScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
      exact (armOpScr_cmp_spec o dst hc hargs hdsts hscr (trel2_inv hrel).1 (trel2_inv hrel).2
        hwp).conseq fun _ ⟨hp, htr, hab, hfc, hm, hs, _⟩ _ =>
          ⟨⟨((o.evalBits va vb, ()) : Tup Val [.bool]), hp, htr, fun {t0 ht rd} hdr _ => by
            cases ht; cases hdr; exact hab rd rfl,
            fun {co w pa' pb' pd lf} {h1 h2 _he} hpa hpb hl => by
              have hn : _ = w := Ty.bits.inj (List.cons.inj h1).1
              subst hn; cases _he; cases hpa; cases hpb; exact hfc hl⟩, hm, hs⟩
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case select t =>
    cases t <;> dsimp only [armOpScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel
        exact (armOpScr_sel_spec d hc hargs hd hscr hpc hpa hpb hwp).conseq
          fun _ ⟨hp, htr, hz, hm, hs, _⟩ _ =>
            ⟨⟨((if vc then va else vb, ()) : Tup Val [.bits _]), hp, htr,
              fun {t0 ht rd} hdr hz' => by cases ht; cases hdr; exact hz hz',
              fun {_ _ _ _ _ _} _ {h2} => by cases h2⟩, hm, hs⟩
      · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
      · exact vr.elim
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case shl t | lshr t | ashr t =>
    dsimp only [armOpScr] at hc
    obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc; rcases hq with ⟨rfl, rfl, rfl⟩
    refine fb hop (fun {_ _ h1 h2} _ => by cases t with | bits _ => cases h2 | _ => cases h1) ?_
    cases t with
    | bits n =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩
      cases pa with
      | gpr r =>
        cases r with
        | reg _ =>
          cases pb with
          | imm _ =>
            exact if hn : (n == 32 || n == 64) = true then .inl ⟨hn, by simp [hn]⟩
            else .inr (by simp [hn])
          | _ => exact .inr rfl
        | SP => exact .inr rfl
      | _ => exact .inr rfl
    | _ => exact .inr rfl
  all_goals
    dsimp only [armOpScr] at hc
    obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc; rcases hq with ⟨rfl, rfl, rfl⟩
    refine fb hop (fun {_ _ h1 h2} he => by cases h1 <;> cases h2 <;> cases he) ?_
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr rfl

theorem armOpScr_noLab {scr : List (Reg × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armOpScr scr code pas dsts vh = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  have hfb {scr' : List (Reg × BitVec 64)}
      (h : (armOp code pas dsts vh).map (fun (c, cl) => (c, cl, scr')) = some (c, clob, scrOut)) :
      Kraken.Directive.label l ∉ c := by
    obtain ⟨⟨ci, cl⟩, hop, rfl, _, _⟩ := Option.map_eq_some_iff.mp h
    exact emitCleanPair_noLab hop l
  have hmap {x : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
      (h : x.map (fun (c, cl, s') => (emitClean c, cl, s')) = some (c, clob, scrOut)) :
      Kraken.Directive.label l ∉ c := by
    obtain ⟨⟨ci, cl, sc⟩, _, rfl, _, _⟩ := Option.map_eq_some_iff.mp h
    exact emitClean_noLab ci l
  dsimp only [armOpScr] at hc
  cases code with
  | add t | sub t | mul t | «and» t | «or» t | xor t =>
    cases t <;> try exact hfb hc
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact vr.elim
    · exact hmap hc
    · exact hfb hc
  | cmp o t m hm =>
    subst hm; cases t <;> try exact hfb hc
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩; exact hmap hc
  | select t =>
    cases t <;> try exact hfb hc
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      try exact vr.elim
    · exact hmap hc
    · exact hfb hc
  | _ =>
    obtain ⟨⟨ci, cl⟩, hop, rfl, _, _⟩ := Option.map_eq_some_iff.mp hc
    exact emitCleanPair_noLab hop l

/-! ## 2. `armOpAddrScr` Specification & Label Freedom (`OPT-3b`) -/

private theorem armOpAddrScr_fallback {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hop : armOp code pas dsts vh = some (c, clob))
    (hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
    (hkeep : armKeepScr code pas = true → (∃ rd, tupDstGprs dsts = [rd]) ∨ tupDstGprs dsts = [])
    (hso : (armKeepScr code pas = true ∧ scrOut = scr ∧ saOut = sa) ∨
      (scrOut = [] ∧ saOut = none)) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  letI := h
  rcases hso with ⟨hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (armOpScr_keep_fallsTo hk hop hdsts hscr hrel hwp).conseq
      fun s' ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hx16⟩ hfr => ?_
    refine ⟨⟨rvs, hp, htr, hz, fun {co w pa pb pd lf} {h1 h2 _he} =>
      absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, hs, ?_⟩
    rcases hkeep hk with ⟨rd, hrd⟩ | hn
    · rw [hrd]
      exact scrAddrOk_kill_reg (hdsts rd (hrd ▸ List.mem_cons_self)) hsa hx16 fun r hrS hnr =>
        hfr.1 r (by rw [hrd]; simp [hrS, hnr])
    · rw [hn, show killScrAddr ([] : List Reg) saOut = saOut by
        cases saOut with | none => rfl | some a => cases a <;> rfl]
      exact scrAddrOk_of_keeps hsa hx16 fun r hrS => hfr.1 r (by rw [hn]; simp [hrS])
  · rw [show killScrAddr (tupDstGprs dsts) none = none from rfl]
    exact (armOpScr_fallback hopSpec (fun {t0} {ht} {rd c' cl'} => @hopZext t0 ht rd c' cl')
      hargs hdsts hscr hrel hwp hop (fun {co w h1 h2} => @hnotCmp co w h1 h2) (.inr rfl)).conseq
      fun _ ⟨h1, hm, hs⟩ _ => ⟨h1, hm, hs, trivial⟩

private theorem armOpAddrScr_bin {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {sa sa' : Option (ScrAddr Reg)} (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpScrIns scr bk n pa pb d).map
      (fun (ci, cl, s') => (emitClean ci, cl, s', sa')) = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hres : P (armBinEval bk va vb, ()))
    (hso : (∃ rx, pa = .gpr (.reg rx) ∧ sa' = sa) ∨
      (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧ sa' = sa) ∨ sa' = none) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n]) ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])
          ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (armZeroExtOp code (pa, pb, ())
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) = true →
            AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (armBinEval bk va vb))) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr
            (tupDstGprs (ts := [.bits n])
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
            saOut) s')
      post := by
  obtain ⟨⟨ci, cl_i, s_i⟩, hbi, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hmap : (armBinOpScrIns scr bk n pa pb d).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) :=
    Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hbi, rfl⟩
  refine (armOpScr_bin_spec bk (code := code) d hmap hargs hd hscr hpa hpb hres).conseq
    fun sx ⟨hres', hm, hs, hx16⟩ hfr => ⟨hres', hm, hs, ?_⟩
  rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · rw [show killScrAddr
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
        none = none from rfl]
    trivial

private theorem armAddrScr_pa_ok {n : Nat} (bk : ArmBinK)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (sa : Option (ScrAddr Reg)) :
    (∃ rx, pa = .gpr (.reg rx) ∧
      (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧
      (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (match pa with | .gpr (.reg _) => sa | _ => none) = none := by
  cases pa with
  | gpr r => cases r with | reg rx => exact .inl ⟨rx, rfl, rfl⟩ | SP => exact .inr (.inr rfl)
  | _ => exact .inr (.inr rfl)

private theorem armOpAddrScr_inr {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (_hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
    (hc : (armOp code pas dsts vh).map
        (fun (c, cl) => (c, cl, ([] : List (Reg × BitVec 64)), (none : Option (ScrAddr Reg)))) =
      some (c, clob, scrOut, saOut)) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc
  rcases hq with ⟨rfl, rfl, rfl, rfl⟩
  rw [show killScrAddr (tupDstGprs dsts) none = none from rfl]
  exact (armOpScr_fallback hopSpec (fun {t0} {ht} {rd c' cl'} => @hopZext t0 ht rd c' cl')
    hargs hdsts hscr hrel hwp hop (fun {co w h1 h2} => @hnotCmp co w h1 h2) (.inr rfl)).conseq
    fun _ ⟨h1, hm, hs⟩ _ => ⟨h1, hm, hs, trivial⟩

theorem armOpAddrScr_spec_aux {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hc : armOpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  letI := h
  have fb {c' cl' scr' sa'} (hop : armOp code pas dsts vh = some (c', cl'))
      (hnc : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
        code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
      (hkeep : armKeepScr code pas = true →
        (∃ rd, tupDstGprs dsts = [rd]) ∨ tupDstGprs dsts = [])
      (hso : (armKeepScr code pas = true ∧ scr' = scr ∧ sa' = sa) ∨
        (scr' = [] ∧ sa' = none)) :=
    armOpAddrScr_fallback (c := c') (clob := cl') (scrOut := scr') (saOut := sa')
      hopSpec (fun {t0} {ht} {rd c'' cl''} => @hopZext t0 ht rd c'' cl'')
      hargs hdsts hscr hsa hrel hwp hop (fun {co w h1 h2} => @hnc co w h1 h2) hkeep hso
  have inr'
      (hnc : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
        code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False)
      (hmap : (armOp code pas dsts vh).map
        (fun (c, cl) => (c, cl, ([] : List (Reg × BitVec 64)), (none : Option (ScrAddr Reg)))) =
        some (c, clob, scrOut, saOut)) :=
    armOpAddrScr_inr hopSpec (fun {t0} {ht} {rd c'' cl''} => @hopZext t0 ht rd c'' cl'')
      hargs hdsts hscr hsa hrel hwp (fun {co w h1 h2} => @hnc co w h1 h2) hmap
  cases code
  case add t | sub t | mul t | «and» t | «or» t | xor t =>
    cases t <;> dsimp only [armOpAddrScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        first
        | exact (armOpAddrScr_bin .add (code := .add (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (armAddrScr_pa_ok .add pa pb sa)).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
        | exact (armOpAddrScr_bin .sub (code := .sub (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (armAddrScr_pa_ok .sub pa pb sa)).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
        | exact (armOpAddrScr_bin .mul (code := .mul (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (by cases pa with
              | gpr r => cases r with
                | reg rx => exact .inl ⟨rx, rfl, rfl⟩
                | SP => cases pb with
                  | gpr rb => cases rb with
                    | reg ry => exact .inr (.inl ⟨rfl, ry, rfl, rfl⟩)
                    | SP => exact .inr (.inr rfl)
                  | _ => exact .inr (.inr rfl)
              | _ => cases pb with
                | gpr rb => cases rb with
                  | reg ry => exact .inr (.inl ⟨rfl, ry, rfl, rfl⟩)
                  | SP => exact .inr (.inr rfl)
                | _ => exact .inr (.inr rfl))).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
        | exact (armOpAddrScr_bin .and (code := .and (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (armAddrScr_pa_ok .and pa pb sa)).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
        | exact (armOpAddrScr_bin .or  (code := .or  (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (armAddrScr_pa_ok .or  pa pb sa)).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
        | exact (armOpAddrScr_bin .xor (code := .xor (.bits n)) d hc hargs hd hscr hsa hpa hpb hwp
            (armAddrScr_pa_ok .xor pa pb sa)).conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩
              _ => ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
                rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
                have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
                fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · exact inr' (fun {_ _ _ h2} _ => by cases h2) hc
      · exact vr.elim
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case cmp o t m hm =>
    subst hm
    cases t <;> dsimp only [armOpAddrScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
      obtain ⟨⟨ci, cl', s'⟩, hci, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
      have hmap : (armCmpOpScrIns scr o n pa pb dst).map
          (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
          some (emitClean ci, cl', s') :=
        Option.map_eq_some_iff.mpr ⟨(ci, cl', s'), hci, rfl⟩
      refine (armOpScr_cmp_spec o dst hmap hargs hdsts hscr (trel2_inv hrel).1 (trel2_inv hrel).2
        hwp).conseq fun sx ⟨hp, htr, hab, hfc, hm, hs, hx16⟩ hfr => ?_
      refine ⟨⟨((o.evalBits va vb, ()) : Tup Val [.bool]), hp, htr, fun {t0 ht rd} hdr _ => by
          cases ht; cases hdr; exact hab rd rfl,
          fun {co w pa' pb' pd lf} {h1 h2 _he} hpa hpb hl => by
            have hn : n = w := Ty.bits.inj (List.cons.inj h1).1
            subst hn; cases _he; cases hpa; cases hpb; exact hfc hl⟩, hm, hs, ?_⟩
      cases pa with
      | gpr r => cases r with
        | reg rx =>
          by_cases h3264 : (n == 32 || n == 64) = true
          · have hn3264 : n = 32 ∨ n = 64 := by simpa [Bool.or_eq_true, beq_iff_eq] using h3264
            have hkx := hx16 ⟨hn3264, rx, rfl⟩
            dsimp only; simp only [h3264, Bool.and_true, ↓reduceIte]
            cases dst with
            | vec vr => exact vr.elim
            | flag _ =>
              rw [show tupDstGprs (ts := [.bool]) (.flag _, ()) = [] from rfl,
                show killScrAddr ([] : List Reg) sa = sa by
                  cases sa with | none => rfl | some a => cases a <;> rfl]
              exact scrAddrOk_of_keeps hsa hkx fun r hr => hfr.1 r (by simp [tupDstGprs, hr])
            | gpr rd =>
              exact scrAddrOk_kill_reg (hdsts rd (by simp [tupDstGprs])) hsa hkx fun r hr hnr =>
                hfr.1 r (by simp [tupDstGprs, hr, hnr])
          · dsimp only
            simp only [Bool.eq_false_iff.mpr h3264, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [show killScrAddr (tupDstGprs (ts := [.bool]) (dst, ())) none = none from rfl]
            trivial
        | SP => dsimp only; simp [killScrAddr, ScrAddrOk]
      | _ => dsimp only; simp [killScrAddr, ScrAddrOk]
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case select t =>
    cases t <;> dsimp only [armOpAddrScr] at hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · rename_i n
      rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel
        obtain ⟨⟨ci, cl', s'⟩, hsi, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
        have hmap : (armSelectOpScrIns scr n pc pa pb d).map
            (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
            some (emitClean ci, cl', s') :=
          Option.map_eq_some_iff.mpr ⟨(ci, cl', s'), hsi, rfl⟩
        refine (armOpScr_sel_spec d hmap hargs hd hscr hpc hpa hpb hwp).conseq
          fun sx ⟨hp, htr, hz, hm, hs, hx16⟩ hfr => ?_
        refine ⟨⟨((if vc then va else vb, ()) : Tup Val [.bits n]), hp, htr,
          fun {t0 ht rd} hdr hz' => by cases ht; cases hdr; exact hz hz',
          fun {_ _ _ _ _ _} _ {h2} => by cases h2⟩, hm, hs, ?_⟩
        cases pa with
        | gpr r => cases r with
          | reg rx =>
            exact scrAddrOk_kill_reg hd hsa (hx16 ⟨rx, rfl⟩) fun r hr hnr =>
              hfr.1 r (by simp [tupDstGprs, hr, hnr])
          | SP =>
            rw [show killScrAddr
              (tupDstGprs (ts := [.bits n])
                ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) none = none
              from rfl]
            trivial
        | _ =>
          rw [show killScrAddr
            (tupDstGprs (ts := [.bits n])
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) none = none
            from rfl]
          trivial
      · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
      · exact vr.elim
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
    · exact inr' (fun {_ _ h1 _} _ => by cases h1) hc
  case shl t | lshr t | ashr t =>
    dsimp only [armOpAddrScr] at hc
    obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc; rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    refine fb hop (fun {_ _ h1 h2} _ => by cases t with | bits _ => cases h2 | _ => cases h1)
      (fun _ => by
        rcases dsts with ⟨d, ⟨⟩⟩
        cases d with
        | gpr r => exact .inl ⟨r, rfl⟩ | flag _ => exact .inr rfl | vec v => exact v.elim) ?_
    cases t with
    | bits n =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩
      cases pa with
      | gpr r => cases r with
        | reg _ => cases pb with
          | imm _ =>
            exact if hn : (n == 32 || n == 64) = true then .inl ⟨hn, by simp [hn], by simp [hn]⟩
            else .inr ⟨by simp [hn], by simp [hn]⟩
          | _ => exact .inr ⟨rfl, rfl⟩
        | SP => exact .inr ⟨rfl, rfl⟩
      | _ => exact .inr ⟨rfl, rfl⟩
    | _ => exact .inr ⟨rfl, rfl⟩
  all_goals
    dsimp only [armOpAddrScr] at hc
    obtain ⟨⟨_, _⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc; rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    refine fb hop (fun {_ _ h1 h2} he => by cases h1 <;> cases h2 <;> cases he) (fun hk => by
      first
      | (rcases dsts with ⟨d, ⟨⟩⟩
         first
         | (rcases d with r | v | f; exact .inl ⟨r, rfl⟩; exact v.elim; exact .inr rfl)
         | (rcases d with r | v; exact .inl ⟨r, rfl⟩; exact v.elim))
      | cases hk) ?_
    first | exact .inl ⟨rfl, rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩

theorem armOpAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armOpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  have hfb {scr' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
      (h : (armOp code pas dsts vh).map (fun (c, cl) => (c, cl, scr', sa')) =
        some (c, clob, scrOut, saOut)) : Kraken.Directive.label l ∉ c := by
    obtain ⟨⟨ci, cl⟩, hop, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp h
    exact emitCleanPair_noLab hop l
  have hmap {x : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
      {sa' : Option (ScrAddr Reg)}
      (h : x.map (fun (c, cl, s') => (emitClean c, cl, s', sa')) =
        some (c, clob, scrOut, saOut)) : Kraken.Directive.label l ∉ c := by
    obtain ⟨⟨ci, cl, sc⟩, _, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp h
    exact emitClean_noLab ci l
  dsimp only [armOpAddrScr] at hc
  cases code with
  | add t | sub t | mul t | «and» t | «or» t | xor t =>
    cases t <;> try exact hfb hc
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      try exact vr.elim
    · exact hmap hc
    · exact hfb hc
  | cmp o t m hm =>
    subst hm; cases t <;> try exact hfb hc
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩; exact hmap hc
  | select t =>
    cases t <;> try exact hfb hc
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      try exact vr.elim
    · exact hmap hc
    · exact hfb hc
  | _ =>
    obtain ⟨⟨ci, cl⟩, hop, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp hc
    exact emitCleanPair_noLab hop l

/-! ## 3. Narrow `sub` 32-bit Zero-Extension Specs (`OPT-13`) -/

private theorem armSubImm32_wp [Host] {m : Nat} (hm : m = 8 ∨ m = 16) (d x : XReg)
    (c : BitVec m) (hclt : c.toNat < 4096) (hd : XRegOrSp.reg d ∉ armScratch)
    (s : MachineData) {ei : ExtOrImmReg}
    (hei : armImm12? c = some ei) :
    _root_.Program.wp
      (emitClean [armIselInsI (.SUB_e (.low (.reg d) .W32) (.low (.reg x) .W32) ei)])
      (fun s' =>
        (armMach.getGpr s' (.reg d)).setWidth 32 =
          (armMach.getGpr s (.reg x)).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        ∀ r ∈ armScratch, armMach.getGpr s' r = armMach.getGpr s r) (fun _ _ => False) s := by
  have hm64 : m ≤ 64 := by rcases hm with rfl | rfl <;> decide
  have _ := hclt
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d
      (((s.regs.getXReg x).toBitVec.setWidth 32 - c.setWidth 32).setWidth 64))
    fun {_} p next jmp Q hk => by
      have himm := armImm12_some hm64 hei .W32 p s.regs
      dsimp only [ExtOrImmReg.interp] at himm
      simp only [t_step_simp] at himm ⊢
      rw [himm]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl) ?_
  rintro s' rfl
  refine ⟨?_, rfl, frame_wr d _ List.mem_cons_self maskNone, fun r hr => ?_⟩
  · simp only [get_reg, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · cases r with
    | SP => simp [get_sp, Reg64s.SP_setXReg]
    | reg xr =>
      have hdx : d ≠ xr := fun e => hd (e ▸ hr)
      exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne _ _ _ _ hdx)

private theorem armSubImm12_eq {m : Nat} (c : BitVec m) (hclt : c.toNat < 4096) :
    armImm12? c = some (.imm { imm := .int64 (Int64.ofNat c.toNat), shift := .S0 }) := by
  have hblt : Nat.blt c.toNat 4096 = true := Nat.blt_eq.mpr hclt
  dsimp only [armImm12?]; simp [hblt]

theorem armOp_sub_zext32 (_ : armGpr.widenZextCmp = true) {h : Host} {k m : Nat}
    {rx : Reg} {c : BitVec m} {rd : Reg} {vh : VariantHint} {code : List Directive}
    {clob : FlagMask} {vx : BitVec m} {s : MachineData} {post : MachineState → Prop}
    (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096) (_hrx : rx ∉ armScratch)
    (hrd : rd ∉ armScratch)
    (hop : armGpr.op (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob))
    (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOp, emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOp, emitCleanPair, armOpIns, armBinOpIns, armArgInIns] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOp, emitCleanPair, armOpIns, armBinOpIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun _ ⟨hg, hm, hfr, _⟩ => ⟨⟨hg, hm⟩, hfr⟩))

theorem armOpScr_sub_zext32 (_ : armGpr.widenZextCmp = true) {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {m : Nat} {rx : Reg} {c : BitVec m} {rd : Reg}
    {vh : VariantHint} {code : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {vx : BitVec m} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opScr? = some fn) (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096)
    (_hrx : rx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hop : fn scr (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut))
    (hscr : ScrOk armMach armScratch scr s) (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  letI := h; cases hf
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOpScr, armOp, emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOpScr, armBinOpScrIns, armArgInScr] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOpScr, armBinOpScrIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl, rfl⟩
        exact armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun s' ⟨hg, hm, hfr, hsk⟩ => ⟨⟨hg, hm, scrOk_of_keeps hscr hsk⟩, hfr⟩))

theorem armOpAddrScr_sub_zext32 (_ : armGpr.widenZextCmp = true) {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)} {m : Nat} {rx : Reg}
    {c : BitVec m} {rd : Reg} {vh : VariantHint} {code : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)} {vx : BitVec m}
    {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opAddrScr? = some fn) (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096)
    (_hrx : rx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hop : fn scr sa (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut, saOut))
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOpAddrScr, armOp, emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOpAddrScr, armBinOpScrIns, armArgInScr] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOpAddrScr, armBinOpScrIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl, rfl, rfl⟩
        refine armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun s' ⟨hg, hm, hfr, hsk⟩ => ?_)
        have hscr' := scrOk_of_keeps hscr hsk
        have hsa' := scrAddrOk_kill_reg hrd hsa (hsk (.reg .X16) x16_mem_scratch)
          fun r hr hnr => hfr.1 r (by simp [hr, hnr])
        exact ⟨⟨hg, hm, hscr', hsa'⟩, hfr⟩)

end LeanQbe.T.Arm64
