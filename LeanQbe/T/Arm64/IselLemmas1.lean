module

public import LeanQbe.T.Arm64.IselLemmas1a
import LeanQbe.T.IselStepAttr

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 1 (Load/Store & `NoLab`)

Load/store `GprTarget` specs (`armLoad*`, `armLoadSext*`, `armStore*`) and non-`op` `NoLab`
theorems while re-exporting `LeanQbe.T.Arm64.IselLemmas1a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

private theorem Reg64s_getXReg_setSP' (regs : Reg64s) (v : UInt64) (x : XReg) :
    ({ regs with SP := v } : Reg64s).getXReg x = regs.getXReg x := by
  cases x <;> rfl

public theorem armUnscaledAddr?_spec {scale : Nat} {addr : AddrExpr} {u : UnscaledAddrExpr}
    (h : armUnscaledAddr? scale addr = some u) :
    u.base = addr.base ∧ ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64),
      u.eval s p = (addr.eval s p).1 := by
  rcases addr with ⟨base, off⟩; cases off with
  | reg _ => cases h
  | imm im =>
    rcases im with ⟨imm, idx⟩; cases imm <;> try cases h
    cases idx with
    | some _ => cases h
    | none =>
      dsimp only [armUnscaledAddr?] at h
      cases hcond : (!armFitsScaledOff scale _ && armFitsUnscaledOff _) <;>
        rw [hcond] at h <;> cases h
      exact ⟨rfl, fun _ _ => rfl⟩

private theorem unscaled_interpLoad_eq [Kraken.Labels] {scale : Nat} {addr : AddrExpr}
    {u : UnscaledAddrExpr} {a : BitVec 64} {rx : XReg} {s : MachineData} {p : Std.Rco Int64}
    {mw : MemWidth} (hu : armUnscaledAddr? scale addr = some u)
    (hrx : addr.base = .low (.reg rx) .W64) (heval : addr.eval s p = (a, s))
    (k : mw.type → MachineData → Effects) :
    u.interpLoad s p k = addr.interpLoad s p k := by
  obtain ⟨hb, he⟩ := armUnscaledAddr?_spec hu
  dsimp only [UnscaledAddrExpr.interpLoad, AddrExpr.interpLoad,
    UnscaledAddrExpr.checkSPAlignment, AddrExpr.checkSPAlignment]
  rw [hb, hrx, he s p, heval]

private theorem unscaled_interpStore_eq [Kraken.Labels] {scale : Nat} {addr : AddrExpr}
    {u : UnscaledAddrExpr} {a : BitVec 64} {rx : XReg} {s : MachineData} {p : Std.Rco Int64}
    {mw : MemWidth} (hu : armUnscaledAddr? scale addr = some u)
    (hrx : addr.base = .low (.reg rx) .W64) (heval : addr.eval s p = (a, s))
    (v : mw.type) (k : MachineData → Effects) :
    u.interpStore s p v k = addr.interpStore s p v k := by
  obtain ⟨hb, he⟩ := armUnscaledAddr?_spec hu
  dsimp only [UnscaledAddrExpr.interpStore, AddrExpr.interpStore,
    UnscaledAddrExpr.checkSPAlignment, AddrExpr.checkSPAlignment]
  rw [hb, hrx, he s p, heval]

public theorem armLoadDir_wp [Host] {t : Ty} {d : XReg} {addr : AddrExpr} {a : BitVec 64}
    {v : Val t} {s : MachineData} {dir : Instr}
    (hdir : armLoadDirI t d addr = some dir) (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (heval : ∀ [Kraken.Labels] p, addr.eval s p = (a, s)) (hload : loadVal s.dmem t a = some v) :
    _root_.Program.wp [.instr dir] (fun s' =>
      ∃ w64 : BitVec 64, s' = wr s d w64 ∧ AbiGprHolds w64 t v) (fun _ _ => False) s := by
  obtain ⟨rx, hrx⟩ := hnoSp
  dsimp only [loadVal] at hload; rw [Option.bind_eq_some_iff] at hload
  rcases hload with ⟨i, hi, hv⟩
  cases t with
  | bool =>
    dsimp only [armLoadDirI] at hdir; dsimp only [Ty.bytes, Ty.size] at hi hv
    cases hb : (i == 0 || i == 1) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, reduceCtorEq] at hv
    subst hv
    have habi :
        AbiGprHolds ((BitVec.zeroExtend 32 (BitVec.ofInt 8 i)).setWidth 64) .bool (i == 1) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hb; dsimp only [AbiGprHolds]
      rcases hb with rfl | rfl <;> decide
    cases huns : armUnscaledAddr? 1 addr <;> (
      rw [huns] at hdir; dsimp only at hdir; injection hdir with hdir; subst hdir
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp (by unfold Mem.loadInt at hi; exact hi)
      refine armDirFallsTo_wp (by
        intro _ p next jmp P hk
        dsimp only [Directive.interp, Instr.interp, Operation.interp]
        try rw [unscaled_interpLoad_eq huns hrx (heval p)]
        dsimp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, MachineData.load,
          MachineData.loadBytes, Kraken.Effects.loadBytes, BitVec.ofBytes,
          MemWidth.bytes, MachineData.setRegOrZr, MemWidth.bits, RegWidth.bits,
          Kraken.Effects.All]
        rw [hrx, heval p]; dsimp only
        rw [Kraken.Effects.All_require_read_access, hbs]; dsimp only; rw [setRegOrZr_zr]
        exact hk _ ⟨_, rfl, habi⟩))
  | bits n =>
    have hns : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64) := by
      rcases (by omega : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64))
        with h | h | h | h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso; revert hdir; simp [armLoadDirI, h1, h2, h3, h4]
    let scale := n / 8
    rcases hns with (rfl | rfl) | (rfl | rfl) <;> (
      dsimp only [armLoadDirI, scale] at hdir ⊢
      dsimp only [Ty.bytes, Ty.size, ofBits] at hi hv
      injection hv with hv; subst hv
      cases huns : armUnscaledAddr? scale addr <;> (
        dsimp only [scale] at huns; rw [huns] at hdir; dsimp only at hdir
        injection hdir with hdir; subst hdir
        obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp (by unfold Mem.loadInt at hi; exact hi)
        refine armDirFallsTo_wp (by
          intro _ p next jmp P hk
          dsimp only [Directive.interp, Instr.interp, Operation.interp]
          try rw [unscaled_interpLoad_eq huns hrx (heval p)]
          try dsimp only [AddrOrLit.interpLoad]
          dsimp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, MachineData.load,
            MachineData.loadBytes, Kraken.Effects.loadBytes, BitVec.ofBytes,
            MemWidth.bytes, MachineData.setRegOrZr, MemWidth.bits, Kraken.Effects.All]
          rw [hrx, heval p]; dsimp only
          rw [Kraken.Effects.All_require_read_access, hbs]; dsimp only; rw [setRegOrZr_zr]
          refine hk _ ⟨_, rfl, by decide, ?_⟩
          first
          | (rw [BitVec.zeroExtend]; exact (BitVec.setWidth_setWidth_of_le _ (by decide)).symm)
          | simp)))
  | float _ | pair _ _ => cases hdir

private theorem emitClean_map_fst2 {α β γ} {x : Option (List Instr × α × β × γ)}
    {c : List Directive} {a : α}
    (h : emitCleanPair (x.map fun p => (p.1, p.2.1)) = some (c, a)) :
    ∃ b g, x.map (fun p => (emitClean p.1, p.2.1, p.2.2.1, p.2.2.2)) = some (c, a, b, g) := by
  rcases x with _ | ⟨ci, a', b, g⟩
  · cases h
  · dsimp only [Option.map, emitCleanPair] at h ⊢
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨b, g, rfl⟩

private theorem emitClean_map_fst3 {α β γ} {x : Option (List Instr × α × β × γ)}
    {c : List Directive} {a : α} {b : β}
    (h : (x.map fun (ci, cl, s', _) => (ci, cl, s')).map
      (fun (ci, cl, s') => (emitClean ci, cl, s')) = some (c, a, b)) :
    ∃ g, x.map (fun p => (emitClean p.1, p.2.1, p.2.2.1, p.2.2.2)) = some (c, a, b, g) := by
  rcases x with _ | ⟨ci, a', b', g⟩
  · cases h
  · dsimp only [Option.map] at h ⊢
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨g, rfl⟩

private theorem armLoadTailAddrScr_wp {h : Host} {k : Nat}
    {scr1 scrOut : List (Reg × BitVec 64)} {sa1 saOut : Option (ScrAddr Reg)}
    {t : Ty} {rd : Reg} {setup : List Instr} {addr : AddrExpr} {effAddr : BitVec 64}
    {ci : List Instr} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hc : armLoadTailIns t rd setup addr = some (ci, clob))
    (hscrOut : scrOut = match rd with | .reg _ => scr1 | .SP => armKillScr [.reg .X16] scr1)
    (hsaOut : saOut = match rd with | .reg _ => sa1 | .SP => none)
    (hrd : rd ∉ armScratch)
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      ScrOk armMach armScratch scr1 s' ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) sa1 s') (fun _ _ => False) s)
    (hv : loadVal (armMach.mem s) t effAddr = some v) :
    armMach.FallsTo armCondReads h k (emitClean ci) (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧
        (armGpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          armMach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h
  subst hscrOut hsaOut
  cases rd with
  | reg d =>
    dsimp only [armLoadTailIns] at hc
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨dir, hdir, rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
    rintro s₁ ⟨heval, _, _, hdmem₁, hst₁, hfr₁, hscr₁, hsa₁⟩
    refine armWp_mono (armLoadDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv)) ?_
    rintro s₂ ⟨w64, rfl, hw64⟩
    have hd16 : (.reg .X16 : Reg) ≠ .reg d := fun e => hrd (e ▸ x16_mem_scratch)
    have habi : AbiGprHolds (armMach.getGpr (wr s₁ d w64) (.reg d)) t v := by
      simpa [armMach, get_wr_same] using hw64
    refine ⟨⟨habi, fun _ ht => by subst ht; exact habi.2, hdmem₁,
        scrOk_wr_nonScr hscr₁ hrd,
        scrAddrOk_kill_reg hrd hsa₁ (get_wr_of_ne s₁ d w64 (.reg .X16) hd16)
          (fun r _ hne => get_wr_of_ne s₁ d w64 r hne)⟩,
      armFrame_status_eq ?_ hst₁⟩
    intro r hr
    have hnd : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
    rw [get_wr_of_ne s₁ d w64 r hnd]
    exact hfr₁.1 r fun h16 =>
      hr (by simp at h16; subst h16; exact List.mem_cons_of_mem _ x16_mem_scratch)
  | SP =>
    dsimp only [armLoadTailIns] at hc
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨dir, hdir, rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
    rintro s₁ ⟨heval, hx₁, _, hdmem₁, hst₁, _, hscr₁, _⟩
    refine armWp_cons (armLoadDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv)) ?_
    rintro s₂ ⟨w64, rfl, hw64⟩
    refine armWp_mono (armMovToSp_wp .X16 (wr s₁ .X16 w64)) ?_
    rintro s₃ rfl
    have hkill : ScrOk armMach armScratch (armKillScr [.reg .X16] scr1)
        { regs := { (wr s₁ .X16 w64).regs with
            SP := UInt64.ofBitVec (get (wr s₁ .X16 w64) (.reg .X16)) },
          status := (wr s₁ .X16 w64).status, dmem := (wr s₁ .X16 w64).dmem } :=
      scrOk_kill16_of_keeps hscr₁ fun x hx => by
        rw [Reg64s_getXReg_setSP', Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm]
    refine ⟨⟨by simpa [armMach, get_sp, get_wr_same] using hw64,
        fun _ ht => by subst ht; simpa [armMach, get_sp, get_wr_same] using hw64.2,
        hdmem₁, hkill, trivial⟩,
      armFrame_status_eq ?_ hst₁⟩
    intro r hr
    simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
    cases r with
    | SP => exact absurd rfl hr.1
    | reg xr =>
      have hx16 : xr ≠ .X16 := fun e => hr.2.1 (congrArg XRegOrSp.reg e)
      simp only [get_reg, Reg64s_getXReg_setSP',
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
      exact congrArg UInt64.toBitVec (hx₁ xr hx16)

public theorem armLoadAddrScr_spec {fn h k scr sa t rd a c clob scrOut saOut v s post}
    (hf : armGpr.loadAddrScr? = some fn)
    (hc_in : fn scr sa t rd a = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hv : loadVal (armMach.mem s) t (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧
        (armGpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          armMach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armLoadAddrScrIns] at hc
  cases hsc : armMemScale t with
  | none => simp [hsc] at hc
  | some scale =>
    simp only [hsc, bind, Option.bind_some] at hc
    have hva : armAddrValid scale a = true := by
      cases h' : armAddrValid scale a with
      | false => simp [h'] at hc
      | true => rfl
    rw [show (!armAddrValid scale a) = false by simp [hva]] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have hsetup := armSetupAddrScr2_wp scr sa scale a s haregs hva hscr hsa
    generalize armSetupAddrScr2 scr sa scale a = res at hc hsetup
    rcases res with ⟨setup, addr, scr1, sa1⟩
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨⟨ci', cl''⟩, htail, hceq2⟩
    cases rd <;> rcases hceq2 with ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact armLoadTailAddrScr_wp htail rfl rfl hrd hnoSp hwpSetup hv

public theorem armLoadZextIdxAddrScr_spec
    {fn h k scr sa t rd base idx sc disp c clob scrOut saOut v vb vi s post}
    (hf : armGpr.loadZextIdxAddrScr? = some fn)
    (hc_in : fn scr sa t rd base idx sc disp = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧
        (armGpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          armMach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadZextIdxAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armLoadZextIdxAddrScrIns] at hc
  cases hsc : armMemScale t with
  | none => rw [hsc] at hc; cases hc
  | some scale =>
    simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc
    rcases hc with ⟨⟨setup, addr, scr1, sa1⟩, hsa2, hc2⟩
    rcases base with rb | _ <;> rcases idx with ri | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
    rcases hsa2 with ⟨hva, hsa2⟩
    · have hrb : (s.regs.getXReg rb).toBitVec = vb := by
        dsimp only [GprHolds, armMach] at hvb; simpa [get_reg] using hvb.2
      have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
        dsimp only [GprHolds, armMach] at hvi; simpa [get_reg] using hvi.2
      have hri16 : ri ≠ .X16 := (xreg_ne_scratch_of_not_mem hidx).1
      have hsetup := armSetupIdxDispAddrScr_wp scr sa true scale rb ri sc disp s hri16 hva
        hscr hsa
      rw [hsa2, hrb, hri] at hsetup
      rcases hsetup with ⟨hnoSp, hwpSetup⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hc2
      rcases hc2 with ⟨⟨ci', cl''⟩, htail, hceq2⟩
      cases rd <;> rcases hceq2 with ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact armLoadTailAddrScr_wp htail rfl rfl hrd hnoSp
          (armWp_mono hwpSetup fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
            ⟨h1, h2, h3, h4, h5, h6, h7, h8 hbase hidx⟩) hv

public theorem armLoadScr_spec {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {t : Ty} {rd : Reg} {a : AddrArg Reg} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {v : Val t} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLoadScr scr t rd a = some (c, clob, scrOut))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hv : loadVal (armMach.mem s) t (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧
        (armGpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          armMach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  dsimp only [armLoadScr, armLoadScrIns] at hc_in
  obtain ⟨saOut, hc'⟩ := emitClean_map_fst3 hc_in
  have hc'' : armLoadAddrScr scr none t rd a = some (c, clob, scrOut, saOut) := hc'
  exact (armLoadAddrScr_spec (fn := armLoadAddrScr) rfl hc'' hrd haregs hscr trivial hv).conseq
    fun _ ⟨h1, h2, h3, h4, _⟩ _ => ⟨h1, h2, h3, h4⟩

public theorem armLoadZextIdxScr_spec {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {t : Ty} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {v : Val t} {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLoadZextIdxScr scr t rd base idx sc disp = some (c, clob, scrOut))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧
        (armGpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          armMach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  dsimp only [armLoadZextIdxScr, armLoadZextIdxScrIns] at hc_in
  obtain ⟨saOut, hc'⟩ := emitClean_map_fst3 hc_in
  have hc'' : armLoadZextIdxAddrScr scr none t rd base idx sc disp =
      some (c, clob, scrOut, saOut) := hc'
  exact (armLoadZextIdxAddrScr_spec (fn := armLoadZextIdxAddrScr) rfl hc'' hrd hbase hidx hscr
    trivial hvb hvi hv).conseq fun _ ⟨h1, h2, h3, h4, _⟩ _ => ⟨h1, h2, h3, h4⟩

public theorem armLoad_zext (_ : armGpr.zeroExtLoad = true) {h : Host} {k : Nat} {t : Ty} {rd : Reg}
    {a : AddrArg Reg} {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop} (hc_in : armLoad t rd a = some (c, clob))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hv : loadVal (armMach.mem s) t (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧ armMach.mem s' = armMach.mem s) post := by
  dsimp only [armLoad, armLoadIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armLoadAddrScr [] none t rd a = some (c, clob, scrOut, saOut) := hc'
  exact (armLoadAddrScr_spec (fn := armLoadAddrScr) rfl hc'' hrd haregs (scrOk_nil s) trivial
    hv).conseq fun _ ⟨h1, _, h3, _⟩ _ => ⟨h1, h3⟩

public theorem armLoadZextIdx_zext {h : Host} {k : Nat} {t : Ty} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask} {v : Val t}
    {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLoadZextIdx t rd base idx sc disp = some (c, clob))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) t v ∧ armMach.mem s' = armMach.mem s) post := by
  dsimp only [armLoadZextIdx, armLoadZextIdxIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armLoadZextIdxAddrScr [] none t rd base idx sc disp =
      some (c, clob, scrOut, saOut) := hc'
  exact (armLoadZextIdxAddrScr_spec (fn := armLoadZextIdxAddrScr) rfl hc'' hrd hbase hidx
    (scrOk_nil s) trivial hvb hvi hv).conseq fun _ ⟨h1, _, h3, _⟩ _ => ⟨h1, h3⟩

public theorem armLoadZextIdx_spec {h : Host} {k : Nat} {t : Ty} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask} {v : Val t}
    {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLoadZextIdx t rd base idx sc disp = some (c, clob))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) t v ∧ armMach.mem s' = armMach.mem s) post :=
  fun hc hk => armLoadZextIdx_zext hc_in hrd hbase hidx hvb hvi hv hc fun s' ⟨h1, h2⟩ hfr =>
    hk s' ⟨h1.toGprHolds, h2⟩ hfr

public theorem armLoadZextIdx_zero32 {h : Host} {k : Nat} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask}
    {v : BitVec 32} {vb : BitVec 64} {vi : BitVec 32} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armLoadZextIdx (.bits 32) rd base idx sc disp = some (c, clob))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) (.bits 32)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.setWidth 64 ∧ armMach.mem s' = armMach.mem s) post :=
  fun hc hk => armLoadZextIdx_zext hc_in hrd hbase hidx hvb hvi hv hc fun s' ⟨h1, h2⟩ hfr =>
    hk s' ⟨h1.2, h2⟩ hfr

public theorem armLoad_spec {h : Host} {k : Nat} {t : Ty} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop} (hc_in : armLoad t rd a = some (c, clob))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hv : loadVal (armMach.mem s) t (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) t v ∧ armMach.mem s' = armMach.mem s) post :=
  fun hc hk => armLoad_zext rfl hc_in hrd haregs hv hc fun s' ⟨h1, h2⟩ hfr =>
    hk s' ⟨h1.toGprHolds, h2⟩ hfr

public theorem armLoad_zero32 {h : Host} {k : Nat} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {v : BitVec 32} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armLoad (.bits 32) rd a = some (c, clob)) (hrd : rd ∉ armScratch)
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hv : loadVal (armMach.mem s) (.bits 32) (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.setWidth 64 ∧ armMach.mem s' = armMach.mem s) post :=
  fun hc hk => armLoad_zext rfl hc_in hrd haregs hv hc fun s' ⟨h1, h2⟩ hfr =>
    hk s' ⟨h1.2, h2⟩ hfr

public theorem armLoadSextDir_wp [Host] {m : Nat} {d : XReg} {addr : AddrExpr} {a : BitVec 64}
    {v : BitVec m} {s : MachineData} {dir : Instr}
    (hdir : armLoadSextDirI m d addr = some dir) (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (heval : ∀ [Kraken.Labels] p, addr.eval s p = (a,
      s)) (hload : loadVal s.dmem (.bits m) a = some v) :
    _root_.Program.wp [.instr dir]
      (fun s' => s' = wr s d (v.signExtend 64)) (fun _ _ => False) s := by
  obtain ⟨rx, hrx⟩ := hnoSp
  dsimp only [loadVal] at hload; rw [Option.bind_eq_some_iff] at hload
  rcases hload with ⟨i, hi, hv⟩
  have hns : m = 8 ∨ m = 16 ∨ m = 32 := by
    revert hdir; dsimp only [armLoadSextDirI]
    split <;> first | (intro _; simp; done) | (intro h; cases h)
  let scale := m / 8
  rcases hns with rfl | rfl | rfl
  all_goals
    dsimp only [armLoadSextDirI] at hdir
    dsimp only [Ty.bytes, Ty.size, ofBits] at hi hv; injection hv with hv; subst hv
    cases huns : armUnscaledAddr? scale addr <;> (
      dsimp only [scale] at huns; rw [huns] at hdir; dsimp only at hdir
      injection hdir with hdir; subst hdir
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp (by unfold Mem.loadInt at hi; exact hi)
      refine armDirFallsTo_wp (by
        intro _ p next jmp P hk
        dsimp only [Directive.interp, Instr.interp, Operation.interp]
        try rw [unscaled_interpLoad_eq huns hrx (heval p)]
        try dsimp only [AddrOrLit.interpLoad]
        dsimp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, MachineData.load,
          MachineData.loadBytes, Kraken.Effects.loadBytes, BitVec.ofBytes,
          MemWidth.bytes, MachineData.setRegOrZr, MemWidth.bits, Kraken.Effects.All]
        rw [hrx, heval p]; dsimp only
        rw [Kraken.Effects.All_require_read_access, hbs]; dsimp only; rw [setRegOrZr_zr]
        exact hk _ rfl))

private theorem armLoadSextTailAddrScr_wp {h : Host} {k m : Nat}
    {scr1 scrOut : List (Reg × BitVec 64)} {sa1 saOut : Option (ScrAddr Reg)}
    {rd : Reg} {setup : List Instr} {addr : AddrExpr} {effAddr : BitVec 64}
    {ci : List Instr} {clob : FlagMask} {v : BitVec m} {s : MachineData}
    {post : MachineState → Prop}
    (hc : armLoadSextTailIns m rd setup addr = some (ci, clob))
    (hscrOut : scrOut = match rd with | .reg _ => scr1 | .SP => armKillScr [.reg .X16] scr1)
    (hsaOut : saOut = match rd with | .reg _ => sa1 | .SP => none)
    (hrd : rd ∉ armScratch)
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      ScrOk armMach armScratch scr1 s' ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) sa1 s') (fun _ _ => False) s)
    (hv : loadVal (armMach.mem s) (.bits m) effAddr = some v) :
    armMach.FallsTo armCondReads h k (emitClean ci) (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h
  subst hscrOut hsaOut
  cases rd with
  | reg d =>
    dsimp only [armLoadSextTailIns] at hc
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨dir, hdir, rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
    rintro s₁ ⟨heval, _, _, hdmem₁, hst₁, hfr₁, hscr₁, hsa₁⟩
    refine armWp_mono (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv))
      ?_
    rintro s₂ rfl
    have hd16 : (.reg .X16 : Reg) ≠ .reg d := fun e => hrd (e ▸ x16_mem_scratch)
    refine ⟨⟨by simp [get_wr_same], hdmem₁, scrOk_wr_nonScr hscr₁ hrd,
        scrAddrOk_kill_reg hrd hsa₁ (get_wr_of_ne s₁ d _ (.reg .X16) hd16)
          (fun r _ hne => get_wr_of_ne s₁ d _ r hne)⟩,
      armFrame_status_eq ?_ hst₁⟩
    intro r hr
    have hnd : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
    rw [get_wr_of_ne s₁ d _ r hnd]
    exact hfr₁.1 r fun h16 =>
      hr (by simp at h16; subst h16; exact List.mem_cons_of_mem _ x16_mem_scratch)
  | SP =>
    dsimp only [armLoadSextTailIns] at hc
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨dir, hdir, rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
    rintro s₁ ⟨heval, hx₁, _, hdmem₁, hst₁, _, hscr₁, _⟩
    refine armWp_cons (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv))
      ?_
    rintro s₂ rfl
    refine armWp_mono (armMovToSp_wp .X16 (wr s₁ .X16 (v.signExtend 64))) ?_
    rintro s₃ rfl
    have hkill : ScrOk armMach armScratch (armKillScr [.reg .X16] scr1)
        { regs := { (wr s₁ .X16 (v.signExtend 64)).regs with
            SP := UInt64.ofBitVec (get (wr s₁ .X16 (v.signExtend 64)) (.reg .X16)) },
          status := (wr s₁ .X16 (v.signExtend 64)).status,
          dmem := (wr s₁ .X16 (v.signExtend 64)).dmem } :=
      scrOk_kill16_of_keeps hscr₁ fun x hx => by
        rw [Reg64s_getXReg_setSP', Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm]
    refine ⟨⟨by simp [get_sp, get_wr_same], hdmem₁, hkill, trivial⟩,
      armFrame_status_eq ?_ hst₁⟩
    intro r hr
    simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
    cases r with
    | SP => exact absurd rfl hr.1
    | reg xr =>
      have hx16 : xr ≠ .X16 := fun e => hr.2.1 (congrArg XRegOrSp.reg e)
      simp only [get_reg, Reg64s_getXReg_setSP',
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
      exact congrArg UInt64.toBitVec (hx₁ xr hx16)

public theorem armLoadSextAddrScr_spec {fn h k scr sa m n rd a c clob scrOut saOut v s post}
    (hf : armGpr.loadSextAddrScr? = some fn)
    (hc_in : fn scr sa m n rd a = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hv : loadVal (armMach.mem s) (.bits m) (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadSextAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armLoadSextAddrScrIns] at hc
  cases hcond : (!(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64)
  · rw [hcond, ite_eq_right Bool.false_ne_true] at hc
    cases hsc : armMemScale (.bits m) with
    | none => rw [hsc] at hc; cases hc
    | some scale =>
      simp only [hsc, bind, Option.bind_some] at hc
      have hva : armAddrValid scale a = true := by
        cases h' : armAddrValid scale a with
        | false => simp [h'] at hc
        | true => rfl
      rw [show (!armAddrValid scale a) = false by simp [hva]] at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have hsetup := armSetupAddrScr2_wp scr sa scale a s haregs hva hscr hsa
      generalize armSetupAddrScr2 scr sa scale a = res at hc hsetup
      rcases res with ⟨setup, addr, scr1, sa1⟩
      rcases hsetup with ⟨hnoSp, hwpSetup⟩
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨ci', cl''⟩, htail, hceq2⟩
      cases rd <;> rcases hceq2 with ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact armLoadSextTailAddrScr_wp htail rfl rfl hrd hnoSp hwpSetup hv
  · rw [hcond] at hc; cases hc

public theorem armLoadSextZextIdxAddrScr_spec
    {fn h k scr sa m n rd base idx sc disp c clob scrOut saOut v vb vi s post}
    (hf : armGpr.loadSextZextIdxAddrScr? = some fn)
    (hc_in : fn scr sa m n rd base idx sc disp = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) (.bits m)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadSextZextIdxAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armLoadSextZextIdxAddrScrIns] at hc
  cases hcond : (!(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64)
  · rw [hcond, ite_eq_right Bool.false_ne_true] at hc
    cases hsc : armMemScale (.bits m) with
    | none => rw [hsc] at hc; cases hc
    | some scale =>
      simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc
      rcases hc with ⟨⟨setup, addr, scr1, sa1⟩, hsa2, hc2⟩
      rcases base with rb | _ <;> rcases idx with ri | _ <;>
        (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
      rcases hsa2 with ⟨hva, hsa2⟩
      · have hrb : (s.regs.getXReg rb).toBitVec = vb := by
          dsimp only [GprHolds, armMach] at hvb; simpa [get_reg] using hvb.2
        have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
          dsimp only [GprHolds, armMach] at hvi; simpa [get_reg] using hvi.2
        have hri16 : ri ≠ .X16 := (xreg_ne_scratch_of_not_mem hidx).1
        have hsetup := armSetupIdxDispAddrScr_wp scr sa true scale rb ri sc disp s hri16 hva
          hscr hsa
        rw [hsa2, hrb, hri] at hsetup
        rcases hsetup with ⟨hnoSp, hwpSetup⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hc2
        rcases hc2 with ⟨⟨ci', cl''⟩, htail, hceq2⟩
        cases rd <;> rcases hceq2 with ⟨rfl, rfl, rfl, rfl⟩ <;>
          exact armLoadSextTailAddrScr_wp htail rfl rfl hrd hnoSp
            (armWp_mono hwpSetup fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
              ⟨h1, h2, h3, h4, h5, h6, h7, h8 hbase hidx⟩) hv
  · rw [hcond] at hc; cases hc

public theorem armLoadSext_spec {h : Host} {k m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {v : BitVec m} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armLoadSext m n rd a = some (c, clob)) (hrd : rd ∉ armScratch)
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hv : loadVal (armMach.mem s) (.bits m) (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s) post := by
  dsimp only [armLoadSext, armLoadSextIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armLoadSextAddrScr [] none m n rd a = some (c, clob, scrOut, saOut) := hc'
  exact (armLoadSextAddrScr_spec (fn := armLoadSextAddrScr) rfl hc'' hrd haregs (scrOk_nil s)
    trivial hv).conseq fun _ ⟨h1, h2, _⟩ _ => ⟨h1, h2⟩

public theorem armLoadSextZextIdx_spec {h : Host} {k m n : Nat} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask} {v : BitVec m}
    {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLoadSextZextIdx m n rd base idx sc disp = some (c, clob))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) (.bits m)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s) post := by
  dsimp only [armLoadSextZextIdx, armLoadSextZextIdxIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armLoadSextZextIdxAddrScr [] none m n rd base idx sc disp =
      some (c, clob, scrOut, saOut) := hc'
  exact (armLoadSextZextIdxAddrScr_spec (fn := armLoadSextZextIdxAddrScr) rfl hc'' hrd hbase hidx
    (scrOk_nil s) trivial hvb hvi hv).conseq fun _ ⟨h1, h2, _⟩ _ => ⟨h1, h2⟩

private theorem getRegOrZr_low64_reg (regs : Reg64s) (x : XReg) :
    regs.getRegOrZr (.low (.reg x) .W64) = (regs.getXReg x).toBitVec := by
  dsimp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp [BitVec.take]

private theorem getRegOrZr_low64_xzr (regs : Reg64s) :
    regs.getRegOrZr (.low .XZR .W64) = 0#64 := rfl

private theorem getRegOrZr_low32_eq (regs : Reg64s) (rx : XRegOrXzr) :
    regs.getRegOrZr (.low rx .W32) = (regs.getRegOrZr (.low rx .W64)).setWidth 32 := by
  cases rx with
  | XZR => rfl
  | reg x =>
    rw [getRegOrZr_low64_reg]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base]
    simp [BitVec.take, hi]

private theorem armStoreValInScr_wp [Host] {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {v : Val t} {s : MachineData}
    {valSetup : List Instr} {rx : XRegOrXzr} {scr' : List (Reg × BitVec 64)}
    (hpa : armStoreValInScr scr t pa = some (valSetup, rx, scr'))
    (hp : armMach.PArgHolds s t pa v)
    (hregs : ∀ r ∈ pa.gprs, r ∉ armScratch)
    (ht : t = .bool ∨ t = .bits 8 ∨ t = .bits 16 ∨ t = .bits 32 ∨ t = .bits 64)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean valSetup) (fun s' =>
      rx ≠ .reg .X16 ∧
      (∃ w64 : BitVec 64, s'.regs.getRegOrZr (.low rx .W64) = w64 ∧ GprHolds w64 t v) ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      (∀ x, x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.regs.SP = s.regs.SP ∧
      ScrOk armMach armScratch scr' s')
      (fun _ _ => False) s := by
  have ht' : t = .bool ∨ ∃ n, n ≤ 64 ∧ t = .bits n := by
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals exact Or.inr ⟨_, by decide, rfl⟩
  cases pa with
  | vec vr => exact vr.elim
  | flag cond =>
    dsimp only [armStoreValInScr] at hpa
    simp only [Option.some.injEq, Prod.mk.injEq] at hpa
    rcases hpa with ⟨rfl, rfl, rfl⟩
    dsimp only [Machine.PArgHolds] at hp
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armCset64_wp .X17 cond s) ?_
    rintro s' rfl
    refine ⟨by decide, ⟨_, rfl, ?_⟩, rfl, rfl,
      fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm, rfl, scrOk_wr_kill hscr⟩
    rw [getRegOrZr_low64_reg, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hp]
    cases v <;> rfl
  | gpr r =>
    have hcases : (∃ x, r = .reg x ∧ valSetup = [] ∧ rx = .reg x ∧ scr' = scr) ∨
        (r = .SP ∧ valSetup = [armIselMovToXI .X17 .SP] ∧ rx = .reg .X17 ∧
          scr' = armKillScr [.reg .X17] scr) := by
      cases r with
      | reg x =>
        rcases ht' with rfl | ⟨n, _, rfl⟩ <;>
          · dsimp only [armStoreValInScr] at hpa
            simp only [Option.some.injEq, Prod.mk.injEq] at hpa
            exact Or.inl ⟨x, rfl, hpa.1.symm, hpa.2.1.symm, hpa.2.2.symm⟩
      | SP =>
        rcases ht' with rfl | ⟨n, _, rfl⟩ <;>
          · dsimp only [armStoreValInScr] at hpa
            simp only [Option.some.injEq, Prod.mk.injEq] at hpa
            exact Or.inr ⟨rfl, hpa.1.symm, hpa.2.1.symm, hpa.2.2.symm⟩
    rcases hcases with ⟨x, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hx16 : XRegOrXzr.reg x ≠ .reg .X16 := fun h =>
        (xreg_ne_scratch_of_not_mem (hregs (.reg x) (by dsimp only [PArg.gprs]; simp))).1
          (by cases h; rfl)
      refine armWp_nil ⟨hx16, ⟨_, rfl, ?_⟩, rfl, rfl, fun _ _ => rfl, rfl, hscr⟩
      rw [getRegOrZr_low64_reg]; exact hp
    · simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armMovToX_wp .X17 .SP s) ?_
      rintro s' rfl
      refine ⟨by decide, ⟨_, rfl, ?_⟩, rfl, rfl,
        fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm, rfl, scrOk_wr_kill hscr⟩
      rw [getRegOrZr_low64_reg, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
      dsimp only [Machine.PArgHolds, armMach] at hp; simpa [get_sp] using hp
  | imm c =>
    rcases ht' with rfl | ⟨n, hn64, rfl⟩
    · cases c
      · dsimp only [armStoreValInScr] at hpa
        simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        rcases hpa with ⟨rfl, rfl, rfl⟩
        dsimp only [Machine.PArgHolds] at hp; subst hp
        refine armWp_nil ⟨by decide, ⟨0#64, by rfl, by rfl⟩, rfl, rfl, fun _ _ => rfl, rfl, hscr⟩
      · dsimp only [armStoreValInScr] at hpa
        simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        rcases hpa with ⟨rfl, rfl, rfl⟩
        dsimp only [Machine.PArgHolds] at hp; subst hp
        refine armWp_mono (armMovImmScr_wp x17_mem_scratch 1#64 hscr) ?_
        rintro s' ⟨h17, hx, hsp, hdm, hst, _, hscr'⟩
        refine ⟨by decide, ⟨_, rfl, ?_⟩, hdm, hst, hx, hsp, hscr'⟩
        rw [getRegOrZr_low64_reg, h17]; rfl
    · dsimp only [armStoreValInScr] at hpa
      by_cases hc0 : (c == 0#n) = true
      · rw [ite_eq_left hc0] at hpa
        simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        rcases hpa with ⟨rfl, rfl, rfl⟩
        dsimp only [Machine.PArgHolds] at hp; subst hp
        have hc0' : c = 0#n := beq_iff_eq.mp hc0
        refine armWp_nil ⟨by decide, ⟨0#64, by rfl, hn64, ?_⟩, rfl, rfl,
          fun _ _ => rfl, rfl, hscr⟩
        rw [BitVec.setWidth_zero, hc0']
      · rw [ite_eq_right hc0] at hpa
        simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        rcases hpa with ⟨rfl, rfl, rfl⟩
        dsimp only [Machine.PArgHolds] at hp; subst hp
        refine armWp_mono (armMovImmScr_wp x17_mem_scratch (c.setWidth 64) hscr) ?_
        rintro s' ⟨h17, hx, hsp, hdm, hst, _, hscr'⟩
        refine ⟨by decide, ⟨_, rfl, hn64, ?_⟩, hdm, hst, hx, hsp, hscr'⟩
        rw [getRegOrZr_low64_reg, h17, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]

private theorem armStoreValIn_wp [Host] {t : Ty} {pa : PArg Reg Empty ArmCond t}
    {v : Val t} {s : MachineData} {valSetup : List Instr} {rx : XRegOrXzr}
    (hpa : armStoreValInIns t pa = some (valSetup, rx))
    (hp : armMach.PArgHolds s t pa v)
    (hregs : ∀ r ∈ pa.gprs, r ∉ armScratch)
    (ht : t = .bool ∨ t = .bits 8 ∨ t = .bits 16 ∨ t = .bits 32 ∨ t = .bits 64) :
    _root_.Program.wp (emitClean valSetup) (fun s' =>
      rx ≠ .reg .X16 ∧
      (∃ w64 : BitVec 64, s'.regs.getRegOrZr (.low rx .W64) = w64 ∧ GprHolds w64 t v) ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      (∀ x, x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.regs.SP = s.regs.SP)
      (fun _ _ => False) s := by
  dsimp only [armStoreValInIns] at hpa
  rcases Option.map_eq_some_iff.mp hpa with ⟨⟨vs, rx', scr'⟩, h1, h2⟩; cases h2
  exact armWp_mono (armStoreValInScr_wp h1 hp hregs ht (scrOk_nil s))
    fun _ ⟨h1, h2, h3, h4, h5, h6, _⟩ => ⟨h1, h2, h3, h4, h5, h6⟩

public theorem armStoreDir_wp [Host] {t : Ty} {rx : XRegOrXzr} {addr : AddrExpr} {a : BitVec 64}
    {v : Val t} {s : MachineData} {dir : Instr}
    (hdir : armStoreDirI t rx addr = some dir) (hnoSp : ∃ r, addr.base = .low (.reg r) .W64)
    (heval : ∀ [Kraken.Labels] p, addr.eval s p = (a, s))
    (hval : GprHolds (s.regs.getRegOrZr (.low rx .W64)) t v)
    (hok : storeOk s.dmem t a) :
    _root_.Program.wp [.instr dir] (fun s' =>
      s'.regs = s.regs ∧ s'.status = s.status ∧ s'.dmem = storeMem s.dmem t a v)
      (fun _ _ => False) s := by
  obtain ⟨r, hr⟩ := hnoSp
  rcases hok with ⟨i, hi⟩
  have h32 : s.regs.getRegOrZr (.low rx .W32) = (s.regs.getRegOrZr (.low rx .W64)).setWidth 32 :=
    getRegOrZr_low32_eq s.regs rx
  cases t with
  | bool =>
    dsimp only [armStoreDirI] at hdir; dsimp only [Ty.bytes, Ty.size] at hi
    cases huns : armUnscaledAddr? 1 addr <;> (
      rw [huns] at hdir; dsimp only at hdir; injection hdir with hdir; subst hdir
      obtain ⟨bs, hbs, _⟩ := Option.map_eq_some_iff.mp (by unfold Mem.loadInt at hi; exact hi)
      refine armDirFallsTo_wp (by
        intro _ p next jmp P hk
        dsimp only [Directive.interp, Instr.interp, Operation.interp]
        try rw [unscaled_interpStore_eq huns hr (heval p)]
        dsimp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, MachineData.store,
          MachineData.storeBytes, Kraken.Effects.storeBytes, BitVec.toBytes,
          MemWidth.bytes, Kraken.Effects.All]
        rw [hr, heval p]; dsimp only
        rw [Int.toBytes_length, Kraken.Effects.All_require_write_access, hbs]
        refine hk _ ⟨rfl, rfl, ?_⟩
        simp only [storeMem, Mem.storeInt, Ty.bytes, Ty.size, toBits, GprHolds] at hval ⊢
        rw [h32, take_setWidth_32_low (by decide : 8 ≤ 32), hval]
        congr 2; cases v <;> rfl))
  | bits n =>
    have hns : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by
      by_cases h8 : n = 8; · exact Or.inl h8
      by_cases h16 : n = 16; · exact Or.inr (Or.inl h16)
      by_cases h32 : n = 32; · exact Or.inr (Or.inr (Or.inl h32))
      by_cases h64 : n = 64; · exact Or.inr (Or.inr (Or.inr h64))
      exfalso; revert hdir; simp [armStoreDirI, h8, h16, h32, h64]
    let scale := n / 8
    rcases hns with rfl | rfl | rfl | rfl <;> (
      dsimp only [armStoreDirI] at hdir; dsimp only [Ty.bytes, Ty.size] at hi
      cases huns : armUnscaledAddr? scale addr <;> (
        dsimp only [scale] at huns; rw [huns] at hdir; dsimp only at hdir
        injection hdir with hdir; subst hdir
        obtain ⟨bs, hbs, _⟩ := Option.map_eq_some_iff.mp (by unfold Mem.loadInt at hi; exact hi)
        refine armDirFallsTo_wp (by
          intro _ p next jmp P hk
          dsimp only [Directive.interp, Instr.interp, Operation.interp]
          try rw [unscaled_interpStore_eq huns hr (heval p)]
          dsimp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, MachineData.store,
            MachineData.storeBytes, Kraken.Effects.storeBytes, BitVec.toBytes,
            MemWidth.bytes, Kraken.Effects.All]
          rw [hr, heval p]; dsimp only
          rw [Int.toBytes_length, Kraken.Effects.All_require_write_access, hbs]
          refine hk _ ⟨rfl, rfl, ?_⟩
          simp only [storeMem, Mem.storeInt, Ty.bytes, Ty.size, toBits, GprHolds] at hval ⊢
          try rw [h32]
          try rw [take_setWidth_32_low (by decide : _ ≤ 32)]
          try (rw [BitVec.setWidth_eq] at hval)
          rw [hval.2]; rfl)))
  | float _ | pair _ _ => cases hdir

private theorem armTy_of_armMemScale {t : Ty} {scale : Nat} (hsc : armMemScale t = some scale) :
    t = .bool ∨ t = .bits 8 ∨ t = .bits 16 ∨ t = .bits 32 ∨ t = .bits 64 := by
  revert hsc; dsimp only [armMemScale]
  split <;> first | (intro _; simp; done) | (intro h; cases h)

private theorem armStoreValInScr_noX16 {scrA scrB : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {vs : List Instr} {rx : XRegOrXzr}
    (ht : t = .bool ∨ t = .bits 8 ∨ t = .bits 16 ∨ t = .bits 32 ∨ t = .bits 64)
    (hv : armStoreValInScr scrA t pa = some (vs, rx, scrB))
    (ha : ∀ p ∈ scrA, p.1 ≠ .reg .X16) : ∀ p ∈ scrB, p.1 ≠ .reg .X16 := by
  intro p hp
  cases pa with
  | vec vr => exact vr.elim
  | flag c =>
    dsimp only [armStoreValInScr] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨_, _, rfl⟩; exact ha p (List.mem_filter.mp hp).1
  | gpr r => cases r with
    | reg _ =>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [armStoreValInScr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
         rcases hv with ⟨_, _, rfl⟩; exact ha p hp)
    | SP =>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [armStoreValInScr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
         rcases hv with ⟨_, _, rfl⟩; exact ha p (List.mem_filter.mp hp).1)
  | imm c =>
    have checkMov : ∀ (v64 : BitVec 64), scrB = (armMovImmScr scrA .X17 v64).2 →
        p.1 ≠ .reg .X16 := by
      intro v64 hscrB; subst hscrB
      dsimp only [armMovImmScr] at hp
      by_cases hhas : armHasScr scrA .X17 v64 = true
      · rw [ite_eq_left hhas] at hp; exact ha p hp
      · rw [ite_eq_right hhas] at hp
        dsimp only [armSetScr] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro e; cases e
        · exact ha p (List.mem_filter.mp hp').1
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · cases c
      · dsimp only [armStoreValInScr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨_, _, rfl⟩; exact ha p hp
      · dsimp only [armStoreValInScr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨_, _, hscrB⟩; exact checkMov 1#64 hscrB.symm
    all_goals
      dsimp only [armStoreValInScr] at hv
      by_cases hc0 : (c == BitVec.ofNat _ 0) = true
      · rw [ite_eq_left hc0] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨_, _, rfl⟩; exact ha p hp
      · rw [ite_eq_right hc0] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨_, _, hscrB⟩; exact checkMov (c.setWidth 64) hscrB.symm

private theorem armStoreDirTail_wp [Host] {t : Ty} {rx : XRegOrXzr} {addr : AddrExpr}
    {effAddr w64 : BitVec 64} {v : Val t} {dir : Instr}
    {scr2 : List (Reg × BitVec 64)} {sa2 : Option (ScrAddr Reg)} {s s₁ s₂ : MachineData}
    (hdir : armStoreDirI t rx addr = some dir) (hnoSp : ∃ r, addr.base = .low (.reg r) .W64)
    (heval₂ : ∀ [Kraken.Labels] p, addr.eval s₂ p = (effAddr, s₂))
    (hrx16 : rx ≠ .reg .X16) (hrx₁ : s₁.regs.getRegOrZr (.low rx .W64) = w64)
    (hw64 : GprHolds w64 t v)
    (hx₁ : ∀ x, x ≠ .X17 → s₁.regs.getXReg x = s.regs.getXReg x) (hsp₁ : s₁.regs.SP = s.regs.SP)
    (hdmem₁ : s₁.dmem = s.dmem) (hst₁ : s₁.status = s.status)
    (hx₂ : ∀ x, x ≠ .X16 → s₂.regs.getXReg x = s₁.regs.getXReg x)
    (hsp₂ : s₂.regs.SP = s₁.regs.SP) (hdmem₂ : s₂.dmem = s₁.dmem) (hst₂ : s₂.status = s₁.status)
    (hscr₂ : ScrOk armMach armScratch scr2 s₂)
    (hsa₂ : ScrAddrOk armMach armScratch (some (.reg .X16)) sa2 s₂)
    (hok : storeOk (armMach.mem s) t effAddr) :
    _root_.Program.wp [.instr dir] (fun s' =>
      (armMach.mem s' = storeMem (armMach.mem s) t effAddr v ∧
        ScrOk armMach armScratch scr2 s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa2 s') ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s₂ := by
  have hval₂ : GprHolds (s₂.regs.getRegOrZr (.low rx .W64)) t v := by
    cases rx with
    | XZR => rw [getRegOrZr_low64_xzr]; rw [getRegOrZr_low64_xzr] at hrx₁; rw [hrx₁]; exact hw64
    | reg rx' =>
      have hne16 : rx' ≠ .X16 := fun h => hrx16 (congrArg XRegOrXzr.reg h)
      rw [getRegOrZr_low64_reg, hx₂ rx' hne16]; rw [getRegOrZr_low64_reg] at hrx₁
      rw [hrx₁]; exact hw64
  have hok₂ : storeOk s₂.dmem t effAddr := by rw [hdmem₂, hdmem₁]; exact hok
  refine armWp_mono (armStoreDir_wp hdir hnoSp heval₂ hval₂ hok₂) ?_
  rintro s₃ ⟨hregs₃, hst₃, hdmem₃⟩
  refine ⟨⟨by simpa [armMach, hdmem₂, hdmem₁] using hdmem₃,
      scrOk_of_keeps hscr₂ fun r _ => by
        cases r with | SP => simp [get_sp, hregs₃] | reg x => simp [get_reg, hregs₃],
      scrAddrOk_of_keeps hsa₂ (by simp [get_reg, hregs₃]) fun r _ => by
        cases r with | SP => simp [get_sp, hregs₃] | reg x => simp [get_reg, hregs₃]⟩,
    armFrame_status_eq ?_ (by rw [hst₃, hst₂, hst₁])⟩
  intro r hr
  cases r with
  | SP => simp [get_sp, hregs₃, hsp₂, hsp₁]
  | reg x =>
    have hx16' : x ≠ .X16 := fun e => hr (by simp [e, armScratch])
    have hx17' : x ≠ .X17 := fun e => hr (by simp [e, armScratch])
    simp [get_reg, hregs₃, hx₂ x hx16', hx₁ x hx17']

private theorem armSetupIdxDispAddrScr_scr_eq {scrA scrB : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {zextIdx : Bool} {scale : Nat} {rb ri : XReg}
    {sc : AddrScale} {disp : Int64} {setup : List Instr} {addr : AddrExpr}
    {scr1 : List (Reg × BitVec 64)} {sa1 : Option (ScrAddr Reg)}
    (hva : armAddrIdxValid scale sc disp = true)
    (h : armSetupIdxDispAddrScr scrA sa zextIdx scale rb ri sc disp = (setup, addr, scr1, sa1)) :
    armSetupIdxDispAddrScr scrB sa zextIdx scale rb ri sc disp =
      (setup, addr, if setup.isEmpty then scrB else armKillScr [.reg .X16] scrB, sa1) ∧
    scr1 = if setup.isEmpty then scrA else armKillScr [.reg .X16] scrA := by
  dsimp only [armSetupIdxDispAddrScr] at h ⊢
  by_cases hdisp0 : disp == 0
  · by_cases hsaEq : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = true
    · have hcond : (disp == 0 && sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = true := by
        simp [hdisp0, hsaEq]
      simp only [hcond, ↓reduceIte] at h ⊢
      cases h; simp
    · have hsaF : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = false :=
        Bool.eq_false_iff.mpr hsaEq
      simp only [hdisp0, hsaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hamt : armMemExtendAmount scale sc with
      | none =>
        dsimp only [armAddrIdxValid] at hva
        rw [beq_iff_eq] at hdisp0; subst hdisp0; simp [hamt] at hva
      | some amt => simp only [hamt] at h ⊢; cases h; simp
  · have hdisp0F : (disp == 0) = false := Bool.eq_false_iff.mpr hdisp0
    dsimp only [armAddrIdxValid] at hva
    simp [hdisp0F] at hva

public theorem armStoreAddrScr_spec {fn h k scr sa t pa a c clob scrOut saOut v s post}
    (hf : armGpr.storeAddrScr? = some fn)
    (hc_in : fn scr sa t pa a = some (c, clob, scrOut, saOut))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hp : armMach.PArgHolds s t pa v) (hok : storeOk (armMach.mem s) t (a.eval (get s))) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' = storeMem (armMach.mem s) t (a.eval (get s)) v ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? saOut s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armStoreAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armStoreAddrScrIns] at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨scale, hsc, hc'⟩
  have hvaValid : armAddrValid scale a = true := by
    cases h' : armAddrValid scale a with
    | false => simp [h'] at hc'
    | true => rfl
  rw [show (!armAddrValid scale a) = false by simp [hvaValid]] at hc'
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at hc'
  rcases hc' with ⟨⟨valSetup, rx, scr1⟩, hva, dir, hdir, rfl, rfl, rfl, rfl⟩
  have ht := armTy_of_armMemScale hsc
  have hpaRegs : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hregs r (List.mem_append_left _ hr)
  have haRegs : ∀ r ∈ a.regs, r ∉ armScratch := fun r hr => hregs r (List.mem_append_right _ hr)
  rw [List.append_assoc]
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine armFallsTo_of_wp (armWp_append (armStoreValInScr_wp hva hp hpaRegs ht hscr) ?_)
  rintro s₁ ⟨hrx16, ⟨w64, hrx₁, hw64⟩, hdmem₁, hst₁, hx₁, hsp₁, hscr₁⟩
  have hsa₁ : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s₁ :=
    scrAddrOk_of_keeps hsa (by simp [get_reg, hx₁ .X16 (by decide)]) fun r hr => by
      cases r with
      | SP => simp [get_sp, hsp₁]
      | reg x => simp [get_reg, hx₁ x (xreg_ne_scratch_of_not_mem hr).2]
  have hsetup := armSetupAddrScr2_wp scr1 sa scale a s₁ haRegs hvaValid hscr₁ hsa₁
  generalize armSetupAddrScr2 scr1 sa scale a = saRes at hdir hsetup
  rcases saRes with ⟨addrSetup, addr, scr2, sa2⟩
  rcases hsetup with ⟨hnoSp, hwpAddr⟩
  have heqAddr : a.eval (get s₁) = a.eval (get s) := by
    cases a with
    | imm _ => rfl
    | baseDisp b disp =>
      have hrb := haRegs b (by simp [AddrArg.regs])
      cases b with
      | SP => simp [AddrArg.eval, get_sp, hsp₁]
      | reg rb => simp [AddrArg.eval, get_reg, hx₁ rb (xreg_ne_scratch_of_not_mem hrb).2]
    | baseIdxDisp b i sc disp =>
      cases b with
      | SP => simp [armAddrValid] at hvaValid
      | reg rb => cases i with
        | SP => simp [armAddrValid] at hvaValid
        | reg ri =>
          have hrb17 := (xreg_ne_scratch_of_not_mem (haRegs (.reg rb) (by simp [AddrArg.regs]))).2
          have hri17 := (xreg_ne_scratch_of_not_mem (haRegs (.reg ri) (by simp [AddrArg.regs]))).2
          simp only [AddrArg.eval, get_reg, hx₁ rb hrb17, hx₁ ri hri17]
  refine armWp_append hwpAddr ?_
  rintro s₂ ⟨heval₂, hx₂, hsp₂, hdmem₂, hst₂, _, hscr₂, hsa₂⟩
  rw [heqAddr] at heval₂
  exact armStoreDirTail_wp hdir hnoSp heval₂ hrx16 hrx₁ hw64 hx₁ hsp₁ hdmem₁ hst₁
    hx₂ hsp₂ hdmem₂ hst₂ hscr₂ hsa₂ hok

public theorem armStoreZextIdxAddrScr_spec
    {fn h k scr sa t pa base idx sc disp c clob scrOut saOut v vb vi s post}
    (hf : armGpr.storeZextIdxAddrScr? = some fn)
    (hc_in : fn scr sa t pa base idx sc disp = some (c, clob, scrOut, saOut))
    (hpaRegs : ∀ r ∈ pa.gprs, r ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hp : armMach.PArgHolds s t pa v)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hok : storeOk (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec)) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' =
          storeMem (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? saOut s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armStoreZextIdxAddrScr] at hc_in
  rw [Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', s'', sa''⟩, hc, hceq⟩; cases hceq
  dsimp only [armStoreZextIdxAddrScrIns] at hc
  cases hsc : armMemScale t with
  | none => simp [hsc] at hc
  | some scale =>
    simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc
    rcases hc with ⟨⟨addrSetup, addr, scr1, sa1⟩, hsa2, hc2⟩
    rcases base with rb | _ <;> rcases idx with ri | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
    rcases hsa2 with ⟨hva', hsa2⟩
    · rcases hc2 with ⟨⟨valSetup, rx, scr2⟩, hva, hc3⟩
      dsimp only at hc3; simp only [Option.some.injEq, Prod.mk.injEq] at hc3
      rcases hc3 with ⟨dir, hdir, rfl, rfl, rfl, rfl⟩
      have ht := armTy_of_armMemScale hsc
      obtain ⟨_, hscr1_rel⟩ := armSetupIdxDispAddrScr_scr_eq (scrB := scr) hva' hsa2
      have hscr1 : ScrOk armMach armScratch scr1 s := by
        rw [hscr1_rel]; by_cases hem : addrSetup.isEmpty
        · simp [hem, hscr]
        · simp [hem, scrOk_killScr _ hscr]
      have hscr1_noX16 : ¬addrSetup.isEmpty → ∀ p ∈ scr1, p.1 ≠ .reg .X16 := by
        intro hne p hp; rw [hscr1_rel] at hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, armKillScr, List.mem_filter] at hp
        intro h; have h16 : (p.1 == .reg .X16) = true := by rw [h]; exact reg_beq_self (.reg .X16)
        simp [h16] at hp
      rw [List.append_assoc]; simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine armFallsTo_of_wp (armWp_append (armStoreValInScr_wp hva hp hpaRegs ht hscr1) ?_)
      rintro s₁ ⟨hrx16, ⟨w64, hrx₁, hw64⟩, hdmem₁, hst₁, hx₁, hsp₁, hscr₂⟩
      have hsa₁ : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s₁ :=
        scrAddrOk_of_keeps hsa (by simp [get_reg, hx₁ .X16 (by decide)]) fun r hr => by
          cases r with
          | SP => simp [get_sp, hsp₁]
          | reg x => simp [get_reg, hx₁ x (xreg_ne_scratch_of_not_mem hr).2]
      have hrb17 : rb ≠ .X17 := (xreg_ne_scratch_of_not_mem hbase).2
      have hri17 : ri ≠ .X17 := (xreg_ne_scratch_of_not_mem hidx).2
      have hri16 : ri ≠ .X16 := (xreg_ne_scratch_of_not_mem hidx).1
      have hrb' : (s₁.regs.getXReg rb).toBitVec = vb := by
        rw [hx₁ rb hrb17]; dsimp only [GprHolds, armMach] at hvb; simpa [get_reg] using hvb.2
      have hri' : (s₁.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
        rw [hx₁ ri hri17]; dsimp only [GprHolds, armMach] at hvi; simpa [get_reg] using hvi.2
      have hsetup := armSetupIdxDispAddrScr_wp scr2 sa true scale rb ri sc disp s₁
        hri16 hva' hscr₂ hsa₁
      obtain ⟨hEqScr2, _⟩ := armSetupIdxDispAddrScr_scr_eq (scrB := scr2) hva' hsa2
      rw [hEqScr2] at hsetup; dsimp only at hsetup; rw [hrb', hri'] at hsetup
      rcases hsetup with ⟨hnoSp, hwpAddr⟩
      refine armWp_append hwpAddr ?_
      rintro s₂ ⟨heval₂, hx₂, hsp₂, hdmem₂, hst₂, _, hscrOut₂, hsa₂fn⟩
      have hsa₂ := hsa₂fn hbase hidx
      have hscr₂' : ScrOk armMach armScratch scr2 s₂ := by
        by_cases hem : addrSetup.isEmpty
        · simpa [hem] using hscrOut₂
        · have hno16 := armStoreValInScr_noX16 ht hva (hscr1_noX16 hem)
          have hkillEq : armKillScr [.reg .X16] scr2 = scr2 := by
            refine List.filter_eq_self.mpr fun p hp => ?_
            have hbf : (p.1 == .reg .X16) = false := Bool.eq_false_iff.mpr fun hb =>
              hno16 p hp (reg_beq_eq hb)
            simp [hbf]
          simpa [hem, hkillEq] using hscrOut₂
      exact armStoreDirTail_wp hdir hnoSp heval₂ hrx16 hrx₁ hw64 hx₁ hsp₁ hdmem₁ hst₁
        hx₂ hsp₂ hdmem₂ hst₂ hscr₂' hsa₂ hok

public theorem armStoreScr_spec {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {t : Ty} {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armStoreScr scr t pa a = some (c, clob, scrOut))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hp : armMach.PArgHolds s t pa v) (hok : storeOk (armMach.mem s) t (a.eval (get s))) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' = storeMem (armMach.mem s) t (a.eval (get s)) v ∧
        ScrOk armMach armScratch scrOut s') post := by
  dsimp only [armStoreScr, armStoreScrIns] at hc_in
  obtain ⟨saOut, hc'⟩ := emitClean_map_fst3 hc_in
  have hc'' : armStoreAddrScr scr none t pa a = some (c, clob, scrOut, saOut) := hc'
  exact (armStoreAddrScr_spec (fn := armStoreAddrScr) rfl hc'' hregs hscr trivial hp hok).conseq
    fun _ ⟨h1, h2, _⟩ _ => ⟨h1, h2⟩

public theorem armStoreZextIdxScr_spec {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {t : Ty} {pa : PArg Reg Empty ArmCond t} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {v : Val t} {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armStoreZextIdxScr scr t pa base idx sc disp = some (c, clob, scrOut))
    (hpaRegs : ∀ r ∈ pa.gprs, r ∉ armScratch)
    (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hp : armMach.PArgHolds s t pa v)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hok : storeOk (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec)) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' =
          storeMem (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v ∧
        ScrOk armMach armScratch scrOut s') post := by
  dsimp only [armStoreZextIdxScr, armStoreZextIdxScrIns] at hc_in
  obtain ⟨saOut, hc'⟩ := emitClean_map_fst3 hc_in
  have hc'' : armStoreZextIdxAddrScr scr none t pa base idx sc disp =
      some (c, clob, scrOut, saOut) := hc'
  exact (armStoreZextIdxAddrScr_spec (fn := armStoreZextIdxAddrScr) rfl hc'' hpaRegs hbase hidx
    hscr trivial hp hvb hvi hok).conseq fun _ ⟨h1, h2, _⟩ _ => ⟨h1, h2⟩

public theorem armStoreZextIdx_spec {h : Host} {k : Nat} {t : Ty} {pa : PArg Reg Empty ArmCond t}
    {base idx : Reg} {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask}
    {v : Val t} {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armStoreZextIdx t pa base idx sc disp = some (c, clob))
    (hpaRegs : ∀ r ∈ pa.gprs, r ∉ armScratch)
    (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hp : armMach.PArgHolds s t pa v)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hok : storeOk (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec)) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' =
        storeMem (armMach.mem s) t (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) v)
      post := by
  dsimp only [armStoreZextIdx, armStoreZextIdxIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armStoreZextIdxAddrScr [] none t pa base idx sc disp =
      some (c, clob, scrOut, saOut) := hc'
  exact (armStoreZextIdxAddrScr_spec (fn := armStoreZextIdxAddrScr) rfl hc'' hpaRegs hbase hidx
    (scrOk_nil s) trivial hp hvb hvi hok).conseq fun _ ⟨h1, _⟩ _ => h1

public theorem armStore_spec {h : Host} {k : Nat} {t : Ty} {pa : PArg Reg Empty ArmCond t}
    {a : AddrArg Reg} {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armStore t pa a = some (c, clob))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ armScratch)
    (hp : armMach.PArgHolds s t pa v) (hok : storeOk (armMach.mem s) t (a.eval (get s))) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' => armMach.mem s' = storeMem (armMach.mem s) t (a.eval (get s)) v) post := by
  dsimp only [armStore, armStoreIns] at hc_in
  obtain ⟨scrOut, saOut, hc'⟩ := emitClean_map_fst2 hc_in
  have hc'' : armStoreAddrScr [] none t pa a = some (c, clob, scrOut, saOut) := hc'
  exact (armStoreAddrScr_spec (fn := armStoreAddrScr) rfl hc'' hregs (scrOk_nil s) trivial hp
    hok).conseq fun _ ⟨h1, _⟩ _ => h1

/-! ## 5. Non-`op` `NoLab` theorems -/

public theorem armClearFlags_noLab (l : Sym) : Kraken.Directive.label l ∉ armGpr.clearFlags := by
  nolab_auto

public theorem armMov_noLab (rd rs : Reg) (l : Sym) :
    Kraken.Directive.label l ∉ armGpr.mov rd rs := by
  nolab_auto

public theorem armMovi_noLab (rd : Reg) (c : BitVec 64) (l : Sym) :
    Kraken.Directive.label l ∉ armGpr.movi rd c := by nolab_auto

public theorem armSetcc_noLab (rd : Reg) (c : ArmCond) (l : Sym) :
    Kraken.Directive.label l ∉ armGpr.setcc rd c := by nolab_auto

public theorem armJmp_noLab (tgt l : Sym) : Kraken.Directive.label l ∉ armGpr.jmp tgt := by
  nolab_auto

public theorem armJcc_noLab (c : ArmCond) (tgt l : Sym) :
    Kraken.Directive.label l ∉ armGpr.jcc c tgt := by
  nolab_auto

public theorem armJnzGpr_noLab (r : Reg) (tgt l : Sym) :
    Kraken.Directive.label l ∉ (armGpr.jnzGpr r tgt).1 := by nolab_auto

public theorem armLoad_noLab {t : Ty} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.load t rd a = some (c, clob)) (l : Sym) : Kraken.Directive.label l ∉ c := by
  nolab_auto

public theorem armLoadZextIdx_noLab {t : Ty} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {c : List Directive} {clob : FlagMask}
    (hc : armLoadZextIdx t rd base idx sc disp = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

public theorem armLoadSext_noLab {m n : Nat} {rd : Reg} {a : AddrArg Reg} {c : List Directive}
    {clob : FlagMask} (hc : armGpr.loadSext m n rd a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

public theorem armLoadSextZextIdx_noLab {m n : Nat} {rd base idx : Reg} {sc : AddrScale}
    {disp : Int64} {c : List Directive} {clob : FlagMask}
    (hc : armLoadSextZextIdx m n rd base idx sc disp = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

public theorem armStore_noLab {t : Ty} {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} (hc : armGpr.store t pa a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

public theorem armStoreZextIdx_noLab {t : Ty} {pa : PArg Reg Empty ArmCond t} {base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask}
    (hc : armStoreZextIdx t pa base idx sc disp = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

end LeanQbe.T.Arm64

