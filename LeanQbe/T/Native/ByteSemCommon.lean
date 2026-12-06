module

public import LeanQbe.T.Native.Machine

/-!
# Arch-Free Byte-Fetching Semantics & Trace Bridge (`LeanQbe.T.Native.ByteSemCommon`)

Architecture-independent operational trace closures, `byteSem` weakest-precondition laws,
zero-size directive skipping, and pinned-host vs. byte-fetching equivalence shared by
`LeanQbe.T.Amd64.Native.ByteSem` and `LeanQbe.T.Arm64.Native.ByteSem` (`0` ISA imports,
`0` `@[extern]`/`unsafe`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Kraken LeanQbe.T

/-! ## 1. Pure Address, List, & Inert-Directive Helpers -/

public theorem int64_add_ofNat_zero (x : Int64) : x + Int64.ofNat 0 = x := by
  apply Int64.toBitVec_inj.mp
  simp

public theorem mem_takeWhile_pred {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.takeWhile p) : p x = true ∧ x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · simp at hx
    · simp only [↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hp, List.mem_cons_self⟩
      · obtain ⟨hpx, hmem⟩ := ih hx
        exact ⟨hpx, List.mem_cons_of_mem _ hmem⟩

public theorem mem_dropWhile_mem {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.dropWhile p) : x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · exact hx
    · exact List.mem_cons_of_mem _ (ih hx)

public theorem eventually_host_pc_eq_of_step_done {S Addr : Type} {Eff : Type _}
    {step1 : S → (S → Prop) → Prop} {stepDone : S → Eff} {doneEff : S → Eff}
    {effAll : Eff → (S → Prop) → Prop} {pc : S → Addr} {ra : Addr}
    (hstep1 : ∀ st Q, step1 st Q = effAll (stepDone st) Q)
    (hallDone : ∀ st Q, effAll (doneEff st) Q → Q st)
    {P : S → Prop} (hP : ∀ st, P st → pc st = ra) :
    ∀ {st : S}, Eventually step1 P st → stepDone st = doneEff st → pc st = ra
  | _, .done _ hp, _ => hP _ hp
  | st, .step _ Q hs hcont, hdone => by
    have hq : Q st := by
      rw [hstep1, hdone] at hs
      exact hallDone st Q hs
    exact eventually_host_pc_eq_of_step_done hstep1 hallDone hP (hcont st hq) hdone

public theorem directivesInterp_append_inert_of_size_zero
    {Instr Const Data : Type} {Eff : Type _}
    (layout : Kraken.Layout Instr Const)
    (prog : Kraken.Program Instr Const)
    (exe : Kraken.Executable Instr Const)
    (hExeGet : ∀ k, (Kraken.Executable.program exe)[k]? =
      Option.map (fun d => Kraken.Sized.mk d (layout.size d k)) prog[k]?)
    (interp : List (Kraken.Sized (Kraken.Directive Instr Const)) →
      Data → Int64 → (Int64 → Data → Eff) → Eff)
    (hStepInert : ∀ (k : Nat) (d : Kraken.Directive Instr Const)
      (ds : List (Kraken.Sized (Kraken.Directive Instr Const)))
      (data : Data) (pc : Int64) (ret : Int64 → Data → Eff),
      layout.size d k = 0 →
      interp (Kraken.Sized.mk d (layout.size d k) :: ds) data pc ret =
        interp ds data (pc + Int64.ofNat (layout.size d k)) ret) :
    ∀ (l₁ l₂ : List (Kraken.Sized (Kraken.Directive Instr Const)))
      (data : Data) (pc : Int64) (ret : Int64 → Data → Eff),
      (∀ c ∈ l₁, c ∈ Kraken.Executable.program exe ∧ c.size = 0) →
      interp (l₁ ++ l₂) data pc ret = interp l₂ data pc ret
  | [], _, _, _, _, _ => rfl
  | c :: ds, l₂, data, pc, ret, hall => by
    have ⟨hcMem, hcSz⟩ := hall c List.mem_cons_self
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hcMem
    have hk' := hExeGet k
    rw [List.getElem?_eq_getElem hk, hkc] at hk'
    cases hpk : prog[k]? with
    | none => rw [hpk] at hk'; cases hk'
    | some d =>
      rw [hpk] at hk'
      simp only [Option.map_some, Option.some.injEq] at hk'
      have hcd : c = Kraken.Sized.mk d (layout.size d k) := by rw [hk']
      have hlsz : layout.size d k = 0 := by rw [hk'] at hcSz; exact hcSz
      dsimp only [List.cons_append]
      rw [hcd, hStepInert k d (ds ++ l₂) data pc ret hlsz, hlsz, int64_add_ofNat_zero]
      exact directivesInterp_append_inert_of_size_zero layout prog exe hExeGet interp hStepInert
        ds l₂ data pc ret (fun x hx => hall x (List.mem_cons_of_mem _ hx))

public theorem directivesInterp_inert_of_size_zero
    {Instr Const Data : Type} {Eff : Type _}
    (layout : Kraken.Layout Instr Const)
    (prog : Kraken.Program Instr Const)
    (exe : Kraken.Executable Instr Const)
    (hExeGet : ∀ k, (Kraken.Executable.program exe)[k]? =
      Option.map (fun d => Kraken.Sized.mk d (layout.size d k)) prog[k]?)
    (interp : List (Kraken.Sized (Kraken.Directive Instr Const)) →
      Data → Int64 → (Int64 → Data → Eff) → Eff)
    (hNil : ∀ data pc ret, interp [] data pc ret = ret pc data)
    (hStepInert : ∀ (k : Nat) (d : Kraken.Directive Instr Const)
      (ds : List (Kraken.Sized (Kraken.Directive Instr Const)))
      (data : Data) (pc : Int64) (ret : Int64 → Data → Eff),
      layout.size d k = 0 →
      interp (Kraken.Sized.mk d (layout.size d k) :: ds) data pc ret =
        interp ds data (pc + Int64.ofNat (layout.size d k)) ret)
    (ds : List (Kraken.Sized (Kraken.Directive Instr Const)))
    (data : Data) (pc : Int64) (ret : Int64 → Data → Eff)
    (hall : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0) :
    interp ds data pc ret = ret pc data := by
  have h1 := directivesInterp_append_inert_of_size_zero layout prog exe hExeGet interp hStepInert
    ds [] data pc ret hall
  simpa only [List.append_nil, hNil] using h1

/-! ## 2. Generic `byteSem` Combinators -/

/-- Omnisemantic weakest-precondition monotony proof for `byteSem`. -/
public theorem byteSem_wp_mono_core {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {P Q : NativePost} (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs)
    (hwp : img.text.size < 2 ^ 63 ∧
      ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
        HostConfEx M img entry abi domOk maxNativeStack ∧
        (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
          ∀ off, img.entry? entry = some off → off < img.text.size →
            ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
              ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
              Eventually (step1 img baseAddr)
                (ReturnPost M s ra bound R scrBufs abi.outs (P ins))
                (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))) :
    img.text.size < 2 ^ 63 ∧
      ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
        HostConfEx M img entry abi domOk maxNativeStack ∧
        (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
          ∀ off, img.entry? entry = some off → off < img.text.size →
            ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
              ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
              Eventually (step1 img baseAddr)
                (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
                (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off)))) := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  refine ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
      ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
    (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)

/-- Operational soundness proof for `byteSem` over any `NativeMachine` and step relation. -/
public theorem byteSem_wp_sound_core {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs} {obs : NativeObs}
    (hsound : ∀ {img baseAddr s st' P},
      step1 img baseAddr s P → stepRel img baseAddr s st' → P st')
    (hstutter : ∀ {img baseAddr ra}, RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRel img baseAddr st st' ↔ st' = st))
    (hwp : img.text.size < 2 ^ 63 ∧
      ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
        HostConfEx M img entry abi domOk maxNativeStack ∧
        (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
          ∀ off, img.entry? entry = some off → off < img.text.size →
            ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
              ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
              Eventually (step1 img baseAddr)
                (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
                (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off)))))
    (hdom : domOk ins = true)
    (hmay : ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        Steps (fun (_ : Unit) => stepRel img baseAddr) ()
          (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
        M.abi.T.mach.pc st' = M.toAddr ra ∧
        M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
        ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs) :
    Q ins obs := by
  rcases hwp with ⟨_, bound, hle, hM, _, hcall⟩
  rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, _, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev : Eventually (step1 img baseAddr)
      (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
          Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
    eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
      (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
  obtain ⟨outs', houts', hq⟩ := eventually_sound_at_ra (e := ())
    (step1 := fun _ => step1 img baseAddr)
    (stepRel := fun _ => stepRel img baseAddr)
    (pc := M.abi.T.mach.pc) hsound (hstutter hconfMax.ra_outside) hev hsteps hpc
  have houtsEq : outs' = obs.outs := houts'.unique houtsObs
  rcases obs with ⟨rc, outs⟩
  dsimp only at hrc houtsEq
  rw [hrc, houtsEq] at hq
  exact hq

/-- Operational totality proof for `byteSem` over any `NativeMachine` and step relation. -/
public theorem byteSem_wp_total_core {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs}
    (hexists : ∀ {img baseAddr s P},
      step1 img baseAddr s P → ∃ st', stepRel img baseAddr s st' ∧ P st')
    (hwp : img.text.size < 2 ^ 63 ∧
      ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
        HostConfEx M img entry abi domOk maxNativeStack ∧
        (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
          ∀ off, img.entry? entry = some off → off < img.text.size →
            ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
              ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
              Eventually (step1 img baseAddr)
                (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
                (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off)))))
    (hdom : domOk ins = true) :
    ∃ obs : NativeObs,
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        Steps (fun (_ : Unit) => stepRel img baseAddr) ()
          (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
        M.abi.T.mach.pc st' = M.toAddr ra ∧
        M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
        ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
    hconfEx ins hdom
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (e := ())
    (step1 := fun _ => step1 img baseAddr) (stepRel := fun _ => stepRel img baseAddr)
    hexists (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
  obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
  exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
    baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-! ## 3. Generic Host-vs-Byte Trace Equivalence & `Spec`/`Returns` Bridge -/

/-- Bundles an architecture's pinned-host vs. byte-fetching execution interface over a shared
`NativeMachine`, factoring all step-equivalence inductions and `Spec`/`Returns` bridges once. -/
public structure ByteSemBridge (Instr Const : Type) (Eff : Type _) where
  mach : NativeMachine
  CodeLoaded : CodeImage → Int64 → mach.abi.T.mach.Host → Prop
  hLoaded : LoadedOk mach CodeLoaded
  ProgClean : Kraken.Program Instr Const → Prop
  byteSem : NativeSem
  stepDone : mach.abi.T.mach.Host → mach.abi.T.mach.State → Eff
  stepBDone : CodeImage → Int64 → mach.abi.T.mach.State → Eff
  doneEff : mach.abi.T.mach.State → Eff
  effAll : Eff → (mach.abi.T.mach.State → Prop) → Prop
  effReach : mach.abi.T.mach.State → Eff → Prop
  layoutOf : mach.abi.T.mach.Host → Kraken.Layout Instr Const
  progOf : mach.abi.T.mach.Host → Kraken.Program Instr Const
  exeOf : mach.abi.T.mach.Host → Kraken.Executable Instr Const
  addrOf : mach.abi.T.mach.Host → Nat → Int64
  hStep1 : ∀ h st Q, mach.abi.T.mach.step h st Q = effAll (stepDone h st) Q
  hStepRel : ∀ h s st', mach.stepRel h s st' = effReach st' (stepDone h s)
  hallDone : ∀ st Q, effAll (doneEff st) Q → Q st
  hReachSound : ∀ eff P st', effReach st' eff → effAll eff P → P st'
  hExeProgLen : ∀ h, (Kraken.Executable.program (exeOf h)).length = (progOf h).length
  hExeGetElem : ∀ h k, (Kraken.Executable.program (exeOf h))[k]? =
    Option.map (fun d => Kraken.Sized.mk d ((layoutOf h).size d k)) (progOf h)[k]?
  hLoadTextSize : ∀ {img baseAddr h},
    CodeLoaded img baseAddr h → (Kraken.Executable.program (exeOf h)).length = (progOf h).length →
    Kraken.Executable.sizeBefore (exeOf h) (Kraken.Executable.program (exeOf h)).length =
      img.text.size
  hLoadFits : ∀ {img baseAddr h},
    CodeLoaded img baseAddr h → baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hAddrOfEq : ∀ {img baseAddr h},
    CodeLoaded img baseAddr h → ∀ k,
      addrOf h k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (exeOf h) k)
  hPcIff : ∀ st a, mach.abi.T.mach.pc st = mach.toAddr a ↔ (mach.addrEq ▸ mach.abi.T.mach.pc st) = a
  hWithAddrsEq : ∀ h k, (Kraken.Executable.withAddresses (exeOf h))[k]? =
    Option.map (fun c => Kraken.Addressable.mk c (addrOf h k))
      (Kraken.Executable.program (exeOf h))[k]?
  hByteStepRelStutter : ∀ {img baseAddr ra},
    RaOutsideImage baseAddr img.text.size ra →
    ∀ st st', mach.abi.T.mach.pc st = mach.toAddr ra →
      (effReach st' (stepBDone img baseAddr st) ↔ st' = st)
  hStepInertDone : ∀ h st ds,
    (∀ c ∈ ds, c ∈ Kraken.Executable.program (exeOf h) ∧ c.size = 0) →
    ds = Kraken.Executable.directivesAtAddress (exeOf h) (mach.addrEq ▸ mach.abi.T.mach.pc st) →
    stepDone h st = doneEff st
  hStepBDoneRa : ∀ {img baseAddr ra},
    RaOutsideImage baseAddr img.text.size ra →
    ∀ {st}, mach.abi.T.mach.pc st = mach.toAddr ra → stepBDone img baseAddr st = doneEff st
  hStepPos : ∀ {img baseAddr h st k c P},
    CodeLoaded img baseAddr h → img.text.size < 2 ^ 63 → ProgClean (progOf h) →
    mach.abi.T.mach.step h st P →
    (Kraken.Executable.program (exeOf h))[k]? = some c → 0 < c.size →
    mach.abi.T.mach.pc st = mach.toAddr (addrOf h k) →
    stepDone h st = stepBDone img baseAddr st
  hByteMayReturn : ∀ img entry abi ins obs,
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : mach.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop)
        (st' : mach.abi.T.mach.State),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        ConformingCall mach img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        Steps (fun (_ : Unit) s s' => effReach s' (stepBDone img baseAddr s)) ()
          (mach.abi.T.mach.mkState s (mach.toAddr (baseAddr + Int64.ofNat off))) st' ∧
        mach.abi.T.mach.pc st' = mach.toAddr ra ∧
        mach.abi.retGpr (mach.abi.T.mach.data st') = obs.rc ∧
        ArenaReadsOuts (mach.abi.T.mach.mem (mach.abi.T.mach.data st')) scrBufs abi.outs obs.outs
  hByteWp : ∀ img entry abi domOk Q,
    byteSem.wp img entry abi domOk Q ↔
      (img.text.size < 2 ^ 63 ∧
       ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
         HostConfEx mach img entry abi domOk maxNativeStack ∧
         (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
           ∀ off, img.entry? entry = some off → off < img.text.size →
             ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
               ConformingCall mach img baseAddr abi ins inBufs scrBufs s ra bound R →
               Eventually (fun s P => effAll (stepBDone img baseAddr s) P)
                 (ReturnPost mach s ra bound R scrBufs abi.outs (Q ins))
                 (mach.abi.T.mach.mkState s (mach.toAddr (baseAddr + Int64.ofNat off)))))
  hByteArch : byteSem.arch = mach.arch

namespace ByteSemBridge

/-- Key trace simulation invariant: whenever the pinned host terminates in `ra` outside `img`,
every reachable step along the trace executes identically on `img.text` under `stepB`. -/
public theorem stepB_eq_host_step_of_eventually {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {img : CodeImage} {baseAddr ra : Int64} {h : B.mach.abi.T.mach.Host}
    (hload : B.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : B.ProgClean (B.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : B.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → B.mach.abi.T.mach.pc st = B.mach.toAddr ra)
    {st : B.mach.abi.T.mach.State} (hev : Eventually (B.mach.abi.T.mach.step h) P st) :
    B.stepDone h st = B.stepBDone img baseAddr st := by
  classical
  let exe := B.exeOf h
  let pcI : Int64 := B.mach.addrEq ▸ B.mach.abi.T.mach.pc st
  let ds := Kraken.Executable.directivesAtAddress exe pcI
  by_cases hall0 : ∀ c ∈ ds, c.size = 0
  · have hmem : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0 :=
      fun c hc => ⟨Kraken.Executable.mem_of_mem_directivesAtAddress hc, hall0 c hc⟩
    have hdone : B.stepDone h st = B.doneEff st := B.hStepInertDone h st ds hmem rfl
    have hpcRa : B.mach.abi.T.mach.pc st = B.mach.toAddr ra :=
      eventually_host_pc_eq_of_step_done (B.hStep1 h) B.hallDone hP hev hdone
    rw [hdone, B.hStepBDoneRa hra hpcRa]
  · have hex : ∃ c ∈ ds, 0 < c.size := by
      by_cases hne : ∃ c ∈ ds, 0 < c.size
      · exact hne
      · exact False.elim (hall0 fun c hc => Nat.eq_zero_of_not_pos fun hpos => hne ⟨c, hc, hpos⟩)
    obtain ⟨c, hcDs, hcPos⟩ := hex
    obtain ⟨x, hxTake, hxc⟩ := List.mem_map.mp hcDs
    obtain ⟨hxPred, hxDrop⟩ := mem_takeWhile_pred _ hxTake
    have hxAddr : x.addr = pcI := by simp only [decide_eq_true_eq] at hxPred; exact hxPred
    have hxIn : x ∈ Kraken.Executable.withAddresses exe := mem_dropWhile_mem _ hxDrop
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
    have hget := B.hWithAddrsEq h k
    rw [List.getElem?_eq_getElem hk, hxk] at hget
    cases hpk : (Kraken.Executable.program exe)[k]? with
    | none => rw [hpk] at hget; cases hget
    | some c' =>
      rw [hpk] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have hcc' : c' = c := by
        have hxsized : x.toSized = c' := congrArg (·.toSized) hget
        exact hxsized.symm.trans hxc
      subst hcc'
      have hxaddr : x.addr = B.addrOf h k := congrArg (·.addr) hget
      have hpcVal : pcI = B.addrOf h k := hxAddr.symm.trans hxaddr
      have haddr : B.mach.abi.T.mach.pc st = B.mach.toAddr (B.addrOf h k) :=
        (B.hPcIff st (B.addrOf h k)).mpr hpcVal
      cases hev with
      | done _ hp =>
        have htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
            img.text.size :=
          B.hLoadTextSize hload (B.hExeProgLen h)
        have hsu : Kraken.Executable.sizeBefore exe (k + 1) =
            Kraken.Executable.sizeBefore exe k + c'.size :=
          Kraken.Executable.sizeBefore_succ exe hpk
        have hle1 : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
          rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
        have hlt : Kraken.Executable.sizeBefore exe k < img.text.size := by omega
        have hfit := B.hLoadFits hload
        have hpRa : pcI = ra := (B.hPcIff st ra).mp (hP _ hp)
        have hRawEq : ra = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k) :=
          hpRa.symm.trans (hpcVal.trans (B.hAddrOfEq hload k))
        have hnat : ra.toUInt64.toNat =
            baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore exe k := by
          rw [hRawEq]
          have h1 : (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat =
              (baseAddr.toBitVec.toNat +
                (Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat) % 2 ^ 64 := by
            simp [Int64.toBitVec_add, BitVec.toNat_add]
          change (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat = _
          rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
          have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
          omega
        rcases hra with hltRa | hgtRa <;> omega
      | step _ _ hs _ =>
        exact B.hStepPos hload hsz hno hs hpk hcPos haddr

public theorem eventually_byte_of_eventually_host {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {img : CodeImage} {baseAddr ra : Int64} {h : B.mach.abi.T.mach.Host}
    (hload : B.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : B.ProgClean (B.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : B.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → B.mach.abi.T.mach.pc st = B.mach.toAddr ra)
    {st₀ : B.mach.abi.T.mach.State} (hev : Eventually (B.mach.abi.T.mach.step h) P st₀) :
    Eventually (fun s Q => B.effAll (B.stepBDone img baseAddr s) Q) P st₀ := by
  induction hev with
  | done s hp => exact .done s hp
  | step s Q hs hcont ih =>
    have heq := B.stepB_eq_host_step_of_eventually hload hsz hno hra hP (.step s Q hs hcont)
    have hs' : B.effAll (B.stepBDone img baseAddr s) Q := by
      rw [← heq, ← B.hStep1]
      exact hs
    exact .step s Q hs' (fun st₁ hq => ih st₁ hq)

public theorem hostSteps_of_byteSteps {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {img : CodeImage} {baseAddr ra : Int64} {h : B.mach.abi.T.mach.Host}
    (hload : B.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : B.ProgClean (B.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : B.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → B.mach.abi.T.mach.pc st = B.mach.toAddr ra)
    {st₀ st' : B.mach.abi.T.mach.State}
    (hbsteps : Steps (fun (_ : Unit) s s' => B.effReach s' (B.stepBDone img baseAddr s)) () st₀ st')
    (hev : Eventually (B.mach.abi.T.mach.step h) P st₀) :
    Steps B.mach.stepRel h st₀ st' := by
  induction hbsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hb hrest ih =>
    have heq := B.stepB_eq_host_step_of_eventually hload hsz hno hra hP hev
    have hrel : B.mach.stepRel h s st₁ := by
      rw [B.hStepRel, heq]
      exact hb
    have hev₁ : Eventually (B.mach.abi.T.mach.step h) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (B.hByteStepRelStutter hra _ _ (hP _ hp)).mp hb
        subst hstut
        exact .done _ hp
      | step _ Q hs hcont =>
        exact hcont st₁ (B.mach.stepRel_sound hs hrel)
    exact .step hrel (ih hev₁)

public theorem byteSteps_of_hostSteps {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {img : CodeImage} {baseAddr ra : Int64} {h : B.mach.abi.T.mach.Host}
    (hload : B.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : B.ProgClean (B.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : B.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → B.mach.abi.T.mach.pc st = B.mach.toAddr ra)
    {st₀ st' : B.mach.abi.T.mach.State}
    (hsteps : Steps B.mach.stepRel h st₀ st')
    (hev : Eventually (B.mach.abi.T.mach.step h) P st₀) :
    Steps (fun (_ : Unit) s s' => B.effReach s' (B.stepBDone img baseAddr s)) () st₀ st' := by
  induction hsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hrel hrest ih =>
    have heq := B.stepB_eq_host_step_of_eventually hload hsz hno hra hP hev
    have hb : B.effReach st₁ (B.stepBDone img baseAddr s) := by
      rw [← heq, ← B.hStepRel]
      exact hrel
    have hev₁ : Eventually (B.mach.abi.T.mach.step h) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (B.hLoaded.stutter_of_ra_outside hload hra _ _ (hP _ hp)).mp hrel
        subst hstut
        exact .done _ hp
      | step _ Q hs hcont =>
        exact hcont st₁ (B.mach.stepRel_sound hs hrel)
    exact .step hb (ih hev₁)

/-- Specification bridge (`<= std3`): lifts any `CodeImage.Spec` under `hostNativeSem` onto
`byteSem`. -/
public theorem spec_byteSem_of_pinned {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {hostOf : Int64 → B.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    (hsz : img.text.size < 2 ^ 63)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      B.ProgClean (B.progOf (hostOf baseAddr)))
    (hspec : img.Spec (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post) :
    img.Spec B.byteSem dom fn abi post := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
    (sem₂ := B.byteSem) B.hByteArch.symm ?_ hspec
  intro Q ⟨bound, hle, hM, hconfEx, hwp⟩
  refine (B.hByteWp img fn abi dom Q).mpr ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf
  exact B.eventually_byte_of_eventually_host hload hsz (hno baseAddr hfit) hconf.ra_outside
    (fun st hpost => hpost.1) hev

/-- Realization wrapper (`<= std3`): lifts any host-pinned `Realization` onto `B.byteSem`. -/
@[expose] public def realize_byteSem {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {U : QbeUnit} {hostOf : Int64 → B.mach.abi.T.mach.Host}
    (R : Realization (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack) U)
    (hsz : R.image.text.size < 2 ^ 63)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + R.image.text.size < 2 ^ 64 →
      B.ProgClean (B.progOf (hostOf baseAddr))) :
    Realization B.byteSem U where
  image := R.image
  exports := R.exports
  lift := fun hfn hcall => B.spec_byteSem_of_pinned hsz hno (R.lift hfn hcall)

/-- Operational reflection (`<= std3`): reflects a `byteSem` run back into a pinned run. -/
public theorem returns_pinned_of_byteSem {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {hostOf : Int64 → B.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post)
    (hdom : dom ins = true)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      B.ProgClean (B.progOf (hostOf baseAddr)))
    (hret : img.Returns B.byteSem fn abi ins obs) :
    img.Returns (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
      fn abi ins obs := by
  rcases (B.hByteMayReturn img fn abi ins obs).mp hret with
    ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hsteps := B.hostSteps_of_byteSteps hload hsz (hno baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hbsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩

/-- Operational lifting (`<= std3`): lifts a pinned run onto `byteSem`. -/
public theorem returns_byteSem_of_pinned {Instr Const : Type} {Eff : Type _}
    (B : ByteSemBridge Instr Const Eff)
    {hostOf : Int64 → B.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63)
    (hdom : dom ins = true)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      B.ProgClean (B.progOf (hostOf baseAddr)))
    (hret : img.Returns (B.mach.hostNativeSem B.CodeLoaded B.hLoaded hostOf maxNativeStack)
      fn abi ins obs) :
    img.Returns B.byteSem fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨_, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hbsteps := B.byteSteps_of_hostSteps hload hsz (hno baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hsteps hev
  exact (B.hByteMayReturn img fn abi ins obs).mpr ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩

end ByteSemBridge

end LeanQbe.T.Native
