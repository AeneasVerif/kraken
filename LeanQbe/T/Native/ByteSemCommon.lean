module

public import LeanQbe.T.Native.Machine
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Arch-Free Byte-Fetching Semantics & Trace Bridge (`LeanQbe.T.Native.ByteSemCommon`)

Architecture-independent operational trace closures, `byteSem` weakest-precondition laws,
zero-size directive skipping, and pinned-host vs. byte-fetching equivalence shared by
`LeanQbe.T.Amd64.Native.ByteSem` and `LeanQbe.T.Arm64.Native.ByteSem` (`0` ISA imports,
`0` `@[extern]`/`unsafe`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std.ExtHashMap LeanQbe.T

/-! ## 1. Pure Address, List, ByteArray, Stack-Split, & Inert-Directive Helpers -/

public theorem pcNat_add_off {baseAddr : Int64} {off sz : Nat}
    (hfit : baseAddr.toUInt64.toNat + sz < 2 ^ 64) (hoff : off < sz) :
    (baseAddr + Int64.ofNat off).toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
  have h1 : (baseAddr + Int64.ofNat off).toBitVec.toNat =
      (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
    simp [Int64.toBitVec_add, BitVec.toNat_add]
  have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
  change (baseAddr + Int64.ofNat off).toBitVec.toNat = baseAddr.toBitVec.toNat + off
  rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

public theorem exists_aligned_baseAddr_4 {img : CodeImage} {ra : Int64}
    (hsz : img.text.size < 2 ^ 63) :
    ∃ baseAddr : Int64,
      baseAddr.toUInt64.toNat % 4 = 0 ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      RaOutsideImage baseAddr img.text.size ra := by
  by_cases hlt : ra.toUInt64.toNat < 2 ^ 63
  · refine ⟨Int64.ofNat (2 ^ 63), ?_, ?_, Or.inl ?_⟩
    · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) % 4 = 0
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) + img.text.size < 2 ^ 64
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    · change ra.toUInt64.toNat < (Int64.ofNat (2 ^ 63)).toBitVec.toNat
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  · refine ⟨0, by decide, ?_, Or.inr ?_⟩
    · change 0 + img.text.size < 2 ^ 64; omega
    · change 0 + img.text.size < ra.toUInt64.toNat; omega

public theorem byteArray_extract_append (b : ByteArray) {a m c : Nat}
    (ham : a ≤ m) (hmc : m ≤ c) (hc : c ≤ b.size) :
    ByteArray.mk (((b.extract a m).data.toList ++ (b.extract m c).data.toList).toArray) =
      b.extract a c := by
  have hs1 : (b.extract a m).size = m - a := by rw [ByteArray.size_extract]; omega
  have hs2 : (b.extract m c).size = c - m := by rw [ByteArray.size_extract]; omega
  have hs3 : (b.extract a c).size = c - a := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext; apply Array.ext
  · simp only [List.size_toArray, List.length_append, Array.length_toList]
    change (b.extract a m).size + (b.extract m c).size = (b.extract a c).size; omega
  · intro i hiL hiR
    have hi : i < c - a := by rw [← hs3]; exact hiR
    have hl1 : (b.extract a m).data.toList.length = m - a := by
      rw [Array.length_toList]; exact hs1
    rw [List.getElem_toArray, List.getElem_append]
    change _ = (b.extract a c)[i]
    rw [ByteArray.getElem_extract hiR]
    split
    · next hlt =>
      rw [Array.getElem_toList]
      change (b.extract a m)[i] = b[a + i]
      exact ByteArray.getElem_extract (by rw [hs1]; omega)
    · next hge =>
      rw [Array.getElem_toList]
      change (b.extract m c)[i - (b.extract a m).data.toList.length] = b[a + i]
      rw [ByteArray.getElem_extract (by rw [hs2]; omega)]
      congr 1; omega

/-- Split `(stackZeros maxNativeStack ++ tail).At (sp0 - maxNativeStack)` into
`Eq (tail.At sp0) ⋆ region (sp0 - b) b ⋆ Eq (stkRem.At (sp0 - maxNativeStack))`. -/
public theorem stackZeros_split_bound (sp0 : BitVec 64) (tail : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hlen : maxNativeStack + tail.length ≤ 2 ^ 64) :
    ((stackZeros maxNativeStack ++ tail).At (sp0 - BitVec.ofNat 64 maxNativeStack)) =⋆
      Eq (tail.At sp0) ⋆ region (sp0 - BitVec.ofNat 64 b) b ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
  let stkRem := (stackZeros maxNativeStack).take (maxNativeStack - b)
  let stkTop := (stackZeros maxNativeStack).drop (maxNativeStack - b)
  have hzs : (stackZeros maxNativeStack).length = maxNativeStack := stackZeros_length _
  have hremLen : stkRem.length = maxNativeStack - b := by simp [stkRem, hzs]
  have htopLen : stkTop.length = b := by simp [stkTop, hzs]; omega
  have hsplit : Eq ((stackZeros maxNativeStack).At (sp0 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))) := by
    rw [← List.take_append_drop (maxNativeStack - b) (stackZeros maxNativeStack)]
    have e := Mem.At_append_sep stkRem stkTop (sp0 - BitVec.ofNat 64 maxNativeStack)
      (by rw [hremLen, htopLen]; unfold maxNativeStack at *; omega)
    rwa [hremLen, bv64_sub_add_sub sp0 hb] at e
  have h1 : Eq ((stackZeros maxNativeStack ++ tail).At (sp0 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq ((stackZeros maxNativeStack).At (sp0 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq (tail.At sp0)) := by
    have e := Mem.At_append_sep (stackZeros maxNativeStack) tail
      (sp0 - BitVec.ofNat 64 maxNativeStack) (by rw [hzs]; exact hlen)
    rwa [hzs, BitVec.sub_add_cancel] at e
  have htop : ∀ f, Eq (stkTop.At (sp0 - BitVec.ofNat 64 b)) f →
      region (sp0 - BitVec.ofNat 64 b) b f := fun _ hm => ⟨stkTop, htopLen, hm.symm⟩
  have h0 : ((Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxNativeStack)) ⋆
      Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))) ⋆ Eq (tail.At sp0))
      ((stackZeros maxNativeStack ++ tail).At (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
    rw [← hsplit, ← h1]
  sep_frame h0 using [htop]

/-- SysV x86-64 specialization splitting stack reservation + return-address cell + arena payload. -/
public theorem stackZeros_ra_split_bound (sp0 : BitVec 64) (ra : Int64) (bs : List UInt8)
    (b : Nat) (hb : b ≤ maxNativeStack) (hbs : bs.length ≤ maxNativeArenaBytes) :
    (((stackZeros maxNativeStack ++ Int.toBytes 8 ra.toBitVec.toInt) ++ bs).At
      (sp0 - BitVec.ofNat 64 maxNativeStack)) =⋆
      Eq (bs.At (sp0 + 8#64)) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
  let raBytes := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hbase := stackZeros_split_bound sp0 (raBytes ++ bs) b hb
    (by rw [List.length_append, hraLen]; unfold maxNativeStack maxNativeArenaBytes at *; omega)
  rw [← List.append_assoc] at hbase
  have h2 : Eq ((raBytes ++ bs).At sp0) = (cell64 sp0 ra.toBitVec ⋆ Eq (bs.At (sp0 + 8#64))) := by
    have e := Mem.At_append_sep raBytes bs sp0
      (by rw [hraLen]; unfold maxNativeArenaBytes at *; omega)
    rwa [hraLen] at e
  rw [h2] at hbase; fperm hbase

/-- Shared PC/offset bounds for any positive-size directive at index `k` of a loaded executable. -/
public theorem instr_pc_bounds_of_size {Instr Const : Type}
    {exe : Kraken.Executable Instr Const} {img : CodeImage} {baseAddr : Int64}
    {k sz : Nat} {d : Kraken.Directive Instr Const}
    (hstart : Kraken.Executable.startAddr exe = baseAddr)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length = img.text.size)
    (hcProg : (Kraken.Executable.program exe)[k]? = some { directive := d, size := sz })
    (hszPos : 0 < sz) {pc : Int64} (hpc : pc = Kraken.Executable.addrOf exe k) :
    let off := Kraken.Executable.sizeBefore exe k
    off + sz ≤ img.text.size ∧
      pc = baseAddr + Int64.ofNat off ∧
      pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off ∧
      baseAddr.toUInt64.toNat ≤ pc.toUInt64.toNat ∧
      pc.toUInt64.toNat + sz ≤ baseAddr.toUInt64.toNat + img.text.size := by
  have hnoff := Kraken.Executable.sizeBefore_succ exe hcProg
  dsimp only at hnoff
  have hleTot : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
    rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
  let off := Kraken.Executable.sizeBefore exe k
  have hoffSz : off + sz ≤ img.text.size := by dsimp only [off]; omega
  have hpcBase : pc = baseAddr + Int64.ofNat off := by
    rw [hpc]; change Kraken.Executable.startAddr exe + Int64.ofNat off = _; rw [hstart]
  have hpcNat : pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
    rw [hpcBase]; exact pcNat_add_off hfit (by omega)
  exact ⟨hoffSz, hpcBase, hpcNat, by omega, by omega⟩

/-- Any positive-size directive address in a loaded image is distinct from an out-of-image `ra`. -/
public theorem addrOf_ne_ra_of_pos_dir {Instr Const : Type}
    {exe : Kraken.Executable Instr Const} {img : CodeImage} {baseAddr ra : Int64}
    {k sz : Nat} {d : Kraken.Directive Instr Const}
    (hstart : Kraken.Executable.startAddr exe = baseAddr)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length = img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    (hcProg : (Kraken.Executable.program exe)[k]? = some { directive := d, size := sz })
    (hszPos : 0 < sz) : Kraken.Executable.addrOf exe k ≠ ra := by
  obtain ⟨_, _, hpcNat, hlo, hhi⟩ :=
    instr_pc_bounds_of_size hstart hfit htot hcProg hszPos rfl
  intro heq
  rw [heq] at hpcNat hlo hhi
  rcases hra with hlt | hgt <;> omega

/-- A zero-size directive (e.g. a label) leaves the next directive's address unchanged. -/
public theorem addrOf_succ_zero_size {Instr Const : Type}
    {exe : Kraken.Executable Instr Const} {k : Nat} {d : Kraken.Directive Instr Const}
    (hc : (Kraken.Executable.program exe)[k]? = some { directive := d, size := 0 }) :
    Kraken.Executable.addrOf exe (k + 1) = Kraken.Executable.addrOf exe k := by
  rw [Kraken.Executable.addrOf_succ exe hc]; exact int64_add_ofNat_zero _

/-- Label directive at index `k` leaves the next directive's address unchanged. -/
public theorem addrOf_succ_label_of_exe {Instr Const : Type}
    {prog : Kraken.Program Instr Const} {layout : Kraken.Layout prog}
    {exe : Kraken.Executable Instr Const}
    (hExe : ∀ k, (Kraken.Executable.program exe)[k]? =
      Option.map (fun d => Kraken.Sized.mk d (layout.size k)) prog[k]?)
    {k : Nat} {lbl : Kraken.Label} (hpk : prog[k]? = some (.label lbl)) :
    Kraken.Executable.addrOf exe (k + 1) = Kraken.Executable.addrOf exe k := by
  have hsz0 : layout.size k = 0 := by unfold Kraken.Layout.size; rw [hpk]
  have hcProg : (Kraken.Executable.program exe)[k]? =
      some { directive := .label lbl, size := 0 } := by
    have := hExe k; rw [hpk] at this; simpa [hsz0] using this
  exact addrOf_succ_zero_size hcProg

/-- Shared stutter proof for any host whose executable starts at `baseAddr` with total size
`img.text.size` when `pc = ra` lies strictly outside `[baseAddr, baseAddr + img.text.size]`. -/
public theorem host_stepRel_stutter_of_ra_outside {Instr Const Data : Type} {Eff : Type _}
    {exe : Kraken.Executable Instr Const} {baseAddr ra : Int64} {textSize : Nat}
    {interp : List (Kraken.Sized (Kraken.Directive Instr Const)) →
      Data → Int64 → (Int64 → Data → Eff) → Eff}
    {effReach : Eff → Prop}
    (hstart : Kraken.Executable.startAddr exe = baseAddr)
    (htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length = textSize)
    (hfit : baseAddr.toUInt64.toNat + textSize < 2 ^ 64)
    (hra : RaOutsideImage baseAddr textSize ra)
    (data : Data) (ret : Int64 → Data → Eff)
    (hNil : interp [] data ra ret = ret ra data) :
    effReach (interp (Kraken.Executable.directivesAtAddress exe ra) data ra ret) ↔
      effReach (ret ra data) := by
  rw [directivesAtAddress_eq_nil_of_ra_outside exe baseAddr textSize hstart htot hfit hra, hNil]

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

public theorem mem_program_of_mem_directivesAtAddress {Instr Const : Type}
    {exe : Kraken.Executable Instr Const} {pc : Int64}
    {c : Kraken.Sized (Kraken.Directive Instr Const)}
    (hc : c ∈ Kraken.Executable.directivesAtAddress exe pc) :
    c ∈ Kraken.Executable.program exe := by
  obtain ⟨x, hxTake, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, hxDrop⟩ := mem_takeWhile_pred _ hxTake
  have hxIn := mem_dropWhile_mem _ hxDrop
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
  have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
  rw [List.getElem?_eq_getElem hk, hxk] at hget
  cases hpk : (Kraken.Executable.program exe)[k]? with
  | none => rw [hpk] at hget; cases hget
  | some c' =>
    rw [hpk] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    have hsz : x.toSized = c' := congrArg (·.toSized) hget
    rw [hsz]
    exact List.mem_of_getElem? hpk

section InertDirs
variable {Instr Const Data : Type} {Eff : Type _}
  (prog : Kraken.Program Instr Const) (layout : Kraken.Layout prog)
  (exe : Kraken.Executable Instr Const)
  (hExeGet : ∀ k, (Kraken.Executable.program exe)[k]? =
    Option.map (fun d => Kraken.Sized.mk d (layout.size k)) prog[k]?)
  (interp : List (Kraken.Sized (Kraken.Directive Instr Const)) →
    Data → Int64 → (Int64 → Data → Eff) → Eff)
  (hStepInert : ∀ (k : Nat) (d : Kraken.Directive Instr Const)
    (ds : List (Kraken.Sized (Kraken.Directive Instr Const)))
    (data : Data) (pc : Int64) (ret : Int64 → Data → Eff),
    prog[k]? = some d → layout.size k = 0 →
    interp (Kraken.Sized.mk d (layout.size k) :: ds) data pc ret =
      interp ds data (pc + Int64.ofNat (layout.size k)) ret)
include prog layout hExeGet hStepInert

public theorem directivesInterp_append_inert_of_size_zero :
    ∀ (l₁ l₂ : List (Kraken.Sized (Kraken.Directive Instr Const)))
      (data : Data) (pc : Int64) (ret : Int64 → Data → Eff),
      (∀ c ∈ l₁, c ∈ Kraken.Executable.program exe ∧ c.size = 0) →
      interp (l₁ ++ l₂) data pc ret = interp l₂ data pc ret
  | [], _, _, _, _, _ => rfl
  | c :: ds, l₂, data, pc, ret, hall => by
    have ⟨hcMem, hcSz⟩ := hall c List.mem_cons_self
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hcMem
    have hk' := hExeGet k; rw [List.getElem?_eq_getElem hk, hkc] at hk'
    cases hpk : prog[k]? with
    | none => rw [hpk] at hk'; cases hk'
    | some d =>
      rw [hpk] at hk'; simp only [Option.map_some, Option.some.injEq] at hk'
      have hcd : c = Kraken.Sized.mk d (layout.size k) := by rw [hk']
      have hlsz : layout.size k = 0 := by rw [hk'] at hcSz; exact hcSz
      dsimp only [List.cons_append]
      rw [hcd, hStepInert k d (ds ++ l₂) data pc ret hpk hlsz, hlsz, int64_add_ofNat_zero]
      exact directivesInterp_append_inert_of_size_zero ds l₂ data pc ret
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

public theorem directivesInterp_inert_of_size_zero
    (hNil : ∀ data pc ret, interp [] data pc ret = ret pc data)
    (ds : List (Kraken.Sized (Kraken.Directive Instr Const)))
    (data : Data) (pc : Int64) (ret : Int64 → Data → Eff)
    (hall : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0) :
    interp ds data pc ret = ret pc data := by
  have h1 := directivesInterp_append_inert_of_size_zero prog layout exe hExeGet interp hStepInert
    ds [] data pc ret hall
  simpa only [List.append_nil, hNil] using h1

end InertDirs

/-! ## 2. Generic `byteSem` Combinators -/

/-- Shared operational `mayReturn` proposition for any host-free byte-fetching semantics. -/
public abbrev ByteSemMayReturnCore (M : NativeMachine)
    (stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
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
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs

/-- Shared omnisemantic `wp` proposition with base-address side-condition `BaseOk`. -/
public abbrev ByteSemWpCoreBase (M : NativeMachine) (BaseOk : Int64 → Prop)
    (step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
    HostConfEx M img entry abi domOk maxNativeStack ∧
    (∀ baseAddr : Int64, BaseOk baseAddr →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.text.size →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1 img baseAddr)
            (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- Shared omnisemantic `wp` proposition without an extra base-address constraint. -/
public abbrev ByteSemWpCore (M : NativeMachine)
    (step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
    HostConfEx M img entry abi domOk maxNativeStack ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.text.size →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1 img baseAddr)
            (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- Omnisemantic weakest-precondition monotony proof for `byteSem` with base-address constraint
`BaseOk`. -/
public theorem byteSem_wp_mono_core_base {M : NativeMachine} {BaseOk : Int64 → Prop}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {P Q : NativePost} (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs)
    (hwp : ByteSemWpCoreBase M BaseOk step1 img entry abi domOk P) :
    ByteSemWpCoreBase M BaseOk step1 img entry abi domOk Q := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  refine ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr hbase hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
      ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
    (hcall baseAddr hbase hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)

/-- Operational soundness proof for `byteSem` with base-address constraint `BaseOk`. -/
public theorem byteSem_wp_sound_core_base {M : NativeMachine} {BaseOk : Int64 → Prop}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs} {obs : NativeObs}
    (hsound : ∀ {img baseAddr s st' P},
      step1 img baseAddr s P → stepRel img baseAddr s st' → P st')
    (hstutter : ∀ {img baseAddr ra}, RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRel img baseAddr st st' ↔ st' = st))
    (hBaseOfSteps : ∀ {img baseAddr ra off s st'},
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 → off < img.text.size →
      RaOutsideImage baseAddr img.text.size ra →
      Steps (fun (_ : Unit) => stepRel img baseAddr) ()
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' →
      M.abi.T.mach.pc st' = M.toAddr ra → BaseOk baseAddr)
    (hwp : ByteSemWpCoreBase M BaseOk step1 img entry abi domOk Q)
    (hdom : domOk ins = true)
    (hmay : ByteSemMayReturnCore M stepRel img entry abi ins obs) :
    Q ins obs := by
  rcases hwp with ⟨_, bound, hle, hM, _, hcall⟩
  rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, _, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
  have hbase := hBaseOfSteps hfit hoff hconfMax.ra_outside hsteps hpc
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev : Eventually (step1 img baseAddr)
      (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
          Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
    eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
      (hcall baseAddr hbase hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
  obtain ⟨outs', houts', hq⟩ := eventually_sound_at_ra (e := ())
    (step1 := fun _ => step1 img baseAddr) (stepRel := fun _ => stepRel img baseAddr)
    (pc := M.abi.T.mach.pc) hsound (hstutter hconfMax.ra_outside) hev hsteps hpc
  have houtsEq : outs' = obs.outs := houts'.unique houtsObs
  rcases obs with ⟨rc, outs⟩
  dsimp only at hrc houtsEq; rw [hrc, houtsEq] at hq; exact hq

/-- Operational totality proof for `byteSem` with base-address constraint `BaseOk`. -/
public theorem byteSem_wp_total_core_base {M : NativeMachine} {BaseOk : Int64 → Prop}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs}
    (hexists : ∀ {img baseAddr s P},
      step1 img baseAddr s P → ∃ st', stepRel img baseAddr s st' ∧ P st')
    (hExBase : ∀ {img : CodeImage} {ra : Int64}, img.text.size < 2 ^ 63 →
      ∃ baseAddr : Int64, BaseOk baseAddr ∧
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        RaOutsideImage baseAddr img.text.size ra)
    (hwp : ByteSemWpCoreBase M BaseOk step1 img entry abi domOk Q)
    (hdom : domOk ins = true) :
    ∃ obs : NativeObs, ByteSemMayReturnCore M stepRel img entry abi ins obs := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  obtain ⟨_, off, inBufs, scrBufs, s, ra, R, _, hent, hoff, hconfMax⟩ := hconfEx ins hdom
  obtain ⟨baseAddr', hbase', hfit', houtside'⟩ := hExBase (img := img) (ra := ra) hsz
  let hconfMax' : ConformingCall M img baseAddr' abi ins inBufs scrBufs s ra maxNativeStack R :=
    { hconfMax with ra_outside := houtside' }
  obtain ⟨R', hconf⟩ := hconfMax'.shrink_bound hle hM
  obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (e := ())
    (step1 := fun _ => step1 img baseAddr') (stepRel := fun _ => stepRel img baseAddr')
    hexists (hcall baseAddr' hbase' hfit' off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
  obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
  exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
    baseAddr', off, inBufs, scrBufs, s, ra, R, st',
    hfit', hsz, hent, hoff, hconfMax', hsteps, hpc, rfl, houts⟩

/-- Omnisemantic weakest-precondition monotony proof for `byteSem`. -/
public theorem byteSem_wp_mono_core {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {P Q : NativePost} (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs)
    (hwp : ByteSemWpCore M step1 img entry abi domOk P) :
    ByteSemWpCore M step1 img entry abi domOk Q := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  obtain ⟨hsz', bound', hle', hM', hconfEx', hcall'⟩ :=
    byteSem_wp_mono_core_base (M := M) (BaseOk := fun _ => True) (step1 := step1) himpl
      ⟨hsz, bound, hle, hM, hconfEx, fun b _ => hcall b⟩
  exact ⟨hsz', bound', hle', hM', hconfEx', fun b => hcall' b trivial⟩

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
    (hwp : ByteSemWpCore M step1 img entry abi domOk Q)
    (hdom : domOk ins = true)
    (hmay : ByteSemMayReturnCore M stepRel img entry abi ins obs) :
    Q ins obs := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  exact byteSem_wp_sound_core_base (M := M) (BaseOk := fun _ => True)
    (step1 := step1) (stepRel := stepRel) hsound hstutter
    (fun _ _ _ _ _ => trivial) ⟨hsz, bound, hle, hM, hconfEx, fun b _ => hcall b⟩ hdom hmay

/-- Operational totality proof for `byteSem` over any `NativeMachine` and step relation. -/
public theorem byteSem_wp_total_core {M : NativeMachine}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepRel : CodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs}
    (hexists : ∀ {img baseAddr s P},
      step1 img baseAddr s P → ∃ st', stepRel img baseAddr s st' ∧ P st')
    (hwp : ByteSemWpCore M step1 img entry abi domOk Q)
    (hdom : domOk ins = true) :
    ∃ obs : NativeObs, ByteSemMayReturnCore M stepRel img entry abi ins obs := by
  rcases hwp with ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
  exact byteSem_wp_total_core_base (M := M) (BaseOk := fun _ => True)
    (step1 := step1) (stepRel := stepRel) hexists
    (fun hsz' =>
      let ⟨b, _, hfit', hout'⟩ := exists_aligned_baseAddr_4 hsz'
      ⟨b, trivial, hfit', hout'⟩)
    ⟨hsz, bound, hle, hM, hconfEx, fun b _ => hcall b⟩ hdom

/-! ## 3. Generic Host-vs-Byte Trace Equivalence & `Spec`/`Returns` Bridge -/

/-- Data/predicate fields of an architecture's pinned-host vs. byte-fetching interface. Kept
separate from `ByteSemBridge : Prop` so Lean emits zero `noConfusion`/`injEq`/`sizeOf` boilerplate
for the proof axioms. -/
public structure ByteSemOps (Instr Const : Type) (Eff : Type _) where
  mach : NativeMachine
  CodeLoaded : CodeImage → Int64 → mach.abi.T.mach.Host → Prop
  BaseOk : Int64 → Prop := fun _ => True
  ProgClean : Kraken.Program Instr Const → Prop
  byteSem : NativeSem
  stepBDone : CodeImage → Int64 → mach.abi.T.mach.State → Eff
  doneEff : mach.abi.T.mach.State → Eff
  effAll : Eff → (mach.abi.T.mach.State → Prop) → Prop
  effReach : mach.abi.T.mach.State → Eff → Prop
  progOf : mach.abi.T.mach.Host → Kraken.Program Instr Const
  layoutOf : (h : mach.abi.T.mach.Host) → Kraken.Layout (progOf h)
  exeOf : mach.abi.T.mach.Host → Kraken.Executable Instr Const
  interpOf : mach.abi.T.mach.Host →
    List (Kraken.Sized (Kraken.Directive Instr Const)) →
    mach.abi.T.mach.MData → Int64 → (Int64 → mach.abi.T.mach.MData → Eff) → Eff

/-- Single-step pinned-host `Effects` expression derived from `O.interpOf`. -/
@[expose] public def ByteSemOps.stepDone {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) (h : O.mach.abi.T.mach.Host)
    (st : O.mach.abi.T.mach.State) : Eff :=
  O.interpOf h
    (Kraken.Executable.directivesAtAddress (O.exeOf h) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st))
    (O.mach.abi.T.mach.data st) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st)
    (fun pc' s' => O.doneEff (O.mach.abi.T.mach.mkState s' (O.mach.toAddr pc')))

/-- Single-directive pinned-host `Effects` step at directive `d` of index `k`. -/
@[expose] public def ByteSemOps.stepOne {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) (h : O.mach.abi.T.mach.Host)
    (st : O.mach.abi.T.mach.State) (d : Kraken.Directive Instr Const) (k : Nat) : Eff :=
  O.interpOf h [{ directive := d, size := (O.layoutOf h).size k }]
    (O.mach.abi.T.mach.data st) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st)
    (fun pc' s' => O.doneEff (O.mach.abi.T.mach.mkState s' (O.mach.toAddr pc')))

@[expose] public def ByteSemOps.BaseOfByteSteps {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ {img baseAddr ra off s st'},
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 → off < img.text.size →
    RaOutsideImage baseAddr img.text.size ra →
    Steps (fun (_ : Unit) s s' => O.effReach s' (O.stepBDone img baseAddr s)) ()
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) st' →
    O.mach.abi.T.mach.pc st' = O.mach.toAddr ra → O.BaseOk baseAddr

@[expose] public def ByteSemOps.StepInertLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ h k d ds data pc ret,
    (O.progOf h)[k]? = some d → (O.layoutOf h).size k = 0 →
    O.interpOf h (Kraken.Sized.mk d ((O.layoutOf h).size k) :: ds) data pc ret =
      O.interpOf h ds data (pc + Int64.ofNat ((O.layoutOf h).size k)) ret

@[expose] public def ByteSemOps.PreDirLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ h {k c}, (Kraken.Executable.program (O.exeOf h))[k]? = some c → 0 < c.size →
    ∃ pre, Kraken.Executable.directivesAtAddress (O.exeOf h)
      (Kraken.Executable.addrOf (O.exeOf h) k) = pre ++ [c] ∧ ∀ x ∈ pre, x.size = 0

@[expose] public def ByteSemOps.StepInstrLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ {img baseAddr h st k ins},
    O.BaseOk baseAddr → O.CodeLoaded img baseAddr h → img.text.size < 2 ^ 63 →
    O.ProgClean (O.progOf h) → (O.progOf h)[k]? = some (.instr ins) →
    O.mach.abi.T.mach.pc st = O.mach.toAddr (Kraken.Executable.addrOf (O.exeOf h) k) →
    O.stepOne h st (.instr ins) k = O.stepBDone img baseAddr st

@[expose] public def ByteSemOps.MayReturnLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ img entry abi ins obs,
    O.byteSem.mayReturn img entry abi ins obs ↔
      ByteSemMayReturnCore O.mach
        (fun img baseAddr s s' => O.effReach s' (O.stepBDone img baseAddr s))
        img entry abi ins obs

@[expose] public def ByteSemOps.WpLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop :=
  ∀ img entry abi domOk Q,
    O.byteSem.wp img entry abi domOk Q ↔
      ByteSemWpCoreBase O.mach O.BaseOk
        (fun img baseAddr s P => O.effAll (O.stepBDone img baseAddr s) P) img entry abi domOk Q

/-- Proof axioms (`Prop`) pairing a `ByteSemOps` instance with its pinned-host vs. byte-fetching
simulation laws, factoring all trace inductions and `Spec`/`Returns` bridges once. -/
public structure ByteSemBridge {Instr Const : Type} {Eff : Type _}
    (O : ByteSemOps Instr Const Eff) : Prop where
  hLoaded : LoadedOk O.mach O.CodeLoaded
  hDoneMk : ∀ st,
    O.doneEff (O.mach.abi.T.mach.mkState (O.mach.abi.T.mach.data st)
      (O.mach.toAddr (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st))) = O.doneEff st
  hStep1 : ∀ h st Q, O.mach.abi.T.mach.step h st Q = O.effAll (O.stepDone h st) Q
  hStepRel : ∀ h s st', O.mach.stepRel h s st' = O.effReach st' (O.stepDone h s)
  hallDone : ∀ st Q, O.effAll (O.doneEff st) Q → Q st
  hExeGetElem : ∀ h k, (Kraken.Executable.program (O.exeOf h))[k]? =
    Option.map (fun d => Kraken.Sized.mk d ((O.layoutOf h).size k)) (O.progOf h)[k]?
  hLoadTextSize : ∀ {img baseAddr h}, O.CodeLoaded img baseAddr h →
    Kraken.Executable.sizeBefore (O.exeOf h) (Kraken.Executable.program (O.exeOf h)).length =
      img.text.size
  hLoadStart : ∀ {img baseAddr h},
    O.CodeLoaded img baseAddr h → Kraken.Executable.startAddr (O.exeOf h) = baseAddr
  hLoadFits : ∀ {img baseAddr h},
    O.CodeLoaded img baseAddr h → baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hPcIff : ∀ st a,
    O.mach.abi.T.mach.pc st = O.mach.toAddr a ↔ (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st) = a
  hByteStepRelStutter : ∀ {img baseAddr ra}, RaOutsideImage baseAddr img.text.size ra →
    ∀ st st', O.mach.abi.T.mach.pc st = O.mach.toAddr ra →
      (O.effReach st' (O.stepBDone img baseAddr st) ↔ st' = st)
  hBaseOfByteSteps : O.BaseOfByteSteps
  hNil : ∀ h data pc ret, O.interpOf h [] data pc ret = ret pc data
  hStepInert : O.StepInertLaw
  hPre : O.PreDirLaw
  hLabelSize : ∀ h k lbl, (O.progOf h)[k]? = some (.label lbl) → (O.layoutOf h).size k = 0
  hByteArrayFail : ∀ h st Q k bs, (O.progOf h)[k]? = some (.byteArray bs) →
    0 < (O.layoutOf h).size k → ¬ O.effAll (O.stepOne h st (.byteArray bs) k) Q
  hWordFail : ∀ h st Q k bytes e, (O.progOf h)[k]? = some (.word bytes e) →
    0 < (O.layoutOf h).size k → ¬ O.effAll (O.stepOne h st (.word bytes e) k) Q
  hNoPseudo : ∀ {img baseAddr h} {k : Nat}, O.CodeLoaded img baseAddr h →
    (∀ a p, (O.progOf h)[k]? ≠ some (Kraken.Directive.align a p)) ∧
    (∀ sz, (O.progOf h)[k]? ≠ some (Kraken.Directive.nop sz)) ∧
    (∀ n, (O.progOf h)[k]? ≠ some (Kraken.Directive.nops n))
  hStepBDoneRa : ∀ {img baseAddr ra}, RaOutsideImage baseAddr img.text.size ra →
    ∀ {st}, O.mach.abi.T.mach.pc st = O.mach.toAddr ra → O.stepBDone img baseAddr st = O.doneEff st
  hStepInstr : O.StepInstrLaw
  hByteMayReturn : O.MayReturnLaw
  hByteWp : O.WpLaw
  hByteArch : O.byteSem.arch = O.mach.arch

namespace ByteSemBridge

/-- Key trace simulation invariant: whenever the pinned host terminates in `ra` outside `img`,
every reachable step along the trace executes identically on `img.text` under `stepB`. -/
public theorem stepB_eq_host_step_of_eventually {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {img : CodeImage} {baseAddr ra : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : O.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → O.mach.abi.T.mach.pc st = O.mach.toAddr ra)
    {st : O.mach.abi.T.mach.State} (hev : Eventually (O.mach.abi.T.mach.step h) P st) :
    O.stepDone h st = O.stepBDone img baseAddr st := by
  classical
  let exe := O.exeOf h
  let pcI : Int64 := O.mach.addrEq ▸ O.mach.abi.T.mach.pc st
  let ds := Kraken.Executable.directivesAtAddress exe pcI
  by_cases hall0 : ∀ c ∈ ds, c.size = 0
  · have hmem : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0 :=
      fun c hc => ⟨mem_program_of_mem_directivesAtAddress hc, hall0 c hc⟩
    have hdone : O.stepDone h st = O.doneEff st := by
      unfold ByteSemOps.stepDone
      rw [directivesInterp_inert_of_size_zero (O.progOf h) (O.layoutOf h) exe
        (B.hExeGetElem h) (O.interpOf h) (B.hStepInert h) (B.hNil h) ds _ _ _ hmem, B.hDoneMk]
    have hpcRa : O.mach.abi.T.mach.pc st = O.mach.toAddr ra :=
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
    have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
    rw [List.getElem?_eq_getElem hk, hxk] at hget
    cases hpk : (Kraken.Executable.program exe)[k]? with
    | none => rw [hpk] at hget; cases hget
    | some c' =>
      rw [hpk] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have hcc' : c' = c := (congrArg (·.toSized) hget).symm.trans hxc
      subst hcc'
      have hpcVal : pcI = Kraken.Executable.addrOf exe k :=
        hxAddr.symm.trans (congrArg (·.addr) hget)
      have haddr : O.mach.abi.T.mach.pc st = O.mach.toAddr (Kraken.Executable.addrOf exe k) :=
        (B.hPcIff st _).mpr hpcVal
      cases hev with
      | done _ hp =>
        have hneRa := addrOf_ne_ra_of_pos_dir (B.hLoadStart hload) (B.hLoadFits hload)
          (B.hLoadTextSize hload) hra hpk hcPos
        exact absurd (hpcVal.symm.trans ((B.hPcIff st ra).mp (hP _ hp))) hneRa
      | step _ Q hs _ =>
        obtain ⟨pre, hds, hpre0⟩ := B.hPre h hpk hcPos
        have hpreMem : ∀ y ∈ pre, y ∈ Kraken.Executable.program exe ∧ y.size = 0 := fun y hy =>
          ⟨mem_program_of_mem_directivesAtAddress (by rw [hds]; simp [hy]), hpre0 y hy⟩
        have hhk := B.hExeGetElem h k; rw [hpk] at hhk
        cases hdk : (O.progOf h)[k]? with
        | none => rw [hdk] at hhk; cases hhk
        | some d =>
          rw [hdk] at hhk; simp only [Option.map_some, Option.some.injEq] at hhk; subst hhk
          have hstepEq : O.stepDone h st = O.stepOne h st d k := by
            unfold ByteSemOps.stepDone ByteSemOps.stepOne
            change O.interpOf h (Kraken.Executable.directivesAtAddress exe pcI)
              (O.mach.abi.T.mach.data st) pcI _ =
              O.interpOf h _ (O.mach.abi.T.mach.data st) pcI _
            rw [hpcVal, hds]
            exact directivesInterp_append_inert_of_size_zero (O.progOf h) (O.layoutOf h) exe
              (B.hExeGetElem h) (O.interpOf h) (B.hStepInert h) pre _ _ _ _ hpreMem
          rw [B.hStep1, hstepEq] at hs; rw [hstepEq]
          cases d with
          | label lbl =>
            have hz := B.hLabelSize h k lbl hdk
            change 0 < (O.layoutOf h).size k at hcPos; omega
          | byteArray bs => exact False.elim (B.hByteArrayFail h st Q k bs hdk hcPos hs)
          | word bytes e => exact False.elim (B.hWordFail h st Q k bytes e hdk hcPos hs)
          | align a p => exact False.elim ((B.hNoPseudo hload).1 a p hdk)
          | nop sz => exact False.elim ((B.hNoPseudo hload).2.1 sz hdk)
          | nops n => exact False.elim ((B.hNoPseudo hload).2.2 n hdk)
          | instr ins => exact B.hStepInstr hBase hload hsz hno hdk haddr

public theorem eventually_byte_of_eventually_host {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {img : CodeImage} {baseAddr ra : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : O.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → O.mach.abi.T.mach.pc st = O.mach.toAddr ra)
    {st₀ : O.mach.abi.T.mach.State} (hev : Eventually (O.mach.abi.T.mach.step h) P st₀) :
    Eventually (fun s Q => O.effAll (O.stepBDone img baseAddr s) Q) P st₀ := by
  induction hev with
  | done s hp => exact .done s hp
  | step s Q hs hcont ih =>
    have heq := B.stepB_eq_host_step_of_eventually hBase hload hsz hno hra hP (.step s Q hs hcont)
    have hs' : O.effAll (O.stepBDone img baseAddr s) Q := by
      rw [← heq, ← B.hStep1]; exact hs
    exact .step s Q hs' (fun st₁ hq => ih st₁ hq)

public theorem hostSteps_of_byteSteps {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {img : CodeImage} {baseAddr ra : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : O.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → O.mach.abi.T.mach.pc st = O.mach.toAddr ra)
    {st₀ st' : O.mach.abi.T.mach.State}
    (hbsteps : Steps (fun (_ : Unit) s s' => O.effReach s' (O.stepBDone img baseAddr s)) () st₀ st')
    (hev : Eventually (O.mach.abi.T.mach.step h) P st₀) :
    Steps O.mach.stepRel h st₀ st' := by
  induction hbsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hb hrest ih =>
    have heq := B.stepB_eq_host_step_of_eventually hBase hload hsz hno hra hP hev
    have hrel : O.mach.stepRel h s st₁ := by rw [B.hStepRel, heq]; exact hb
    have hev₁ : Eventually (O.mach.abi.T.mach.step h) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (B.hByteStepRelStutter hra _ _ (hP _ hp)).mp hb
        subst hstut; exact .done _ hp
      | step _ Q hs hcont => exact hcont st₁ (O.mach.stepRel_sound hs hrel)
    exact .step hrel (ih hev₁)

public theorem byteSteps_of_hostSteps {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {img : CodeImage} {baseAddr ra : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : O.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → O.mach.abi.T.mach.pc st = O.mach.toAddr ra)
    {st₀ st' : O.mach.abi.T.mach.State}
    (hsteps : Steps O.mach.stepRel h st₀ st')
    (hev : Eventually (O.mach.abi.T.mach.step h) P st₀) :
    Steps (fun (_ : Unit) s s' => O.effReach s' (O.stepBDone img baseAddr s)) () st₀ st' := by
  induction hsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hrel hrest ih =>
    have heq := B.stepB_eq_host_step_of_eventually hBase hload hsz hno hra hP hev
    have hb : O.effReach st₁ (O.stepBDone img baseAddr s) := by
      rw [← heq, ← B.hStepRel]; exact hrel
    have hev₁ : Eventually (O.mach.abi.T.mach.step h) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (B.hLoaded.stutter_of_ra_outside hload hra _ _ (hP _ hp)).mp hrel
        subst hstut; exact .done _ hp
      | step _ Q hs hcont => exact hcont st₁ (O.mach.stepRel_sound hs hrel)
    exact .step hb (ih hev₁)

/-- Specification bridge (`<= std3`): lifts any `CodeImage.Spec` under `hostNativeSem` onto
`byteSem`. -/
public theorem spec_byteSem_of_pinned {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {hostOf : Int64 → O.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    (hsz : img.text.size < 2 ^ 63)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      O.ProgClean (O.progOf (hostOf baseAddr)))
    (hspec : img.Spec (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post) :
    img.Spec O.byteSem dom fn abi post := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
    (sem₂ := O.byteSem) B.hByteArch.symm ?_ hspec
  intro Q ⟨bound, hle, hM, hconfEx, hwp⟩
  refine (B.hByteWp img fn abi dom Q).mpr ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr hBase hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf
  exact B.eventually_byte_of_eventually_host hBase hload hsz (hno baseAddr hfit) hconf.ra_outside
    (fun st hpost => hpost.1) hev

/-- Realization wrapper (`<= std3`): lifts any host-pinned `Realization` onto `O.byteSem`. -/
@[expose] public def realize_byteSem {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {U : QbeUnit} {hostOf : Int64 → O.mach.abi.T.mach.Host}
    (R : Realization (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack) U)
    (hsz : R.image.text.size < 2 ^ 63)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + R.image.text.size < 2 ^ 64 →
      O.ProgClean (O.progOf (hostOf baseAddr))) :
    Realization O.byteSem U where
  image := R.image
  exports := R.exports
  lift := fun hfn hcall => B.spec_byteSem_of_pinned hsz hno (R.lift hfn hcall)

/-- Operational reflection (`<= std3`): reflects a `byteSem` run back into a pinned run. -/
public theorem returns_pinned_of_byteSem {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {hostOf : Int64 → O.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post)
    (hdom : dom ins = true)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      O.ProgClean (O.progOf (hostOf baseAddr)))
    (hret : img.Returns O.byteSem fn abi ins obs) :
    img.Returns (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      fn abi ins obs := by
  rcases (B.hByteMayReturn img fn abi ins obs).mp hret with
    ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩
  have hBase := B.hBaseOfByteSteps hfit hoff hconfMax.ra_outside hbsteps hpc
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hsteps := B.hostSteps_of_byteSteps hBase hload hsz (hno baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hbsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩

/-- Operational lifting (`<= std3`) with explicit `BaseOk baseAddr` witness. -/
public theorem returns_byteSem_of_pinned_base {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    {hostOf : Int64 → O.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63)
    (hdom : dom ins = true)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      O.ProgClean (O.progOf (hostOf baseAddr)))
    (hret : ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : O.mach.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop)
      (st' : O.mach.abi.T.mach.State),
      O.BaseOk baseAddr ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      O.CodeLoaded img baseAddr (hostOf baseAddr) ∧
      img.entry? fn = some off ∧ off < img.text.size ∧
      ConformingCall O.mach img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      Steps O.mach.stepRel (hostOf baseAddr)
        (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) st' ∧
      O.mach.abi.T.mach.pc st' = O.mach.toAddr ra ∧
      O.mach.abi.retGpr (O.mach.abi.T.mach.data st') = obs.rc ∧
      ArenaReadsOuts (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st'))
        scrBufs abi.outs obs.outs) :
    img.Returns O.byteSem fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hBase, hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨_, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hbsteps := B.byteSteps_of_hostSteps hBase hload hsz (hno baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hsteps hev
  exact (B.hByteMayReturn img fn abi ins obs).mpr ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩

/-- Operational lifting (`<= std3`): lifts a pinned run onto `byteSem` when `BaseOk` holds for all
base addresses. -/
public theorem returns_byteSem_of_pinned {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O) (hBaseAll : ∀ b, O.BaseOk b)
    {hostOf : Int64 → O.mach.abi.T.mach.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63)
    (hdom : dom ins = true)
    (hno : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      O.ProgClean (O.progOf (hostOf baseAddr)))
    (hret : img.Returns (O.mach.hostNativeSem O.CodeLoaded B.hLoaded hostOf maxNativeStack)
      fn abi ins obs) :
    img.Returns O.byteSem fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩
  exact B.returns_byteSem_of_pinned_base hspec hsz hdom hno
    ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hBaseAll baseAddr, hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩

end ByteSemBridge

end LeanQbe.T.Native
