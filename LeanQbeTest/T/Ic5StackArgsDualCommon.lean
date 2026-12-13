/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Ic5StackArgsCommon
public import LeanQbe.T.Native.StackAbi
public import LeanQbe.T.MainCertCore
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaStackLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `IC-5` Stack-Args & `CallTable` Native ABI & Proofs (`Ic5StackArgsDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. Target-generic `LinkedCertTablesStack` helpers (`ic5_cert_bound_le`,
   `ic5_emitTables_infix_of_cert`, `ic5_fnSpecRoStack_of_cert`, `ic5Tables_nonempty`).
3. Uncapped-arity `NativeAbiExt` / `NativeDom` / `NativePost` specifications across all 3 BoringSSL
   arities (`13`-arg `seal_scatter`, `10`-arg `open_gather`, `7`-arg `ec_method_mul`).
4. Shared arena-unpacking (`fperm`) & `Ic5EntryLift` lifting theorems + totality witnesses shared
   by `Ic5StackArgsX64Test` and `Ic5StackArgsArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Ic5StackArgsDualCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbeTest.T.Ic5StackArgs

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "Ic5StackArgsDualCommon"
  checkEnvNoX64OrVll "Ic5StackArgsDualCommon"
end

/-! ## 2. Target-Generic Certificate Helpers & `NativeAbiExt` Contracts -/

@[expose] public section

def ic5FnNames : List Sym := ic5Module.fns.map Fn.name
def ic5TableNames : List Sym := ic5Tables.map CallTable.name
def ic5Globals : List String := ic5FnNames

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Little-endian 64-bit word decoded from the first 8 bytes of `bs`. -/
def word64OfBytes (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes (bs.take 8))

def slice8Dom (abi : NativeAbiExt) (n : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDomExt abi maxNativeArenaBytes ins &&
    decide (ins.size = n) &&
    ins.toList.all (fun bs => decide (8 ≤ bs.length))

def sealScatterAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args := #[ .imm ctxTag, .scratchPtr 0, .scratchPtr 1, .scratchPtr 2, .scratchLen 1
             , .ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2, .ptr 3, .len 3 ]
    scratch := #[8, 16, 8], outs := #[(0, 8), (1, 8), (2, 8)] }

def sealScatterDom (ctxTag : UInt64) : NativeDom := slice8Dom (sealScatterAbi ctxTag) 4

def sealScatterPost (ctxTag : UInt64) : NativePost := fun ins obs =>
  let b0 := ins[0]?.getD []; let b1 := ins[1]?.getD []
  let b2 := ins[2]?.getD []; let b3 := ins[3]?.getD []
  let ct := sealScatterCt (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
  let tag := sealScatterTag (ctxTag == 1) (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
    (word64OfBytes b3) (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b0.length) 16#64 ctxTag.toBitVec
  obs.rc = 1#64 ∧
  obs.outs = #[Int.toBytes 8 ct.toInt, Int.toBytes 8 tag.toInt, Int.toBytes 8 (16#64).toInt]

def openGatherAbi (ctxTag : UInt64) : NativeAbiExt :=
  { args := #[ .imm ctxTag, .scratchPtr 0
             , .ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2, .ptr 3, .len 3 ]
    scratch := #[8], outs := #[(0, 8)] }

def openGatherDom (ctxTag : UInt64) : NativeDom := slice8Dom (openGatherAbi ctxTag) 4

def openGatherPost (ctxTag : UInt64) : NativePost := fun ins obs =>
  let b0 := ins[0]?.getD []; let b1 := ins[1]?.getD []
  let b2 := ins[2]?.getD []; let b3 := ins[3]?.getD []
  let pt := openGatherPt (word64OfBytes b0) (word64OfBytes b1)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b0.length)
  let expectedTag := openGatherTag (ctxTag == 1) (word64OfBytes b1) (word64OfBytes b3)
    (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b2.length) ctxTag.toBitVec
  obs.rc = (word64OfBytes b2 ^^^ expectedTag) ∧ obs.outs = #[Int.toBytes 8 pt.toInt]

def ecMethodMulAbi (vtableTag group gScalar pScalar ctx : UInt64) : NativeAbiExt :=
  { args := #[.imm vtableTag, .imm group, .scratchPtr 0, .imm gScalar, .ptr 0, .imm pScalar,
              .imm ctx]
    scratch := #[8], outs := #[(0, 8)] }

def ecMethodMulDom (vtableTag group gScalar pScalar ctx : UInt64) : NativeDom :=
  slice8Dom (ecMethodMulAbi vtableTag group gScalar pScalar ctx) 1

def ecMethodMulPost (vtableTag group gScalar pScalar ctx : UInt64) : NativePost := fun ins obs =>
  let res := ecMethodMulRes (vtableTag == 1) (word64OfBytes (ins[0]?.getD [])) pScalar.toBitVec
    gScalar.toBitVec group.toBitVec ctx.toBitVec vtableTag.toBitVec
  obs.rc = res ∧ obs.outs = #[Int.toBytes 8 res.toInt]

def sealScatterSampleIns : NativeInputs :=
  #[Int.toBytes 8 (0x1122334455667788#64).toInt, Int.toBytes 8 (0x0102030405060708#64).toInt,
    Int.toBytes 8 (0xA0B0C0D0E0F00102#64).toInt, Int.toBytes 8 (0xCAFEBABEDEADBEEF#64).toInt]

def openGatherSampleIns : NativeInputs :=
  #[Int.toBytes 8 (0x1122334455667788#64).toInt, Int.toBytes 8 (0x0102030405060708#64).toInt,
    Int.toBytes 8
      (openGatherTag false 0x0102030405060708#64 0xCAFEBABEDEADBEEF#64 8#64 8#64 0#64).toInt,
    Int.toBytes 8 (0xCAFEBABEDEADBEEF#64).toInt]

def ecMethodMulSampleIns : NativeInputs := #[Int.toBytes 8 (0x000000000000002A#64).toInt]

def Ic5AllReturnsProp (sem : RoStackNativeSem) (img : RoCodeImage) : Prop :=
  (∃ obs, img.ReturnsStack sem "bssl_aead_seal_scatter_dispatch"
      (sealScatterAbi 0) sealScatterSampleIns obs ∧ sealScatterPost 0 sealScatterSampleIns obs) ∧
  (∃ obs, img.ReturnsStack sem "bssl_aead_seal_scatter_dispatch"
      (sealScatterAbi 1) sealScatterSampleIns obs ∧ sealScatterPost 1 sealScatterSampleIns obs) ∧
  (∃ obs, img.ReturnsStack sem "bssl_aead_open_gather_dispatch"
      (openGatherAbi 0) openGatherSampleIns obs ∧ openGatherPost 0 openGatherSampleIns obs) ∧
  (∃ obs, img.ReturnsStack sem "bssl_aead_open_gather_dispatch"
      (openGatherAbi 1) openGatherSampleIns obs ∧ openGatherPost 1 openGatherSampleIns obs) ∧
  (∃ obs, img.ReturnsStack sem "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi 0 7 11 13 19) ecMethodMulSampleIns obs ∧
      ecMethodMulPost 0 7 11 13 19 ecMethodMulSampleIns obs) ∧
  (∃ obs, img.ReturnsStack sem "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi 1 7 11 13 19) ecMethodMulSampleIns obs ∧
      ecMethodMulPost 1 7 11 13 19 ecMethodMulSampleIns obs)

/-- Architecture-parametric entry-lifting interface from `ic5Env` arena specs to `img.SpecStack`. -/
def Ic5EntryLift (sem : RoStackNativeSem) (img : RoCodeImage) : Prop :=
  ∀ {f : Fn}, f ∈ ic5Module.fns →
    ∀ {abi : NativeAbiExt} {domOk : NativeDom} {Q : NativePost},
      f.as = nativeSig abi.args.toList →
      f.rs = [i64] →
      abi.scratchWellFormed = true →
      8 * (abi.args.size - 6) ≤ maxNativeArenaBytes →
      (∀ ins, domOk ins = true → nativeArenaDomExt abi maxNativeArenaBytes ins = true) →
      (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs abi.scratch →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
          ic5Env f.name (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
              Q ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) →
      img.SpecStack sem domOk f.name abi Q

end

/-! ## 3. Private Memory & Arena Unpacking Helpers (`fperm`, `0` `ac_rfl`) -/

private theorem legalSig_replicate_i64 {lt : LegalTarget} (h64 : lt.legalSig [i64] = [i64]) :
    ∀ n, lt.legalSig (List.replicate n i64) = List.replicate n i64
  | 0 => rfl
  | n + 1 => by
    have ht : lt.legalTys i64 = [i64] := (legalSig_eq_cons_iff h64).1
    change lt.legalTys i64 ++ lt.legalSig (List.replicate n i64) = i64 :: List.replicate n i64
    rw [ht, legalSig_replicate_i64 h64 n]
    rfl

private theorem ic5_fn_legal_and_noExit {lt : LegalTarget} (h64 : lt.legalSig [i64] = [i64])
    {f : Fn} (hf : f ∈ ic5Module.fns) :
    lt.legalSig f.as = f.as ∧ lt.legalSig f.rs = f.rs ∧
    ∀ args m Q X X', ic5Env f.name f.as f.rs args m Q X → ic5Env f.name f.as f.rs args m Q X' := by
  simp only [ic5Module, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨legalSig_replicate_i64 h64 _, h64, fun _ _ _ _ _ h => h⟩

private theorem toBytes_ofInt_eq_8 (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * 8) := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ (8 * 8) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ (8 * 8) = ((2 ^ (8 * 8) : Nat) : Int) by decide,
      Int.sub_emod_right, Int.emod_emod]

private theorem eq_At_split_cell64 (p : BitVec 64) {bs : List UInt8}
    (h8 : 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (cell64 p (word64OfBytes bs) ⋆ Eq ((bs.drop 8).At (p + 8#64))) := by
  have htake : (bs.take 8).length = 8 := List.length_take_of_le h8
  have hlen' : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    rw [htake, List.length_drop]; omega
  have hsep := Mem.At_append_sep (bs.take 8) (bs.drop 8) p hlen'
  rw [List.take_append_drop, htake] at hsep
  have hcell : cell64 p (word64OfBytes bs) = Eq ((bs.take 8).At p) := by
    change Eq ((Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt).At p) =
      Eq ((bs.take 8).At p)
    have htb : Int.toBytes 8 (Int.ofBytes (bs.take 8)) = bs.take 8 := by
      have h1 := Int.toBytes_ofBytes_all (bs.take 8)
      rwa [htake] at h1
    rw [toBytes_ofInt_eq_8, htb]
  rwa [hcell]

private theorem cell64_zero_of_replicate8 (p : BitVec 64) :
    Eq ((List.replicate 8 (0 : UInt8)).At p) = cell64 p 0#64 := rfl

private theorem loadBytes_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : m.loadBytes a 8 = some (Int.toBytes 8 v.toInt) := by
  simpa [Int.toBytes_length] using
    loadBytes_sep_At (a := a) (bs := Int.toBytes 8 v.toInt) (by simp [Int.toBytes_length]) hm

private theorem le_sum_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem h') (Nat.le_add_left _ _)

private theorem input_bounds_at {abi : NativeAbiExt} {ins : NativeInputs}
    (hdom : nativeArenaDomExt abi maxNativeArenaBytes ins = true)
    (hall8 : ins.toList.all (fun bs => decide (8 ≤ bs.length)) = true)
    (i : Nat) (hi : i < ins.size) :
    8 ≤ (ins[i]'hi).length ∧ (ins[i]'hi).length ≤ 2 ^ 64 ∧ ins[i]?.getD [] = ins[i]'hi := by
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxNativeArenaBytes := by
    simpa using NativeAbiExt.extra_of_guardDom hdom
  have hmem : ins[i] ∈ ins.toList := by simp [Array.getElem_mem]
  have hmap : (ins[i]'hi).length ∈ ins.toList.map List.length := List.mem_map_of_mem hmem
  have hleMax : (ins[i]'hi).length ≤ maxNativeArenaBytes :=
    Nat.le_trans (le_sum_of_mem hmap) (Nat.le_trans (Nat.le_add_right _ _) hsum)
  refine ⟨of_decide_eq_true (List.all_eq_true.mp hall8 _ hmem),
    Nat.le_trans hleMax (by unfold maxNativeArenaBytes; decide), ?_⟩
  rw [Array.getElem?_eq_getElem hi]; rfl

private theorem unpack_arena4 {abi : NativeAbiExt} {ins : NativeInputs}
    {inBufs : List (BitVec 64 × List UInt8)}
    (hdomExt : nativeArenaDomExt abi maxNativeArenaBytes ins = true)
    (hsz : ins.size = 4)
    (hall8 : ins.toList.all (fun bs => decide (8 ≤ bs.length)) = true)
    (hin : ArenaMatchesInputs inBufs ins) :
    ∃ p0 p1 p2 p3 b0 b1 b2 b3 F_in,
      inBufs = [(p0, b0), (p1, b1), (p2, b2), (p3, b3)] ∧
      ins[0]?.getD [] = b0 ∧ ins[1]?.getD [] = b1 ∧
      ins[2]?.getD [] = b2 ∧ ins[3]?.getD [] = b3 ∧
      arenaMem inBufs = (cell64 p0 (word64OfBytes b0) ⋆ cell64 p1 (word64OfBytes b1) ⋆
        cell64 p2 (word64OfBytes b2) ⋆ cell64 p3 (word64OfBytes b3) ⋆ F_in) := by
  have hlenIn : inBufs.length = 4 := hin.1.trans hsz
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, _ | ⟨⟨p3, b3⟩, _ | _⟩⟩⟩⟩ <;>
    try (simp at hlenIn)
  have hb0 : b0 = ins[0]'(by omega) := hin.2 0 (by omega)
  have hb1 : b1 = ins[1]'(by omega) := hin.2 1 (by omega)
  have hb2 : b2 = ins[2]'(by omega) := hin.2 2 (by omega)
  have hb3 : b3 = ins[3]'(by omega) := hin.2 3 (by omega)
  subst hb0 hb1 hb2 hb3
  obtain ⟨h8_0, hl0, hg0⟩ := input_bounds_at hdomExt hall8 0 (by omega)
  obtain ⟨h8_1, hl1, hg1⟩ := input_bounds_at hdomExt hall8 1 (by omega)
  obtain ⟨h8_2, hl2, hg2⟩ := input_bounds_at hdomExt hall8 2 (by omega)
  obtain ⟨h8_3, hl3, hg3⟩ := input_bounds_at hdomExt hall8 3 (by omega)
  refine ⟨p0, p1, p2, p3, _, _, _, _,
    Eq (((ins[0]'(by omega)).drop 8).At (p0 + 8#64)) ⋆
    Eq (((ins[1]'(by omega)).drop 8).At (p1 + 8#64)) ⋆
    Eq (((ins[2]'(by omega)).drop 8).At (p2 + 8#64)) ⋆
    Eq (((ins[3]'(by omega)).drop 8).At (p3 + 8#64)),
    rfl, hg0, hg1, hg2, hg3, ?_⟩
  dsimp only [arenaMem]
  rw [eq_At_split_cell64 p0 h8_0 hl0, eq_At_split_cell64 p1 h8_1 hl1,
      eq_At_split_cell64 p2 h8_2 hl2, eq_At_split_cell64 p3 h8_3 hl3]
  sep_perm

/-! ## 4. Target-Generic Certificate & `RoStackNativeSem` Lifting Theorems -/

public section

theorem ic5Tables_nonempty :
    ∀ tbl ∈ ic5Tables, ∀ f ∈ tbl.targets, f.isEmpty = false := by
  intro tbl htbl f hf
  simp only [ic5Tables, List.mem_cons, List.not_mem_nil, or_false] at htbl
  rcases htbl with rfl | rfl | rfl <;>
    (simp only [evp_aead_seal_scatter_tbl, evp_aead_open_gather_tbl, ec_method_mul_tbl,
       List.mem_cons, List.not_mem_nil, or_false] at hf;
     rcases hf with rfl | rfl <;> rfl)

theorem ic5_cert_bound_le {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCertTablesStack T L lt hcl ic5Module ic5Tables [] [] 0 2048)
    {f : Fn} (hf : f ∈ ic5Module.fns) :
    cert.bound f.name ≤ maxNativeStack :=
  Nat.le_trans (cert.bound_le_max hf) (by unfold maxNativeStack; decide)

theorem ic5_emitTables_infix_of_cert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCertTablesStack T L lt hcl ic5Module ic5Tables [] [] 0 2048) :
    ∃ k₀, (emitTables T.toIsa ic5Tables).IsInfixAt cert.code k₀ := by
  have hcm := cert.compile_eq
  dsimp only [compileModuleTablesStack] at hcm
  cases haux : compileModuleTablesStackAux T.toIsa lt T.frame.raBytes [] [] 0 ic5Tables
      ic5Module.fns cert.hints with
  | error _ => rw [haux] at hcm; cases hcm
  | ok res =>
    rcases res with ⟨cs, bs⟩
    rw [haux] at hcm
    injection hcm with hpair
    injection hpair with hcode _
    exact ⟨cs.length, [], by rw [List.append_nil, ← hcode, List.drop_left]⟩

theorem ic5_fnSpecRoStack_of_cert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (hfs : FrameStackOk T) (h64 : lt.legalSig [i64] = [i64])
    (cert : LinkedCertTablesStack T L lt hcl ic5Module ic5Tables [] [] 0 2048)
    (h : T.mach.Host) (ro : RoState)
    (hinf : cert.code.IsInfixAt (T.mach.prog h) 0)
    (hu : T.LabelsUnique h) (htables : T.TablesOk h ic5Tables)
    {f : Fn} (hf : f ∈ ic5Module.fns) :
    T.FnSpecRoStack h ro f.name (ic5Env f.name f.as f.rs) (cert.bound f.name) 0 := by
  obtain ⟨has, hrs, hnoex⟩ := ic5_fn_legal_and_noExit h64 hf
  exact (cert.fnSpecRoStack_noExit_id hfs h ro ic5Env 0 hinf hu
    ic5Module_acyclic ic5Module_wf ic5Module_wp htables hf has hrs hnoex).2

/-- Closed `RoStackNativeSem` specification for 13-arg `EVP_AEAD::seal_scatter` (`<= std3`). -/
theorem ic5_seal_scatter_spec_of {sem : RoStackNativeSem} {img : RoCodeImage}
    (hlift : Ic5EntryLift sem img) (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack sem (sealScatterDom ctxTag)
      "bssl_aead_seal_scatter_dispatch" (sealScatterAbi ctxTag) (sealScatterPost ctxTag) := by
  refine hlift (f := bsslAeadSealScatterDispatchFn) (by simp [ic5Module]) rfl rfl rfl
    (by show 8 * (13 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1) ?_
  intro ins hdom inBufs scrBufs hin hscr m harena
  simp only [sealScatterDom, slice8Dom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
  obtain ⟨p0, p1, p2, p3, b0, b1, b2, b3, F_in, rfl, hg0, hg1, hg2, hg3, hInEq⟩ :=
    unpack_arena4 hdomExt hsz hall8 hin
  have hlenScr : scrBufs.length = 3 := hscr.1
  rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | ⟨⟨s1, sb1⟩, _ | ⟨⟨s2, sb2⟩, _ | _⟩⟩⟩ <;>
    try (simp at hlenScr)
  have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 3; decide)
  have hsb1 : sb1 = List.replicate 16 0 := hscr.2 1 (by show 1 < 3; decide)
  have hsb2 : sb2 = List.replicate 8 0 := hscr.2 2 (by show 2 < 3; decide)
  subst hsb0 hsb1 hsb2
  rw [hInEq] at harena
  dsimp only [arenaMem] at harena
  rw [eq_At_split_cell64 s1 (by decide) (by decide),
      cell64_zero_of_replicate8 s0, cell64_zero_of_replicate8 s2,
      show word64OfBytes (List.replicate 16 (0 : UInt8)) = 0#64 from rfl] at harena
  let F := F_in ⋆ Eq (((List.replicate 16 (0 : UInt8)).drop 8).At (s1 + 8#64))
  have hmSep : (cell64 s0 0#64 ⋆ cell64 s1 0#64 ⋆ cell64 s2 0#64 ⋆
      cell64 p0 (word64OfBytes b0) ⋆ cell64 p1 (word64OfBytes b1) ⋆
      cell64 p2 (word64OfBytes b2) ⋆ cell64 p3 (word64OfBytes b3) ⋆ F) m := by
    dsimp only [F]; fperm harena
  suffices hSpec : ∀ (isChacha : Bool), (ctxTag == 1) = isChacha →
      sealScatterSpec isChacha
        (nativeArgs [(p0, b0), (p1, b1), (p2, b2), (p3, b3)]
          [(s0, List.replicate 8 0), (s1, List.replicate 16 0), (s2, List.replicate 8 0)]
          (sealScatterAbi ctxTag).args.toList)
        m (fun rets m' => ∃ outs,
          ArenaReadsOuts m'
            [(s0, List.replicate 8 0), (s1, List.replicate 16 0), (s2, List.replicate 8 0)]
            (sealScatterAbi ctxTag).outs outs ∧
          sealScatterPost ctxTag ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False) by
    rcases hctx with rfl | rfl
    · exact Or.inl ⟨rfl, hSpec false rfl⟩
    · exact Or.inr ⟨rfl, hSpec true rfl⟩
  intro isChacha hcc
  refine ⟨0#64, 0#64, 0#64, word64OfBytes b0, word64OfBytes b1, word64OfBytes b2,
    word64OfBytes b3, F, hmSep, fun m' hm' => ?_⟩
  let ct := sealScatterCt (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
  let tag := sealScatterTag isChacha (word64OfBytes b0) (word64OfBytes b1) (word64OfBytes b2)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b2.length)
    (word64OfBytes b3) (BitVec.ofNat 64 b3.length) (BitVec.ofNat 64 b0.length)
    16#64 ctxTag.toBitVec
  have hO : (cell64 s0 ct ⋆ (cell64 s1 tag ⋆ cell64 s2 16#64 ⋆ cell64 p0 (word64OfBytes b0) ⋆
      cell64 p1 (word64OfBytes b1) ⋆ cell64 p2 (word64OfBytes b2) ⋆
      cell64 p3 (word64OfBytes b3) ⋆ F)) m' := by fperm hm'
  have hT : (cell64 s1 tag ⋆ (cell64 s0 ct ⋆ cell64 s2 16#64 ⋆ cell64 p0 (word64OfBytes b0) ⋆
      cell64 p1 (word64OfBytes b1) ⋆ cell64 p2 (word64OfBytes b2) ⋆
      cell64 p3 (word64OfBytes b3) ⋆ F)) m' := by fperm hm'
  have hL : (cell64 s2 16#64 ⋆ (cell64 s0 ct ⋆ cell64 s1 tag ⋆ cell64 p0 (word64OfBytes b0) ⋆
      cell64 p1 (word64OfBytes b1) ⋆ cell64 p2 (word64OfBytes b2) ⋆
      cell64 p3 (word64OfBytes b3) ⋆ F)) m' := by fperm hm'
  refine ⟨#[Int.toBytes 8 ct.toInt, Int.toBytes 8 tag.toInt, Int.toBytes 8 (16#64).toInt],
    ⟨rfl, fun k hk => ?_⟩, ?_⟩
  · rcases k with _ | _ | _ | k
    · exact loadBytes_cell64 hO
    · exact loadBytes_cell64 hT
    · exact loadBytes_cell64 hL
    · change k + 3 < 3 at hk; omega
  · dsimp only [sealScatterPost]
    rw [hg0, hg1, hg2, hg3, hcc]
    exact ⟨rfl, rfl⟩

/-- Closed `RoStackNativeSem` specification for 10-arg `EVP_AEAD::open_gather` (`<= std3`). -/
theorem ic5_open_gather_spec_of {sem : RoStackNativeSem} {img : RoCodeImage}
    (hlift : Ic5EntryLift sem img) (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack sem (openGatherDom ctxTag)
      "bssl_aead_open_gather_dispatch" (openGatherAbi ctxTag) (openGatherPost ctxTag) := by
  refine hlift (f := bsslAeadOpenGatherDispatchFn) (by simp [ic5Module]) rfl rfl rfl
    (by show 8 * (10 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1) ?_
  intro ins hdom inBufs scrBufs hin hscr m harena
  simp only [openGatherDom, slice8Dom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
  obtain ⟨p0, p1, p2, p3, b0, b1, b2, b3, F, rfl, hg0, hg1, hg2, hg3, hInEq⟩ :=
    unpack_arena4 hdomExt hsz hall8 hin
  have hlenScr : scrBufs.length = 1 := hscr.1
  rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | _⟩ <;> try (simp at hlenScr)
  have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
  subst hsb0
  rw [hInEq] at harena
  dsimp only [arenaMem] at harena
  rw [cell64_zero_of_replicate8 s0] at harena
  have hmSep : (cell64 s0 0#64 ⋆ cell64 p0 (word64OfBytes b0) ⋆ cell64 p1 (word64OfBytes b1) ⋆
      cell64 p2 (word64OfBytes b2) ⋆ cell64 p3 (word64OfBytes b3) ⋆ F) m := by
    fperm harena
  suffices hSpec : ∀ (isChacha : Bool), (ctxTag == 1) = isChacha →
      openGatherSpec isChacha
        (nativeArgs [(p0, b0), (p1, b1), (p2, b2), (p3, b3)]
          [(s0, List.replicate 8 0)] (openGatherAbi ctxTag).args.toList)
        m (fun rets m' => ∃ outs,
          ArenaReadsOuts m' [(s0, List.replicate 8 0)] (openGatherAbi ctxTag).outs outs ∧
          openGatherPost ctxTag ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False) by
    rcases hctx with rfl | rfl
    · exact Or.inl ⟨rfl, hSpec false rfl⟩
    · exact Or.inr ⟨rfl, hSpec true rfl⟩
  intro isChacha hcc
  refine ⟨0#64, word64OfBytes b0, word64OfBytes b1, word64OfBytes b2, word64OfBytes b3,
    F, hmSep, fun m' hm' => ?_⟩
  let pt := openGatherPt (word64OfBytes b0) (word64OfBytes b1)
    (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b0.length)
  have hO : (cell64 s0 pt ⋆ (cell64 p0 (word64OfBytes b0) ⋆ cell64 p1 (word64OfBytes b1) ⋆
      cell64 p2 (word64OfBytes b2) ⋆ cell64 p3 (word64OfBytes b3) ⋆ F)) m' := by fperm hm'
  refine ⟨_, ArenaReadsOuts.singleton (loadBytes_cell64 hO), ?_⟩
  dsimp only [openGatherPost, nativeArgs, evalNativeArg, List.getD, openGatherAbi]
  rw [hg0, hg1, hg2, hg3, hcc]
  exact ⟨rfl, rfl⟩

/-- Closed `RoStackNativeSem` specification for 7-arg `EC_METHOD::mul` (`<= std3`). -/
theorem ic5_ec_method_mul_spec_of {sem : RoStackNativeSem} {img : RoCodeImage}
    (hlift : Ic5EntryLift sem img) (vtableTag group gScalar pScalar ctx : UInt64)
    (hvt : vtableTag = 0 ∨ vtableTag = 1) :
    img.SpecStack sem (ecMethodMulDom vtableTag group gScalar pScalar ctx)
      "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      (ecMethodMulPost vtableTag group gScalar pScalar ctx) := by
  refine hlift (f := bsslEcMethodMulDispatchFn) (by simp [ic5Module]) rfl rfl rfl
    (by show 8 * (7 - 6) ≤ maxNativeArenaBytes; unfold maxNativeArenaBytes; decide)
    (fun ins hdom => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1) ?_
  intro ins hdom inBufs scrBufs hin hscr m harena
  simp only [ecMethodMulDom, slice8Dom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨hdomExt, hsz⟩, hall8⟩ := hdom
  have hlenIn : inBufs.length = 1 := hin.1.trans hsz
  have hlenScr : scrBufs.length = 1 := hscr.1
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | _⟩ <;> try (simp at hlenIn)
  rcases scrBufs with _ | ⟨⟨s0, sb0⟩, _ | _⟩ <;> try (simp at hlenScr)
  have hb0 : b0 = ins[0]'(by omega) := hin.2 0 (by omega)
  have hsb0 : sb0 = List.replicate 8 0 := hscr.2 0 (by show 0 < 1; decide)
  subst hb0 hsb0
  obtain ⟨h8_0, hl0, hg0⟩ := input_bounds_at hdomExt hall8 0 (by omega)
  let F := Eq (((ins[0]'(by omega)).drop 8).At (p0 + 8#64))
  dsimp only [arenaMem] at harena
  rw [eq_At_split_cell64 p0 h8_0 hl0, cell64_zero_of_replicate8 s0] at harena
  have hmSep : (cell64 s0 0#64 ⋆ cell64 p0 (word64OfBytes (ins[0]'(by omega))) ⋆ F) m := by
    dsimp only [F]; fperm harena
  suffices hSpec : ∀ (isP384 : Bool), (vtableTag == 1) = isP384 →
      ecMethodMulSpec isP384
        (nativeArgs [(p0, ins[0]'(by omega))] [(s0, List.replicate 8 0)]
          (ecMethodMulAbi vtableTag group gScalar pScalar ctx).args.toList)
        m (fun rets m' => ∃ outs,
          ArenaReadsOuts m' [(s0, List.replicate 8 0)]
            (ecMethodMulAbi vtableTag group gScalar pScalar ctx).outs outs ∧
          ecMethodMulPost vtableTag group gScalar pScalar ctx ins ⟨rets.1, outs⟩)
        (fun _ _ _ _ => False) by
    rcases hvt with rfl | rfl
    · exact Or.inl ⟨rfl, hSpec false rfl⟩
    · exact Or.inr ⟨rfl, hSpec true rfl⟩
  intro isP384 hcc
  refine ⟨0#64, word64OfBytes (ins[0]'(by omega)), F, hmSep, fun m' hm' => ?_⟩
  let res := ecMethodMulRes isP384 (word64OfBytes (ins[0]'(by omega)))
    pScalar.toBitVec gScalar.toBitVec group.toBitVec ctx.toBitVec vtableTag.toBitVec
  have hO : (cell64 s0 res ⋆ (cell64 p0 (word64OfBytes (ins[0]'(by omega))) ⋆ F)) m' := by
    fperm hm'
  refine ⟨_, ArenaReadsOuts.singleton (loadBytes_cell64 hO), ?_⟩
  dsimp only [ecMethodMulPost, nativeArgs, evalNativeArg, List.getD, ecMethodMulAbi]
  rw [hg0, hcc]
  exact ⟨rfl, rfl⟩

/-- Operational totality witness across all 3 BoringSSL arities (13, 10, and 7 args) and both
dispatch arms each (`<= std3`). -/
theorem ic5_all_returns_of {sem : RoStackNativeSem} {img : RoCodeImage}
    (hlift : Ic5EntryLift sem img) : Ic5AllReturnsProp sem img :=
  ⟨RoCodeImage.total_of_spec_stack (ic5_seal_scatter_spec_of hlift 0 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack (ic5_seal_scatter_spec_of hlift 1 (Or.inr rfl)) (by decide),
   RoCodeImage.total_of_spec_stack (ic5_open_gather_spec_of hlift 0 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack (ic5_open_gather_spec_of hlift 1 (Or.inr rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
     (ic5_ec_method_mul_spec_of hlift 0 7 11 13 19 (Or.inl rfl)) (by decide),
   RoCodeImage.total_of_spec_stack
     (ic5_ec_method_mul_spec_of hlift 1 7 11 13 19 (Or.inr rfl)) (by decide)⟩

end

#assert_std3 ic5Module_ok
#assert_std3 ic5_seal_scatter_spec_of
#assert_std3 ic5_open_gather_spec_of
#assert_std3 ic5_ec_method_mul_spec_of
#assert_std3 ic5_all_returns_of

end LeanQbeTest.T.Ic5StackArgsDualCommon
