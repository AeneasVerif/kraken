/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Det.RelocBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Det.Reloc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack 8B-Aligned Relocation Semantics, `V_mid`, & `NativeBinAlignedSlabIndep` Bridge
(`SingleFile/UnivNativeBinSlabIndepBase`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`) zero-slack relocation foundation for proving universal
`NativeBinAlignedSlabIndep` across all 6 verified native binaries in `multi6VerifiedBins`:

1. **Universal `NativeBinAlignedSlabIndep` Bridges:**
   - `nativeBinAlignedSlabIndep_of_wp_const`: lifts any placement-polymorphic `Func.wp` pinning a
     constant return code `rc` directly into `NativeBinAlignedSlabIndep`.
   - `nativeBinAlignedSlabIndep_of_interp_reloc`: lifts pairwise `interpFn` return-code agreement
     between canonical `(qbe3P0, qbe3P1, qbe3P2)` and arbitrary non-null 8B-aligned non-wrapping
     `(p0, p1, p2)` + `Qbe3WpSingleton` into `∃ rc, NativeBinAlignedSlabIndep bin b0 b1 workCap rc`.
2. **Zero-Slack 8B-Aligned Relocation Semantics (`ZSReloc`):**
   - `ZSCellKind`, `ZSFieldRange`, `ZSStructDesc`, `ZSRegionSpec`, `ZSCfg` (requiring ONLY
     `align8 : Bool` and zero-slack `base.toNat + size < 2^64` matching `ArenaNoWrap`!).
   - `ZSScalInfo`, `ZSPtrBnd` (incl. zero-slack `.room k` and no-wrap-back `.tail h hi`),
     `ZSRKind` (incl. `.shiftedBase r h` for zero-carve workspace base pointers), `ZSSig`.
   - `ZSValidPlacement`, `ZSValidPair`, `ZSGoodPair`, and constructive pigeonhole
     `ZSGoodPair.exists_mid` (`A = 2^40`, `k ∈ 1..2000`, `N ≤ 16`) producing a completely
     disjoint intermediate placement `ρ_mid` that additionally satisfies `64 ∣ base` and
     `base + size + 2^40 < 2^64`.
   - `ZSScalRel`, `ZSPtrBndRel`, `ZSValRel`, `ZSTupValRel`, `ZSMemRel`, `zsRelocVal`,
     `zsRelocTup`, `zsRelocMem` with symmetry, transitivity, and explicit `V_mid` relocation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivNativeBinSlabIndepBase leaked arch imports: {arch.toList}"

/-! ## 1. Universal `NativeBinAlignedSlabIndep` Bridges -/

public section

private theorem fn_eq_of_mem_nodup_zs : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hg') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hf') hnd.1
    · exact fn_eq_of_mem_nodup_zs hnd.2 hf' hg' hnm

private theorem fn_body_eq_of_mem_nodup {M : Module} (hnd : M.namesNodup)
    {fn : Sym} {as rs : List Ty} {b₁ b₂ : Func as rs}
    (h1 : (⟨fn, as, rs, b₁⟩ : Fn) ∈ M.fns) (h2 : (⟨fn, as, rs, b₂⟩ : Fn) ∈ M.fns) :
    b₁ = b₂ := by
  have hndF : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have hfnEq := fn_eq_of_mem_nodup_zs hndF h1 h2 rfl
  cases hfnEq
  rfl

/-- Lift a placement-polymorphic `Func.wp` pinning a constant return code `rc` under ANY
`ModuleOk Γ bin.unit.mod` directly into `NativeBinAlignedSlabIndep`. -/
theorem nativeBinAlignedSlabIndep_of_wp_const {bin : VerifiedNativeBin}
    {b0 b1 : ByteArray} {workCap : Nat} {rc : UInt64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    {Γ : Env} (hMod : ModuleOk Γ bin.unit.mod)
    {body : Func qbe3Sig [i64]} (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (hall : ∀ (p0 p1 p2 : BitVec 64) (m : Mem 64),
      p0 ≠ 0#64 → p1 ≠ 0#64 → p2 ≠ 0#64 → p2.toNat % 8 = 0 →
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                   (p2, (zeroByteArray workCap).data.toList)] →
      (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
       bytes p2 (zeroByteArray workCap).data.toList) m →
      Func.wp Γ body
        (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
         p2, BitVec.ofNat 64 workCap, ()) m
        (fun rets _ => rets.1 = rc.toBitVec)
        (fun _ _ _ _ => False)) :
    NativeBinAlignedSlabIndep bin b0 b1 workCap rc :=
  ⟨hfit, Γ, body, hMod, hmem, hall⟩

/-- Extract a concrete terminating `interpFn` run on canonical `(qbe3P0, qbe3P1, qbe3P2)` from
`Qbe3WpSingleton`. -/
theorem qbe3WpSingleton_exists_interpFn {bin : VerifiedNativeBin}
    {b0 b1 : ByteArray} {workCap : Nat}
    {body : Func qbe3Sig [i64]} (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) :
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    ∃ (fuel : Nat) (rc : UInt64) (m' : Mem 64),
      interpFn bin.unit.mod fuel ⟨bin.fn, qbe3Sig, [i64], body⟩
        (qbe3Args b0 b1 (zeroByteArray workCap))
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc.toBitVec, ()) m' := by
  obtain ⟨out, _, _, hfit', Γ, body', hMod, hmem', hwpBody⟩ := hwp
  have hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size] at hfit'
  have hbeq : body' = body := fn_body_eq_of_mem_nodup hMod.nodup hmem' hmem
  cases hbeq
  haveI : ModuleNoStackAlloc bin.unit.mod := ModuleNoStackAlloc.of_opsDet bin.opsDet
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := hMod.fnsOk pre ⟨bin.fn, qbe3Sig, [i64], body⟩ post' hsplit
  have hwpMod : Func.wp (Env.ofModule bin.unit.mod Γ) body
      (qbe3Args b0 b1 (zeroByteArray workCap))
      (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun rets m' => ∃ out' : Qbe3Out,
        qbe3ReadOut b0 b1 (zeroByteArray workCap) rets m' = some out' ∧ out' = out)
      (fun _ _ _ _ => False) := by
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwpBody
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [bin.externs_nil] at he
  obtain ⟨fuel, rets, m', hrun, out', hread, houtEq⟩ :=
    interpFn_terminates_of_wp hMod bin.externs_nil hmem hwpMod
  rw [houtEq] at hread
  have hrc : rets = (out.1.toBitVec, ()) := by
    unfold qbe3ReadOut at hread
    cases h0 : m'.loadBytes qbe3P0 b0.size <;>
      cases h1 : m'.loadBytes (qbe3P1 b0) b1.size <;>
      cases h2 : m'.loadBytes (qbe3P2 b0 b1) (zeroByteArray workCap).size <;>
      simp only [h0, h1, h2] at hread
    · cases hread
    · cases hread
    · cases hread
    · cases hread
    · cases hread
    · cases hread
    · cases hread
    · have h1eq := congrArg Prod.fst (Option.some.inj hread)
      have hbv : rets.1 = out.1.toBitVec := by
        rw [← h1eq]
      rcases rets with ⟨r0, ⟨⟩⟩
      exact congrArg (·, ()) hbv
  rw [hrc] at hrun
  exact ⟨hfit, fuel, out.1, m', hrun⟩

/-- Universal `NativeBinAlignedSlabIndep` bridge from pairwise `interpFn` return-code agreement
between canonical `qbe3` placement and arbitrary non-null 8B-aligned non-wrapping `(p0, p1, p2)`.
-/
theorem nativeBinAlignedSlabIndep_of_interp_reloc {bin : VerifiedNativeBin}
    {b0 b1 : ByteArray} {workCap : Nat}
    {body : Func qbe3Sig [i64]} (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
    (hreloc : ∀ (p0 p1 p2 : BitVec 64) (m : Mem 64),
      p0 ≠ 0#64 → p1 ≠ 0#64 → p2 ≠ 0#64 → p2.toNat % 8 = 0 →
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                   (p2, (zeroByteArray workCap).data.toList)] →
      (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
       bytes p2 (zeroByteArray workCap).data.toList) m →
      ∀ (fuel₁ : Nat) (rc : BitVec 64) (m₁' : Mem 64),
        interpFn bin.unit.mod fuel₁ ⟨bin.fn, qbe3Sig, [i64], body⟩
          (qbe3Args b0 b1 (zeroByteArray workCap))
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc, ()) m₁' →
        ∃ (fuel₂ : Nat) (m₂' : Mem 64),
          interpFn bin.unit.mod fuel₂ ⟨bin.fn, qbe3Sig, [i64], body⟩
            (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
             p2, BitVec.ofNat 64 workCap, ()) m = .ok (rc, ()) m₂') :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc := by
  obtain ⟨hfit, fuel₁, rc, m₁', hrun₁⟩ := qbe3WpSingleton_exists_interpFn hmem hwp
  have hwf : body.Wf := bin.unit.modOk.wf_mem hmem
  refine ⟨rc, hfit, Env.orRun bin.unit.env bin.unit.mod, body,
    bin.unit.modOk.orRun bin.opsDet, hmem, ?_⟩
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm
  obtain ⟨fuel₂, m₂', hrun₂⟩ :=
    hreloc p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc.toBitVec m₁' hrun₁
  have hrun_ok : runEnv bin.unit.mod bin.fn qbe3Sig [i64]
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m
      (fun rets _ => rets.1 = rc.toBitVec) (fun _ _ _ _ => False) :=
    ⟨body, fuel₂, .ok (rc.toBitVec, ()) m₂',
      lookupFn_of_mem bin.unit.modOk.nodup hmem, hrun₂, (fun hc => by cases hc), rfl⟩
  exact runEnv_wp_of_mem bin.unit.modOk.nodup bin.opsDet
    (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf _ m _ _ hrun_ok

end

/-! ## 2. Zero-Slack 8B-Aligned Region Configuration & Relocation Kinds -/

@[expose] public section

/-- Semantic classification of an 8-byte aligned slot `[8*q, 8*q + 8)` in a zero-slack struct. -/
inductive ZSCellKind where
  /-- Eight pure scalar bytes (bit-identical across placements). -/
  | scal
  /-- Non-null 8-byte pointer into region `r` (`bnd = true` ⇒ `0 ≤ off ≤ size r`). -/
  | ptr (r : RegionId) (bnd : Bool := false)
  /-- Nullable 8-byte bounded pointer into region `r` (`0` or `0 ≤ off ≤ size r`). -/
  | optPtr (r : RegionId)
  /-- Nullable or offset 8-byte pointer into region `r` (`v₁ = v₂ ∨ v₂ = v₁ + δ_r`). -/
  | optPtrOff (r : RegionId)
  /-- Shifted base pointer `base r - h` (with `h < base r`) for zero-carve allocators/headers. -/
  | shiftedBase (r : RegionId) (h : Nat)
  /-- Immutable shifted capacity scalar `h + size r` paired with `shiftedBase r h`. -/
  | shiftedCap (r : RegionId) (h : Nat)
  /-- Scalar-tail pointer inside region `r` with `h ≤ off ≤ hi` (`hi < 2^63`). -/
  | tailPtr (r : RegionId) (h hi : Nat)
  /-- Exact-offset non-null header pointer `base r + off` inside region `r`. -/
  | hdrPtr (r : RegionId) (off : Nat)
  deriving Inhabited

def ZSCellKind.beq : ZSCellKind → ZSCellKind → Bool
  | .scal, .scal => true
  | .ptr r1 b1, .ptr r2 b2 => r1 == r2 && b1 == b2
  | .optPtr r1, .optPtr r2 => r1 == r2
  | .optPtrOff r1, .optPtrOff r2 => r1 == r2
  | .shiftedBase r1 h1, .shiftedBase r2 h2 => r1 == r2 && h1 == h2
  | .shiftedCap r1 h1, .shiftedCap r2 h2 => r1 == r2 && h1 == h2
  | .tailPtr r1 h1 hi1, .tailPtr r2 h2 hi2 => r1 == r2 && h1 == h2 && hi1 == hi2
  | .hdrPtr r1 o1, .hdrPtr r2 o2 => r1 == r2 && o1 == o2
  | _, _ => false

theorem ZSCellKind.beq_self : (a : ZSCellKind) → a.beq a = true
  | .scal => rfl
  | .ptr _ _ | .optPtr _ | .optPtrOff _ | .shiftedBase _ _ | .shiftedCap _ _
  | .tailPtr _ _ _ | .hdrPtr _ _ => by
    simp [ZSCellKind.beq]

theorem ZSCellKind.eq_of_beq : (a b : ZSCellKind) → a.beq b = true → a = b
  | .scal, .scal, _ => rfl
  | .ptr _ _, .ptr _ _, h => by simp [ZSCellKind.beq] at h; rw [h.1, h.2]
  | .optPtr _, .optPtr _, h => by simp [ZSCellKind.beq] at h; rw [h]
  | .optPtrOff _, .optPtrOff _, h => by simp [ZSCellKind.beq] at h; rw [h]
  | .shiftedBase _ _, .shiftedBase _ _, h => by simp [ZSCellKind.beq] at h; rw [h.1, h.2]
  | .shiftedCap _ _, .shiftedCap _ _, h => by simp [ZSCellKind.beq] at h; rw [h.1, h.2]
  | .tailPtr _ _ _, .tailPtr _ _ _, h => by
    simp [ZSCellKind.beq] at h; rw [h.1.1, h.1.2, h.2]
  | .hdrPtr _ _, .hdrPtr _ _, h => by simp [ZSCellKind.beq] at h; rw [h.1, h.2]
  | .scal, .ptr _ _, h | .scal, .optPtr _, h | .scal, .optPtrOff _, h
  | .scal, .shiftedBase _ _, h
  | .scal, .shiftedCap _ _, h | .scal, .tailPtr _ _ _, h | .scal, .hdrPtr _ _, h
  | .ptr _ _, .scal, h | .ptr _ _, .optPtr _, h | .ptr _ _, .optPtrOff _, h
  | .ptr _ _, .shiftedBase _ _, h
  | .ptr _ _, .shiftedCap _ _, h | .ptr _ _, .tailPtr _ _ _, h | .ptr _ _, .hdrPtr _ _, h
  | .optPtr _, .scal, h | .optPtr _, .ptr _ _, h | .optPtr _, .optPtrOff _, h
  | .optPtr _, .shiftedBase _ _, h
  | .optPtr _, .shiftedCap _ _, h | .optPtr _, .tailPtr _ _ _, h | .optPtr _, .hdrPtr _ _, h
  | .optPtrOff _, .scal, h | .optPtrOff _, .ptr _ _, h | .optPtrOff _, .optPtr _, h
  | .optPtrOff _, .shiftedBase _ _, h | .optPtrOff _, .shiftedCap _ _, h
  | .optPtrOff _, .tailPtr _ _ _, h | .optPtrOff _, .hdrPtr _ _, h
  | .shiftedBase _ _, .scal, h | .shiftedBase _ _, .ptr _ _, h | .shiftedBase _ _, .optPtr _, h
  | .shiftedBase _ _, .optPtrOff _, h | .shiftedBase _ _, .shiftedCap _ _, h
  | .shiftedBase _ _, .tailPtr _ _ _, h
  | .shiftedBase _ _, .hdrPtr _ _, h
  | .shiftedCap _ _, .scal, h | .shiftedCap _ _, .ptr _ _, h | .shiftedCap _ _, .optPtr _, h
  | .shiftedCap _ _, .optPtrOff _, h | .shiftedCap _ _, .shiftedBase _ _, h
  | .shiftedCap _ _, .tailPtr _ _ _, h
  | .shiftedCap _ _, .hdrPtr _ _, h
  | .tailPtr _ _ _, .scal, h | .tailPtr _ _ _, .ptr _ _, h | .tailPtr _ _ _, .optPtr _, h
  | .tailPtr _ _ _, .optPtrOff _, h | .tailPtr _ _ _, .shiftedBase _ _, h
  | .tailPtr _ _ _, .shiftedCap _ _, h
  | .tailPtr _ _ _, .hdrPtr _ _, h
  | .hdrPtr _ _, .scal, h | .hdrPtr _ _, .ptr _ _, h | .hdrPtr _ _, .optPtr _, h
  | .hdrPtr _ _, .optPtrOff _, h | .hdrPtr _ _, .shiftedBase _ _, h
  | .hdrPtr _ _, .shiftedCap _ _, h
  | .hdrPtr _ _, .tailPtr _ _ _, h => by
    cases h

@[instance_reducible] instance instDecidableEqZSCellKind : DecidableEq ZSCellKind :=
  decEqOfBeq ZSCellKind.beq ZSCellKind.beq_self ZSCellKind.eq_of_beq

/-- Scalar field value-range invariant on bytes `[off, off + width)` of a struct block. -/
structure ZSFieldRange where
  off : Nat
  width : Nat
  lo : Nat
  hi : Nat
  deriving Inhabited, DecidableEq

/-- Layout of a typed struct prefix (`ptrCells` keyed by 8-byte slot index `q = off / 8`). -/
structure ZSStructDesc where
  size : Nat
  ptrCells : Trie ZSCellKind := .empty
  fieldRanges : List ZSFieldRange := []
  deriving Inhabited, DecidableEq

/-- Kind of 8-byte slot `q` in `sd`; out-of-range slots are always `.scal`. -/
def ZSStructDesc.slotKind (sd : ZSStructDesc) (q : Nat) : ZSCellKind :=
  if 8 * q + 8 ≤ sd.size then (sd.ptrCells.find? q).getD .scal else .scal

/-- True iff 8-byte slot `q` holds pure scalar bytes (including `shiftedCap` scalars!). -/
def ZSStructDesc.isPureScalarSlot (sd : ZSStructDesc) (q : Nat) : Bool :=
  match sd.slotKind q with
  | .scal | .shiftedCap _ _ => true
  | _ => false

/-- True iff byte offset `off` inside a region with struct prefix `sd` is byte-identical across
placements. -/
def ZSStructDesc.isScalarByte (sd : ZSStructDesc) (off : Nat) : Bool :=
  if off < sd.size then sd.isPureScalarSlot (off / 8) else true

/-- Specification of a single zero-slack memory region (`align8 = true` ⇒ `base % 8 = 0`). -/
structure ZSRegionSpec where
  align8 : Bool := false
  struct? : Option ZSStructDesc := none
  deriving Inhabited, DecidableEq

/-- Static zero-slack region configuration. -/
structure ZSCfg where
  regions : List ZSRegionSpec
  deriving Inhabited, DecidableEq

def ZSCfg.numRegions (cfg : ZSCfg) : Nat := cfg.regions.length

def ZSCfg.regionSpec (cfg : ZSCfg) (r : RegionId) : ZSRegionSpec :=
  (listGet? cfg.regions r).getD default

def ZSCfg.align8 (cfg : ZSCfg) (r : RegionId) : Bool :=
  (cfg.regionSpec r).align8

def ZSCfg.struct? (cfg : ZSCfg) (r : RegionId) : Option ZSStructDesc :=
  (cfg.regionSpec r).struct?

def ZSCfg.isScalarRegion (cfg : ZSCfg) (r : RegionId) : Bool :=
  (cfg.struct? r).isNone

def ZSCfg.isScalarByte (cfg : ZSCfg) (r : RegionId) (off : Nat) : Bool :=
  match cfg.struct? r with
  | none => true
  | some sd => sd.isScalarByte off

/-- Check that every declared `fieldRanges` entry covers only pure-scalar bytes of `sd`. -/
def ZSCfg.fieldRangesScalar (cfg : ZSCfg) : Bool :=
  cfg.regions.all fun rs =>
    match rs.struct? with
    | none => true
    | some sd =>
      sd.fieldRanges.all fun fr =>
        (List.range fr.width).all fun i => sd.isScalarByte (fr.off + i)

/-- True iff no struct region in `cfg` contains an `.optPtrOff` cell (guaranteeing full
`ZSMemRel.trans` across arbitrary placements). -/
def ZSStructDesc.noOptPtrOff (sd : ZSStructDesc) : Bool :=
  (List.range (sd.size / 8)).all fun q =>
    match sd.slotKind q with
    | .optPtrOff _ => false
    | _ => true

def ZSCfg.noOptPtrOff (cfg : ZSCfg) : Bool :=
  cfg.regions.all fun reg =>
    match reg.struct? with
    | none => true
    | some sd => sd.noOptPtrOff

/-- Sound refinement on a scalar value (`v₁ = v₂`). -/
inductive ZSScalInfo where
  | any
  /-- Unsigned value `v.toNat ∈ [lo, hi]` with `step ∣ (v.toNat - lo)` (`step = 0` ⇒ `v = lo`). -/
  | range (lo hi step : Nat)
  /-- Unsigned `i64` value in `[lo, ρ.size r]`. -/
  | regCap (r : RegionId) (lo : Nat := 0)
  /-- Unsigned `i64` value in `[lo, h + ρ.size r]` (or exact `= h + ρ.size r` when `exact`). -/
  | shiftedCap (r : RegionId) (h : Nat) (lo : Nat := 0)
  /-- Unsigned `i64` capacity fitting safely against `ρ.base r` with ZERO slack:
  `lo ≤ v.toNat` and `(ρ_i.base r).toNat + v.toNat < 2^64`. -/
  | baseCap (r : RegionId) (lo : Nat := 0)
  /-- Unsigned `i64` complement `~0#64 - x` of a `baseCap r` value. -/
  | invBaseCap (r : RegionId)
  deriving Inhabited, DecidableEq

/-- Zero-slack boundedness level for a pointer into region `r`. -/
inductive ZSPtrBnd where
  /-- Arbitrary pointer arithmetic `v₂ = v₁ + δ r`. -/
  | unbnd
  /-- Zero-slack bounded offset `lo ≤ off ≤ ρ.size r`. -/
  | bnd (lo : Nat := 0)
  /-- Strictly inside region: `0 ≤ off < ρ.size r`. -/
  | strictInReg
  /-- Zero-slack headroom: `0 ≤ off` and `off + k ≤ ρ.size r`. -/
  | room (k : Nat)
  /-- Scalar-tail pointer `h ≤ off ≤ hi` (`hi < 2^63`), no wrap-back into `[0, h)`. -/
  | tail (h hi : Nat)
  deriving Inhabited, DecidableEq

/-- Abstract zero-slack relocation kind of an SSA value. -/
inductive ZSRKind where
  | scal (info : ZSScalInfo := .any)
  | ptr (r : RegionId) (bnd : ZSPtrBnd := .unbnd)
  /-- Exact/strided pointer into region `r` with `off ∈ [lo, hi]`, `step ∣ (off - lo)`,
  and `off ≤ ρ.size r` (ZERO slack!). -/
  | hdr (r : RegionId) (lo hi step : Nat)
  /-- Nullable zero-slack bounded pointer into region `r`: `0` or `0 ≤ off ≤ ρ.size r`. -/
  | optPtr (r : RegionId)
  /-- Nullable exact-offset header pointer into region `r`: `0` or `base r + off`. -/
  | optHdr (r : RegionId) (off : Nat)
  /-- Shifted nullable pointer: `v₁ = v₂ ∨ v₂ = v₁ + δ r`. -/
  | optPtrOff (r : RegionId)
  /-- Shifted base pointer `base r - h` (with `h < base r`). -/
  | shiftedBase (r : RegionId) (h : Nat)
  /-- Canonical wrap-guard limit `BitVec.allOnes 64 - base r`. -/
  | wrapLimit (r : RegionId)
  deriving Inhabited, DecidableEq

/-- Function-level zero-slack relocation signature. -/
structure ZSSig where
  argKinds : List ZSRKind
  retKinds : List ZSRKind
  deriving Inhabited, DecidableEq

/-- Convert a struct `ZSCellKind` into its SSA `ZSRKind`. -/
def ZSRKind.ofCellKind : ZSCellKind → ZSRKind
  | .scal => .scal .any
  | .ptr r false => .ptr r .unbnd
  | .ptr r true => .ptr r (.bnd 0)
  | .optPtr r => .optPtr r
  | .optPtrOff r => .optPtrOff r
  | .shiftedBase r h => .shiftedBase r h
  | .shiftedCap r h => .scal (.shiftedCap r h h)
  | .tailPtr r h hi => .ptr r (.tail h hi)
  | .hdrPtr r off => .hdr r off off 0

def ZSRKind.isScal : ZSRKind → Bool
  | .scal _ => true
  | _ => false

/-- True iff `ZSRKind` is transitive across `V_mid` chaining (excludes only `.optPtrOff`). -/
def ZSRKind.isTransitive : ZSRKind → Bool
  | .optPtrOff _ => false
  | _ => true

/-- Zero-slack maximum tail-pointer offset (`2^62`), ensuring `off + 8 < 2^64` and safe sums. -/
def zsMaxTailHi : Nat := 2 ^ 62

/-- Decidable subtyping on `ZSScalInfo`. -/
def ZSScalInfo.le : ZSScalInfo → ZSScalInfo → Bool
  | _, .any => true
  | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
      lo₂ ≤ lo₁ && hi₁ ≤ hi₂ &&
      (s₂ == 1 || (s₂ == 0 && lo₁ == lo₂ && (s₁ == 0 || lo₁ == hi₁)) ||
        (s₂ > 0 && s₁ % s₂ == 0 && (lo₁ - lo₂) % s₂ == 0))
  | .regCap r₁ lo₁, .regCap r₂ lo₂ => r₁ == r₂ && lo₂ ≤ lo₁
  | .regCap r₁ lo₁, .baseCap r₂ lo₂ => r₁ == r₂ && lo₂ ≤ lo₁
  | .shiftedCap r₁ h₁ lo₁, .shiftedCap r₂ h₂ lo₂ => r₁ == r₂ && h₁ == h₂ && lo₂ ≤ lo₁
  | .baseCap r₁ lo₁, .baseCap r₂ lo₂ => r₁ == r₂ && lo₂ ≤ lo₁
  | .invBaseCap r₁, .invBaseCap r₂ => r₁ == r₂
  | _, _ => false

/-- Decidable subtyping on `ZSPtrBnd`. -/
def ZSPtrBnd.le : ZSPtrBnd → ZSPtrBnd → Bool
  | _, .unbnd => true
  | .strictInReg, .strictInReg => true
  | .strictInReg, .bnd lo => lo == 0
  | .strictInReg, .room k => k ≤ 1
  | .room k₁, .room k₂ => k₂ ≤ k₁
  | .room _, .bnd lo => lo == 0
  | .room k, .strictInReg => 1 ≤ k
  | .bnd lo₁, .bnd lo₂ => lo₂ ≤ lo₁
  | .bnd lo₁, .tail h hi => h ≤ lo₁ && qbe3MaxBytes ≤ hi && hi ≤ zsMaxTailHi
  | .tail h₁ hi₁, .tail h₂ hi₂ => h₂ ≤ h₁ && hi₁ ≤ hi₂ && hi₂ ≤ zsMaxTailHi
  | _, _ => false

/-- Decidable subtyping on `ZSRKind` at IR type `t` under `cfg`. -/
def ZSRKind.le (cfg : ZSCfg) (t : Ty) : ZSRKind → ZSRKind → Bool
  | .scal s₁, .scal s₂ => s₁.le s₂
  | .ptr r₁ b₁, .ptr r₂ b₂ => r₁ == r₂ && b₁.le b₂
  | .hdr r₁ lo₁ hi₁ s₁, .hdr r₂ lo₂ hi₂ s₂ =>
      r₁ == r₂ && lo₂ ≤ lo₁ && hi₁ ≤ hi₂ &&
      (s₂ == 1 || (s₂ == 0 && lo₁ == lo₂ && (s₁ == 0 || lo₁ == hi₁)) ||
        (s₂ > 0 && s₁ % s₂ == 0 && (lo₁ - lo₂) % s₂ == 0))
  | .hdr r₁ _ _ _, .ptr r₂ .unbnd => r₁ == r₂
  | .hdr r₁ lo₁ _ _, .ptr r₂ (.bnd lo₂) => r₁ == r₂ && lo₂ ≤ lo₁
  | .hdr r₁ lo₁ hi₁ _, .ptr r₂ (.tail h hi) => r₁ == r₂ && h ≤ lo₁ && hi₁ ≤ hi && hi ≤ zsMaxTailHi
  | .hdr r₁ _ _ _, .optPtr r₂ => r₁ == r₂
  | .hdr r₁ lo₁ hi₁ _, .optHdr r₂ off => r₁ == r₂ && lo₁ == off && hi₁ == off
  | .hdr r₁ _ _ _, .optPtrOff r₂ => r₁ == r₂
  | .ptr r₁ (.bnd _), .optPtr r₂ => r₁ == r₂
  | .ptr r₁ .strictInReg, .optPtr r₂ => r₁ == r₂
  | .ptr r₁ (.room _), .optPtr r₂ => r₁ == r₂
  | .ptr r₁ _, .optPtrOff r₂ => r₁ == r₂
  | .optPtr r₁, .optPtr r₂ => r₁ == r₂
  | .optPtr r₁, .optPtrOff r₂ => r₁ == r₂
  | .optHdr r₁ o₁, .optHdr r₂ o₂ => r₁ == r₂ && o₁ == o₂
  | .optHdr r₁ _, .optPtr r₂ => r₁ == r₂
  | .optHdr r₁ _, .optPtrOff r₂ => r₁ == r₂
  | .optPtrOff r₁, .optPtrOff r₂ => r₁ == r₂
  | .scal (.range 0 0 _), .optPtr r₂ => t == i64 && r₂ < cfg.numRegions
  | .scal (.range 0 0 _), .optHdr r₂ _ => t == i64 && r₂ < cfg.numRegions
  | .scal _, .optPtrOff r₂ => t == i64 && r₂ < cfg.numRegions
  | .shiftedBase r₁ h₁, .shiftedBase r₂ h₂ => r₁ == r₂ && h₁ == h₂
  | .wrapLimit r₁, .wrapLimit r₂ => r₁ == r₂
  | _, _ => false

/-- Sound join on `ZSScalInfo`. -/
def ZSScalInfo.join : ZSScalInfo → ZSScalInfo → ZSScalInfo
  | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
      let lo := min lo₁ lo₂
      let hi := max hi₁ hi₂
      let diff := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
      .range lo hi (Nat.gcd (Nat.gcd s₁ s₂) diff)
  | .regCap r₁ lo₁, .regCap r₂ lo₂ => if r₁ == r₂ then .regCap r₁ (min lo₁ lo₂) else .any
  | .shiftedCap r₁ h₁ lo₁, .shiftedCap r₂ h₂ lo₂ =>
      if r₁ == r₂ && h₁ == h₂ then .shiftedCap r₁ h₁ (min lo₁ lo₂) else .any
  | .baseCap r₁ lo₁, .baseCap r₂ lo₂ => if r₁ == r₂ then .baseCap r₁ (min lo₁ lo₂) else .any
  | .invBaseCap r₁, .invBaseCap r₂ => if r₁ == r₂ then .invBaseCap r₁ else .any
  | _, _ => .any

/-- Sound join on `ZSPtrBnd`. -/
def ZSPtrBnd.join : ZSPtrBnd → ZSPtrBnd → ZSPtrBnd
  | .strictInReg, .strictInReg => .strictInReg
  | .strictInReg, .bnd _ => .bnd 0
  | .bnd _, .strictInReg => .bnd 0
  | .strictInReg, .room k => .room (min 1 k)
  | .room k, .strictInReg => .room (min 1 k)
  | .room k₁, .room k₂ => .room (min k₁ k₂)
  | .room _, .bnd _ => .bnd 0
  | .bnd _, .room _ => .bnd 0
  | .bnd lo₁, .bnd lo₂ => .bnd (min lo₁ lo₂)
  | .tail h₁ hi₁, .tail h₂ hi₂ =>
      let hi := max hi₁ hi₂
      if hi ≤ zsMaxTailHi then .tail (min h₁ h₂) hi else .unbnd
  | _, _ => .unbnd

/-- Sound join on `ZSRKind`. -/
def ZSRKind.join : ZSRKind → ZSRKind → Option ZSRKind
  | .scal s₁, .scal s₂ => some (.scal (s₁.join s₂))
  | .ptr r₁ b₁, .ptr r₂ b₂ => if r₁ == r₂ then some (.ptr r₁ (b₁.join b₂)) else none
  | .hdr r₁ lo₁ hi₁ s₁, .hdr r₂ lo₂ hi₂ s₂ =>
      if r₁ == r₂ then
        let lo := min lo₁ lo₂
        let hi := max hi₁ hi₂
        let diff := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
        some (.hdr r₁ lo hi (Nat.gcd (Nat.gcd s₁ s₂) diff))
      else none
  | .hdr r₁ lo₁ _ _, .ptr r₂ b₂ =>
      if r₁ == r₂ then some (.ptr r₁ ((ZSPtrBnd.bnd lo₁).join b₂)) else none
  | .ptr r₁ b₁, .hdr r₂ lo₂ _ _ =>
      if r₁ == r₂ then some (.ptr r₁ (b₁.join (.bnd lo₂))) else none
  | .optPtr r₁, .optPtr r₂ => if r₁ == r₂ then some (.optPtr r₁) else none
  | .optPtr r₁, .scal (.range 0 0 _) => some (.optPtr r₁)
  | .scal (.range 0 0 _), .optPtr r₂ => some (.optPtr r₂)
  | .optPtr r₁, .ptr r₂ .strictInReg => if r₁ == r₂ then some (.optPtr r₁) else none
  | .ptr r₁ .strictInReg, .optPtr r₂ => if r₁ == r₂ then some (.optPtr r₂) else none
  | .optPtr r₁, .ptr r₂ (.bnd _) => if r₁ == r₂ then some (.optPtr r₁) else none
  | .ptr r₁ (.bnd _), .optPtr r₂ => if r₁ == r₂ then some (.optPtr r₂) else none
  | .optPtr r₁, .ptr r₂ (.room _) => if r₁ == r₂ then some (.optPtr r₁) else none
  | .ptr r₁ (.room _), .optPtr r₂ => if r₁ == r₂ then some (.optPtr r₂) else none
  | .optPtr r₁, .hdr r₂ _ _ _ => if r₁ == r₂ then some (.optPtr r₁) else none
  | .hdr r₁ _ _ _, .optPtr r₂ => if r₁ == r₂ then some (.optPtr r₂) else none
  | .ptr r₁ (.bnd _), .scal (.range 0 0 _) => some (.optPtr r₁)
  | .scal (.range 0 0 _), .ptr r₂ (.bnd _) => some (.optPtr r₂)
  | .ptr r₁ .strictInReg, .scal (.range 0 0 _) => some (.optPtr r₁)
  | .scal (.range 0 0 _), .ptr r₂ .strictInReg => some (.optPtr r₂)
  | .ptr r₁ (.room _), .scal (.range 0 0 _) => some (.optPtr r₁)
  | .scal (.range 0 0 _), .ptr r₂ (.room _) => some (.optPtr r₂)
  | .optHdr r₁ o₁, .optHdr r₂ o₂ =>
      if r₁ == r₂ && o₁ == o₂ then some (.optHdr r₁ o₁) else none
  | .optHdr r₁ o₁, .scal (.range 0 0 _) => some (.optHdr r₁ o₁)
  | .scal (.range 0 0 _), .optHdr r₂ o₂ => some (.optHdr r₂ o₂)
  | .optHdr r₁ o₁, .hdr r₂ lo₂ hi₂ _ =>
      if r₁ == r₂ && lo₂ == o₁ && hi₂ == o₁ then some (.optHdr r₁ o₁) else none
  | .hdr r₁ lo₁ hi₁ _, .optHdr r₂ o₂ =>
      if r₁ == r₂ && lo₁ == o₂ && hi₁ == o₂ then some (.optHdr r₂ o₂) else none
  | .hdr r₁ lo₁ hi₁ _, .scal (.range 0 0 _) =>
      if lo₁ == hi₁ then some (.optHdr r₁ lo₁) else some (.optPtr r₁)
  | .scal (.range 0 0 _), .hdr r₂ lo₂ hi₂ _ =>
      if lo₂ == hi₂ then some (.optHdr r₂ lo₂) else some (.optPtr r₂)
  | .optPtrOff r₁, .optPtrOff r₂ => if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .ptr r₂ _ | .ptr r₁ _, .optPtrOff r₂ =>
      if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .optPtr r₂ | .optPtr r₁, .optPtrOff r₂ =>
      if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .optHdr r₂ _ | .optHdr r₁ _, .optPtrOff r₂ =>
      if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .hdr r₂ _ _ _ | .hdr r₁ _ _ _, .optPtrOff r₂ =>
      if r₁ == r₂ then some (.optPtrOff r₁) else none
  | .optPtrOff r₁, .scal _ => some (.optPtrOff r₁)
  | .scal _, .optPtrOff r₂ => some (.optPtrOff r₂)
  | .ptr r₁ .unbnd, .scal _ => some (.optPtrOff r₁)
  | .scal _, .ptr r₂ .unbnd => some (.optPtrOff r₂)
  | .shiftedBase r₁ h₁, .shiftedBase r₂ h₂ =>
      if r₁ == r₂ && h₁ == h₂ then some (.shiftedBase r₁ h₁) else none
  | .wrapLimit r₁, .wrapLimit r₂ => if r₁ == r₂ then some (.wrapLimit r₁) else none
  | _, _ => none

/-! ## 3. Zero-Slack Placements, `ZSGoodPair`, & Constructive `V_mid` -/

/-- Address `p` lies inside some region `r < cfg.numRegions` of `ρ`. -/
def zsInDom (cfg : ZSCfg) (ρ : Placement) (p : BitVec 64) : Prop :=
  ∃ r < cfg.numRegions, inRegion ρ r p

/-- Sum of region sizes across `0 .. cfg.numRegions - 1`. -/
def zsTotalSize (cfg : ZSCfg) (ρ : Placement) : Nat :=
  ((List.range cfg.numRegions).map ρ.size).sum

/-- Zero-slack valid placement (`base + size < 2^64`, `align8`, `totalSize ≤ qbe3MaxBytes`,
pairwise disjoint). Matches `NativeBinAlignedSlabIndep`'s exact `ArenaNoWrap` + `% 8 = 0`! -/
structure ZSValidPlacement (cfg : ZSCfg) (ρ : Placement) : Prop where
  nonnull : ∀ r < cfg.numRegions, ρ.base r ≠ 0#64
  aligned : ∀ r < cfg.numRegions, cfg.align8 r = true → (ρ.base r).toNat % 8 = 0
  structSize : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → sd.size ≤ ρ.size r
  fits : ∀ r < cfg.numRegions, (ρ.base r).toNat + ρ.size r < 2 ^ 64
  totalSize : zsTotalSize cfg ρ ≤ qbe3MaxBytes
  disjoint : ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions, r₁ ≠ r₂ →
    ∀ p, inRegion ρ r₁ p → ¬ inRegion ρ r₂ p

/-- Two zero-slack valid placements of equal region sizes. -/
structure ZSValidPair (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) : Prop where
  valid₁ : ZSValidPlacement cfg ρ₁
  valid₂ : ZSValidPlacement cfg ρ₂
  sameSize : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r

/-- Two-sided lock-step zero-slack good pair (`shift_coh₁`, `shift_coh₂`, `null_disj`). -/
structure ZSGoodPair (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) : Prop where
  valid₁ : ZSValidPlacement cfg ρ₁
  valid₂ : ZSValidPlacement cfg ρ₂
  sameSize : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r
  shift_coh₁ : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
    ∀ p : BitVec 64,
      inRegion ρ₁ r₁ p → inRegion ρ₂ r₂ (p + ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r
  shift_coh₂ : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
    ∀ p : BitVec 64,
      inRegion ρ₂ r₂ p → inRegion ρ₁ r₁ (p - ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r
  null_disj : ∀ r < cfg.numRegions, ρ₁.delta ρ₂ r ≠ 0#64 →
    ∀ p : BitVec 64, zsInDom cfg ρ₁ p → ¬ zsInDom cfg ρ₂ p

theorem ZSGoodPair.toValidPair {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} (hg : ZSGoodPair cfg ρ₁ ρ₂) :
    ZSValidPair cfg ρ₁ ρ₂ :=
  ⟨hg.valid₁, hg.valid₂, hg.sameSize⟩

/-! ## 4. Zero-Slack Value, Tuple, and Memory Relocation Relations -/

/-- Zero-slack scalar refinement relation (`v₁ = v₂`). -/
def ZSScalRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) : ZSScalInfo → (t : Ty) → Val t → Prop
  | .any, _, _ => True
  | .range lo hi step, .bits _, v => lo ≤ v.toNat ∧ v.toNat ≤ hi ∧ step ∣ (v.toNat - lo)
  | .range _ _ _, _, _ => True
  | .regCap r lo, .bits 64, v => r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ ρ₁.size r
  | .regCap _ _, _, _ => True
  | .shiftedCap r h lo, .bits 64, v =>
      r < cfg.numRegions ∧ lo ≤ v.toNat ∧ v.toNat ≤ h + ρ₁.size r
  | .shiftedCap _ _ _, _, _ => True
  | .baseCap r lo, .bits 64, v =>
      r < cfg.numRegions ∧ lo ≤ v.toNat ∧
      (ρ₁.base r).toNat + v.toNat < 2 ^ 64 ∧ (ρ₂.base r).toNat + v.toNat < 2 ^ 64
  | .baseCap _ _, _, _ => True
  | .invBaseCap r, .bits 64, v =>
      r < cfg.numRegions ∧
      ∃ x : Nat, v.toNat = 2 ^ 64 - 1 - x ∧
        (ρ₁.base r).toNat + x < 2 ^ 64 ∧ (ρ₂.base r).toNat + x < 2 ^ 64
  | .invBaseCap _, _, _ => True

/-- Zero-slack boundedness relation for a pointer into region `r`. -/
def ZSPtrBndRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (r : RegionId) :
    ZSPtrBnd → BitVec 64 → BitVec 64 → Prop
  | .unbnd, v₁, v₂ => r < cfg.numRegions ∧ v₂ = v₁ + ρ₁.delta ρ₂ r
  | .bnd lo, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, lo ≤ off ∧ off ≤ ρ₁.size r ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .strictInReg, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, off < ρ₁.size r ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .room k, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, off + k ≤ ρ₁.size r ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .tail h hi, v₁, v₂ =>
      r < cfg.numRegions ∧ hi ≤ zsMaxTailHi ∧
      ∃ off : Nat, h ≤ off ∧ off ≤ hi ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off

/-- Zero-slack semantic relocation relation between two SSA values of type `t`. -/
def ZSValRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) : ZSRKind → (t : Ty) → Val t → Val t → Prop
  | .scal info, t, v₁, v₂ => v₁ = v₂ ∧ ZSScalRel cfg ρ₁ ρ₂ info t v₁
  | .ptr r bnd, .bits 64, v₁, v₂ => ZSPtrBndRel cfg ρ₁ ρ₂ r bnd v₁ v₂
  | .ptr _ _, _, _, _ => False
  | .hdr r lo hi step, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ∃ off : Nat, lo ≤ off ∧ off ≤ hi ∧ step ∣ (off - lo) ∧ off ≤ ρ₁.size r ∧
        v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off
  | .hdr _ _ _ _, _, _, _ => False
  | .optPtr r, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ((v₁ = 0#64 ∧ v₂ = 0#64) ∨
        ∃ off : Nat, off ≤ ρ₁.size r ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off)
  | .optPtr _, _, _, _ => False
  | .optHdr r off, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      ((v₁ = 0#64 ∧ v₂ = 0#64) ∨
        (off ≤ ρ₁.size r ∧
          v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off))
  | .optHdr _ _, _, _, _ => False
  | .optPtrOff r, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧ (v₁ = v₂ ∨ v₂ = v₁ + ρ₁.delta ρ₂ r)
  | .optPtrOff _, _, _, _ => False
  | .shiftedBase r h, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧ h < (ρ₁.base r).toNat ∧ h < (ρ₂.base r).toNat ∧
      v₁ = ρ₁.base r - BitVec.ofNat 64 h ∧ v₂ = ρ₂.base r - BitVec.ofNat 64 h
  | .shiftedBase _ _, _, _, _ => False
  | .wrapLimit r, .bits 64, v₁, v₂ =>
      r < cfg.numRegions ∧
      v₁ = BitVec.allOnes 64 - ρ₁.base r ∧ v₂ = BitVec.allOnes 64 - ρ₂.base r
  | .wrapLimit _, _, _, _ => False

/-- Pointwise zero-slack relocation relation on value tuples. -/
def ZSTupValRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) :
    List ZSRKind → (ts : List Ty) → Tup Val ts → Tup Val ts → Prop
  | [], [], (), () => True
  | k :: ks, t :: ts, (v₁, xs₁), (v₂, xs₂) =>
      ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂ ∧ ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | _, _, _, _ => False

/-- Field-range invariant on all declared in-bounds `fieldRanges` of `sd` at region `r`. -/
def ZSFieldRangeOk (ρ : Placement) (r : RegionId) (sd : ZSStructDesc) (m : Mem 64) : Prop :=
  ∀ fr ∈ sd.fieldRanges, fr.off + fr.width ≤ sd.size → ∀ bs : List UInt8,
    m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs →
    fr.lo ≤ Nat.ofBytes bs ∧ Nat.ofBytes bs ≤ fr.hi

/-- Zero-slack memory relocation relation over partial `Kraken.Mem 64` memories. -/
structure ZSMemRel (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop where
  dom₁ : ∀ p : BitVec 64, (m₁.get? p).isSome → zsInDom cfg ρ₁ p
  dom₂ : ∀ p : BitVec 64, (m₂.get? p).isSome → zsInDom cfg ρ₂ p
  mappedEq : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
    (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome ↔
      (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome
  scalarBytes : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
    cfg.isScalarByte r off = true →
    m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)
  ptrSlots : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ∀ q : Nat, sd.slotKind q ≠ .scal →
      ∀ v₁ v₂ : BitVec 64,
        loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some v₁ →
        loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ →
        ZSValRel cfg ρ₁ ρ₂ (ZSRKind.ofCellKind (sd.slotKind q)) i64 v₁ v₂
  fieldRanges₁ : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ZSFieldRangeOk ρ₁ r sd m₁
  fieldRanges₂ : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ZSFieldRangeOk ρ₂ r sd m₂

/-! ## 5. Explicit `V_mid` State Relocation (`zsRelocVal`, `zsRelocTup`, `zsRelocMem`) -/

def zsRelocVal (ρ₁ ρ₂ : Placement) : ZSRKind → (t : Ty) → Val t → Val t
  | .scal _, _, v => v
  | .ptr r _, .bits 64, v => v + ρ₁.delta ρ₂ r
  | .hdr r _ _ _, .bits 64, v => v + ρ₁.delta ρ₂ r
  | .optPtr r, .bits 64, v => if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ r
  | .optHdr r _, .bits 64, v => if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ r
  | .optPtrOff r, .bits 64, v => if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ r
  | .shiftedBase r h, .bits 64, _ => ρ₂.base r - BitVec.ofNat 64 h
  | .wrapLimit r, .bits 64, _ => BitVec.allOnes 64 - ρ₂.base r
  | _, _, v => v

def zsRelocTup (ρ₁ ρ₂ : Placement) : List ZSRKind → (ts : List Ty) → Tup Val ts → Tup Val ts
  | k :: ks, t :: ts, (v, xs) => (zsRelocVal ρ₁ ρ₂ k t v, zsRelocTup ρ₁ ρ₂ ks ts xs)
  | _, _, xs => xs

def zsRelocByteAt (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64)
    (r : RegionId) (off : Nat) : Option UInt8 :=
  match cfg.struct? r with
  | some sd =>
      let q := off / 8
      match sd.slotKind q with
      | .scal | .shiftedCap _ _ => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)
      | ck =>
          match loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) with
          | some v₁ =>
              let v₂ := zsRelocVal ρ₁ ρ₂ (ZSRKind.ofCellKind ck) i64 v₁
              (Int.toBytes 8 v₂.toInt)[off % 8]?
          | none => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)
  | none => m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)

def zsRelocRegionEntries (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64)
    (r : RegionId) : List (BitVec 64 × UInt8) :=
  (List.range (ρ₁.size r)).filterMap fun off =>
    (zsRelocByteAt cfg ρ₁ ρ₂ m₁ r off).map fun b => (ρ₂.base r + BitVec.ofNat 64 off, b)

def zsRelocMem (cfg : ZSCfg) (ρ₁ ρ₂ : Placement) (m₁ : Mem 64) : Mem 64 :=
  Std.ExtHashMap.ofList <|
    (List.range cfg.numRegions).flatMap (zsRelocRegionEntries cfg ρ₁ ρ₂ m₁)

end

/-! ## 6. Zero-Slack Algebraic Lemmas & Constructive `V_mid` Pigeonhole -/

public section

theorem ZSValidPlacement.base_pos {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions) :
    1 ≤ (ρ.base r).toNat := by
  have hne := hV.nonnull r hr
  have hpos : (ρ.base r).toNat ≠ 0 := fun h0 =>
    hne (BitVec.eq_of_toNat_eq (by simpa using h0))
  omega

theorem ZSValidPlacement.add_ofNat_toNat {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {off : Nat} (hoff : off ≤ ρ.size r) :
    (ρ.base r + BitVec.ofNat 64 off).toNat = (ρ.base r).toNat + off := by
  have hfit := hV.fits r hr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem ZSValidPlacement.add_ofNat_ne_zero {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {off : Nat} (hoff : off ≤ ρ.size r) :
    ρ.base r + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have hto := congrArg BitVec.toNat h0
  rw [hV.add_ofNat_toNat hr hoff] at hto
  have hpos := hV.base_pos hr
  simp at hto
  omega

theorem ZSValidPlacement.add_ofNat_inj {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {o₁ o₂ : Nat} (h₁ : o₁ ≤ ρ.size r) (h₂ : o₂ ≤ ρ.size r)
    (heq : ρ.base r + BitVec.ofNat 64 o₁ = ρ.base r + BitVec.ofNat 64 o₂) : o₁ = o₂ := by
  have hto := congrArg BitVec.toNat heq
  rw [hV.add_ofNat_toNat hr h₁, hV.add_ofNat_toNat hr h₂] at hto
  omega

private theorem zs_list_le_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | _ :: _, _, .head _ => Nat.le_add_right _ _
  | y :: _, _, .tail _ h => Nat.le_trans (zs_list_le_sum h) (Nat.le_add_left _ y)

theorem ZSValidPlacement.size_le_total {cfg : ZSCfg} {ρ : Placement}
    (_hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions) :
    ρ.size r ≤ zsTotalSize cfg ρ :=
  zs_list_le_sum (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)

theorem ZSValidPlacement.size_le_max {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions) :
    ρ.size r ≤ qbe3MaxBytes :=
  Nat.le_trans (hV.size_le_total hr) hV.totalSize

theorem zsTotalSize_eq_of_sameSize {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    zsTotalSize cfg ρ₁ = zsTotalSize cfg ρ₂ := by
  unfold zsTotalSize
  congr 1
  exact List.map_congr_left fun r hr => hsz r (List.mem_range.mp hr)

theorem ZSGoodPair.mk' {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) (hV₂ : ZSValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hcoh : ∀ r < cfg.numRegions, ∀ r₁ < cfg.numRegions, ∀ r₂ < cfg.numRegions,
      ∀ p : BitVec 64,
        inRegion ρ₁ r₁ p → inRegion ρ₂ r₂ (p + ρ₁.delta ρ₂ r) → r₁ = r ∧ r₂ = r)
    (hnull : ∀ r < cfg.numRegions, ρ₁.delta ρ₂ r ≠ 0#64 →
      ∀ p : BitVec 64, zsInDom cfg ρ₁ p → ¬ zsInDom cfg ρ₂ p) :
    ZSGoodPair cfg ρ₁ ρ₂ where
  valid₁ := hV₁
  valid₂ := hV₂
  sameSize := hsz
  shift_coh₁ := hcoh
  shift_coh₂ := fun r hr r₁ hr₁ r₂ hr₂ p hp₂ hp₁ => by
    have heq : (p - ρ₁.delta ρ₂ r) + ρ₁.delta ρ₂ r = p := BitVec.sub_add_cancel _ _
    exact hcoh r hr r₁ hr₁ r₂ hr₂ (p - ρ₁.delta ρ₂ r) hp₁ (by rw [heq]; exact hp₂)
  null_disj := hnull

theorem ZSGoodPair.symm {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair cfg ρ₁ ρ₂) : ZSGoodPair cfg ρ₂ ρ₁ := by
  refine ZSGoodPair.mk' hg.valid₂ hg.valid₁ (fun r hr => (hg.sameSize r hr).symm) ?_ ?_
  · intro r hr r₂ hr₂ r₁ hr₁ p hp₂ hp₁
    have heq : p + ρ₂.delta ρ₁ r = p - ρ₁.delta ρ₂ r := by
      rw [Placement.delta_symm, BitVec.sub_eq_add_neg]
    have ⟨h1, h2⟩ := hg.shift_coh₂ r hr r₁ hr₁ r₂ hr₂ p hp₂ (heq ▸ hp₁)
    exact ⟨h2, h1⟩
  · intro r hr hne p hp₂ hp₁
    have hne' : ρ₁.delta ρ₂ r ≠ 0#64 := fun h0 => hne (by rw [Placement.delta_symm, h0]; rfl)
    exact hg.null_disj r hr hne' p hp₁ hp₂

private theorem bv64_add_neg_zs (x : BitVec 64) : x + -x = 0#64 := by wnf_omega

private theorem bv64_neg_add_zs (x : BitVec 64) : -x + x = 0#64 := by wnf_omega

private theorem bv64_neg_sub_zs (x y : BitVec 64) : -(x - y) = -x + y := by wnf_omega

private theorem zs_mod_rearr1 (bm b2 a1 a2 o1 o2 : BitVec 64)
    (h : a1 + o1 + (bm - a2) = b2 + o2) :
    bm + o1 = (b2 + (a2 - a1)) + o2 := by
  have h1 := congrArg (· + (a2 + -a1)) h
  rw [BitVec.sub_eq_add_neg] at h1 ⊢
  have hl : a1 + o1 + (bm + -a2) + (a2 + -a1) = bm + o1 := by
    calc a1 + o1 + (bm + -a2) + (a2 + -a1)
        = (a1 + -a1) + ((-a2 + a2) + (bm + o1)) := by ac_rfl
      _ = 0#64 + (0#64 + (bm + o1)) := by rw [bv64_add_neg_zs, bv64_neg_add_zs]
      _ = bm + o1 := by simp
  rw [hl, show b2 + o2 + (a2 + -a1) = b2 + (a2 + -a1) + o2 by ac_rfl] at h1
  exact h1

private theorem zs_mod_rearr2 (bm a1 b1 a2 o1 o2 : BitVec 64)
    (h : a1 + o1 + (b1 - a2) = bm + o2) :
    bm + o2 = (a1 + (b1 - a2)) + o1 := by rw [← h]; ac_rfl

private theorem zs_mod_rearr3 (bm b1 a1 a2 o1 o2 : BitVec 64)
    (h : b1 + o1 + (a2 - bm) = a1 + o2) :
    bm + o2 = (b1 + (a2 - a1)) + o1 := by
  have h1 := congrArg (· + (bm + -a1)) h
  rw [BitVec.sub_eq_add_neg] at h1 ⊢
  have hl : b1 + o1 + (a2 + -bm) + (bm + -a1) = b1 + (a2 + -a1) + o1 := by
    calc b1 + o1 + (a2 + -bm) + (bm + -a1)
        = (-bm + bm) + (b1 + (a2 + -a1) + o1) := by ac_rfl
      _ = 0#64 + (b1 + (a2 + -a1) + o1) := by rw [bv64_neg_add_zs]
      _ = b1 + (a2 + -a1) + o1 := BitVec.zero_add _
  have hr : a1 + o2 + (bm + -a1) = bm + o2 := by
    calc a1 + o2 + (bm + -a1) = (a1 + -a1) + (bm + o2) := by ac_rfl
      _ = 0#64 + (bm + o2) := by rw [bv64_add_neg_zs]
      _ = bm + o2 := BitVec.zero_add _
  rw [hl, hr] at h1; exact h1.symm

private theorem zs_mod_rearr4 (bm a1 a2 b1 o1 o2 : BitVec 64)
    (h : bm + o1 + (a2 - b1) = a1 + o2) :
    bm + o1 = (a1 - (a2 - b1)) + o2 := by
  have h1 := congrArg (· - (a2 - b1)) h
  rw [BitVec.add_sub_cancel] at h1; rw [h1]; simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem zs_mod_interval_of_offsets (b c : BitVec 64) (s₁ s₂ o₁ o₂ : Nat)
    (h1 : o₁ < s₁) (h2 : o₂ < s₂) (hsum : s₁ + s₂ < 2 ^ 64)
    (heq : b + BitVec.ofNat 64 o₁ = c + BitVec.ofNat 64 o₂) :
    (b - (c - BitVec.ofNat 64 s₁)).toNat < s₁ + s₂ := by
  have hdiff : b - (c - BitVec.ofNat 64 s₁) = BitVec.ofNat 64 (s₁ + o₂ - o₁) := by
    have h_o : BitVec.ofNat 64 (s₁ + o₂ - o₁) + BitVec.ofNat 64 o₁ =
        BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂ := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    have hadd : (b - (c - BitVec.ofNat 64 s₁)) + BitVec.ofNat 64 o₁ =
        BitVec.ofNat 64 (s₁ + o₂ - o₁) + BitVec.ofNat 64 o₁ := by
      rw [h_o, BitVec.sub_eq_add_neg, bv64_neg_sub_zs]
      calc b + (-c + BitVec.ofNat 64 s₁) + BitVec.ofNat 64 o₁
          = (b + BitVec.ofNat 64 o₁) + (-c + BitVec.ofNat 64 s₁) := by ac_rfl
        _ = (c + BitVec.ofNat 64 o₂) + (-c + BitVec.ofNat 64 s₁) := by rw [heq]
        _ = (c + -c) + (BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂) := by ac_rfl
        _ = 0#64 + (BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂) := by rw [bv64_add_neg_zs]
        _ = BitVec.ofNat 64 s₁ + BitVec.ofNat 64 o₂ := BitVec.zero_add _
    simpa [BitVec.add_sub_cancel] using congrArg (· - BitVec.ofNat 64 o₁) hadd
  rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- A modular interval of width `w < A` contains at most ONE grid point `k * A` (`1 ≤ k ≤ K`,
`K * A + w < 2^64`). -/
private theorem zs_grid_hit_le_one (A K : Nat) (c : BitVec 64) (w : Nat)
    (hw : w < A) (hKA : K * A + w < 2 ^ 64) :
    (((List.range K).map (· + 1)).filter fun k =>
      decide ((BitVec.ofNat 64 (k * A) - c).toNat < w)).length ≤ 1 := by
  have huniq : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ K → 1 ≤ k₂ → k₂ ≤ K →
      (BitVec.ofNat 64 (k₁ * A) - c).toNat < w →
      (BitVec.ofNat 64 (k₂ * A) - c).toNat < w → k₁ = k₂ := by
    intro k₁ k₂ h1a h1b h2a h2b hr1 hr2
    apply Classical.byContradiction
    intro hne
    have hlt : ∀ a b, 1 ≤ a → a < b → b ≤ K →
        (BitVec.ofNat 64 (a * A) - c).toNat < w →
        (BitVec.ofNat 64 (b * A) - c).toNat < w → False := by
      intro a b ha hab hb hra hrb
      let d1 := BitVec.ofNat 64 (a * A) - c
      let d2 := BitVec.ofNat 64 (b * A) - c
      have hdiff : d2 - d1 = BitVec.ofNat 64 ((b - a) * A) := by
        dsimp only [d1, d2]
        have hba : (b - a) * A + a * A = b * A := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hab)]
        have hbv : BitVec.ofNat 64 ((b - a) * A) + BitVec.ofNat 64 (a * A) =
            BitVec.ofNat 64 (b * A) := by rw [← BitVec.ofNat_add, hba]
        rw [BitVec.sub_eq_add_neg, bv64_neg_sub_zs, BitVec.sub_eq_add_neg]
        calc BitVec.ofNat 64 (b * A) + -c + (-BitVec.ofNat 64 (a * A) + c)
            = (-c + c) + (BitVec.ofNat 64 (b * A) + -BitVec.ofNat 64 (a * A)) := by ac_rfl
          _ = 0#64 + (BitVec.ofNat 64 ((b - a) * A) + BitVec.ofNat 64 (a * A) +
                -BitVec.ofNat 64 (a * A)) := by rw [bv64_neg_add_zs, hbv]
          _ = BitVec.ofNat 64 ((b - a) * A) + (BitVec.ofNat 64 (a * A) +
                -BitVec.ofNat 64 (a * A)) := by rw [BitVec.zero_add, BitVec.add_assoc]
          _ = BitVec.ofNat 64 ((b - a) * A) := by rw [bv64_add_neg_zs, BitVec.add_zero]
      have hto := congrArg BitVec.toNat hdiff
      have hd1_lt : d1.toNat < w := hra
      have hd2_lt : d2.toNat < w := hrb
      have hba_lt : (b - a) * A < 2 ^ 64 := by
        have := Nat.mul_le_mul_right A (show b - a ≤ K by omega); omega
      have hba_ge : A ≤ (b - a) * A := by
        have := Nat.mul_le_mul_right A (show 1 ≤ b - a by omega); simpa using this
      have hba_le : (b - a) * A ≤ K * A := Nat.mul_le_mul_right A (by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hba_lt, BitVec.toNat_sub] at hto
      by_cases hle : d1.toNat ≤ d2.toNat
      · have hmod : (2 ^ 64 - d1.toNat + d2.toNat) % 2 ^ 64 = d2.toNat - d1.toNat := by
          rw [show 2 ^ 64 - d1.toNat + d2.toNat = 2 ^ 64 + (d2.toNat - d1.toNat) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hto; omega
      · have hmod : (2 ^ 64 - d1.toNat + d2.toNat) % 2 ^ 64 = 2 ^ 64 - d1.toNat + d2.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hto; omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt k₁ k₂ h1a h h2b hr1 hr2
    · exact hlt k₂ k₁ h2a h h1b hr2 hr1
  have hnd : (((List.range K).map (· + 1)).filter fun k =>
      decide ((BitVec.ofNat 64 (k * A) - c).toNat < w)).Nodup :=
    (List.Pairwise.map (· + 1) (fun _ _ h heq => h (Nat.succ.inj heq)) List.nodup_range).filter _
  match hf : ((List.range K).map (· + 1)).filter (fun k =>
      decide ((BitVec.ofNat 64 (k * A) - c).toNat < w)) with
  | [] => simp
  | [_] => simp
  | k₁ :: k₂ :: rest =>
    exfalso
    rw [hf, List.nodup_cons] at hnd
    have hmem1 : k₁ ∈ ((List.range K).map (· + 1)).filter fun k =>
        decide ((BitVec.ofNat 64 (k * A) - c).toNat < w) := by rw [hf]; exact .head _
    have hmem2 : k₂ ∈ ((List.range K).map (· + 1)).filter fun k =>
        decide ((BitVec.ofNat 64 (k * A) - c).toNat < w) := by rw [hf]; exact .tail _ (.head _)
    rw [List.mem_filter, List.mem_map] at hmem1 hmem2
    rcases hmem1 with ⟨⟨i₁, hi₁, rfl⟩, hd1⟩
    rcases hmem2 with ⟨⟨i₂, hi₂, rfl⟩, hd2⟩
    have heq := huniq (i₁ + 1) (i₂ + 1) (by omega) (List.mem_range.mp hi₁)
      (by omega) (List.mem_range.mp hi₂) (of_decide_eq_true hd1) (of_decide_eq_true hd2)
    exact hnd.1 (heq ▸ List.mem_cons_self)

/-- Simple pigeonhole on `k ∈ [1, K]` with `A = 2^40` avoiding `< K` intervals of width `< A`. -/
private theorem zs_exists_grid_avoiding (A K : Nat)
    (forb : List (BitVec 64 × Nat))
    (hw : ∀ p ∈ forb, p.2 < A)
    (hKA : K * A + A < 2 ^ 64)
    (hcnt : forb.length < K) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧
      ∀ p ∈ forb, ¬ ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2) := by
  let cands := (List.range K).map (· + 1)
  let bad (k : Nat) : Bool :=
    forb.any fun p => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2)
  have hbad_le : ∀ (fs : List (BitVec 64 × Nat)), (∀ p ∈ fs, p.2 < A) →
      (cands.filter fun k =>
        fs.any fun p => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2)).length ≤
      fs.length := by
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hps
      have hsplit : ∀ (xs : List Nat) (f g : Nat → Bool),
          (xs.filter fun x => f x || g x).length ≤
            (xs.filter f).length + (xs.filter g).length := by
        intro xs f g
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons]
          cases f x <;> cases g x <;> simp <;> omega
      have hs := hsplit cands
        (fun k => decide ((BitVec.ofNat 64 (k * A) - p.1).toNat < p.2))
        (fun k => ps.any fun q => decide ((BitVec.ofNat 64 (k * A) - q.1).toNat < q.2))
      have hp := zs_grid_hit_le_one A K p.1 p.2 (hps p List.mem_cons_self)
        (by have := hps p List.mem_cons_self; omega)
      have htl := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      dsimp only [cands] at hs htl ⊢
      simp only [List.any_cons, List.length_cons] at hs ⊢
      omega
  have hgood_pos : 0 < (cands.filter fun k => !bad k).length := by
    have haux : ∀ (xs : List Nat) (f : Nat → Bool),
        (xs.filter f).length + (xs.filter fun x => !f x).length = xs.length := by
      intro xs f
      induction xs with
      | nil => simp
      | cons x xs ihx => simp only [List.filter_cons]; cases f x <;> simp <;> omega
    have hpart := haux cands bad
    have hclen : cands.length = K := by simp [cands]
    have hble := hbad_le forb hw
    dsimp only [bad] at hpart ⊢
    omega
  cases hfilt : cands.filter (fun k => !bad k) with
  | nil => rw [hfilt] at hgood_pos; cases hgood_pos
  | cons k ks =>
    have hmem : k ∈ cands.filter (fun k => !bad k) := by rw [hfilt]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_map] at hmem
    rcases hmem with ⟨⟨i, hi, rfl⟩, hnbad⟩
    have hiK := List.mem_range.mp hi
    refine ⟨i + 1, by omega, by omega, fun p hp hlt => ?_⟩
    have hany : bad (i + 1) = true := List.any_eq_true.mpr ⟨p, hp, decide_eq_true hlt⟩
    rw [hany] at hnbad
    cases hnbad

/-- **Zero-Slack Constructive `V_mid` Chaining Theorem (`ZSGoodPair.exists_mid`):**
Between ANY two zero-slack valid placements `ρ₁` and `ρ₂` (`cfg.numRegions ≤ 16`, `totalSize ≤
qbe3MaxBytes`), constructs an intermediate placement `ρ_mid` on the `2^40` grid (`k ∈ [1, 2000]`)
that is completely disjoint from BOTH `ρ₁` and `ρ₂`, satisfies BOTH `ZSGoodPair cfg ρ₁ ρ_mid` and
`ZSGoodPair cfg ρ_mid ρ₂`, AND additionally has `64 ∣ (ρ_mid.base r).toNat`, `2^40 ≤ (ρ_mid.base
r).toNat`, and `(ρ_mid.base r).toNat + zsTotalSize cfg ρ_mid + 2^40 < 2^64`! -/
theorem ZSGoodPair.exists_mid {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hN : cfg.numRegions ≤ 16)
    (hV₁ : ZSValidPlacement cfg ρ₁) (hV₂ : ZSValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    ∃ ρ_mid : Placement,
      ZSValidPlacement cfg ρ_mid ∧
      (∀ r < cfg.numRegions, ρ_mid.size r = ρ₁.size r) ∧
      (∀ r < cfg.numRegions, 64 ∣ (ρ_mid.base r).toNat) ∧
      (∀ r < cfg.numRegions, 2 ^ 40 ≤ (ρ_mid.base r).toNat) ∧
      (∀ r < cfg.numRegions, (ρ_mid.base r).toNat + zsTotalSize cfg ρ_mid + 2 ^ 40 < 2 ^ 64) ∧
      (∀ p, zsInDom cfg ρ₁ p → ¬ zsInDom cfg ρ_mid p) ∧
      (∀ p, zsInDom cfg ρ_mid p → ¬ zsInDom cfg ρ₂ p) ∧
      ZSGoodPair cfg ρ₁ ρ_mid ∧ ZSGoodPair cfg ρ_mid ρ₂ := by
  let N := cfg.numRegions
  let A : Nat := 2 ^ 40
  let K : Nat := 2000
  let T := zsTotalSize cfg ρ₁
  have hTle : T ≤ 2 ^ 36 := hV₁.totalSize
  have hbuild : ∀ (m : Nat), m ≤ N →
      ∃ b : RegionId → BitVec 64,
        (∀ r < m, ∃ k, 1 ≤ k ∧ k ≤ K ∧ b r = BitVec.ofNat 64 (k * A)) ∧
        (∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
          b r₁ + BitVec.ofNat 64 o₁ ≠ b r₂ + BitVec.ofNat 64 o₂) ∧
        (∀ r < m, ∀ j < N, ∀ o₁ < ρ₁.size r, ∀ o₂ < ρ₁.size j,
          b r + BitVec.ofNat 64 o₁ ≠ ρ₁.base j + BitVec.ofNat 64 o₂ ∧
          b r + BitVec.ofNat 64 o₁ ≠ ρ₂.base j + BitVec.ofNat 64 o₂) ∧
        (∀ a < m, ∀ r₁ < N, ∀ r₂ < m, a ≠ r₁ → a ≠ r₂ →
          ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
            ρ₁.base r₁ + BitVec.ofNat 64 o₁ + (b a - ρ₁.base a) ≠
              b r₂ + BitVec.ofNat 64 o₂) ∧
        (∀ a < m, ∀ r₁ < m, ∀ r₂ < N, a ≠ r₁ → a ≠ r₂ →
          ∀ o₁ < ρ₁.size r₁, ∀ o₂ < ρ₁.size r₂,
            b r₁ + BitVec.ofNat 64 o₁ + (ρ₂.base a - b a) ≠
              ρ₂.base r₂ + BitVec.ofNat 64 o₂) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => 0#64, ?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr <;> omega
    | succ m ih =>
      obtain ⟨b, hb_v, hb_disj, hb_ext, hb_c1, hb_c2⟩ := ih (Nat.le_of_succ_le hm)
      have hmN : m < N := hm
      have hSm_le : ρ₁.size m ≤ T := hV₁.size_le_total hmN
      let fDisjMid : List (BitVec 64 × Nat) :=
        (List.range m).map fun j => (b j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      let fDisj1 : List (BitVec 64 × Nat) :=
        (List.range N).map fun j =>
          (ρ₁.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      let fDisj2 : List (BitVec 64 × Nat) :=
        (List.range N).map fun j =>
          (ρ₂.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j)
      let fC1a : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun r₂ =>
          (List.range N).map fun r₁ =>
            (b r₂ + (ρ₁.base m - ρ₁.base r₁) - BitVec.ofNat 64 (ρ₁.size r₁),
              ρ₁.size r₁ + ρ₁.size r₂)
      let fC1b : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun a =>
          (List.range N).map fun r₁ =>
            (ρ₁.base r₁ + (b a - ρ₁.base a) - BitVec.ofNat 64 (ρ₁.size m),
              ρ₁.size m + ρ₁.size r₁)
      let fC2a : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun r₁ =>
          (List.range N).map fun r₂ =>
            (b r₁ + (ρ₂.base m - ρ₂.base r₂) - BitVec.ofNat 64 (ρ₁.size r₂),
              ρ₁.size r₂ + ρ₁.size r₁)
      let fC2b : List (BitVec 64 × Nat) :=
        (List.range m).flatMap fun a =>
          (List.range N).map fun r₂ =>
            (ρ₂.base r₂ - (ρ₂.base a - b a) - BitVec.ofNat 64 (ρ₁.size m),
              ρ₁.size m + ρ₁.size r₂)
      let forb := fDisjMid ++ fDisj1 ++ fDisj2 ++ fC1a ++ fC1b ++ fC2a ++ fC2b
      have hall_w : ∀ p ∈ forb, p.2 < A := by
        intro p hp
        have hsz_le : ∀ j < N, ρ₁.size j ≤ T := fun j hj => hV₁.size_le_total hj
        simp only [forb, List.mem_append] at hp
        rcases hp with (((((h | h) | h) | h) | h) | h) | h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (Nat.lt_trans (List.mem_range.mp hj) hmN); dsimp only [A]; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (List.mem_range.mp hj); dsimp only [A]; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          have := hsz_le j (List.mem_range.mp hj); dsimp only [A]; omega
        · obtain ⟨r₂, hr₂, hr₁m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁m
          have := hsz_le r₂ (Nat.lt_trans (List.mem_range.mp hr₂) hmN)
          have := hsz_le r₁ (List.mem_range.mp hr₁); dsimp only [A]; omega
        · obtain ⟨a, _, hr₁m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁m
          have := hsz_le r₁ (List.mem_range.mp hr₁); dsimp only [A]; omega
        · obtain ⟨r₁, hr₁, hr₂m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂m
          have := hsz_le r₁ (Nat.lt_trans (List.mem_range.mp hr₁) hmN)
          have := hsz_le r₂ (List.mem_range.mp hr₂); dsimp only [A]; omega
        · obtain ⟨a, _, hr₂m⟩ := List.mem_flatMap.mp h
          obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂m
          have := hsz_le r₂ (List.mem_range.mp hr₂); dsimp only [A]; omega
      have hlen_forb : forb.length < K := by
        have hflat : ∀ (k : Nat) (f : Nat → List (BitVec 64 × Nat)),
            (∀ i, (f i).length = N) → ((List.range k).flatMap f).length = k * N := by
          intro k f hf
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ihk]
            simp [hf, Nat.add_mul]
        have h1 : fDisjMid.length = m := by simp [fDisjMid]
        have h2 : fDisj1.length = N := by simp [fDisj1]
        have h3 : fDisj2.length = N := by simp [fDisj2]
        have h4 : fC1a.length = m * N := hflat m _ (fun _ => by simp)
        have h5 : fC1b.length = m * N := hflat m _ (fun _ => by simp)
        have h6 : fC2a.length = m * N := hflat m _ (fun _ => by simp)
        have h7 : fC2b.length = m * N := hflat m _ (fun _ => by simp)
        have hmN_le : m * N ≤ N * N := Nat.mul_le_mul_right N (Nat.le_of_lt hmN)
        have hNN : N * N ≤ 256 := Nat.mul_le_mul hN hN
        simp only [forb, List.length_append, h1, h2, h3, h4, h5, h6, h7]
        dsimp only [K]; omega
      obtain ⟨k, hk1, hkK, havoid⟩ := zs_exists_grid_avoiding A K forb hall_w (by decide) hlen_forb
      let bm : BitVec 64 := BitVec.ofNat 64 (k * A)
      let b' : RegionId → BitVec 64 := fun r => if r = m then bm else b r
      have hsum_lt : ∀ j₁ < N, ∀ j₂ < N, ρ₁.size j₁ + ρ₁.size j₂ < 2 ^ 64 := fun j₁ hj₁ j₂ hj₂ => by
        have := hV₁.size_le_total hj₁; have := hV₁.size_le_total hj₂; omega
      refine ⟨b', ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr; dsimp only [b']
        by_cases hrm : r = m
        · subst r; simp only [↓reduceIte]; exact ⟨k, hk1, hkK, rfl⟩
        · simp only [hrm, ↓reduceIte]; exact hb_v r (by omega)
      · intro r₁ hr₁ r₂ hr₂ hne o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases h1 : r₁ = m
        · subst r₁; have h2 : r₂ ≠ m := Ne.symm hne; simp only [↓reduceIte, h2] at heq
          have hmem : (b r₂ - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size r₂) ∈ forb := by
            simp only [forb, fDisjMid, List.mem_append, List.mem_map, List.mem_range]
            left; left; left; left; left; left; exact ⟨r₂, by omega, rfl⟩
          exact havoid _ hmem (zs_mod_interval_of_offsets bm (b r₂) (ρ₁.size m) (ρ₁.size r₂)
            o₁ o₂ ho₁ ho₂ (hsum_lt m hmN r₂ (by omega)) heq)
        · by_cases h2 : r₂ = m
          · subst r₂; simp only [h1, ↓reduceIte] at heq
            have hmem : (b r₁ - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size r₁) ∈ forb := by
              simp only [forb, fDisjMid, List.mem_append, List.mem_map, List.mem_range]
              left; left; left; left; left; left; exact ⟨r₁, by omega, rfl⟩
            exact havoid _ hmem (zs_mod_interval_of_offsets bm (b r₁) (ρ₁.size m) (ρ₁.size r₁)
              o₂ o₁ ho₂ ho₁ (hsum_lt m hmN r₁ (by omega)) heq.symm)
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hb_disj r₁ (by omega) r₂ (by omega) hne o₁ ho₁ o₂ ho₂ heq
      · intro r hr j hj o₁ ho₁ o₂ ho₂
        dsimp only [b']
        by_cases hrm : r = m
        · subst r; simp only [↓reduceIte]; constructor
          · intro h
            have hmem : (ρ₁.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j) ∈ forb :=
              by simp only [forb, fDisj1, List.mem_append, List.mem_map, List.mem_range]
                 left; left; left; left; left; right; exact ⟨j, hj, rfl⟩
            exact havoid _ hmem (zs_mod_interval_of_offsets bm (ρ₁.base j) (ρ₁.size m) (ρ₁.size j)
              o₁ o₂ ho₁ ho₂ (hsum_lt m hmN j hj) h)
          · intro h
            have hmem : (ρ₂.base j - BitVec.ofNat 64 (ρ₁.size m), ρ₁.size m + ρ₁.size j) ∈ forb :=
              by simp only [forb, fDisj2, List.mem_append, List.mem_map, List.mem_range]
                 left; left; left; left; right; exact ⟨j, hj, rfl⟩
            exact havoid _ hmem (zs_mod_interval_of_offsets bm (ρ₂.base j) (ρ₁.size m) (ρ₁.size j)
              o₁ o₂ ho₁ ho₂ (hsum_lt m hmN j hj) h)
        · simp only [hrm, ↓reduceIte]; exact hb_ext r (by omega) j hj o₁ ho₁ o₂ ho₂
      · intro a ha r₁ hr₁ r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases ha_m : a = m
        · subst a; have hr2_ne : r₂ ≠ m := Ne.symm hne2
          simp only [↓reduceIte, hr2_ne] at heq
          have heq' := zs_mod_rearr1 bm (b r₂) (ρ₁.base r₁) (ρ₁.base m)
            (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
          have hmem : (b r₂ + (ρ₁.base m - ρ₁.base r₁) - BitVec.ofNat 64 (ρ₁.size r₁),
              ρ₁.size r₁ + ρ₁.size r₂) ∈ forb := by
            simp only [forb, fC1a, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
            left; left; left; right; exact ⟨r₂, by omega, r₁, hr₁, rfl⟩
          exact havoid _ hmem (zs_mod_interval_of_offsets bm (b r₂ + (ρ₁.base m - ρ₁.base r₁))
            (ρ₁.size r₁) (ρ₁.size r₂) o₁ o₂ ho₁ ho₂ (hsum_lt r₁ hr₁ r₂ (by omega)) heq')
        · by_cases hr2_m : r₂ = m
          · subst r₂; simp only [ha_m, ↓reduceIte] at heq
            have heq' := zs_mod_rearr2 bm (ρ₁.base r₁) (b a) (ρ₁.base a)
              (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
            have hmem : (ρ₁.base r₁ + (b a - ρ₁.base a) - BitVec.ofNat 64 (ρ₁.size m),
                ρ₁.size m + ρ₁.size r₁) ∈ forb := by
              simp only [forb, fC1b, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_range]
              left; left; right; exact ⟨a, by omega, r₁, hr₁, rfl⟩
            exact havoid _ hmem (zs_mod_interval_of_offsets bm (ρ₁.base r₁ + (b a - ρ₁.base a))
              (ρ₁.size m) (ρ₁.size r₁) o₂ o₁ ho₂ ho₁ (hsum_lt m hmN r₁ hr₁) heq')
          · simp only [ha_m, hr2_m, ↓reduceIte] at heq
            exact hb_c1 a (by omega) r₁ hr₁ r₂ (by omega) hne1 hne2 o₁ ho₁ o₂ ho₂ heq
      · intro a ha r₁ hr₁ r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
        dsimp only [b'] at heq
        by_cases ha_m : a = m
        · subst a; have hr1_ne : r₁ ≠ m := Ne.symm hne1
          simp only [↓reduceIte, hr1_ne] at heq
          have heq' := zs_mod_rearr3 bm (b r₁) (ρ₂.base r₂) (ρ₂.base m)
            (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
          have hmem : (b r₁ + (ρ₂.base m - ρ₂.base r₂) - BitVec.ofNat 64 (ρ₁.size r₂),
              ρ₁.size r₂ + ρ₁.size r₁) ∈ forb := by
            simp only [forb, fC2a, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
            left; right; exact ⟨r₁, by omega, r₂, hr₂, rfl⟩
          exact havoid _ hmem (zs_mod_interval_of_offsets bm (b r₁ + (ρ₂.base m - ρ₂.base r₂))
            (ρ₁.size r₂) (ρ₁.size r₁) o₂ o₁ ho₂ ho₁ (hsum_lt r₂ hr₂ r₁ (by omega)) heq')
        · by_cases hr1_m : r₁ = m
          · subst r₁; simp only [ha_m, ↓reduceIte] at heq
            have heq' := zs_mod_rearr4 bm (ρ₂.base r₂) (ρ₂.base a) (b a)
              (BitVec.ofNat 64 o₁) (BitVec.ofNat 64 o₂) heq
            have hmem : (ρ₂.base r₂ - (ρ₂.base a - b a) - BitVec.ofNat 64 (ρ₁.size m),
                ρ₁.size m + ρ₁.size r₂) ∈ forb := by
              simp only [forb, fC2b, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_range]
              right; exact ⟨a, by omega, r₂, hr₂, rfl⟩
            exact havoid _ hmem (zs_mod_interval_of_offsets bm (ρ₂.base r₂ - (ρ₂.base a - b a))
              (ρ₁.size m) (ρ₁.size r₂) o₁ o₂ ho₁ ho₂ (hsum_lt m hmN r₂ hr₂) heq')
          · simp only [ha_m, hr1_m, ↓reduceIte] at heq
            exact hb_c2 a (by omega) r₁ (by omega) r₂ hr₂ hne1 hne2 o₁ ho₁ o₂ ho₂ heq
  obtain ⟨b, hb_v, hb_disj, hb_ext, hb_c1, hb_c2⟩ := hbuild N (Nat.le_refl N)
  let ρ_mid : Placement := ⟨b, ρ₁.size, ρ₁.code⟩
  have hb_toNat : ∀ r < N, ∃ k, 1 ≤ k ∧ k ≤ K ∧ (b r).toNat = k * A := by
    intro r hr
    obtain ⟨k, hk1, hkK, hbr⟩ := hb_v r hr
    refine ⟨k, hk1, hkK, ?_⟩
    rw [hbr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [K, A] at hkK ⊢; omega)]
  have hVm : ZSValidPlacement cfg ρ_mid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr h0
      obtain ⟨k, hk1, _, htn⟩ := hb_toNat r hr
      have h0' := congrArg BitVec.toNat h0
      simp only [ρ_mid, htn, BitVec.toNat_zero] at h0'
      dsimp only [A] at h0'; omega
    · intro r hr _
      obtain ⟨k, _, _, htn⟩ := hb_toNat r hr
      change (b r).toNat % 8 = 0
      rw [htn]; dsimp only [A]; omega
    · intro r hr sd hsd; exact hV₁.structSize r hr sd hsd
    · intro r hr
      obtain ⟨k, _, hkK, htn⟩ := hb_toNat r hr
      have hsr : ρ₁.size r ≤ T := hV₁.size_le_total hr
      change (b r).toNat + ρ₁.size r < 2 ^ 64
      rw [htn]; dsimp only [K, A] at hkK ⊢; omega
    · exact hV₁.totalSize
    · intro r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, hp₁⟩ ⟨o₂, ho₂, hp₂⟩
      exact hb_disj r₁ hr₁ r₂ hr₂ hne o₁ ho₁ o₂ ho₂ (hp₁.symm.trans hp₂)
  have h64 : ∀ r < N, 64 ∣ (ρ_mid.base r).toNat := fun r hr => by
    obtain ⟨k, _, _, htn⟩ := hb_toNat r hr
    change 64 ∣ (b r).toNat; rw [htn]
    exact ⟨k * 2 ^ 34, by dsimp only [A]; omega⟩
  have hge40 : ∀ r < N, 2 ^ 40 ≤ (ρ_mid.base r).toNat := fun r hr => by
    obtain ⟨k, hk1, _, htn⟩ := hb_toNat r hr
    change 2 ^ 40 ≤ (b r).toNat; rw [htn]; dsimp only [A]
    have := Nat.mul_le_mul_right (2 ^ 40) hk1; omega
  have hfit40 : ∀ r < N, (ρ_mid.base r).toNat + zsTotalSize cfg ρ_mid + 2 ^ 40 < 2 ^ 64 := by
    intro r hr
    obtain ⟨k, _, hkK, htn⟩ := hb_toNat r hr
    have htm : zsTotalSize cfg ρ_mid = T := rfl
    change (b r).toNat + _ + 2 ^ 40 < 2 ^ 64
    rw [htn, htm]; dsimp only [K, A] at hkK ⊢; omega
  have hd1m : ∀ p, zsInDom cfg ρ₁ p → ¬ zsInDom cfg ρ_mid p := by
    intro p ⟨j, hj, o₂, ho₂, hp1⟩ ⟨r, hr, o₁, ho₁, hpm⟩
    exact (hb_ext r hr j hj o₁ ho₁ o₂ ho₂).1 (hpm.symm.trans hp1)
  have hdm2 : ∀ p, zsInDom cfg ρ_mid p → ¬ zsInDom cfg ρ₂ p := by
    intro p ⟨r, hr, o₁, ho₁, hpm⟩ ⟨j, hj, o₂, ho₂, hp2⟩
    have ho₂' : o₂ < ρ₁.size j := (hsz j hj).symm ▸ ho₂
    exact (hb_ext r hr j hj o₁ ho₁ o₂ ho₂').2 (hpm.symm.trans hp2)
  have hg1m : ZSGoodPair cfg ρ₁ ρ_mid := by
    refine ZSGoodPair.mk' hV₁ hVm (fun _ _ => rfl) ?_ (fun _ _ _ p hp1 hpm => hd1m p hp1 hpm)
    intro r hr r₁ hr₁ r₂ hr₂ p ⟨o₁, ho₁, hp₁⟩ ⟨o₂, ho₂, hp₂⟩
    subst hp₁
    by_cases h1 : r = r₁
    · subst h1
      have hsh : ρ₁.base r + BitVec.ofNat 64 o₁ + ρ₁.delta ρ_mid r =
          ρ_mid.base r + BitVec.ofNat 64 o₁ := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o₁), ← BitVec.add_assoc,
          Placement.base_add_delta]
      rw [hsh] at hp₂
      by_cases h2 : r = r₂
      · exact ⟨rfl, h2.symm⟩
      · exact False.elim (hb_disj r hr r₂ hr₂ h2 o₁ ho₁ o₂ ho₂ hp₂)
    · by_cases h2 : r = r₂
      · subst h2
        have hsh : ρ₁.base r₁ + BitVec.ofNat 64 o₁ =
            ρ₁.base r + BitVec.ofNat 64 o₂ := by
          have h1' := congrArg (· - ρ₁.delta ρ_mid r) hp₂
          rw [BitVec.add_sub_cancel] at h1'
          rw [h1']
          have hsub : ρ_mid.base r + BitVec.ofNat 64 o₂ - ρ₁.delta ρ_mid r =
              ρ₁.base r + BitVec.ofNat 64 o₂ := by
            simp only [Placement.delta]; wnf_omega
          exact hsub
        exact False.elim (hV₁.disjoint r₁ hr₁ r hr (Ne.symm h1) _ ⟨o₁, ho₁, rfl⟩
          ⟨o₂, ho₂, hsh⟩)
      · exact False.elim (hb_c1 r hr r₁ hr₁ r₂ hr₂ h1 h2 o₁ ho₁ o₂ ho₂ hp₂)
  have hgm2 : ZSGoodPair cfg ρ_mid ρ₂ := by
    refine ZSGoodPair.mk' hVm hV₂ hsz (fun r hr r₁ hr₁ r₂ hr₂ p ⟨o₁, ho₁, hp₁⟩ ⟨o₂, ho₂, hp₂⟩ => ?_)
      (fun _ _ _ p hpm hp2 => hdm2 p hpm hp2)
    subst hp₁
    have ho₂' : o₂ < ρ₁.size r₂ := (hsz r₂ hr₂).symm ▸ ho₂
    by_cases h1 : r = r₁
    · subst h1
      have hsh : ρ_mid.base r + BitVec.ofNat 64 o₁ + ρ_mid.delta ρ₂ r =
          ρ₂.base r + BitVec.ofNat 64 o₁ := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o₁), ← BitVec.add_assoc,
          Placement.base_add_delta]
      rw [hsh] at hp₂
      by_cases h2 : r = r₂
      · exact ⟨rfl, h2.symm⟩
      · exact False.elim (hV₂.disjoint r hr r₂ hr₂ h2 _ ⟨o₁, (hsz r hr) ▸ ho₁, rfl⟩
          ⟨o₂, ho₂, hp₂⟩)
    · by_cases h2 : r = r₂
      · subst h2
        have hsh : ρ_mid.base r₁ + BitVec.ofNat 64 o₁ =
            ρ_mid.base r + BitVec.ofNat 64 o₂ := by
          have h1' := congrArg (· - ρ_mid.delta ρ₂ r) hp₂
          rw [BitVec.add_sub_cancel] at h1'
          rw [h1']
          have hsub : ρ₂.base r + BitVec.ofNat 64 o₂ - ρ_mid.delta ρ₂ r =
              ρ_mid.base r + BitVec.ofNat 64 o₂ := by
            simp only [Placement.delta]; wnf_omega
          exact hsub
        exact False.elim (hb_disj r₁ hr₁ r hr (Ne.symm h1) o₁ ho₁ o₂ ho₂' hsh)
      · exact False.elim (hb_c2 r hr r₁ hr₁ r₂ hr₂ h1 h2 o₁ ho₁ o₂ ho₂' hp₂)
  exact ⟨ρ_mid, hVm, fun _ _ => rfl, h64, hge40, hfit40, hd1m, hdm2, hg1m, hgm2⟩

/-! ## 7. Symmetry, Transitivity, & `zsRelocMem` Lemmas -/

private theorem zsScalRel_of_ne_i64 {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {s : ZSScalInfo} {t : Ty} (ht : t ≠ i64) {v : Val t}
    (hs : ZSScalRel cfg ρ₁ ρ₂ s t v) (ρ₁' ρ₂' : Placement) :
    ZSScalRel cfg ρ₁' ρ₂' s t v := by
  cases t with
  | bool | float _ | pair _ _ => cases s <;> exact hs
  | bits n =>
    have hn : n ≠ 64 := fun h => ht (h ▸ rfl)
    cases s with
    | any | range _ _ _ => exact hs
    | regCap _ _ | shiftedCap _ _ _ | baseCap _ _ | invBaseCap _ =>
      delta ZSScalRel ZSScalRel.match_1 ZSScalRel._sparseCasesOn_1
      dsimp only; simp only [hn, ↓reduceDIte]

theorem ZSScalRel.symm {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {s : ZSScalInfo} {t : Ty} {v : Val t} (hs : ZSScalRel cfg ρ₁ ρ₂ s t v) :
    ZSScalRel cfg ρ₂ ρ₁ s t v := by
  by_cases ht : t = i64
  · subst ht
    cases s with
    | any | range _ _ _ => exact hs
    | regCap r lo => exact ⟨hs.1, hs.2.1, (hsz r hs.1) ▸ hs.2.2⟩
    | shiftedCap r h lo => exact ⟨hs.1, hs.2.1, (hsz r hs.1) ▸ hs.2.2⟩
    | baseCap r lo => exact ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
    | invBaseCap r =>
      rcases hs with ⟨hr, x, hv, hf1, hf2⟩
      exact ⟨hr, x, hv, hf2, hf1⟩
  · exact zsScalRel_of_ne_i64 ht hs ρ₂ ρ₁

theorem ZSScalRel.trans {cfg : ZSCfg} {ρ₁ ρm ρ₂ : Placement}
    {s : ZSScalInfo} {t : Ty} {v : Val t}
    (hs1 : ZSScalRel cfg ρ₁ ρm s t v) (hs2 : ZSScalRel cfg ρm ρ₂ s t v) :
    ZSScalRel cfg ρ₁ ρ₂ s t v := by
  by_cases ht : t = i64
  · subst ht
    cases s with
    | any | range _ _ _ | regCap _ _ | shiftedCap _ _ _ => exact hs1
    | baseCap r lo => exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs2.2.2.2⟩
    | invBaseCap r =>
      rcases hs1 with ⟨hr, x₁, hv1, hf1, _⟩
      rcases hs2 with ⟨_, x₂, hv2, _, hf2⟩
      have hx1 : x₁ < 2 ^ 64 := by omega
      have hx2 : x₂ < 2 ^ 64 := by omega
      have hxeq : x₁ = x₂ := by omega
      subst hxeq
      exact ⟨hr, x₁, hv1, hf1, hf2⟩
  · exact zsScalRel_of_ne_i64 ht hs1 ρ₁ ρ₂

@[expose] def zsCapOk (cfg : ZSCfg) (ρm : Placement) (s : ZSScalInfo) (t : Ty) (v : Val t) : Prop :=
  match s, t, v with
  | .baseCap _ _, .bits 64, v64 => v64.toNat ≤ zsTotalSize cfg ρm
  | .invBaseCap _, .bits 64, v64 => ∀ x, v64.toNat = 2 ^ 64 - 1 - x → x ≤ zsTotalSize cfg ρm
  | _, _, _ => True

@[expose] def zsShOk (k : ZSRKind) : Prop :=
  match k with
  | .shiftedBase _ hh => hh < 2 ^ 40
  | _ => True

@[expose] def zsValCapOk (cfg : ZSCfg) (ρm : Placement) (k : ZSRKind) (t : Ty) (v : Val t) : Prop :=
  match k with
  | .scal s => zsCapOk cfg ρm s t v
  | _ => True

theorem ZSScalRel.reloc {cfg : ZSCfg} {ρ₁ ρ₂ ρm : Placement}
    (hfitM : ∀ r < cfg.numRegions, (ρm.base r).toNat + zsTotalSize cfg ρm + 2 ^ 40 < 2 ^ 64)
    {s : ZSScalInfo} {t : Ty} {v : Val t}
    (hs : ZSScalRel cfg ρ₁ ρ₂ s t v) (hCapOk : zsCapOk cfg ρm s t v) :
    ZSScalRel cfg ρ₁ ρm s t v := by
  by_cases ht : t = i64
  · subst ht
    cases s with
    | any | range _ _ _ | regCap _ _ | shiftedCap _ _ _ => exact hs
    | baseCap r lo =>
      have hm := hfitM r hs.1
      have hvle : v.toNat ≤ zsTotalSize cfg ρm := hCapOk
      exact ⟨hs.1, hs.2.1, hs.2.2.1, by omega⟩
    | invBaseCap r =>
      rcases hs with ⟨hr, x, hv, hf1, _⟩
      have hm := hfitM r hr
      have hxle : x ≤ zsTotalSize cfg ρm := hCapOk x hv
      exact ⟨hr, x, hv, hf1, by omega⟩
  · exact zsScalRel_of_ne_i64 ht hs ρ₁ ρm

private theorem zsValRel_non_scal_i64 {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k : ZSRKind} (hk : k.isScal = false) {t : Ty} {v₁ v₂ : Val t}
    (h : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) : t = i64 := by
  cases k with
  | scal _ => cases hk
  | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rfl
      · exfalso
        unfold ZSValRel at h
        simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h

private theorem bv64_add_left_cancel_zs {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (· - a) h
  simpa [BitVec.add_comm, BitVec.add_sub_cancel] using h1

private theorem base_add_ofNat_delta_zs (ρ₁ ρ₂ : Placement) (r : RegionId) (off : Nat) :
    ρ₁.base r + BitVec.ofNat 64 off + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
    Placement.base_add_delta]

theorem ZSValRel.symm {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t} (h : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ZSValRel cfg ρ₂ ρ₁ k t v₂ v₁ := by
  cases k with
  | scal info => rcases h with ⟨rfl, hs⟩; exact ⟨rfl, hs.symm hsz⟩
  | ptr r bnd =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    cases bnd with
    | unbnd =>
      rcases h with ⟨hr, rfl⟩
      refine ⟨hr, ?_⟩
      rw [Placement.delta_symm]; wnf_omega
    | bnd lo =>
      rcases h with ⟨hr, off, hlo, hhi, rfl, rfl⟩
      exact ⟨hr, off, hlo, (hsz r hr) ▸ hhi, rfl, rfl⟩
    | strictInReg =>
      rcases h with ⟨hr, off, hlt, rfl, rfl⟩
      exact ⟨hr, off, (hsz r hr) ▸ hlt, rfl, rfl⟩
    | room k =>
      rcases h with ⟨hr, off, hle, rfl, rfl⟩
      exact ⟨hr, off, (hsz r hr) ▸ hle, rfl, rfl⟩
    | tail hh hi =>
      rcases h with ⟨hr, hhi, off, h1, h2, rfl, rfl⟩
      exact ⟨hr, hhi, off, h1, h2, rfl, rfl⟩
  | hdr r lo hi step =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, off, hlo, hhi, hd, hsz', rfl, rfl⟩
    exact ⟨hr, off, hlo, hhi, hd, (hsz r hr) ▸ hsz', rfl, rfl⟩
  | optPtr r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, hle, rfl, rfl⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hr, Or.inr ⟨off, (hsz r hr) ▸ hle, rfl, rfl⟩⟩
  | optHdr r off =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨hle, rfl, rfl⟩⟩
    · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hr, Or.inr ⟨(hsz r hr) ▸ hle, rfl, rfl⟩⟩
  | optPtrOff r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, rfl | rfl⟩
    · exact ⟨hr, Or.inl rfl⟩
    · refine ⟨hr, Or.inr ?_⟩
      rw [Placement.delta_symm]; wnf_omega
  | shiftedBase r hh =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, h1, h2, rfl, rfl⟩
    exact ⟨hr, h2, h1, rfl, rfl⟩
  | wrapLimit r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, rfl, rfl⟩
    exact ⟨hr, rfl, rfl⟩

theorem ZSValRel.trans {cfg : ZSCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ZSValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {k : ZSRKind} (htr : k.isTransitive = true) {t : Ty} {v₁ vm v₂ : Val t}
    (h1 : ZSValRel cfg ρ₁ ρm k t v₁ vm) (h2 : ZSValRel cfg ρm ρ₂ k t vm v₂) :
    ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂ := by
  cases k with
  | optPtrOff _ => cases htr
  | scal info =>
    rcases h1 with ⟨rfl, hs1⟩; rcases h2 with ⟨rfl, hs2⟩
    exact ⟨rfl, hs1.trans hs2⟩
  | ptr r bnd =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    cases bnd with
    | unbnd =>
      rcases h1 with ⟨hr, rfl⟩; rcases h2 with ⟨_, rfl⟩
      exact ⟨hr, by rw [BitVec.add_assoc, Placement.delta_add]⟩
    | bnd lo =>
      rcases h1 with ⟨hr, o1, hlo1, hhi1, rfl, rfl⟩
      rcases h2 with ⟨_, o2, _, hhi2, heq, rfl⟩
      have ho : o1 = o2 := hVm.add_ofNat_inj hr ((hsz1m r hr) ▸ hhi1) hhi2 heq
      subst ho; exact ⟨hr, o1, hlo1, hhi1, rfl, rfl⟩
    | strictInReg =>
      rcases h1 with ⟨hr, o1, hlt1, rfl, rfl⟩
      rcases h2 with ⟨_, o2, hlt2, heq, rfl⟩
      have ho : o1 = o2 :=
        hVm.add_ofNat_inj hr (Nat.le_of_lt ((hsz1m r hr) ▸ hlt1)) (Nat.le_of_lt hlt2) heq
      subst ho; exact ⟨hr, o1, hlt1, rfl, rfl⟩
    | room k =>
      rcases h1 with ⟨hr, o1, hle1, rfl, rfl⟩
      rcases h2 with ⟨_, o2, hle2, heq, rfl⟩
      have ho : o1 = o2 := hVm.add_ofNat_inj hr (by rw [← hsz1m r hr]; omega) (by omega) heq
      subst ho; exact ⟨hr, o1, hle1, rfl, rfl⟩
    | tail hh hi =>
      rcases h1 with ⟨hr, hhi, o1, h1a, h1b, rfl, rfl⟩
      rcases h2 with ⟨_, _, o2, _, h2b, heq, rfl⟩
      have hc : BitVec.ofNat 64 o1 = BitVec.ofNat 64 o2 := bv64_add_left_cancel_zs heq
      have htn := congrArg BitVec.toNat hc
      have hlim : zsMaxTailHi < 2 ^ 64 := by decide
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at htn
      subst htn; exact ⟨hr, hhi, o1, h1a, h1b, rfl, rfl⟩
  | hdr r lo hi step =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    rcases h1 with ⟨hr, o1, hlo1, hhi1, hd1, hsz1, rfl, rfl⟩
    rcases h2 with ⟨_, o2, _, _, _, hsz2, heq, rfl⟩
    have ho : o1 = o2 := hVm.add_ofNat_inj hr ((hsz1m r hr) ▸ hsz1) hsz2 heq
    subst ho; exact ⟨hr, o1, hlo1, hhi1, hd1, hsz1, rfl, rfl⟩
  | optPtr r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    rcases h1 with ⟨hr, ⟨rfl, rfl⟩ | ⟨o1, hle1, rfl, rfl⟩⟩
    · rcases h2 with ⟨_, ⟨_, rfl⟩ | ⟨o2, hle2, h0, _⟩⟩
      · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd h0.symm (hVm.add_ofNat_ne_zero hr hle2)
    · rcases h2 with ⟨_, ⟨h0, _⟩ | ⟨o2, hle2, heq, rfl⟩⟩
      · exact absurd h0 (hVm.add_ofNat_ne_zero hr ((hsz1m r hr) ▸ hle1))
      · have ho : o1 = o2 := hVm.add_ofNat_inj hr ((hsz1m r hr) ▸ hle1) hle2 heq
        subst ho; exact ⟨hr, Or.inr ⟨o1, hle1, rfl, rfl⟩⟩
  | optHdr r off =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    rcases h1 with ⟨hr, ⟨rfl, rfl⟩ | ⟨hle1, rfl, rfl⟩⟩
    · rcases h2 with ⟨_, ⟨_, rfl⟩ | ⟨hle2, h0, _⟩⟩
      · exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd h0.symm (hVm.add_ofNat_ne_zero hr hle2)
    · rcases h2 with ⟨_, ⟨h0, _⟩ | ⟨_, _, rfl⟩⟩
      · exact absurd h0 (hVm.add_ofNat_ne_zero hr ((hsz1m r hr) ▸ hle1))
      · exact ⟨hr, Or.inr ⟨hle1, rfl, rfl⟩⟩
  | shiftedBase r hh =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    rcases h1 with ⟨hr, h1a, _, rfl, _⟩; rcases h2 with ⟨_, _, h2b, _, rfl⟩
    exact ⟨hr, h1a, h2b, rfl, rfl⟩
  | wrapLimit r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h1
    rcases h1 with ⟨hr, rfl, _⟩; rcases h2 with ⟨_, _, rfl⟩
    exact ⟨hr, rfl, rfl⟩

theorem ZSTupValRel.symm {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r) :
    ∀ {ks : List ZSRKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → ZSTupValRel cfg ρ₂ ρ₁ ks ts xs₂ xs₁
  | [], [], (), (), _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), ⟨h, hs⟩ => ⟨h.symm hsz, ZSTupValRel.symm hsz hs⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => False.elim h

theorem ZSTupValRel.trans {cfg : ZSCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ZSValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r) :
    ∀ {ks : List ZSRKind} (_htr : ks.all ZSRKind.isTransitive = true)
      {ts : List Ty} {xs₁ xsm xs₂ : Tup Val ts},
      ZSTupValRel cfg ρ₁ ρm ks ts xs₁ xsm →
      ZSTupValRel cfg ρm ρ₂ ks ts xsm xs₂ →
      ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | [], _, [], (), (), (), _, _ => trivial
  | k :: ks, htr, _ :: _, (_, _), (_, _), (_, _), ⟨h1, hs1⟩, ⟨h2, hs2⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at htr
      exact ⟨h1.trans hVm hsz1m htr.1 h2, ZSTupValRel.trans hVm hsz1m htr.2 hs1 hs2⟩
  | [], _, _ :: _, _, _, _, h, _ | _ :: _, _, [], _, _, _, h, _ => False.elim h

private theorem loadVal_i64_of_loadBytes_zs {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : m.loadBytes a 8 = some bs) :
    loadVal m i64 a = some (BitVec.ofInt 64 (Int.ofBytes bs)) := by
  unfold loadVal
  dsimp only [Ty.bytes, Ty.size]
  rw [mem_loadInt_def, h]
  rfl

private theorem loadVal_i64_some_loadBytes_zs {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) :
    ∃ bs : List UInt8, m.loadBytes a 8 = some bs ∧ v = BitVec.ofInt 64 (Int.ofBytes bs) := by
  unfold loadVal at h
  dsimp only [Ty.bytes, Ty.size] at h
  rw [mem_loadInt_def] at h
  cases hlb : m.loadBytes a 8 with
  | none => rw [hlb] at h; cases h
  | some bs =>
    rw [hlb] at h; dsimp only [Option.map, ofBits] at h
    cases h; exact ⟨bs, rfl, rfl⟩

private theorem loadBytes_isSome_at_zs {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) :
    ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome = true := by
  rw [mem_loadBytes_def] at h
  have hrec : ∀ (xs : List Nat) (res : List UInt8),
      (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id = some res →
      ∀ x ∈ xs, (m.get? (a + BitVec.ofNat 64 x)).isSome = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hx; cases hx
    | cons x xs ih =>
      intro res hres y hy
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hres
      cases hg : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hg] at hres; simp at hres
      | some _ =>
        rw [hg] at hres; simp only [Option.bind_some] at hres
        cases htl : (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id with
        | none => rw [htl] at hres; simp at hres
        | some tl =>
          rcases List.mem_cons.mp hy with rfl | hy'
          · rw [hg]; rfl
          · exact ih tl htl y hy'
  intro i hi
  exact hrec (List.range n) bs h i (List.mem_range.mpr hi)

private theorem loadBytes_exists_of_isSome_zs {m : Mem 64} {a : BitVec 64} {n : Nat}
    (hall : ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome = true) :
    ∃ bs : List UInt8, m.loadBytes a n = some bs := by
  rw [mem_loadBytes_def]
  have hrec : ∀ xs : List Nat, (∀ x ∈ xs, x < n) →
      ∃ bs : List UInt8, (xs.map fun j => m.get? (a + BitVec.ofNat 64 j)).mapM id = some bs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x xs ih =>
      intro hxs
      have hx := hall x (hxs x List.mem_cons_self)
      cases hg : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hg] at hx; cases hx
      | some b =>
        obtain ⟨tl, htl⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        exact ⟨b :: tl, by
          simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind, hg, htl,
            Option.bind_some]; rfl⟩
  exact hrec (List.range n) (fun _ hx => List.mem_range.mp hx)

private theorem loadVal_i64_transfer_zs {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) {r : RegionId} (hr : r < cfg.numRegions)
    {off : Nat} (hoff : off + 8 ≤ ρ₁.size r) {v₁ : BitVec 64}
    (hl₁ : loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 off) = some v₁) :
    ∃ v₂, loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 off) = some v₂ := by
  obtain ⟨bs₁, hbs₁, _⟩ := loadVal_i64_some_loadBytes_zs hl₁
  have hall1 := loadBytes_isSome_at_zs hbs₁
  have hall2 : ∀ i < 8, (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i)).isSome = true := fun i hi => by
    have h1 := hall1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
    exact (hm.mappedEq r hr (off + i) (by omega)).mp h1
  obtain ⟨bs₂, hbs₂⟩ := loadBytes_exists_of_isSome_zs hall2
  exact ⟨BitVec.ofInt 64 (Int.ofBytes bs₂), loadVal_i64_of_loadBytes_zs hbs₂⟩

theorem ZSMemRel.symm {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ZSMemRel cfg ρ₂ ρ₁ m₂ m₁ where
  dom₁ := hm.dom₂
  dom₂ := hm.dom₁
  mappedEq := fun r hr off hoff => (hm.mappedEq r hr off ((hsz r hr).symm ▸ hoff)).symm
  scalarBytes := fun r hr off hoff hsc =>
    (hm.scalarBytes r hr off ((hsz r hr).symm ▸ hoff) hsc).symm
  ptrSlots := fun r hr sd hsd q hne v₂ v₁ hl₂ hl₁ =>
    (hm.ptrSlots r hr sd hsd q hne v₁ v₂ hl₁ hl₂).symm hsz
  fieldRanges₁ := hm.fieldRanges₂
  fieldRanges₂ := hm.fieldRanges₁

theorem ZSCfg.noOptPtrOff_sound {cfg : ZSCfg} (h : cfg.noOptPtrOff = true)
    {r : RegionId} (hr : r < cfg.numRegions) {sd : ZSStructDesc} (hsd : cfg.struct? r = some sd)
    (q : Nat) (r' : RegionId) : sd.slotKind q ≠ .optPtrOff r' := by
  intro hck
  by_cases hq8 : 8 * q + 8 ≤ sd.size
  · have hmem : cfg.regionSpec r ∈ cfg.regions := by
      unfold ZSCfg.regionSpec
      have hrec : ∀ (xs : List ZSRegionSpec) (idx : Nat), idx < xs.length →
          ∃ x, listGet? xs idx = some x ∧ x ∈ xs := by
        intro xs; induction xs with
        | nil => intro _ hlt; cases hlt
        | cons a as ih =>
          intro idx hlt; cases idx with
          | zero => exact ⟨a, rfl, List.mem_cons_self⟩
          | succ j =>
            obtain ⟨x, hx, hm⟩ := ih j (Nat.lt_of_succ_lt_succ hlt)
            exact ⟨x, hx, List.mem_cons_of_mem _ hm⟩
      obtain ⟨x, hx, hm⟩ := hrec cfg.regions r hr; rw [hx]; exact hm
    have h1 := List.all_eq_true.mp h (cfg.regionSpec r) hmem
    have hsd' : (cfg.regionSpec r).struct? = some sd := hsd
    rw [hsd'] at h1
    have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr (by omega))
    rw [hck] at h2; cases h2
  · unfold ZSStructDesc.slotKind at hck; simp [hq8] at hck

theorem ZSMemRel.trans_opt {cfg : ZSCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ZSValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    {m₁ mm m₂ : Mem 64}
    (hm1 : ZSMemRel cfg ρ₁ ρm m₁ mm) (hm2 : ZSMemRel cfg ρm ρ₂ mm m₂)
    (hopt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      ∃ v, loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some v ∧
           loadVal mm i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) = some v ∧
           loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v) :
    ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ where
  dom₁ := hm1.dom₁
  dom₂ := hm2.dom₂
  mappedEq := fun r hr off hoff =>
    (hm1.mappedEq r hr off hoff).trans (hm2.mappedEq r hr off ((hsz1m r hr) ▸ hoff))
  scalarBytes := fun r hr off hoff hsc =>
    (hm1.scalarBytes r hr off hoff hsc).trans (hm2.scalarBytes r hr off ((hsz1m r hr) ▸ hoff) hsc)
  ptrSlots := fun r hr sd hsd q hne v₁ v₂ hl₁ hl₂ => by
    have hq8 : 8 * q + 8 ≤ sd.size := by
      by_cases h : 8 * q + 8 ≤ sd.size
      · exact h
      · exfalso; apply hne; unfold ZSStructDesc.slotKind; simp [h]
    have hsd_sz : sd.size ≤ ρ₁.size r := by rw [hsz1m r hr]; exact hVm.structSize r hr sd hsd
    obtain ⟨vm, hlm⟩ := loadVal_i64_transfer_zs hm1 hr (by omega) hl₁
    have hr1 := hm1.ptrSlots r hr sd hsd q hne v₁ vm hl₁ hlm
    have hr2 := hm2.ptrSlots r hr sd hsd q hne vm v₂ hlm hl₂
    cases hck : sd.slotKind q with
    | optPtrOff r' =>
      obtain ⟨v0, h01, _, h02⟩ := hopt r hr sd hsd q r' hck
      have hv1 : v₁ = v0 := Option.some.inj (hl₁.symm.trans h01)
      have hv2 : v₂ = v0 := Option.some.inj (hl₂.symm.trans h02)
      rw [hck] at hr1
      exact ⟨hr1.1, Or.inl (hv1.trans hv2.symm)⟩
    | ptr _ b =>
      rw [hck] at hr1 hr2
      exact hr1.trans hVm hsz1m (by cases b <;> rfl) hr2
    | _ =>
      rw [hck] at hr1 hr2
      exact hr1.trans hVm hsz1m rfl hr2
  fieldRanges₁ := hm1.fieldRanges₁
  fieldRanges₂ := hm2.fieldRanges₂

theorem ZSMemRel.trans {cfg : ZSCfg} {ρ₁ ρm ρ₂ : Placement}
    (hVm : ZSValidPlacement cfg ρm)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hnoOpt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q ≠ .optPtrOff r')
    {m₁ mm m₂ : Mem 64}
    (hm1 : ZSMemRel cfg ρ₁ ρm m₁ mm) (hm2 : ZSMemRel cfg ρm ρ₂ mm m₂) :
    ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ :=
  ZSMemRel.trans_opt hVm hsz1m hm1 hm2 fun r hr sd hsd q r' hck =>
    absurd hck (hnoOpt r hr sd hsd q r')

/-- Every `zsRelocVal` maps a `ZSValRel ρ₁ ρ₂` witness into a `ZSValRel ρ₁ ρm` witness. -/
theorem zsRelocVal_rel {cfg : ZSCfg} {ρ₁ ρ₂ ρm : Placement}
    (hge40 : ∀ r < cfg.numRegions, 2 ^ 40 ≤ (ρm.base r).toNat)
    (hfitM : ∀ r < cfg.numRegions, (ρm.base r).toNat + zsTotalSize cfg ρm + 2 ^ 40 < 2 ^ 64)
    {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t}
    (h : ZSValRel cfg ρ₁ ρ₂ k t v₁ v₂)
    (hShOk : zsShOk k) (hCapOk : zsValCapOk cfg ρm k t v₁) :
    ZSValRel cfg ρ₁ ρm k t v₁ (zsRelocVal ρ₁ ρm k t v₁) := by
  cases k with
  | scal info =>
    rcases h with ⟨_, hs⟩
    exact ⟨rfl, hs.reloc hfitM hCapOk⟩
  | ptr r bnd =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    cases bnd with
    | unbnd => exact ⟨h.1, rfl⟩
    | bnd lo =>
      rcases h with ⟨hr, off, hlo, hhi, rfl, _⟩
      exact ⟨hr, off, hlo, hhi, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩
    | strictInReg =>
      rcases h with ⟨hr, off, hlt, rfl, _⟩
      exact ⟨hr, off, hlt, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩
    | room k =>
      rcases h with ⟨hr, off, hle, rfl, _⟩
      exact ⟨hr, off, hle, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩
    | tail hh hi =>
      rcases h with ⟨hr, hhi, off, h1, h2, rfl, _⟩
      exact ⟨hr, hhi, off, h1, h2, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩
  | hdr r lo hi step =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, off, hlo, hhi, hd, hsz, rfl, _⟩
    exact ⟨hr, off, hlo, hhi, hd, hsz, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩
  | optPtr r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    dsimp only [zsRelocVal]
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨off, hle, rfl, _⟩⟩
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hz : ρ₁.base r + BitVec.ofNat 64 off = 0#64
      · simp only [hz, beq_self_eq_true, ↓reduceIte]; exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · have hbf : (ρ₁.base r + BitVec.ofNat 64 off == 0#64) = false := beq_false_of_ne hz
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hr, Or.inr ⟨off, hle, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩⟩
  | optHdr r off =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    dsimp only [zsRelocVal]
    rcases h with ⟨hr, ⟨rfl, _⟩ | ⟨hle, rfl, _⟩⟩
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hz : ρ₁.base r + BitVec.ofNat 64 off = 0#64
      · simp only [hz, beq_self_eq_true, ↓reduceIte]; exact ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
      · have hbf : (ρ₁.base r + BitVec.ofNat 64 off == 0#64) = false := beq_false_of_ne hz
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hr, Or.inr ⟨hle, rfl, base_add_ofNat_delta_zs ρ₁ ρm r off⟩⟩
  | optPtrOff r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    by_cases h0 : v₁ = 0#64
    · subst h0; exact ⟨h.1, Or.inl rfl⟩
    · simp only [zsRelocVal, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h.1, Or.inr rfl⟩
  | shiftedBase r hh =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    rcases h with ⟨hr, h1a, _, rfl, _⟩
    have h40 := hge40 r hr
    have hsh : hh < 2 ^ 40 := hShOk
    exact ⟨hr, h1a, by omega, rfl, rfl⟩
  | wrapLimit r =>
    obtain rfl : t = i64 := zsValRel_non_scal_i64 rfl h
    exact ⟨h.1, h.2.1, rfl⟩

private theorem zs_getElem?_ofList_unique {α : Type} {xs : List (BitVec 64 × α)}
    (hpw : xs.Pairwise fun a b => (a.1 == b.1) = false)
    {k : BitVec 64} {v : α} (hmem : (k, v) ∈ xs) :
    (Std.ExtHashMap.ofList xs).get? k = some v := by
  rw [ExtHashMap.get?_eq_getElem?]
  exact ExtHashMap.getElem?_ofList_of_mem (k_beq := by simp) hpw hmem

/-- Explicit `zsRelocMem` constructs a `ZSMemRel`-related memory at `ρm`! -/
theorem zsRelocMem_rel_opt {cfg : ZSCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) (hVm : ZSValidPlacement cfg ρm)
    (hge40 : ∀ r < cfg.numRegions, 2 ^ 40 ≤ (ρm.base r).toNat)
    (hfitM : ∀ r < cfg.numRegions, (ρm.base r).toNat + zsTotalSize cfg ρm + 2 ^ 40 < 2 ^ 64)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hfrs : cfg.fieldRangesScalar = true)
    (hShOk : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ZSMemRel cfg ρ₁ ρm m₁ (zsRelocMem cfg ρ₁ ρm m₁) ∧
    (∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some 0#64 →
      loadVal (zsRelocMem cfg ρ₁ ρm m₁) i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) = some 0#64) := by
  let ents := (List.range cfg.numRegions).flatMap (zsRelocRegionEntries cfg ρ₁ ρm m₁)
  have hkeys : ∀ e ∈ ents, ∃ r < cfg.numRegions, ∃ off < ρ₁.size r,
      e.1 = ρm.base r + BitVec.ofNat 64 off ∧
      zsRelocByteAt cfg ρ₁ ρm m₁ r off = some e.2 := by
    intro e he
    obtain ⟨r, hr, hre⟩ := List.mem_flatMap.mp he
    have hr' := List.mem_range.mp hr
    obtain ⟨off, hoff, hfe⟩ := List.mem_filterMap.mp hre
    have hoff' := List.mem_range.mp hoff
    cases hba : zsRelocByteAt cfg ρ₁ ρm m₁ r off with
    | none => rw [hba] at hfe; cases hfe
    | some b =>
      rw [hba] at hfe; simp only [Option.map_some, Option.some.injEq] at hfe
      rw [← hfe]; exact ⟨r, hr', off, hoff', rfl, hba⟩
  have hnodup : (ents.map Prod.fst).Nodup := by
    have hnd_r : ∀ r < cfg.numRegions,
        ((zsRelocRegionEntries cfg ρ₁ ρm m₁ r).map Prod.fst).Nodup := by
      intro r hr
      unfold zsRelocRegionEntries
      have hgen : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x < ρ₁.size r) →
          ((xs.filterMap fun off =>
              (zsRelocByteAt cfg ρ₁ ρm m₁ r off).map fun b =>
                (ρm.base r + BitVec.ofNat 64 off, b)).map Prod.fst).Nodup := by
        intro xs
        induction xs with
        | nil => intro _ _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd hlt
          rw [List.nodup_cons] at hnd
          simp only [List.filterMap_cons]
          cases hba : zsRelocByteAt cfg ρ₁ ρm m₁ r x with
          | none =>
            exact ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
          | some b =>
            simp only [Option.map_some, List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
            obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hp
            cases hby : zsRelocByteAt cfg ρ₁ ρm m₁ r y with
            | none => rw [hby] at hfy; cases hfy
            | some b' =>
              rw [hby] at hfy; simp only [Option.map_some, Option.some.injEq] at hfy
              subst hfy; dsimp only at hpeq
              have hxlt := hlt x List.mem_cons_self
              have hylt := hlt y (List.mem_cons_of_mem _ hy)
              have hxy := hVm.add_ofNat_inj hr (Nat.le_of_lt ((hsz1m r hr) ▸ hylt))
                (Nat.le_of_lt ((hsz1m r hr) ▸ hxlt)) hpeq
              exact hnd.1 (hxy ▸ hy)
      exact hgen (List.range (ρ₁.size r)) List.nodup_range (fun _ hx => List.mem_range.mp hx)
    have hgen_rs : ∀ rs : List Nat, rs.Nodup → (∀ r ∈ rs, r < cfg.numRegions) →
        ((rs.flatMap (zsRelocRegionEntries cfg ρ₁ ρm m₁)).map Prod.fst).Nodup := by
      intro rs
      induction rs with
      | nil => intro _ _; exact List.nodup_nil
      | cons r rs ih =>
        intro hnd hlt
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨hnd_r r (hlt r List.mem_cons_self),
          ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab
        subst hab
        obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
        obtain ⟨pb, hpb, hpeq⟩ := List.mem_map.mp hb
        obtain ⟨oa, hoa, hfa⟩ := List.mem_filterMap.mp hpa
        obtain ⟨r', hr', hpb'⟩ := List.mem_flatMap.mp hpb
        obtain ⟨ob, hob, hfb⟩ := List.mem_filterMap.mp hpb'
        cases h1 : zsRelocByteAt cfg ρ₁ ρm m₁ r oa with
        | none => rw [h1] at hfa; cases hfa
        | some ba =>
          rw [h1] at hfa; simp only [Option.map_some, Option.some.injEq] at hfa; subst hfa
          cases h2 : zsRelocByteAt cfg ρ₁ ρm m₁ r' ob with
          | none => rw [h2] at hfb; cases hfb
          | some bb =>
            rw [h2] at hfb; simp only [Option.map_some, Option.some.injEq] at hfb; subst hfb
            dsimp only at hpeq
            have hne : r ≠ r' := fun h => hnd.1 (h ▸ hr')
            exact hVm.disjoint r (hlt r List.mem_cons_self) r' (hlt r' (List.mem_cons_of_mem _ hr'))
              hne _ ⟨oa, (hsz1m r (hlt r List.mem_cons_self)) ▸ List.mem_range.mp hoa, rfl⟩
              ⟨ob, (hsz1m r' (hlt r' (List.mem_cons_of_mem _ hr'))) ▸ List.mem_range.mp hob,
                hpeq.symm⟩
    exact hgen_rs (List.range cfg.numRegions) List.nodup_range (fun _ hr => List.mem_range.mp hr)
  have hdist : ents.Pairwise (fun x y => (x.1 == y.1) = false) := by
    have hpw := List.nodup_iff_pairwise_ne.mp hnodup
    rw [List.pairwise_map] at hpw
    exact hpw.imp fun hne => beq_false_of_ne hne
  have hget_iff : ∀ k b, (zsRelocMem cfg ρ₁ ρm m₁).get? k = some b ↔ (k, b) ∈ ents := by
    intro k b
    unfold zsRelocMem
    constructor
    · intro h
      have hmem : k ∈ ExtHashMap.ofList ents := by
        rw [ExtHashMap.mem_iff_isSome_getElem?, ← ExtHashMap.get?_eq_getElem?, h]; rfl
      rw [ExtHashMap.mem_ofList, List.contains_iff_exists_mem_beq] at hmem
      obtain ⟨x, hx, hbeq⟩ := hmem
      obtain ⟨⟨px, bx⟩, hpx, rfl⟩ := List.mem_map.mp hx
      simp only [beq_iff_eq] at hbeq; subst hbeq
      have hgetv := zs_getElem?_ofList_unique hdist hpx
      rw [hgetv, Option.some.injEq] at h
      exact h ▸ hpx
    · exact zs_getElem?_ofList_unique hdist
  have hget_at : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
      (zsRelocMem cfg ρ₁ ρm m₁).get? (ρm.base r + BitVec.ofNat 64 off) =
        zsRelocByteAt cfg ρ₁ ρm m₁ r off := by
    intro r hr off hoff
    cases hba : zsRelocByteAt cfg ρ₁ ρm m₁ r off with
    | some b =>
      rw [hget_iff]
      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
      refine List.mem_filterMap.mpr ⟨off, List.mem_range.mpr hoff, ?_⟩
      rw [hba]; rfl
    | none =>
      cases hg : (zsRelocMem cfg ρ₁ ρm m₁).get? (ρm.base r + BitVec.ofNat 64 off) with
      | none => rfl
      | some b =>
        exfalso
        have hmem := (hget_iff _ b).mp hg
        obtain ⟨r', hr', off', hoff', heq, hba'⟩ := hkeys _ hmem
        by_cases hrr : r = r'
        · subst hrr
          have ho := hVm.add_ofNat_inj hr (Nat.le_of_lt ((hsz1m r hr) ▸ hoff))
            (Nat.le_of_lt ((hsz1m r hr) ▸ hoff')) heq
          subst ho; rw [hba] at hba'; cases hba'
        · exact hVm.disjoint r hr r' hr' hrr _
            ⟨off, (hsz1m r hr) ▸ hoff, rfl⟩ ⟨off', (hsz1m r' hr') ▸ hoff', heq⟩
  have hba_isSome : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
      (zsRelocByteAt cfg ρ₁ ρm m₁ r off).isSome ↔
        (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome := by
    intro r hr off hoff
    unfold zsRelocByteAt
    cases hst : cfg.struct? r with
    | none => exact Iff.rfl
    | some sd =>
      dsimp only
      cases hck : sd.slotKind (off / 8) with
      | scal | shiftedCap _ _ => exact Iff.rfl
      | ptr _ _ | optPtr _ | optPtrOff _ | shiftedBase _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
        dsimp only
        cases hlv : loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * (off / 8))) with
        | none => exact Iff.rfl
        | some v₁ =>
          let rv := zsRelocVal ρ₁ ρm (ZSRKind.ofCellKind (sd.slotKind (off / 8))) i64 v₁
          have hidx : off % 8 < (Int.toBytes 8 rv.toInt).length := by
            rw [Int.toBytes_length]; omega
          have hsm : ((Int.toBytes 8 rv.toInt)[off % 8]?).isSome = true := by
            rw [List.getElem?_eq_getElem hidx]; rfl
          dsimp only [rv] at hsm; rw [hck] at hsm
          have h1sm : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome = true := by
            obtain ⟨bs, hbs, _⟩ := loadVal_i64_some_loadBytes_zs hlv
            have hg := loadBytes_isSome_at_zs hbs (off % 8) (by omega)
            rw [BitVec.add_assoc, ← BitVec.ofNat_add,
              show 8 * (off / 8) + off % 8 = off by omega] at hg
            exact hg
          rw [hsm, h1sm]
  have hsc_eq : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r, cfg.isScalarByte r off = true →
      (zsRelocMem cfg ρ₁ ρm m₁).get? (ρm.base r + BitVec.ofNat 64 off) =
        m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) := by
    intro r hr off hoff hsc
    rw [hget_at r hr off hoff]
    unfold zsRelocByteAt
    unfold ZSCfg.isScalarByte at hsc
    cases hst : cfg.struct? r with
    | none => rfl
    | some sd =>
      rw [hst] at hsc; unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot at hsc
      dsimp only
      by_cases hlt : off < sd.size
      · simp only [hlt, ↓reduceIte] at hsc
        cases hck : sd.slotKind (off / 8) <;> rw [hck] at hsc <;> first | rfl | cases hsc
      · have hq : ¬ (8 * (off / 8) + 8 ≤ sd.size) := by omega
        have hsc0 : sd.slotKind (off / 8) = .scal := by
          unfold ZSStructDesc.slotKind; simp [hq]
        rw [hsc0]
  refine ⟨⟨hm.dom₁, ?_, ?_, ?_, ?_, hm.fieldRanges₁, ?_⟩, fun r hr sd hsd q r' hck hl₁ => ?_⟩
  · intro p hp
    cases hg : (zsRelocMem cfg ρ₁ ρm m₁).get? p with
    | none => rw [hg] at hp; cases hp
    | some b =>
      obtain ⟨r, hr, off, hoff, rfl, _⟩ := hkeys (p, b) ((hget_iff p b).mp hg)
      exact ⟨r, hr, off, (hsz1m r hr) ▸ hoff, rfl⟩
  · intro r hr off hoff
    rw [hget_at r hr off hoff]
    exact (hba_isSome r hr off hoff).symm
  · intro r hr off hoff hsc; exact (hsc_eq r hr off hoff hsc).symm
  · intro r hr sd hsd q hne v₁ vm hl₁ hlm
    have hq8 : 8 * q + 8 ≤ sd.size := by
      by_cases h : 8 * q + 8 ≤ sd.size
      · exact h
      · exfalso; apply hne; unfold ZSStructDesc.slotKind; simp [h]
    have hsd_sz : sd.size ≤ ρ₁.size r := hV₁.structSize r hr sd hsd
    obtain ⟨v₂, hl₂⟩ := loadVal_i64_transfer_zs hm hr (by omega) hl₁
    have hrel12 := hm.ptrSlots r hr sd hsd q hne v₁ v₂ hl₁ hl₂
    have hvm_eq : vm = zsRelocVal ρ₁ ρm (ZSRKind.ofCellKind (sd.slotKind q)) i64 v₁ := by
      cases hck : sd.slotKind q with
      | scal => exact absurd hck hne
      | shiftedCap r' hh =>
        have hsc_slot : ∀ i < 8, cfg.isScalarByte r (8 * q + i) = true := fun i hi => by
          unfold ZSCfg.isScalarByte; rw [hsd]; unfold ZSStructDesc.isScalarByte
          simp only [show 8 * q + i < sd.size by omega, ↓reduceIte]
          unfold ZSStructDesc.isPureScalarSlot
          rw [show (8 * q + i) / 8 = q by omega, hck]
        have hcongr : loadVal (zsRelocMem cfg ρ₁ ρm m₁) i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) =
            loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) := by
          unfold loadVal; dsimp only [Ty.bytes, Ty.size]
          rw [mem_loadInt_def, mem_loadInt_def, mem_loadBytes_def, mem_loadBytes_def]
          have hmap : ((List.range 8).map fun j => (zsRelocMem cfg ρ₁ ρm m₁).get?
              (ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)) =
              ((List.range 8).map fun j => m₁.get?
                (ρ₁.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)) := by
            apply List.map_congr_left; intro i hi
            have hi8 := List.mem_range.mp hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hsc_eq r hr (8 * q + i) (by omega) (hsc_slot i hi8)
          rw [hmap]
        rw [hcongr, hl₁, Option.some.injEq] at hlm
        rw [← hlm]; rfl
      | ptr _ _ | optPtr _ | optPtrOff _ | shiftedBase _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
        let target := zsRelocVal ρ₁ ρm (ZSRKind.ofCellKind (sd.slotKind q)) i64 v₁
        have hlb : (zsRelocMem cfg ρ₁ ρm m₁).loadBytes (ρm.base r + BitVec.ofNat 64 (8 * q)) 8 =
            some (Int.toBytes 8 target.toInt) := by
          rw [mem_loadBytes_def]
          have hbi : ∀ i (hi : i < 8), (zsRelocMem cfg ρ₁ ρm m₁).get?
              (ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i) =
              some ((Int.toBytes 8 target.toInt)[i]'(by rw [Int.toBytes_length]; exact hi)) := by
            intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, hget_at r hr (8 * q + i) (by omega)]
            unfold zsRelocByteAt
            rw [hsd]; dsimp only
            have hdiv : (8 * q + i) / 8 = q := by omega
            have hmod : (8 * q + i) % 8 = i := by omega
            rw [hdiv, hmod, hck]; dsimp only; rw [hl₁]; dsimp only
            rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]
            simp only [target, hck]
          have hrec : ∀ (k : Nat) (hk : k ≤ 8),
              ((List.range k).map fun j => (zsRelocMem cfg ρ₁ ρm m₁).get?
                (ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)).mapM id =
              some ((Int.toBytes 8 target.toInt).take k) := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
              simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
                hbi k (by omega), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
              congr 1
              rw [List.take_add_one, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]
              simp
          have h8 := hrec 8 (Nat.le_refl 8)
          rw [List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl 8)] at h8
          exact h8
        have hlv : loadVal (zsRelocMem cfg ρ₁ ρm m₁) i64 (ρm.base r + BitVec.ofNat 64 (8 * q)) =
            some target := by
          rw [loadVal_i64_of_loadBytes_zs hlb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl target]
        rw [hlv, Option.some.injEq] at hlm
        simpa only [target, hck] using hlm.symm
    rw [hvm_eq]
    have hShSlot : zsShOk (ZSRKind.ofCellKind (sd.slotKind q)) := by
      cases hck : sd.slotKind q with
      | shiftedBase r' hh => exact hShOk r hr sd hsd q hh r' hck
      | ptr _ b => cases b <;> trivial
      | _ => trivial
    have hCapSlot : zsValCapOk cfg ρm (ZSRKind.ofCellKind (sd.slotKind q)) i64 v₁ := by
      cases sd.slotKind q with
      | ptr _ b => cases b <;> trivial
      | _ => trivial
    exact zsRelocVal_rel hge40 hfitM hrel12 hShSlot hCapSlot
  · intro r hr sd hsd fr hfr hbd bs hbs
    have hfr_sc : ∀ i < fr.width, cfg.isScalarByte r (fr.off + i) = true := by
      intro i hi
      unfold ZSCfg.fieldRangesScalar at hfrs
      have hr_mem : cfg.regionSpec r ∈ cfg.regions := by
        unfold ZSCfg.regionSpec
        have hrec : ∀ (xs : List ZSRegionSpec) (idx : Nat), idx < xs.length →
            ∃ x, listGet? xs idx = some x ∧ x ∈ xs := by
          intro xs
          induction xs with
          | nil => intro _ hlt; cases hlt
          | cons a as ih =>
            intro idx hlt
            cases idx with
            | zero => exact ⟨a, rfl, List.mem_cons_self⟩
            | succ j =>
              obtain ⟨x, hx, hm⟩ := ih j (Nat.lt_of_succ_lt_succ hlt)
              exact ⟨x, hx, List.mem_cons_of_mem _ hm⟩
        obtain ⟨x, hx, hxm⟩ := hrec cfg.regions r hr
        rw [hx]; exact hxm
      have h1 := List.all_eq_true.mp hfrs (cfg.regionSpec r) hr_mem
      have hsd' : (cfg.regionSpec r).struct? = some sd := hsd
      rw [hsd'] at h1
      have h2 := List.all_eq_true.mp h1 fr hfr
      have h3 := List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
      unfold ZSCfg.isScalarByte; rw [hsd]; exact h3
    have hsd_sz : sd.size ≤ ρ₁.size r := hV₁.structSize r hr sd hsd
    have hlb1 : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
      rw [mem_loadBytes_def] at hbs ⊢
      rw [← hbs]; congr 1; apply List.map_congr_left; intro i hi
      have hiw := List.mem_range.mp hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hsc_eq r hr (fr.off + i) (by omega) (hfr_sc i hiw)).symm
    exact hm.fieldRanges₁ r hr sd hsd fr hfr hbd bs hlb1
  · have hq8 : 8 * q + 8 ≤ sd.size := by
      by_cases h : 8 * q + 8 ≤ sd.size
      · exact h
      · exfalso; unfold ZSStructDesc.slotKind at hck; simp [h] at hck
    have hsd_sz : sd.size ≤ ρ₁.size r := hV₁.structSize r hr sd hsd
    have hlb : (zsRelocMem cfg ρ₁ ρm m₁).loadBytes (ρm.base r + BitVec.ofNat 64 (8 * q)) 8 =
        some (Int.toBytes 8 (0#64 : BitVec 64).toInt) := by
      rw [mem_loadBytes_def]
      have hbi : ∀ i (hi : i < 8), (zsRelocMem cfg ρ₁ ρm m₁).get?
          (ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i) =
          some ((Int.toBytes 8 (0#64 : BitVec 64).toInt)[i]'(by
            rw [Int.toBytes_length]; exact hi)) := by
        intro i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hget_at r hr (8 * q + i) (by omega)]
        unfold zsRelocByteAt; rw [hsd]; dsimp only
        rw [show (8 * q + i) / 8 = q by omega, show (8 * q + i) % 8 = i by omega, hck]
        dsimp only; rw [hl₁]; dsimp only [ZSRKind.ofCellKind, zsRelocVal]
        rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]
        rfl
      have hrec : ∀ (k : Nat) (hk : k ≤ 8),
          ((List.range k).map fun j => (zsRelocMem cfg ρ₁ ρm m₁).get?
            (ρm.base r + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)).mapM id =
          some ((Int.toBytes 8 (0#64 : BitVec 64).toInt).take k) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
            hbi k (by omega), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          congr 1
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]
          simp
      have h8 := hrec 8 (Nat.le_refl 8)
      rw [List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl 8)] at h8
      exact h8
    rw [loadVal_i64_of_loadBytes_zs hlb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl 0#64]

theorem zsRelocMem_rel {cfg : ZSCfg} {ρ₁ ρ₂ ρm : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) (hVm : ZSValidPlacement cfg ρm)
    (hge40 : ∀ r < cfg.numRegions, 2 ^ 40 ≤ (ρm.base r).toNat)
    (hfitM : ∀ r < cfg.numRegions, (ρm.base r).toNat + zsTotalSize cfg ρm + 2 ^ 40 < 2 ^ 64)
    (hsz1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r)
    (hfrs : cfg.fieldRangesScalar = true)
    (hShOk : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ZSMemRel cfg ρ₁ ρm m₁ (zsRelocMem cfg ρ₁ ρm m₁) :=
  (zsRelocMem_rel_opt hV₁ hVm hge40 hfitM hsz1m hfrs hShOk hm).1

end

/-! ## 8. `#assert_std3` Audit -/

#assert_std3 nativeBinAlignedSlabIndep_of_wp_const
#assert_std3 qbe3WpSingleton_exists_interpFn
#assert_std3 nativeBinAlignedSlabIndep_of_interp_reloc
#assert_std3 ZSCellKind
#assert_std3 ZSCellKind.beq
#assert_std3 ZSCellKind.beq_self
#assert_std3 ZSCellKind.eq_of_beq
#assert_std3 instDecidableEqZSCellKind
#assert_std3 ZSFieldRange
#assert_std3 ZSStructDesc
#assert_std3 ZSStructDesc.slotKind
#assert_std3 ZSStructDesc.isPureScalarSlot
#assert_std3 ZSStructDesc.isScalarByte
#assert_std3 ZSRegionSpec
#assert_std3 ZSCfg
#assert_std3 ZSCfg.numRegions
#assert_std3 ZSCfg.regionSpec
#assert_std3 ZSCfg.align8
#assert_std3 ZSCfg.struct?
#assert_std3 ZSCfg.isScalarRegion
#assert_std3 ZSCfg.isScalarByte
#assert_std3 ZSCfg.fieldRangesScalar
#assert_std3 ZSStructDesc.noOptPtrOff
#assert_std3 ZSCfg.noOptPtrOff
#assert_std3 ZSScalInfo
#assert_std3 ZSPtrBnd
#assert_std3 ZSRKind
#assert_std3 ZSSig
#assert_std3 ZSRKind.ofCellKind
#assert_std3 ZSRKind.isScal
#assert_std3 ZSRKind.isTransitive
#assert_std3 zsMaxTailHi
#assert_std3 ZSScalInfo.le
#assert_std3 ZSPtrBnd.le
#assert_std3 ZSRKind.le
#assert_std3 ZSScalInfo.join
#assert_std3 ZSPtrBnd.join
#assert_std3 ZSRKind.join
#assert_std3 zsInDom
#assert_std3 zsTotalSize
#assert_std3 ZSValidPlacement
#assert_std3 ZSValidPair
#assert_std3 ZSGoodPair
#assert_std3 ZSGoodPair.toValidPair
#assert_std3 ZSScalRel
#assert_std3 ZSPtrBndRel
#assert_std3 ZSValRel
#assert_std3 ZSTupValRel
#assert_std3 ZSFieldRangeOk
#assert_std3 ZSMemRel
#assert_std3 zsRelocVal
#assert_std3 zsRelocTup
#assert_std3 zsRelocByteAt
#assert_std3 zsRelocRegionEntries
#assert_std3 zsRelocMem
#assert_std3 ZSValidPlacement.base_pos
#assert_std3 ZSValidPlacement.add_ofNat_toNat
#assert_std3 ZSValidPlacement.add_ofNat_ne_zero
#assert_std3 ZSValidPlacement.add_ofNat_inj
#assert_std3 ZSValidPlacement.size_le_total
#assert_std3 ZSValidPlacement.size_le_max
#assert_std3 zsTotalSize_eq_of_sameSize
#assert_std3 ZSGoodPair.mk'
#assert_std3 ZSGoodPair.symm
#assert_std3 ZSGoodPair.exists_mid
#assert_std3 ZSScalRel.symm
#assert_std3 ZSScalRel.trans
#assert_std3 zsCapOk
#assert_std3 zsShOk
#assert_std3 zsValCapOk
#assert_std3 ZSScalRel.reloc
#assert_std3 ZSValRel.symm
#assert_std3 ZSValRel.trans
#assert_std3 ZSTupValRel.symm
#assert_std3 ZSTupValRel.trans
#assert_std3 ZSMemRel.symm
#assert_std3 ZSCfg.noOptPtrOff_sound
#assert_std3 ZSMemRel.trans_opt
#assert_std3 ZSMemRel.trans
#assert_std3 zsRelocVal_rel
#assert_std3 zsRelocMem_rel_opt
#assert_std3 zsRelocMem_rel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
