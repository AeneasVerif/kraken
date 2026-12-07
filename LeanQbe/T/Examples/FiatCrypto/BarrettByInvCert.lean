/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.FiatCrypto.Barrett.RidiculousFish
public import LeanQbe.T.Examples.FiatCrypto.ByInv.Divstep
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Verified `QbeUnit`s, `NativeProc`s & `<= std3` Guards (`BarrettByInvCert`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) packaging of both PR-FC-3 families
for dual-arch `byteSem` realization (verified per ISA in `FiatCryptoBarrettByInvX64Cert` and
`FiatCryptoBarrettByInvArm64Cert` to preserve strict x64/Arm64 module isolation):

1. `ctBarrettByInvUnit`: single verified `QbeUnit` containing all four division-free, branch-free
   DOIT constant-time kernels (`barrett_reduce32`, `barrett_reduce64`, `divstep64`, `divstep4`).
2. `modU16Unit`: verified `QbeUnit` containing BoringSSL's `mod_u16` (uses `clz` + public-divisor
   `udiv`, functionally verified, separated from the strict syntactic DOIT unit).
3. Five arch-free `NativeProc`s (`barrettReduce32Proc`, `barrettReduce64Proc`, `modU16Proc`,
   `divstep64Proc`, `divstep4Proc`) with closed `QbeCallSpec` proofs and `#assert_std3` audits.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.FiatCrypto.Barrett
open LeanQbe.T.Examples.FiatCrypto.ByInv

/-! ## 1. Verified `QbeUnit`s (`ctBarrettByInvUnit` and `modU16Unit`) -/

@[expose] public section

/-- Constant-time division-free, branch-free module (`barrett_reduce32`, `barrett_reduce64`,
`divstep64`, `divstep4`). -/
def ctBarrettByInvMod : Module :=
  ⟨[barrettReduce32Fn, barrettReduce64Fn, divstep64Fn, divstep4Fn], [], []⟩

def ctBarrettByInvEnv : Env
  | "barrett_reduce32", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => barrettReduce32Spec
  | "barrett_reduce64", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => barrettReduce64Spec
  | "divstep64", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => divstep64Spec
  | "divstep4", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => divstep4Spec
  | _, _, _ => fun _ _ _ _ => False

/-- BoringSSL `mod_u16` module (functionally verified; separated from the DOIT-only unit because
of its public-divisor `udiv`). -/
def modU16Mod : Module := ⟨[modU16Fn], [], []⟩

def modU16Env : Env
  | "mod_u16", [.bits 64, .bits 64], [.bits 64] => modU16Spec
  | _, _, _ => fun _ _ _ _ => False

end

public theorem ctBarrettByInvMod_acyclic : ctBarrettByInvMod.checkAcyclic = true := by rfl
public theorem modU16Mod_acyclic : modU16Mod.checkAcyclic = true := by rfl

public theorem ctBarrettByInvMod_ok : ModuleOk ctBarrettByInvEnv ctBarrettByInvMod :=
  Module.moduleOk_of_checkAcyclic ctBarrettByInvMod_acyclic
    (by
      intro f hf
      simp only [ctBarrettByInvMod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact barrettReduce32_wf
      · exact barrettReduce64_wf
      · exact divstep64_wf
      · exact divstep4_wf)
    (by
      intro f hf xs m Q X hc
      simp only [ctBarrettByInvMod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact barrettReduce32_wp ctBarrettByInvEnv xs m Q X hc
      · exact barrettReduce64_wp ctBarrettByInvEnv xs m Q X hc
      · exact divstep64_wp ctBarrettByInvEnv xs m Q X hc
      · exact divstep4_wp ctBarrettByInvEnv xs m Q X hc)

public theorem modU16Mod_ok : ModuleOk modU16Env modU16Mod :=
  Module.moduleOk_of_checkAcyclic modU16Mod_acyclic
    (by
      intro f hf
      simp only [modU16Mod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      exact modU16_wf)
    (by
      intro f hf xs m Q X hc
      simp only [modU16Mod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      exact modU16_wp modU16Env xs m Q X hc)

@[expose] public def ctBarrettByInvUnit : QbeUnit :=
  ⟨ctBarrettByInvMod, ctBarrettByInvEnv, ctBarrettByInvMod_ok⟩

@[expose] public def modU16Unit : QbeUnit :=
  ⟨modU16Mod, modU16Env, modU16Mod_ok⟩

/-! ## 2. Little-Endian Byte/Limb Marshaling Helpers -/

private theorem int_ofBytes_eq_littleEndian (bs : List UInt8) :
    Int.ofBytes bs = (littleEndian bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes_cons, littleEndian, ih]
    omega

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem bytes_to_words64 :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 8 * m → ∃ xs : List (BitVec 64), xs.length = m ∧ bytes64 xs = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | m + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    let bs1 := bs.take 8
    let bs2 := bs.drop 8
    have hlen1 : bs1.length = 8 := List.length_take_of_le h8
    have hlen2 : bs2.length = 8 * m := by dsimp only [bs2]; rw [List.length_drop, hlen]; omega
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m bs2 hlen2
    let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]
      rw [toBytes_ofInt64_eq]
      have htb := Int.toBytes_ofBytes_all bs1
      rwa [hlen1] at htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]; rfl

private theorem array64_eq_bytes64_At (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p xs h

private theorem eq_At_to_array64 {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 k bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64]
  · rw [array64_eq_bytes64_At p xs (hxs ▸ hk), hbx]

private theorem bytes64_rep2 : bytes64 [0#64, 0#64] = List.replicate 16 0 := by decide
private theorem bytes64_rep8 : bytes64 (List.replicate 8 0#64) = List.replicate 64 0 := by decide

private theorem arenaReadsOuts_single_at {m' : Mem 64} {p : BitVec 64} {b outBs : List UInt8}
    {R : Mem 64 → Prop} (houtLen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, b)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At houtLen hm')

/-! ## 3. Register-Only `NativeProc`s (`barrettReduce32`, `barrettReduce64`, `modU16`) -/

@[expose] public section

def barrett32Abi (n d : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm d, .imm (UInt64.ofNat (barrettMagic 32 d.toNat)),
    .imm (UInt64.ofNat (barrettShift d.toNat))]

def barrett64Abi (n d : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm d, .imm (UInt64.ofNat (barrettMagic 64 d.toNat)),
    .imm (UInt64.ofNat (barrettShift d.toNat))]

def modU16Abi (n d : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm d]

def modPost (n d : UInt64) : NativePost :=
  fun _ obs => obs.rc = BitVec.ofNat 64 (n.toNat % d.toNat)

end

public theorem barrettReduce32_callSpec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd32 : d.toNat < 2 ^ 32) :
    QbeCallSpec ctBarrettByInvUnit "barrett_reduce32" (barrett32Abi n d)
      (nativeArenaDom (barrett32Abi n d)) (modPost n d) := by
  refine ⟨barrettReduce32Fn.body,
    by simp [ctBarrettByInvUnit, ctBarrettByInvMod, barrettReduce32Fn, nativeSig, barrett32Abi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  refine barrettReduce32_wp ctBarrettByInvEnv _ m _ _ ?_
  have hmlt : barrettMagic 32 d.toNat < 2 ^ 32 := barrettMagic_lt hd (by omega)
  have hshlt : barrettShift d.toNat < 64 := by
    unfold barrettShift; have := clog2_le hd (show d.toNat ≤ 2 ^ 32 by omega); omega
  simp only [barrett32Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, modPost]
  refine ⟨by simpa using hn, by simpa using hd, by simpa using hd32,
    ?_, ?_, ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩
  · simp [Nat.mod_eq_of_lt (by omega : barrettMagic 32 d.toNat < 2 ^ 64)]
  · simp [Nat.mod_eq_of_lt (by omega : barrettShift d.toNat < 2 ^ 64)]

public theorem barrettReduce64_callSpec (n d : UInt64) (hd : 1 < d.toNat) :
    QbeCallSpec ctBarrettByInvUnit "barrett_reduce64" (barrett64Abi n d)
      (nativeArenaDom (barrett64Abi n d)) (modPost n d) := by
  refine ⟨barrettReduce64Fn.body,
    by simp [ctBarrettByInvUnit, ctBarrettByInvMod, barrettReduce64Fn, nativeSig, barrett64Abi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  refine barrettReduce64_wp ctBarrettByInvEnv _ m _ _ ?_
  have hmlt : barrettMagic 64 d.toNat < 2 ^ 64 := barrettMagic_lt hd (Nat.le_of_lt d.toBitVec.isLt)
  have hshlt : barrettShift d.toNat < 64 := by
    unfold barrettShift
    have hc := clog2_le hd (Nat.le_of_lt d.toBitVec.isLt)
    have hp := clog2_pos hd
    omega
  simp only [barrett64Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, modPost]
  refine ⟨by simpa using hd, ?_, ?_, ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩
  · simp [Nat.mod_eq_of_lt hmlt]
  · simp [Nat.mod_eq_of_lt (by omega : barrettShift d.toNat < 2 ^ 64)]

public theorem modU16_callSpec (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) :
    QbeCallSpec modU16Unit "mod_u16" (modU16Abi n d)
      (nativeArenaDom (modU16Abi n d)) (modPost n d) := by
  refine ⟨modU16Fn.body,
    by simp [modU16Unit, modU16Mod, modU16Fn, nativeSig, modU16Abi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  refine modU16_wp modU16Env _ m _ _ ?_
  simp only [modU16Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, modPost]
  exact ⟨by simpa using hn, by simpa using hd, by simpa using hd16,
    ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

@[expose] public def barrettReduce32Proc (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd32 : d.toNat < 2 ^ 32) : NativeProc :=
  { unit := ctBarrettByInvUnit, fn := "barrett_reduce32", abi := barrett32Abi n d,
    dom := nativeArenaDom (barrett32Abi n d), post := modPost n d,
    spec := barrettReduce32_callSpec n d hn hd hd32 }

@[expose] public def barrettReduce64Proc (n d : UInt64) (hd : 1 < d.toNat) : NativeProc :=
  { unit := ctBarrettByInvUnit, fn := "barrett_reduce64", abi := barrett64Abi n d,
    dom := nativeArenaDom (barrett64Abi n d), post := modPost n d,
    spec := barrettReduce64_callSpec n d hd }

@[expose] public def modU16Proc (n d : UInt64)
    (hn : n.toNat < 2 ^ 32) (hd : 1 < d.toNat) (hd16 : d.toNat < 2 ^ 16) : NativeProc :=
  { unit := modU16Unit, fn := "mod_u16", abi := modU16Abi n d,
    dom := nativeArenaDom (modU16Abi n d), post := modPost n d,
    spec := modU16_callSpec n d hn hd hd16 }

/-! ## 4. Scratch-Backed `NativeProc`s (`divstep64`, `divstep4`) -/

@[expose] public section

def divstep64Abi (d f g : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm d, .imm f, .imm g] #[16] #[(0, 16)]

def divstep64Post (d f g : UInt64) : NativePost :=
  fun _ obs =>
    obs.outs.size = 1 ∧
    let outBs := obs.outs.getD 0 []
    outBs.length = 16 ∧
    (obs.rc.toInt, twosComp 64 (littleEndian (outBs.take 8)),
      twosComp 64 (littleEndian (outBs.drop 8))) =
      divstepSpec d.toBitVec.toInt f.toBitVec.toInt g.toBitVec.toInt

def divstep4Abi (d : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm d, .ptr 0, .ptr 1] #[64] #[(0, 64)]

/-- Decidable domain for `divstep4`: two 32-byte inputs `(f, g)` with `f` odd and
`|f|, |g| < 2^254`. -/
def divstep4Dom (d : UInt64) : NativeDom := fun ins =>
  nativeArenaDom (divstep4Abi d) maxNativeArenaBytes ins &&
  decide (ins.size = 2 ∧
    (ins.getD 0 []).length = 32 ∧ (ins.getD 1 []).length = 32 ∧
    twosComp 256 (littleEndian (ins.getD 0 [])) % 2 = 1 ∧
    -(2 ^ 254 : Int) < twosComp 256 (littleEndian (ins.getD 0 [])) ∧
    twosComp 256 (littleEndian (ins.getD 0 [])) < (2 ^ 254 : Int) ∧
    -(2 ^ 254 : Int) < twosComp 256 (littleEndian (ins.getD 1 [])) ∧
    twosComp 256 (littleEndian (ins.getD 1 [])) < (2 ^ 254 : Int))

def divstep4Post (d : UInt64) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧
    let outBs := obs.outs.getD 0 []
    outBs.length = 64 ∧
    (obs.rc.toInt, twosComp 256 (littleEndian (outBs.take 32)),
      twosComp 256 (littleEndian (outBs.drop 32))) =
      divstepSpec d.toBitVec.toInt
        (twosComp 256 (littleEndian (ins.getD 0 [])))
        (twosComp 256 (littleEndian (ins.getD 1 [])))

end

private theorem scratch_one_sz {scrBufs : List (BitVec 64 × List UInt8)} {sz : Nat}
    (h : ArenaMatchesScratch scrBufs #[sz]) : ∃ p, scrBufs = [(p, List.replicate sz 0)] := by
  obtain ⟨hlen, hval⟩ := h
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have h0 := hval 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    exact ⟨p, by rw [h0]; rfl⟩
  · simp at hlen

private theorem littleEndian_bytes64_two (a b : BitVec 64) :
    littleEndian ((bytes64 [a, b]).take 8) = a.toNat ∧
    littleEndian ((bytes64 [a, b]).drop 8) = b.toNat := by
  have hb : bytes64 [a, b] = bytes64 [a] ++ bytes64 [b] := by
    simp [bytes64]
  have hlen1 : (bytes64 [a]).length = 8 := by rw [bytes64_length]; rfl
  rw [hb, List.take_left' hlen1, List.drop_left' hlen1,
    LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64,
    LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64]
  simp [limbsVal]

private theorem bv64_toInt_eq_twosComp64 (x : BitVec 64) :
    twosComp 64 x.toNat = x.toInt := by
  unfold twosComp
  rw [Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_msb_cond]
  have hmsb : x.msb = decide (2 ^ 63 ≤ x.toNat) := BitVec.msb_eq_toNat
  rw [hmsb]
  by_cases hlt : x.toNat < 2 ^ 63
  · simp [hlt, show ¬ (2 ^ 63 ≤ x.toNat) by omega]
  · simp [hlt, show 2 ^ 63 ≤ x.toNat by omega]

private theorem array_getD_singleton {α : Type} (x d : α) : #[x].getD 0 d = x := rfl

public theorem divstep64_callSpec (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) :
    QbeCallSpec ctBarrettByInvUnit "divstep64" (divstep64Abi d f g)
      (nativeArenaDom (divstep64Abi d f g)) (divstep64Post d f g) := by
  refine ⟨divstep64Fn.body,
    by simp [ctBarrettByInvUnit, ctBarrettByInvMod, divstep64Fn, nativeSig, divstep64Abi,
      NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ hscr _ _ m hm
  obtain ⟨p, rfl⟩ := scratch_one_sz hscr
  have hAt : Eq ((List.replicate 16 0).At p) = array64 p [0#64, 0#64] := by
    rw [array64_eq_bytes64_At p [0#64, 0#64] (by decide), ← bytes64_rep2]
  have hm' : (array64 p [0#64, 0#64] ⋆ arenaMem inBufs) m := by
    dsimp only [arenaMem] at hm
    rw [sep_emp, hAt] at hm
    rwa [sep_comm] at hm
  refine divstep64_wp ctBarrettByInvEnv _ m _ _
    ⟨0#64, 0#64, arenaMem inBufs, hf_odd, hd_lo, hd_hi, hf_lo, hf_hi, hg_lo, hg_hi, hm',
      fun d1 f1 g1 m' heq hmOut => ?_⟩
  simp only [divstep64Abi, NativeAbi.ofArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, Option.getD_some] at hmOut heq ⊢
  have hAtOut : array64 p [f1, g1] = Eq ((bytes64 [f1, g1]).At p) :=
    array64_eq_bytes64_At p [f1, g1] (by simp)
  rw [hAtOut] at hmOut
  have hlen : (bytes64 [f1, g1]).length = 16 := by rw [bytes64_length]; rfl
  have hro : ArenaReadsOuts m' [(p, List.replicate 16 0)] #[(0, 16)] #[bytes64 [f1, g1]] := by
    have hr := arenaReadsOuts_single_at (b := List.replicate 16 0) (by rw [hlen]; decide) hmOut
    rwa [hlen] at hr
  refine ⟨#[bytes64 [f1, g1]], by simpa [divstep64Abi, NativeAbi.ofArgs] using hro, rfl, hlen, ?_⟩
  have ⟨ht, hd'⟩ := littleEndian_bytes64_two f1 g1
  change (d1.toInt, twosComp 64 (littleEndian ((#[bytes64 [f1, g1]].getD 0 []).take 8)),
      twosComp 64 (littleEndian ((#[bytes64 [f1, g1]].getD 0 []).drop 8))) = _
  rw [array_getD_singleton, ht, hd', bv64_toInt_eq_twosComp64, bv64_toInt_eq_twosComp64]
  exact heq

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 x.toInt ++ bytes64 (rest ++ ys) =
      (Int.toBytes 8 x.toInt ++ bytes64 rest) ++ bytes64 ys
    rw [ih, List.append_assoc]

public theorem divstep4_callSpec (d : UInt64)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1) :
    QbeCallSpec ctBarrettByInvUnit "divstep4" (divstep4Abi d) (divstep4Dom d) (divstep4Post d) := by
  refine ⟨divstep4Fn.body,
    by simp [ctBarrettByInvUnit, ctBarrettByInvMod, divstep4Fn, nativeSig, divstep4Abi,
      NativeAbi.ofArgs],
    rfl, fun ins hdom => (Bool.and_eq_true _ _ |>.mp hdom).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdomP := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hdom).2
  obtain ⟨hsz, hlen0, hlen1, hf_odd, hf_lo, hf_hi, hg_lo, hg_hi⟩ := hdomP
  obtain ⟨p, rfl⟩ := scratch_one_sz hscr
  obtain ⟨hinLen, hinEq⟩ := hin
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | _⟩⟩ <;> try (simp at hinLen; omega)
  have hb0 : b0 = ins.getD 0 [] := by
    have h0 := hinEq 0 (by omega)
    simpa [Array.getD, hsz] using h0
  have hb1 : b1 = ins.getD 1 [] := by
    have h1 := hinEq 1 (by omega)
    simpa [Array.getD, hsz] using h1
  rw [← hb0] at hlen0 hf_odd hf_lo hf_hi
  rw [← hb1] at hlen1 hg_lo hg_hi
  obtain ⟨fs, hfs, hvalF, hAtF⟩ := eq_At_to_array64 (p := p0) 4 (by decide) hlen0
  obtain ⟨gs, hgs, hvalG, hAtG⟩ := eq_At_to_array64 (p := p1) 4 (by decide) hlen1
  let out0 : List (BitVec 64) := List.replicate 8 0#64
  have hAtOut : Eq ((List.replicate 64 0).At p) = array64 p out0 := by
    rw [array64_eq_bytes64_At p out0 (by simp [out0]), ← bytes64_rep8]
  have hm' : (array64 p out0 ⋆ array64 p0 fs ⋆ array64 p1 gs ⋆ emp) m := by
    dsimp only [arenaMem] at hm
    rw [hAtF, hAtG, hAtOut] at hm
    exact sep_ac hm
  have hFev : evalTwosComp4 fs = twosComp 256 (littleEndian b0) := by
    unfold evalTwosComp4; rw [hvalF]
  have hGev : evalTwosComp4 gs = twosComp 256 (littleEndian b1) := by
    unfold evalTwosComp4; rw [hvalG]
  refine divstep4_wp ctBarrettByInvEnv _ m _ _
    ⟨fs, gs, out0, emp, hfs, hgs, List.length_replicate,
      hFev ▸ hf_odd, hd_lo, hd_hi, hFev ▸ hf_lo, hFev ▸ hf_hi, hGev ▸ hg_lo, hGev ▸ hg_hi, hm',
      fun d1 fs1 gs1 m' hfs1 hgs1 heq hmOut => ?_⟩
  simp only [divstep4Abi, NativeAbi.ofArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hmOut heq ⊢
  have hAtRes : array64 p (fs1 ++ gs1) = Eq ((bytes64 (fs1 ++ gs1)).At p) :=
    array64_eq_bytes64_At p (fs1 ++ gs1) (by rw [List.length_append, hfs1, hgs1]; decide)
  rw [hAtRes] at hmOut
  have hlenOut : (bytes64 (fs1 ++ gs1)).length = 64 := by
    rw [bytes64_length, List.length_append, hfs1, hgs1]
  have hro : ArenaReadsOuts m' [(p, List.replicate 64 0)] #[(0, 64)] #[bytes64 (fs1 ++ gs1)] := by
    have hr := arenaReadsOuts_single_at (b := List.replicate 64 0) (by rw [hlenOut]; decide)
      (sep_ac hmOut : (Eq ((bytes64 (fs1 ++ gs1)).At p) ⋆ (array64 p0 fs ⋆ array64 p1 gs ⋆ emp)) m')
    rwa [hlenOut] at hr
  refine ⟨#[bytes64 (fs1 ++ gs1)], by simpa [divstep4Abi, NativeAbi.ofArgs] using hro,
    rfl, hlenOut, ?_⟩
  have hlenF1 : (bytes64 fs1).length = 32 := by rw [bytes64_length, hfs1]
  have htake : (bytes64 (fs1 ++ gs1)).take 32 = bytes64 fs1 := by
    rw [bytes64_append, List.take_left' hlenF1]
  have hdrop : (bytes64 (fs1 ++ gs1)).drop 32 = bytes64 gs1 := by
    rw [bytes64_append, List.drop_left' hlenF1]
  change (d1.toInt, twosComp 256 (littleEndian ((#[bytes64 (fs1 ++ gs1)].getD 0 []).take 32)),
      twosComp 256 (littleEndian ((#[bytes64 (fs1 ++ gs1)].getD 0 []).drop 32))) = _
  rw [array_getD_singleton, htake, hdrop,
    LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64,
    LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64]
  simpa only [evalTwosComp4, ← hb0, ← hb1, ← hFev, ← hGev] using heq

@[expose] public def divstep64Proc (d f g : UInt64)
    (hf_odd : f.toBitVec.toInt % 2 = 1)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1)
    (hf_lo : -(2 ^ 62 : Int) < f.toBitVec.toInt)
    (hf_hi : f.toBitVec.toInt < (2 ^ 62 : Int))
    (hg_lo : -(2 ^ 62 : Int) < g.toBitVec.toInt)
    (hg_hi : g.toBitVec.toInt < (2 ^ 62 : Int)) : NativeProc :=
  { unit := ctBarrettByInvUnit, fn := "divstep64", abi := divstep64Abi d f g,
    dom := nativeArenaDom (divstep64Abi d f g), post := divstep64Post d f g,
    spec := divstep64_callSpec d f g hf_odd hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi }

@[expose] public def divstep4Proc (d : UInt64)
    (hd_lo : -(2 ^ 63 : Int) + 1 < d.toBitVec.toInt)
    (hd_hi : d.toBitVec.toInt < (2 ^ 63 : Int) - 1) : NativeProc :=
  { unit := ctBarrettByInvUnit, fn := "divstep4", abi := divstep4Abi d,
    dom := divstep4Dom d, post := divstep4Post d,
    spec := divstep4_callSpec d hd_lo hd_hi }

/-! ## 5. Strict `<= std3` Axiom Assertions -/

#assert_std3 division_algorithm
#assert_std3 barrettReducePure_eq
#assert_std3 modU16Pure_eq
#assert_std3 bv64_clog2_eq
#assert_std3 barrettReduce32_wp
#assert_std3 barrettReduce64_wp
#assert_std3 modU16_wp
#assert_std3 divstep_step_mat
#assert_std3 divstep_step_gcd
#assert_std3 divstep_iter_invariant
#assert_std3 divstep_modinv_corollary
#assert_std3 divstepSpecFull_step_inv
#assert_std3 divstepSat_correct
#assert_std3 divstepSat_correct_full
#assert_std3 divstep64_wp
#assert_std3 divstep4_wp
#assert_std3 ctBarrettByInvMod_ok
#assert_std3 modU16Mod_ok
#assert_std3 barrettReduce32_callSpec
#assert_std3 barrettReduce64_callSpec
#assert_std3 modU16_callSpec
#assert_std3 divstep64_callSpec
#assert_std3 divstep4_callSpec

end LeanQbe.T.Examples.FiatCrypto.BarrettByInvCert
