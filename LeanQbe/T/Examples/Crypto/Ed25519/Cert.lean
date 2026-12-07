/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.ProofsCT
public import LeanQbe.T.InlinePlanLemmas
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Ed25519.ProofsCT
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Parametric `Realization` & Verified `FastInterp` Certificates for Ed25519
(`LeanQbe.T.Examples.Crypto.Ed25519.Cert`)

Zero ISA-specific imports (`<= std3`, zero `sorry`). Exports:
1. `ed25519Unit` and `@[interp_realization] ed25519InterpReal`.
2. C ABI contracts (`NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, `NativeProc`)
   for all 9 verified 6-argument byte-slice entry points:
   `ed25519_scalarmult_base_bytes`, `ed25519_derive_pubkey_bytes`,
   `ed25519_point_add_bytes`, `ed25519_point_double_bytes`, `ed25519_encode_point_bytes`,
   `ed25519_point_decode_bytes`, `ed25519_scalarmult_bytes`,
   `ed25519_scalar_reduce_bytes`, and `ed25519_scalar_muladd_bytes`.
3. Arch-parametric `Realization sem ed25519Unit` machine-semantics bridges.
4. `FastInterp` `Spec6At`, `Verified6` (`SlotAlloc` + `Fuse` + `Pack64`), and
   `runFastInterp` / `runFastInterpPacked` exact functional equality theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Ed25519

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Materialized `TFlatFn` Segment, Verified `QbeUnit`, & C ABIs -/

@[expose] public section

open scoped LeanQbe.T in
inline_seg! edFlatSeg ed25519Mod.fns (compile := true)

/-- Flat-materialized Ed25519 module equal to `ed25519Mod.inlinePlan []`. -/
def ed25519FlatMod : Module :=
  { fns := edFlatSeg.fns, externs := [] }

theorem ed25519FlatMod_eq : ed25519FlatMod = ed25519Mod.inlinePlan [] := by
  simp only [ed25519FlatMod, Module.inlinePlan, ed25519Mod, edFlatSeg.inl_eq]

theorem ed25519FlatMod_ok : ModuleOk ed25519Env ed25519FlatMod := by
  rw [ed25519FlatMod_eq]
  exact Module.inlinePlan_ok [] ed25519Mod_ok

private theorem hasSig_flatMod {s : SigEntry} (h : s ∈ ed25519Mod.sigs) :
    ∃ f ∈ ed25519FlatMod.fns, f.sig = s := by
  have hs : s ∈ ed25519FlatMod.sigs := by
    rw [ed25519FlatMod_eq, Module.inlinePlan_sigs]
    exact h
  exact List.mem_map.mp hs

/-- Verified QBE module unit for RFC 8032 Ed25519 (`ed25519FlatMod`, `ed25519Env`,
`ed25519FlatMod_ok`). -/
def ed25519Unit : QbeUnit :=
  ⟨ed25519FlatMod, ed25519Env, ed25519FlatMod_ok⟩

/-- Reference semantics realization registered with `@[interp_realization]` for `#native_exec`. -/
@[interp_realization]
def ed25519InterpReal : InterpRealization ed25519Unit :=
  InterpRealization.ofUnit ed25519Unit rfl

/-- Parametric 6-argument C ABI `(in0, len0, in1, len1, out, lenOut)` with `reqOut`-byte output. -/
def edBytesAbi (reqOut : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    scratch := #[reqOut]
    outs := #[(0, reqOut)] }

/-- Computable `< p25519` canonical coordinate check for 128-byte `(X, Y, Z, T)` point inputs. -/
def pointBytesArgOkB (bs : List UInt8) : Bool :=
  if bs.length == 128 then
    decide (leBytesToNat (bs.take 32) < p25519 ∧
      leBytesToNat ((bs.drop 32).take 32) < p25519 ∧
      leBytesToNat ((bs.drop 64).take 32) < p25519 ∧
      leBytesToNat ((bs.drop 96).take 32) < p25519)
  else
    true

/-- Shared `NativeDom` requiring 2 inputs fitting in `maxNativeArenaBytes` plus `extraOkB`. -/
def edBytesDom (reqOut : Nat)
    (extraOkB : List UInt8 → List UInt8 → Bool := fun _ _ => true) : NativeDom :=
  fun ins =>
    nativeArenaDom (edBytesAbi reqOut) maxNativeArenaBytes ins &&
    decide (ins.size = 2) &&
    extraOkB ins[0]! ins[1]!

def edScalarmultBaseDom : NativeDom := edBytesDom 32
def edDerivePubkeyDom : NativeDom := edBytesDom 32
def edScalarReduceDom : NativeDom := edBytesDom 32
def edScalarMuladdDom : NativeDom := edBytesDom 32
def edPointDoubleDom : NativeDom := edBytesDom 128 (fun b0 _ => pointBytesArgOkB b0)
def edEncodePointDom : NativeDom := edBytesDom 32 (fun b0 _ => pointBytesArgOkB b0)
def edPointAddDom : NativeDom :=
  edBytesDom 128 (fun b0 b1 => pointBytesArgOkB b0 && pointBytesArgOkB b1)
def edScalarmultDom : NativeDom := edBytesDom 128 (fun _ b1 => pointBytesArgOkB b1)
def edPointDecodeDom : NativeDom := edBytesDom 128

/-- Decode 128 little-endian bytes `(X, Y, Z, T)` into `ExtPoint`. -/
def edPointFrom128 (bs : List UInt8) : ExtPoint :=
  { X := leBytesToNat (bs.take 32)
    Y := leBytesToNat ((bs.drop 32).take 32)
    Z := leBytesToNat ((bs.drop 64).take 32)
    T := leBytesToNat ((bs.drop 96).take 32) }

def edPointAddBytesOut (b0 b1 : List UInt8) : List UInt8 :=
  extPointBytes (edPointAdd (edPointFrom128 b0) (edPointFrom128 b1))

def edPointDoubleBytesOut (b0 _ : List UInt8) : List UInt8 :=
  match b0.length with
  | 128 => extPointBytes (edPointDouble (edPointFrom128 b0))
  | _ => []

def edEncodePointBytesOut (b0 _ : List UInt8) : List UInt8 :=
  match b0.length with
  | 128 => edPointEncode (edPointFrom128 b0)
  | _ => []

def edScalarmultBytesOut (s b1 : List UInt8) : List UInt8 :=
  extPointBytes (edScalarmult (leBytesToNat s) (edPointFrom128 b1))

/-- Shared `NativePost` for all 8 length-checked `bytes6EnvSpec`-based entry points. -/
def edBytesPost (req0 reqOut : Nat) (req1? : Option Nat)
    (outFn : List UInt8 → List UInt8 → List UInt8) : NativePost :=
  fun ins obs =>
    if (ins.size == 2 && ins[0]!.length == req0 &&
        req1?.all (fun r1 => ins[1]!.length == r1)) then
      obs.rc = 1#64 ∧ obs.outs = #[outFn ins[0]! ins[1]!]
    else
      obs.rc = 0#64 ∧ obs.outs = #[List.replicate reqOut 0]

def edScalarmultBasePost : NativePost :=
  edBytesPost 32 32 none (fun s _ => edScalarmultBaseSpec s)

def edDerivePubkeyPost : NativePost :=
  edBytesPost 32 32 none (fun h _ => edDerivePubkeySpec h)

def edScalarReducePost : NativePost :=
  edBytesPost 64 32 none (fun bs64 _ => edScalarReduceBytes bs64)

def edScalarMuladdPost : NativePost :=
  edBytesPost 32 32 (some 64) (fun a bc => edScalarMulAddBytes a (bc.take 32) (bc.drop 32))

def edPointDoublePost : NativePost := edBytesPost 128 128 none edPointDoubleBytesOut
def edEncodePointPost : NativePost := edBytesPost 128 32 none edEncodePointBytesOut
def edPointAddPost : NativePost := edBytesPost 128 128 (some 128) edPointAddBytesOut
def edScalarmultPost : NativePost := edBytesPost 32 128 (some 128) edScalarmultBytesOut

/-- `NativePost` for `ed25519_point_decode_bytes`: returns `1` and decoded extended point on
valid RFC 8032 encodings, `0` and neutral point on invalid 32-byte inputs, and `0` + preserved
zeroed scratch on invalid slice lengths. -/
def edPointDecodePost : NativePost :=
  fun ins obs =>
    if ins.size = 2 ∧ ins[0]!.length = 32 then
      match edPointDecode ins[0]! with
      | some P => obs.rc = 1#64 ∧ obs.outs = #[extPointBytes P]
      | none => obs.rc = 0#64 ∧ obs.outs = #[extPointBytes edPointNeutral]
    else
      obs.rc = 0#64 ∧ obs.outs = #[List.replicate 128 0]

end

/-! ## 2. Shared Arena / `QbeCallSpec` Bridges & Arch-Parametric `Realization` Theorems -/

public section

theorem pointBytesArgOk_of_B {bs : List UInt8} (h : pointBytesArgOkB bs = true) :
    pointBytesArgOk bs := by
  intro hlen
  unfold pointBytesArgOkB at h
  simp only [hlen, BEq.rfl, ↓reduceIte, decide_eq_true_eq] at h
  rcases h with ⟨hX, hY, hZ, hT⟩
  refine ⟨edPointFrom128 bs, ⟨hX, hY, hZ, hT⟩, ?_⟩
  have hb0 : (bs.take 32).length = 32 := by simp [hlen]
  have hb1 : ((bs.drop 32).take 32).length = 32 := by simp [hlen]
  have hb2 : ((bs.drop 64).take 32).length = 32 := by simp [hlen]
  have hb3 : ((bs.drop 96).take 32).length = 32 := by simp [hlen]
  have hcat : bs = bs.take 32 ++ (bs.drop 32).take 32 ++
      (bs.drop 64).take 32 ++ (bs.drop 96).take 32 := by
    have hs1 : bs.take 32 ++ bs.drop 32 = bs := List.take_append_drop 32 bs
    have hs2 : (bs.drop 32).take 32 ++ (bs.drop 32).drop 32 = bs.drop 32 :=
      List.take_append_drop 32 (bs.drop 32)
    have hs3 : (bs.drop 64).take 32 ++ (bs.drop 64).drop 32 = bs.drop 64 :=
      List.take_append_drop 32 (bs.drop 64)
    have hd96 : (bs.drop 64).drop 32 = bs.drop 96 := by rw [List.drop_drop]
    have hd64 : (bs.drop 32).drop 32 = bs.drop 64 := by rw [List.drop_drop]
    have ht32 : (bs.drop 96).take 32 = bs.drop 96 := by
      rw [List.take_of_length_le]; simp [hlen]
    have h3 : (bs.drop 64).take 32 ++ (bs.drop 96).take 32 = bs.drop 64 := by
      rw [ht32, ← hd96]; exact List.take_append_drop 32 (bs.drop 64)
    have h2 : (bs.drop 32).take 32 ++ ((bs.drop 64).take 32 ++ (bs.drop 96).take 32) =
        bs.drop 32 := by
      rw [h3, ← hd64]; exact List.take_append_drop 32 (bs.drop 32)
    have h1 : bs.take 32 ++ ((bs.drop 32).take 32 ++
        ((bs.drop 64).take 32 ++ (bs.drop 96).take 32)) = bs := by
      rw [h2]; exact List.take_append_drop 32 bs
    simpa only [List.append_assoc] using h1.symm
  rw [extPointBytes]
  dsimp only [edPointFrom128]
  have hlen0 : natToLEBytes 32 (leBytesToNat (bs.take 32)) = bs.take 32 := by
    simpa [hb0] using natToLEBytes_leBytesToNat (bs.take 32)
  have hlen1 : natToLEBytes 32 (leBytesToNat ((bs.drop 32).take 32)) = (bs.drop 32).take 32 := by
    simpa [hb1] using natToLEBytes_leBytesToNat ((bs.drop 32).take 32)
  have hlen2 : natToLEBytes 32 (leBytesToNat ((bs.drop 64).take 32)) = (bs.drop 64).take 32 := by
    simpa [hb2] using natToLEBytes_leBytesToNat ((bs.drop 64).take 32)
  have hlen3 : natToLEBytes 32 (leBytesToNat ((bs.drop 96).take 32)) = (bs.drop 96).take 32 := by
    simpa [hb3] using natToLEBytes_leBytesToNat ((bs.drop 96).take 32)
  rw [hlen0, hlen1, hlen2, hlen3]
  exact hcat

theorem pointBytesArgOkB_extPointBytes {P : ExtPoint} (hb : pointBounds P) :
    pointBytesArgOkB (extPointBytes P) = true := by
  have hlen : (extPointBytes P).length = 128 := extPointBytes_length P
  unfold pointBytesArgOkB
  simp only [hlen, BEq.rfl, ↓reduceIte, decide_eq_true_eq]
  rcases hb with ⟨hX, hY, hZ, hT⟩
  have hlX : (natToLEBytes 32 P.X).length = 32 := natToLEBytes_length 32 P.X
  have hlY : (natToLEBytes 32 P.Y).length = 32 := natToLEBytes_length 32 P.Y
  have hlZ : (natToLEBytes 32 P.Z).length = 32 := natToLEBytes_length 32 P.Z
  have hlT : (natToLEBytes 32 P.T).length = 32 := natToLEBytes_length 32 P.T
  have htake0 : (extPointBytes P).take 32 = natToLEBytes 32 P.X := by
    unfold extPointBytes
    rw [List.append_assoc, List.append_assoc, List.take_left' hlX]
  have hdrop32 : (extPointBytes P).drop 32 =
      natToLEBytes 32 P.Y ++ natToLEBytes 32 P.Z ++ natToLEBytes 32 P.T := by
    unfold extPointBytes
    rw [List.append_assoc, List.append_assoc, List.drop_left' hlX, List.append_assoc]
  have htake1 : ((extPointBytes P).drop 32).take 32 = natToLEBytes 32 P.Y := by
    rw [hdrop32, List.append_assoc, List.take_left' hlY]
  have hdrop64 : (extPointBytes P).drop 64 = natToLEBytes 32 P.Z ++ natToLEBytes 32 P.T := by
    rw [show (64 : Nat) = 32 + 32 from rfl, ← List.drop_drop, hdrop32, List.append_assoc,
      List.drop_left' hlY]
  have htake2 : ((extPointBytes P).drop 64).take 32 = natToLEBytes 32 P.Z := by
    rw [hdrop64, List.take_left' hlZ]
  have hdrop96 : (extPointBytes P).drop 96 = natToLEBytes 32 P.T := by
    rw [show (96 : Nat) = 64 + 32 from rfl, ← List.drop_drop, hdrop64, List.drop_left' hlZ]
  have htake3 : ((extPointBytes P).drop 96).take 32 = natToLEBytes 32 P.T := by
    rw [hdrop96, List.take_of_length_le (by omega)]
  have hp256 : p25519 < 2 ^ (8 * 32) := by decide
  rw [htake0, htake1, htake2, htake3,
    leBytesToNat_natToLEBytes, leBytesToNat_natToLEBytes,
    leBytesToNat_natToLEBytes, leBytesToNat_natToLEBytes,
    Nat.mod_eq_of_lt (Nat.lt_trans hX hp256), Nat.mod_eq_of_lt (Nat.lt_trans hY hp256),
    Nat.mod_eq_of_lt (Nat.lt_trans hZ hp256), Nat.mod_eq_of_lt (Nat.lt_trans hT hp256)]
  exact ⟨hX, hY, hZ, hT⟩

private theorem arenaMem_pair_singleton_eq {p0 p1 pout : BitVec 64}
    {b0 b1 bout : List UInt8} :
    (arenaMem [(p0, b0), (p1, b1)] ⋆ arenaMem [(pout, bout)]) =
    (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (bout.At pout) ⋆ emp) := by
  simp only [arenaMem, sep_emp]

private theorem edBytesDom_elim {reqOut : Nat} {extraOkB : List UInt8 → List UInt8 → Bool}
    {ins : NativeInputs} (hdom : edBytesDom reqOut extraOkB ins = true) :
    nativeArenaDom (edBytesAbi reqOut) maxNativeArenaBytes ins = true ∧
    ins.size = 2 ∧
    (ins[0]!).length ≤ maxNativeArenaBytes ∧
    (ins[1]!).length ≤ maxNativeArenaBytes ∧
    reqOut ≤ maxNativeArenaBytes ∧
    extraOkB ins[0]! ins[1]! = true := by
  dsimp only [edBytesDom] at hdom
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨hna, hsz⟩, hex⟩
  have hsum : (ins.toList.map List.length).sum + (edBytesAbi reqOut).scratch.toList.sum ≤
      maxNativeArenaBytes := by
    dsimp only [nativeArenaDom, NativeAbi.guardDom] at hna
    rw [Bool.and_eq_true, decide_eq_true_eq] at hna
    exact hna.2
  refine ⟨hna, hsz, ?_, ?_, ?_, hex⟩
  all_goals
    rcases ins with ⟨xs⟩
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp_all [edBytesAbi] <;> omega

private theorem edAbi_arena_setup {reqOut : Nat}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (hsz : ins.size = 2)
    (hIn : ArenaMatchesInputs inBufs ins)
    (hScr : ArenaMatchesScratch scrBufs (edBytesAbi reqOut).scratch)
    (hNWIn : ArenaNoWrap inBufs) (hNWScr : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 p1 pout,
      inBufs = [(p0, ins[0]!), (p1, ins[1]!)] ∧
      scrBufs = [(pout, List.replicate reqOut 0)] ∧
      p0.toNat + ins[0]!.length < 2 ^ 64 ∧
      p1.toNat + ins[1]!.length < 2 ^ 64 ∧
      pout.toNat + reqOut < 2 ^ 64 ∧
      nativeArgs inBufs scrBufs (edBytesAbi reqOut).args.toList =
        (p0, BitVec.ofNat 64 ins[0]!.length, p1, BitVec.ofNat 64 ins[1]!.length,
          pout, BitVec.ofNat 64 reqOut, ()) ∧
      (Eq (ins[0]!.At p0) ⋆ Eq (ins[1]!.At p1) ⋆
        Eq ((List.replicate reqOut 0).At pout) ⋆ emp) m := by
  rcases hIn with ⟨hInLen, hInEq⟩
  rcases hScr with ⟨hScrLen, hScrEq⟩
  have hiLen : inBufs.length = 2 := by simpa [hsz] using hInLen
  have hsLen : scrBufs.length = 1 := by simpa [edBytesAbi] using hScrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | _⟩⟩ <;> simp at hiLen
  rcases scrBufs with _ | ⟨⟨pout, bout⟩, _ | _⟩ <;> simp at hsLen
  have hb0 : b0 = ins[0]! := by
    have h0 := hInEq 0 (by omega)
    simpa [getElem!_pos, hsz] using h0
  have hb1 : b1 = ins[1]! := by
    have h1 := hInEq 1 (by omega)
    simpa [getElem!_pos, hsz] using h1
  have hbout : bout = List.replicate reqOut 0 := by
    have h0 := hScrEq 0 (by simp [edBytesAbi])
    simpa [edBytesAbi] using h0
  subst hb0; subst hb1; subst hbout
  have hnw0 : p0.toNat + ins[0]!.length < 2 ^ 64 := hNWIn (p0, ins[0]!) (by simp)
  have hnw1 : p1.toNat + ins[1]!.length < 2 ^ 64 := hNWIn (p1, ins[1]!) (by simp)
  have hnwO : pout.toNat + reqOut < 2 ^ 64 := by
    have h := hNWScr (pout, List.replicate reqOut 0) (by simp)
    simpa using h
  refine ⟨p0, p1, pout, rfl, rfl, hnw0, hnw1, hnwO, ?_, ?_⟩
  · simp [edBytesAbi, nativeArgs, evalNativeArg]; rfl
  · rw [arenaMem_pair_singleton_eq] at hm; exact hm

private theorem edAbi_readsOuts {reqOut : Nat}
    {m' : Mem 64} {p0 p1 pout : BitVec 64} {in0 in1 outBs : List UInt8}
    (houtLen : outBs.length = reqOut) (hnwO : pout.toNat + reqOut < 2 ^ 64)
    (hm' : (Eq (outBs.At pout) ⋆ Eq (in0.At p0) ⋆ Eq (in1.At p1) ⋆ emp) m') :
    ArenaReadsOuts m' [(pout, List.replicate reqOut 0)] (edBytesAbi reqOut).outs #[outBs] := by
  have hle : outBs.length ≤ 2 ^ 64 := by omega
  have hm'' : (Eq (outBs.At pout) ⋆ (Eq (in0.At p0) ⋆ Eq (in1.At p1) ⋆ emp)) m' :=
    sep_ac (by ac_rfl) hm'
  have hload := loadBytes_sep_At hle hm''
  rw [houtLen] at hload
  exact ArenaReadsOuts.singleton (j := 0) (len := reqOut) (by simpa using hload)

/-- Shared `QbeCallSpec` bridge covering all 8 `bytes6EnvSpec`-based 6-arg `*_bytes`
wrappers (`0` duplicated per-function Arena proofs). -/
public theorem edBytes_callSpec
    (fnNm : Sym) (prog : Func [i64, i64, i64, i64, i64, i64] [i64])
    (hMem : Fn.mk fnNm [i64, i64, i64, i64, i64, i64] [i64] prog ∈ ed25519Mod.fns)
    (req0 reqOut : Nat) (req1? : Option Nat)
    (hScrWf : (edBytesAbi reqOut).scratchWellFormed = true)
    (extraOkB : List UInt8 → List UInt8 → Bool) (extraOk : List UInt8 → List UInt8 → Prop)
    (hExtra : ∀ b0 b1, extraOkB b0 b1 = true → extraOk b0 b1)
    (outFn : List UInt8 → List UInt8 → List UInt8)
    (hEnv : ∀ args m Q X,
      bytes6EnvSpec req0 reqOut req1? extraOk outFn args m Q X →
      ed25519Env fnNm [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    QbeCallSpec ed25519Unit fnNm (edBytesAbi reqOut) (edBytesDom reqOut extraOkB)
      (edBytesPost req0 reqOut req1? outFn) := by
  refine QbeCallSpec.ofIn ⟨hasSig_flatMod (List.mem_map.mpr ⟨_, hMem, rfl⟩),
    hScrWf, fun ins hdom => (edBytesDom_elim hdom).1, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNWIn hNWScr m hm
  obtain ⟨_, hsz, hl0, hl1, hlO, hexB⟩ := edBytesDom_elim hdom
  obtain ⟨p0, p1, pout, -, hscrEq, _, _, hnwO, hargs, hmAt⟩ :=
    edAbi_arena_setup hsz hIn hScr hNWIn hNWScr hm
  rw [hargs]
  change ed25519Env fnNm [i64, i64, i64, i64, i64, i64] [i64] _ m _ _
  refine hEnv _ m _ _ ?_
  refine ⟨ins[0]!, ins[1]!, List.replicate reqOut 0, emp, hl0, hl1, by simp [hlO],
    hExtra _ _ hexB, hmAt, rfl, rfl, by simp, ?_⟩
  intro rc outBs m' houtLen hrc hrc1 hOut1 hOut0 hm'
  rw [List.length_replicate] at houtLen
  rw [hscrEq]
  refine ⟨#[outBs], edAbi_readsOuts houtLen hnwO hm', ?_⟩
  dsimp only [edBytesPost]
  cases req1? with
  | none =>
    simp only [Option.all_none, Bool.and_true, Bool.and_eq_true, beq_iff_eq, hsz, true_and]
    by_cases ha : ins[0]!.length = req0
    · have h1 : rc = 1#64 := hrc1.mpr ⟨ha, List.length_replicate, trivial⟩
      simp [ha, h1, hOut1 h1]
    · have hnot : ¬(ins[0]!.length = req0 ∧ (List.replicate reqOut (0 : UInt8)).length = reqOut ∧
          True) := fun ⟨h, _⟩ => ha h
      have h0 : rc = 0#64 := by
        rcases hrc with rfl | rfl
        · rfl
        · exact absurd (hrc1.mp rfl) hnot
      simp [ha, h0, hOut0 h0]
  | some r1 =>
    simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, hsz, true_and]
    by_cases ha : ins[0]!.length = req0 ∧ ins[1]!.length = r1
    · have h1 : rc = 1#64 := hrc1.mpr ⟨ha.1, List.length_replicate, ha.2⟩
      simp [ha.1, ha.2, h1, hOut1 h1]
    · have hnot : ¬(ins[0]!.length = req0 ∧ (List.replicate reqOut (0 : UInt8)).length = reqOut ∧
          ins[1]!.length = r1) := fun ⟨h1', _, h2'⟩ => ha ⟨h1', h2'⟩
      have h0 : rc = 0#64 := by
        rcases hrc with rfl | rfl
        · rfl
        · exact absurd (hrc1.mp rfl) hnot
      simp [ha, h0, hOut0 h0]

theorem edScalarmultBase_callSpec :
    QbeCallSpec ed25519Unit "ed25519_scalarmult_base_bytes" (edBytesAbi 32)
      edScalarmultBaseDom edScalarmultBasePost :=
  edBytes_callSpec "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesProg
    (by unfold ed25519Mod; simp [ed25519ScalarmultBaseBytesFn])
    32 32 none rfl (fun _ _ => true) (fun _ _ => True)
    (fun _ _ _ => trivial) (fun s _ => edScalarmultBaseSpec s)
    (fun _ _ _ _ h => h)

theorem edDerivePubkey_callSpec :
    QbeCallSpec ed25519Unit "ed25519_derive_pubkey_bytes" (edBytesAbi 32)
      edDerivePubkeyDom edDerivePubkeyPost :=
  edBytes_callSpec "ed25519_derive_pubkey_bytes" ed25519DerivePubkeyBytesProg
    (by unfold ed25519Mod; simp [ed25519DerivePubkeyBytesFn])
    32 32 none rfl (fun _ _ => true) (fun _ _ => True)
    (fun _ _ _ => trivial) (fun h _ => edDerivePubkeySpec h)
    (fun _ _ _ _ h => h)

theorem edScalarReduce_callSpec :
    QbeCallSpec ed25519Unit "ed25519_scalar_reduce_bytes" (edBytesAbi 32)
      edScalarReduceDom edScalarReducePost :=
  edBytes_callSpec "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesProg
    (by unfold ed25519Mod; simp [ed25519ScalarReduceBytesFn])
    64 32 none rfl (fun _ _ => true) (fun _ _ => True)
    (fun _ _ _ => trivial) (fun bs64 _ => edScalarReduceBytes bs64)
    (fun _ _ _ _ h => h)

theorem edScalarMuladd_callSpec :
    QbeCallSpec ed25519Unit "ed25519_scalar_muladd_bytes" (edBytesAbi 32)
      edScalarMuladdDom edScalarMuladdPost :=
  edBytes_callSpec "ed25519_scalar_muladd_bytes" ed25519ScalarMuladdBytesProg
    (by unfold ed25519Mod; simp [ed25519ScalarMuladdBytesFn])
    32 32 (some 64) rfl (fun _ _ => true) (fun _ _ => True)
    (fun _ _ _ => trivial) (fun a bc => edScalarMulAddBytes a (bc.take 32) (bc.drop 32))
    (fun _ _ _ _ h => h)

theorem edPointDouble_callSpec :
    QbeCallSpec ed25519Unit "ed25519_point_double_bytes" (edBytesAbi 128)
      edPointDoubleDom edPointDoublePost :=
  edBytes_callSpec "ed25519_point_double_bytes" ed25519PointDoubleBytesProg
    (by unfold ed25519Mod; simp [ed25519PointDoubleBytesFn])
    128 128 none rfl (fun b0 _ => pointBytesArgOkB b0)
    (fun b0 _ => pointBytesArgOk b0) (fun _ _ h => pointBytesArgOk_of_B h)
    edPointDoubleBytesOut
    (fun _ _ _ _ h => h)

theorem edEncodePoint_callSpec :
    QbeCallSpec ed25519Unit "ed25519_encode_point_bytes" (edBytesAbi 32)
      edEncodePointDom edEncodePointPost :=
  edBytes_callSpec "ed25519_encode_point_bytes" ed25519EncodePointBytesProg
    (by unfold ed25519Mod; simp [ed25519EncodePointBytesFn])
    128 32 none rfl (fun b0 _ => pointBytesArgOkB b0)
    (fun b0 _ => pointBytesArgOk b0) (fun _ _ h => pointBytesArgOk_of_B h)
    edEncodePointBytesOut
    (fun _ _ _ _ h => h)

theorem edPointAdd_callSpec :
    QbeCallSpec ed25519Unit "ed25519_point_add_bytes" (edBytesAbi 128)
      edPointAddDom edPointAddPost :=
  edBytes_callSpec "ed25519_point_add_bytes" ed25519PointAddBytesProg
    (by unfold ed25519Mod; simp [ed25519PointAddBytesFn])
    128 128 (some 128) rfl
    (fun b0 b1 => pointBytesArgOkB b0 && pointBytesArgOkB b1)
    (fun b0 b1 => pointBytesArgOk b0 ∧ pointBytesArgOk b1)
    (fun _ _ h => by
      rw [Bool.and_eq_true] at h
      exact ⟨pointBytesArgOk_of_B h.1, pointBytesArgOk_of_B h.2⟩)
    edPointAddBytesOut
    (fun _ _ _ _ h => h)

theorem edScalarmult_callSpec :
    QbeCallSpec ed25519Unit "ed25519_scalarmult_bytes" (edBytesAbi 128)
      edScalarmultDom edScalarmultPost :=
  edBytes_callSpec "ed25519_scalarmult_bytes" ed25519ScalarmultBytesProg
    (by unfold ed25519Mod; simp [ed25519ScalarmultBytesFn])
    32 128 (some 128) rfl
    (fun _ b1 => pointBytesArgOkB b1) (fun _ b1 => pointBytesArgOk b1)
    (fun _ _ h => pointBytesArgOk_of_B h) edScalarmultBytesOut
    (fun _ _ _ _ h => h)

theorem edPointDecode_callSpec :
    QbeCallSpec ed25519Unit "ed25519_point_decode_bytes" (edBytesAbi 128)
      edPointDecodeDom edPointDecodePost := by
  refine QbeCallSpec.ofIn ⟨hasSig_flatMod (by
      show ("ed25519_point_decode_bytes", nativeSig (edBytesAbi 128).args.toList, [i64]) ∈
        ed25519Mod.sigs
      unfold ed25519Mod
      simp [Module.sigs, Fn.sig, ed25519PointDecodeBytesFn, edBytesAbi, nativeSig]),
    rfl, fun ins hdom => (edBytesDom_elim hdom).1, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNWIn hNWScr m hm
  obtain ⟨_, hsz, hl0, hl1, hlO, _⟩ := edBytesDom_elim hdom
  obtain ⟨p0, p1, pout, -, hscrEq, _, _, hnwO, hargs, hmAt⟩ :=
    edAbi_arena_setup hsz hIn hScr hNWIn hNWScr hm
  rw [hargs]
  dsimp only [ed25519Unit, ed25519Env]
  refine ⟨ins[0]!, ins[1]!, List.replicate 128 0, emp, hl0, hl1, by simp [hlO],
    hmAt, rfl, rfl, by simp, ?_⟩
  intro rc outBs m' houtLen hrc hValid hInvalid hm'
  rw [List.length_replicate] at houtLen
  rw [hscrEq]
  refine ⟨#[outBs], edAbi_readsOuts houtLen hnwO hm', ?_⟩
  dsimp only [edPointDecodePost]
  split
  · next hok =>
    have hV := hValid ⟨hok.2, List.length_replicate⟩
    cases hdec : edPointDecode ins[0]! with
    | none => rw [hdec] at hV; exact ⟨hV.1, by simp [hV.2]⟩
    | some P => rw [hdec] at hV; exact ⟨hV.1, by simp [hV.2]⟩
  · next hbad =>
    have hnot : ¬(ins[0]!.length = 32 ∧ (List.replicate 128 0).length = 128) := by
      intro ⟨ha, _⟩; exact hbad ⟨hsz, ha⟩
    have hI := hInvalid hnot
    exact ⟨hI.1, by simp [hI.2]⟩

end

@[expose] public section

def edScalarmultBaseProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_scalarmult_base_bytes", edBytesAbi 32,
    edScalarmultBaseDom, edScalarmultBasePost, edScalarmultBase_callSpec⟩

def edDerivePubkeyProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_derive_pubkey_bytes", edBytesAbi 32,
    edDerivePubkeyDom, edDerivePubkeyPost, edDerivePubkey_callSpec⟩

def edScalarReduceProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_scalar_reduce_bytes", edBytesAbi 32,
    edScalarReduceDom, edScalarReducePost, edScalarReduce_callSpec⟩

def edScalarMuladdProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_scalar_muladd_bytes", edBytesAbi 32,
    edScalarMuladdDom, edScalarMuladdPost, edScalarMuladd_callSpec⟩

def edPointDoubleProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_point_double_bytes", edBytesAbi 128,
    edPointDoubleDom, edPointDoublePost, edPointDouble_callSpec⟩

def edEncodePointProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_encode_point_bytes", edBytesAbi 32,
    edEncodePointDom, edEncodePointPost, edEncodePoint_callSpec⟩

def edPointAddProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_point_add_bytes", edBytesAbi 128,
    edPointAddDom, edPointAddPost, edPointAdd_callSpec⟩

def edScalarmultProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_scalarmult_bytes", edBytesAbi 128,
    edScalarmultDom, edScalarmultPost, edScalarmult_callSpec⟩

def edPointDecodeProc : NativeProc :=
  ⟨ed25519Unit, "ed25519_point_decode_bytes", edBytesAbi 128,
    edPointDecodeDom, edPointDecodePost, edPointDecode_callSpec⟩

end

public section

/-- Arch-parametric functional soundness over any `Realization sem ed25519Unit` and `NativeProc`. -/
theorem ed25519_spec_of_realization {sem : NativeSem} (R : Realization sem ed25519Unit)
    (P : NativeProc) (hunit : P.unit = ed25519Unit) (hexp : P.fn ∈ R.exports) :
    ∀ {ins : NativeInputs} {obs : NativeObs},
      P.dom ins = true → R.image.Returns sem P.fn P.abi ins obs → P.Returns ins obs := by
  rcases P with ⟨u, fn, abi, dom, post, spec⟩
  dsimp only at *
  subst hunit
  exact fun hdom hret => R.returns hexp hdom hret

/-- Arch-parametric non-trivial input consistency over any `Realization sem ed25519Unit`. -/
theorem ed25519_consistent_of_realization {sem : NativeSem} (R : Realization sem ed25519Unit)
    (P : NativeProc) (hunit : P.unit = ed25519Unit) (hexp : P.fn ∈ R.exports)
    {ins : NativeInputs} (hdom : P.dom ins = true) :
    ¬QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) := by
  rcases P with ⟨u, fn, abi, dom, post, spec⟩
  dsimp only at *
  subst hunit
  exact R.consistent (P := ⟨ed25519Unit, fn, abi, dom, post, spec⟩) hexp hdom

/-- Totality & functional determinism for `edBytesPost` entry points on any `Realization`. -/
theorem edBytes_exists_returns_of_realization {sem : NativeSem} (R : Realization sem ed25519Unit)
    {fnNm : Sym} {req0 reqOut : Nat} {req1? : Option Nat}
    {extraOkB : List UInt8 → List UInt8 → Bool} {outFn : List UInt8 → List UInt8 → List UInt8}
    {cspec : QbeCallSpec ed25519Unit fnNm (edBytesAbi reqOut)
      (edBytesDom reqOut extraOkB) (edBytesPost req0 reqOut req1? outFn)}
    (hexp : fnNm ∈ R.exports) {b0 b1 : List UInt8}
    (hdom : edBytesDom reqOut extraOkB #[b0, b1] = true)
    (h0 : b0.length = req0)
    (h1 : match req1? with | some r1 => b1.length = r1 | none => True) :
    let P : NativeProc := ⟨ed25519Unit, fnNm, edBytesAbi reqOut, edBytesDom reqOut extraOkB,
      edBytesPost req0 reqOut req1? outFn, cspec⟩
    ∃ obs, R.image.Returns sem fnNm (edBytesAbi reqOut) #[b0, b1] obs ∧
      P.Returns #[b0, b1] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[outFn b0 b1] := by
  let P : NativeProc := ⟨ed25519Unit, fnNm, edBytesAbi reqOut, edBytesDom reqOut extraOkB,
    edBytesPost req0 reqOut req1? outFn, cspec⟩
  have hdomP : P.dom #[b0, b1] = true := hdom
  obtain ⟨obs, himg, hret, hpost⟩ := R.exists_returns (P := P) hexp hdomP
  have hspec : obs.rc = 1#64 ∧ obs.outs = #[outFn b0 b1] := by
    dsimp only [P, edBytesPost] at hpost
    cases req1? with
    | none => simp [h0] at hpost; exact hpost
    | some r1 => simp [h0, show b1.length = r1 from h1] at hpost; exact hpost
  exact ⟨obs, himg, hret, hspec.1, hspec.2⟩

/-- Exact return determinism for valid-length calls to `ed25519_derive_pubkey_bytes`. -/
theorem ed25519_derive_pubkey_returns_eq_spec {sem : NativeSem} (R : Realization sem ed25519Unit)
    (hexp : "ed25519_derive_pubkey_bytes" ∈ R.exports) {h dummy : List UInt8} {obs : NativeObs}
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64)
    (hr : R.image.Returns sem "ed25519_derive_pubkey_bytes" (edBytesAbi 32) #[h, dummy] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] := by
  have hmax : 64 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 32) maxNativeArenaBytes #[h, dummy] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edDerivePubkeyProc.dom #[h, dummy] = true := by
    simp [edDerivePubkeyProc, edDerivePubkeyDom, edBytesDom, hna]
  have hret := R.returns (P := edDerivePubkeyProc) hexp hdom hr
  have hpost := edDerivePubkeyProc.post_of_returns hret
  dsimp only [edDerivePubkeyProc, edDerivePubkeyPost, edBytesPost] at hpost
  simpa [hh] using hpost

/-- Totality & RFC 8032 functional agreement for `ed25519_derive_pubkey_bytes`. -/
theorem ed25519_derive_pubkey_exists_returns {sem : NativeSem} (R : Realization sem ed25519Unit)
    (hexp : "ed25519_derive_pubkey_bytes" ∈ R.exports) (h dummy : List UInt8)
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, R.image.Returns sem "ed25519_derive_pubkey_bytes" (edBytesAbi 32) #[h, dummy] obs ∧
      edDerivePubkeyProc.Returns #[h, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] := by
  have hmax : 64 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 32) maxNativeArenaBytes #[h, dummy] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edDerivePubkeyDom #[h, dummy] = true := by
    simp [edDerivePubkeyDom, edBytesDom, hna]
  exact edBytes_exists_returns_of_realization R hexp hdom hh trivial

/-- Totality & functional agreement for `ed25519_scalarmult_base_bytes`. -/
theorem ed25519_scalarmult_base_exists_returns {sem : NativeSem} (R : Realization sem ed25519Unit)
    (hexp : "ed25519_scalarmult_base_bytes" ∈ R.exports) (s dummy : List UInt8)
    (hs : s.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, R.image.Returns sem "ed25519_scalarmult_base_bytes" (edBytesAbi 32) #[s, dummy] obs ∧
      edScalarmultBaseProc.Returns #[s, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edScalarmultBaseSpec s] := by
  have hmax : 64 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 32) maxNativeArenaBytes #[s, dummy] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edScalarmultBaseDom #[s, dummy] = true := by
    simp [edScalarmultBaseDom, edBytesDom, hna]
  exact edBytes_exists_returns_of_realization R hexp hdom hs trivial

/-- Totality & RFC 8032 functional agreement for `ed25519_point_decode_bytes`. -/
theorem ed25519_point_decode_exists_returns {sem : NativeSem} (R : Realization sem ed25519Unit)
    (hexp : "ed25519_point_decode_bytes" ∈ R.exports) (enc dummy : List UInt8)
    (he : enc.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 160) :
    ∃ obs, R.image.Returns sem "ed25519_point_decode_bytes" (edBytesAbi 128) #[enc, dummy] obs ∧
      edPointDecodeProc.Returns #[enc, dummy] obs ∧
      match edPointDecode enc with
      | some P => obs.rc = 1#64 ∧ obs.outs = #[extPointBytes P]
      | none => obs.rc = 0#64 ∧ obs.outs = #[extPointBytes edPointNeutral] := by
  have hmax : 160 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 128) maxNativeArenaBytes #[enc, dummy] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edPointDecodeProc.dom #[enc, dummy] = true := by
    simp [edPointDecodeProc, edPointDecodeDom, edBytesDom, hna]
  obtain ⟨obs, himg, hret, hpost⟩ := R.exists_returns (P := edPointDecodeProc) hexp hdom
  dsimp only [edPointDecodeProc, edPointDecodePost] at hpost
  simp [he] at hpost
  exact ⟨obs, himg, hret, hpost⟩

end

/-! ## 3. Verified `FastInterp` (`Spec6At`, `Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

@[expose] public section

def edBytesFiPre (extraOk : List UInt8 → List UInt8 → Prop)
    (bs1 bs2 : List UInt8) (n : Nat) : Prop :=
  bs1.length ≤ maxNativeArenaBytes ∧ bs2.length ≤ maxNativeArenaBytes ∧
  n ≤ maxNativeArenaBytes ∧ extraOk bs1 bs2

def edBytesFiExpected (req0 reqOut : Nat) (req1? : Option Nat)
    (outFn : List UInt8 → List UInt8 → List UInt8)
    (bs1 bs2 : List UInt8) (n : Nat) : BitVec 64 × List UInt8 :=
  if (bs1.length == req0 && n == reqOut &&
      req1?.all (fun r1 => bs2.length == r1)) then
    (1#64, outFn bs1 bs2)
  else
    (0#64, List.replicate n 0)

def edBytesFiPost (req0 reqOut : Nat) (req1? : Option Nat)
    (outFn : List UInt8 → List UInt8 → List UInt8)
    (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ outBs, outBs.length = n ∧
    (rc, outBs) = edBytesFiExpected req0 reqOut req1? outFn bs1 bs2 n ∧
    (Eq (outBs.At (FastInterp.po bs1.length bs2.length)) ⋆
      Eq (bs1.At 0#64) ⋆ Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆ emp) m'

def edPointDecodeFiExpected (bs1 _ : List UInt8) (n : Nat) : BitVec 64 × List UInt8 :=
  if bs1.length = 32 ∧ n = 128 then
    match edPointDecode bs1 with
    | some P => (1#64, extPointBytes P)
    | none => (0#64, extPointBytes edPointNeutral)
  else
    (0#64, List.replicate n 0)

def edPointDecodeFiPost (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ outBs, outBs.length = n ∧
    (rc, outBs) = edPointDecodeFiExpected bs1 bs2 n ∧
    (Eq (outBs.At (FastInterp.po bs1.length bs2.length)) ⋆
      Eq (bs1.At 0#64) ⋆ Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆ emp) m'

end

public section

private theorem fiMem_split3 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (Eq (bs1.At FastInterp.p1) ⋆ Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆
      Eq ((List.replicate n (0 : UInt8)).At (FastInterp.po bs1.length bs2.length)) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have hb12 : (bs1 ++ bs2).length + (List.replicate n (0 : UInt8)).length ≤ 2 ^ 64 := by
    simp; omega
  have hb1 : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have h1 := eq_append_At 0#64 (bs1 ++ bs2) (List.replicate n 0) hb12
  have h2 := eq_append_At 0#64 bs1 bs2 hb1
  rw [sep_emp]
  have heq : Eq ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) =
      (Eq (bs1.At FastInterp.p1) ⋆ Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆
        Eq ((List.replicate n 0).At (FastInterp.po bs1.length bs2.length))) := by
    rw [h1, h2]
    simp only [FastInterp.p1, FastInterp.p2, FastInterp.po, BitVec.zero_add, List.length_append]
    ac_rfl
  rw [← heq]

/-- Shared `FastInterp.Spec6At` builder for all 8 `bytes6EnvSpec`-based entry points. -/
theorem edBytes_spec6At (fnNm : Sym) (prog : Func [i64, i64, i64, i64, i64, i64] [i64])
    (req0 reqOut : Nat) (req1? : Option Nat)
    (extraOk : List UInt8 → List UInt8 → Prop)
    (outFn : List UInt8 → List UInt8 → List UInt8)
    (hCorrect : ∀ args m Q X,
      bytes6EnvSpec req0 reqOut req1? extraOk outFn args m Q X →
      Func.wp (Env.ofModule ed25519Mod ed25519Env) prog args m Q X) :
    FastInterp.Spec6At ed25519Env ed25519Mod
      { name := fnNm, as := [i64, i64, i64, i64, i64, i64], rs := [i64], body := prog }
      (edBytesFiPre extraOk) (edBytesFiPost req0 reqOut req1? outFn) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨hb1, hb2, hn, hex⟩ hfit => ?_⟩
  refine hCorrect _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  refine ⟨bs1, bs2, List.replicate n 0, emp, hb1, hb2, by simp [hn], hex,
    fiMem_split3 bs1 bs2 n hfit, rfl, rfl, by simp, ?_⟩
  intro rc outBs m' houtLen hrc hrc1 hOut1 hOut0 hm'
  rw [List.length_replicate] at houtLen
  refine ⟨outBs, houtLen, ?_, ?_⟩
  · dsimp only [edBytesFiExpected]
    cases req1? with
    | none =>
      simp only [Option.all_none, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
      by_cases hcond : bs1.length = req0 ∧ n = reqOut
      · have h1 : rc = 1#64 := hrc1.mpr ⟨hcond.1, by simp [hcond.2], trivial⟩
        simp [hcond, h1, hOut1 h1]
      · have hnot : ¬(bs1.length = req0 ∧ (List.replicate n (0 : UInt8)).length = reqOut ∧
            True) := fun ⟨ha, hb, _⟩ => hcond ⟨ha, by simpa using hb⟩
        have h0 : rc = 0#64 := by
          rcases hrc with rfl | rfl
          · rfl
          · exact absurd (hrc1.mp rfl) hnot
        simp [hcond, h0, hOut0 h0]
    | some r1 =>
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq]
      by_cases hcond : (bs1.length = req0 ∧ n = reqOut) ∧ bs2.length = r1
      · have h1 : rc = 1#64 := hrc1.mpr ⟨hcond.1.1, by simp [hcond.1.2], hcond.2⟩
        simp [hcond.1, hcond.2, h1, hOut1 h1]
      · have hnot : ¬(bs1.length = req0 ∧ (List.replicate n (0 : UInt8)).length = reqOut ∧
            bs2.length = r1) := fun ⟨ha, hb, hc⟩ => hcond ⟨⟨ha, by simpa using hb⟩, hc⟩
        have h0 : rc = 0#64 := by
          rcases hrc with rfl | rfl
          · rfl
          · exact absurd (hrc1.mp rfl) hnot
        simp [hcond, h0, hOut0 h0]
  · simpa [FastInterp.p1] using hm'

/-- `FastInterp.Spec6At` for `ed25519_point_decode_bytes`. -/
theorem edPointDecode_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519PointDecodeBytesFn
      (edBytesFiPre (fun _ _ => True)) edPointDecodeFiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨hb1, hb2, hn, _⟩ hfit => ?_⟩
  refine ed25519PointDecodeBytes_correct (Env.ofModule ed25519Mod ed25519Env)
    (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩)
    _ ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) _ _ ?_
  refine ⟨bs1, bs2, List.replicate n 0, emp, hb1, hb2, by simp [hn],
    fiMem_split3 bs1 bs2 n hfit, rfl, rfl, by simp, ?_⟩
  intro rc outBs m' houtLen _ hValid hInvalid hm'
  rw [List.length_replicate] at houtLen
  refine ⟨outBs, houtLen, ?_, ?_⟩
  · dsimp only [edPointDecodeFiExpected]
    split
    · next hok =>
      have hV := hValid ⟨hok.1, by simp [hok.2]⟩
      cases hdec : edPointDecode bs1 with
      | none => rw [hdec] at hV; exact Prod.ext hV.1 hV.2
      | some P => rw [hdec] at hV; exact Prod.ext hV.1 hV.2
    · next hbad =>
      have hnot : ¬(bs1.length = 32 ∧ (List.replicate n (0 : UInt8)).length = 128) := by
        intro ⟨ha, hb⟩; exact hbad ⟨ha, by simpa using hb⟩
      have hI := hInvalid hnot
      exact Prod.ext hI.1 hI.2
  · simpa [FastInterp.p1] using hm'

theorem edBytesFi_runFastInterp_eq
    (V : FastInterp.Verified6) (req0 reqOut : Nat) (req1? : Option Nat)
    (outFn : List UInt8 → List UInt8 → List UInt8)
    (hPostEq : ∀ bs1 bs2 n rc m',
      V.Post bs1 bs2 n rc m' → edBytesFiPost req0 reqOut req1? outFn bs1 bs2 n rc m')
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    FastInterp.runFastInterp V bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (edBytesFiExpected req0 reqOut req1? outFn
          bs1.data.toList bs2.data.toList n).1,
        ⟨(edBytesFiExpected req0 reqOut req1? outFn
          bs1.data.toList bs2.data.toList n).2.toArray⟩) := by
  refine FastInterp.runFastInterp_eq_expected V bs1 bs2 n hPre hFit
    (edBytesFiExpected req0 reqOut req1? outFn) fun r m' hpost => ?_
  obtain ⟨outBs, houtLen, hexp, hm'⟩ := hPostEq _ _ _ r m' hpost
  have hle : outBs.length ≤ 2 ^ 64 := by
    rw [houtLen]
    have hlt : n < USize.size := by omega
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt USize.size_le)
  have hm'' : (Eq (outBs.At (FastInterp.po bs1.data.toList.length bs2.data.toList.length)) ⋆
      (Eq (bs1.data.toList.At 0#64) ⋆
        Eq (bs2.data.toList.At (FastInterp.p2 bs1.data.toList.length)) ⋆ emp)) m' :=
    sep_ac (by ac_rfl) hm'
  have hload := loadBytes_sep_At hle hm''
  rw [houtLen] at hload
  exact ⟨outBs, by simpa [Array.length_toList] using hload, hexp⟩

theorem edPointDecodeFi_runFastInterp_eq
    (V : FastInterp.Verified6)
    (hPostEq : ∀ bs1 bs2 n rc m',
      V.Post bs1 bs2 n rc m' → edPointDecodeFiPost bs1 bs2 n rc m')
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    FastInterp.runFastInterp V bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (edPointDecodeFiExpected bs1.data.toList bs2.data.toList n).1,
        ⟨(edPointDecodeFiExpected bs1.data.toList bs2.data.toList n).2.toArray⟩) := by
  refine FastInterp.runFastInterp_eq_expected V bs1 bs2 n hPre hFit
    edPointDecodeFiExpected fun r m' hpost => ?_
  obtain ⟨outBs, houtLen, hexp, hm'⟩ := hPostEq _ _ _ r m' hpost
  have hle : outBs.length ≤ 2 ^ 64 := by
    rw [houtLen]
    have hlt : n < USize.size := by omega
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt USize.size_le)
  have hm'' : (Eq (outBs.At (FastInterp.po bs1.data.toList.length bs2.data.toList.length)) ⋆
      (Eq (bs1.data.toList.At 0#64) ⋆
        Eq (bs2.data.toList.At (FastInterp.p2 bs1.data.toList.length)) ⋆ emp)) m' :=
    sep_ac (by ac_rfl) hm'
  have hload := loadBytes_sep_At hle hm''
  rw [houtLen] at hload
  exact ⟨outBs, by simpa [Array.length_toList] using hload, hexp⟩

theorem edScalarmultBase_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519ScalarmultBaseBytesFn
      (edBytesFiPre (fun _ _ => True))
      (edBytesFiPost 32 32 none (fun s _ => edScalarmultBaseSpec s)) :=
  edBytes_spec6At "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesProg 32 32 none
    (fun _ _ => True) (fun s _ => edScalarmultBaseSpec s)
    (ed25519ScalarmultBaseBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edDerivePubkey_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519DerivePubkeyBytesFn
      (edBytesFiPre (fun _ _ => True))
      (edBytesFiPost 32 32 none (fun h _ => edDerivePubkeySpec h)) :=
  edBytes_spec6At "ed25519_derive_pubkey_bytes" ed25519DerivePubkeyBytesProg 32 32 none
    (fun _ _ => True) (fun h _ => edDerivePubkeySpec h)
    (ed25519DerivePubkeyBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edScalarReduce_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519ScalarReduceBytesFn
      (edBytesFiPre (fun _ _ => True))
      (edBytesFiPost 64 32 none (fun bs64 _ => edScalarReduceBytes bs64)) :=
  edBytes_spec6At "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesProg 64 32 none
    (fun _ _ => True) (fun bs64 _ => edScalarReduceBytes bs64)
    (ed25519ScalarReduceBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edScalarMuladd_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519ScalarMuladdBytesFn
      (edBytesFiPre (fun _ _ => True))
      (edBytesFiPost 32 32 (some 64)
        (fun a bc => edScalarMulAddBytes a (bc.take 32) (bc.drop 32))) :=
  edBytes_spec6At "ed25519_scalar_muladd_bytes" ed25519ScalarMuladdBytesProg 32 32 (some 64)
    (fun _ _ => True) (fun a bc => edScalarMulAddBytes a (bc.take 32) (bc.drop 32))
    (ed25519ScalarMuladdBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edPointDouble_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519PointDoubleBytesFn
      (edBytesFiPre (fun b0 _ => pointBytesArgOk b0))
      (edBytesFiPost 128 128 none edPointDoubleBytesOut) :=
  edBytes_spec6At "ed25519_point_double_bytes" ed25519PointDoubleBytesProg 128 128 none
    (fun b0 _ => pointBytesArgOk b0) edPointDoubleBytesOut
    (ed25519PointDoubleBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edEncodePoint_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519EncodePointBytesFn
      (edBytesFiPre (fun b0 _ => pointBytesArgOk b0))
      (edBytesFiPost 128 32 none edEncodePointBytesOut) :=
  edBytes_spec6At "ed25519_encode_point_bytes" ed25519EncodePointBytesProg 128 32 none
    (fun b0 _ => pointBytesArgOk b0) edEncodePointBytesOut
    (ed25519EncodePointBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edPointAdd_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519PointAddBytesFn
      (edBytesFiPre (fun b0 b1 => pointBytesArgOk b0 ∧ pointBytesArgOk b1))
      (edBytesFiPost 128 128 (some 128) edPointAddBytesOut) :=
  edBytes_spec6At "ed25519_point_add_bytes" ed25519PointAddBytesProg 128 128 (some 128)
    (fun b0 b1 => pointBytesArgOk b0 ∧ pointBytesArgOk b1) edPointAddBytesOut
    (ed25519PointAddBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

theorem edScalarmult_spec6At :
    FastInterp.Spec6At ed25519Env ed25519Mod ed25519ScalarmultBytesFn
      (edBytesFiPre (fun _ b1 => pointBytesArgOk b1))
      (edBytesFiPost 32 128 (some 128) edScalarmultBytesOut) :=
  edBytes_spec6At "ed25519_scalarmult_bytes" ed25519ScalarmultBytesProg 32 128 (some 128)
    (fun _ b1 => pointBytesArgOk b1) edScalarmultBytesOut
    (ed25519ScalarmultBytes_correct (Env.ofModule ed25519Mod ed25519Env)
      (fun _ _ _ _ h => by simpa [Env.ofModule, Env.restrict] using ⟨by decide, h⟩))

end

@[expose] public section

/-- Build any verified `FastInterp.Verified6` (`SlotAlloc` + `Fuse`) reusing precomputed `P`, `Psa`,
and `Pfuse` (`0` redundant passes across all 9 entrypoints). -/
def edVerified6From {fn : Fn} {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hfn : fn ∈ ed25519Mod.fns) (hspec : FastInterp.Spec6At ed25519Env ed25519Mod fn Pre Post)
    {P : FastInterp.Prog} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog) (hsa : Psa = FastInterp.slotAlloc P)
    (Pfuse : FastInterp.Prog) (hfuse : Pfuse = FastInterp.fuse Psa) : FastInterp.Verified6 :=
  ((FastInterp.Verified6.ofSpec ed25519Mod_ok rfl hfn hspec hc).slotAllocWith Psa hsa).fuseWith
    Pfuse hfuse

def edScalarmultBaseVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edScalarmultBase_spec6At hc Psa hsa Pfuse hfuse

def edDerivePubkeyVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edDerivePubkey_spec6At hc Psa hsa Pfuse hfuse

def edScalarReduceVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edScalarReduce_spec6At hc Psa hsa Pfuse hfuse

def edScalarMuladdVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edScalarMuladd_spec6At hc Psa hsa Pfuse hfuse

def edPointDoubleVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edPointDouble_spec6At hc Psa hsa Pfuse hfuse

def edEncodePointVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edEncodePoint_spec6At hc Psa hsa Pfuse hfuse

def edPointAddVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edPointAdd_spec6At hc Psa hsa Pfuse hfuse

def edScalarmultVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edScalarmult_spec6At hc Psa hsa Pfuse hfuse

def edPointDecodeVerified6 {P} (hc : FastInterp.compile ed25519Mod = .ok P)
    (Psa : FastInterp.Prog := FastInterp.slotAlloc P)
    (hsa : Psa = FastInterp.slotAlloc P := by rfl)
    (Pfuse : FastInterp.Prog := FastInterp.fuse Psa)
    (hfuse : Pfuse = FastInterp.fuse Psa := by rfl) : FastInterp.Verified6 :=
  edVerified6From (by simp only [ed25519Mod, List.mem_cons, true_or, or_true])
    edPointDecode_spec6At hc Psa hsa Pfuse hfuse

end

/-! ## 4. Strict `std3` Axiom Guards -/

public section

#assert_std3 ed25519Unit
#assert_std3 ed25519InterpReal
#assert_std3 edBytes_callSpec
#assert_std3 edScalarmultBase_callSpec
#assert_std3 edDerivePubkey_callSpec
#assert_std3 edScalarReduce_callSpec
#assert_std3 edScalarMuladd_callSpec
#assert_std3 edPointDouble_callSpec
#assert_std3 edEncodePoint_callSpec
#assert_std3 edPointAdd_callSpec
#assert_std3 edScalarmult_callSpec
#assert_std3 edPointDecode_callSpec
#assert_std3 ed25519_spec_of_realization
#assert_std3 ed25519_consistent_of_realization
#assert_std3 ed25519_derive_pubkey_returns_eq_spec
#assert_std3 ed25519_derive_pubkey_exists_returns
#assert_std3 ed25519_scalarmult_base_exists_returns
#assert_std3 ed25519_point_decode_exists_returns
#assert_std3 edBytes_spec6At
#assert_std3 edPointDecode_spec6At
#assert_std3 edScalarmultBase_spec6At
#assert_std3 edDerivePubkey_spec6At
#assert_std3 edScalarReduce_spec6At
#assert_std3 edScalarMuladd_spec6At
#assert_std3 edPointDouble_spec6At
#assert_std3 edEncodePoint_spec6At
#assert_std3 edPointAdd_spec6At
#assert_std3 edScalarmult_spec6At

end

end LeanQbe.T.Examples.Crypto.Ed25519
