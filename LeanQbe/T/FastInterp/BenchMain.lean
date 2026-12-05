/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Notation

/-!
# Verified Fuel-Free FastInterp Real-Solver Benchmark Executable (`FastInterp.BenchMain`)

Standalone compiled native Lean binary (`fastinterp_bench`) exercising our `100%` verified
(`<= std3`, `0` `sorry`/`unsafe`/`partial`), fuel-free, base-0 `FastInterp` runtime
(`Verified6.ofSpec` + `fiPrepass` for `kissat` by default, `--no-prepass` to disable +
`Verified6.slotAlloc` by default, `--no-slot-alloc` to disable +
`Verified6.fuse` by default, `--no-fuse` to disable + `runFastInterpWith` /
`runFastInterpRc` / `VM.runSafe`) on real solver workloads with nanosecond wall-clock timing
split into `compile_ms` (with `opt_ms`, `slot_ms`, and `fuse_ms` breakouts), `initMem_ms`, and
`runSafe_ms`:

- `collatz`: `collatzMod` wrapped via `FiHdr` (`[u64 n][u64 fuel]`), e.g. `collatz(27, 200)` × N.
- `lrat`: `lratBytesModule` on built-in accept/reject vectors or `--cnf` + `--lrat` files.
- `arisca`: `ariscaFiMod` on built-in `2×2` unsigned multiplier or `--aig` + `--art` files.
- `bv`: `486`-fn `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` on `BCONST false` or `--prog` file.
- `kissat`: `422`-fn `kissatFiMod` on one or more DIMACS `.cnf` files (`--work-mib`, `--fuel`,
  `--iters`, optional linear-time SAT model re-check via `kissatFiRecheckModelBA`).
- `bignum`: `81`-fn `bignumFiMod` (`rtC0CoreMod` + `bignum_fi`) exercising `bn_mul` (`n=16, 64`),
  `bn_add` (`n=64`), and `bn_divmod` (`64/32`) against pure Lean `Nat` oracles & checksums.
- `self-test`: end-to-end verified check across all solver suites + bignum asserting exact `rc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.BenchMain

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. Verified `FiHdr` Base-0 Collatz Wrapper (`collatzFiMod`) -/

private def collatzFiFn : Fn :=
  tqbe $collatz_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %x =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      %r =l call $collatz_check(%x, %fuel)
      ret %r
    }
  }

private def collatzFiExtern : Extern :=
  ⟨"collatz_check", [i64, i64], [i64]⟩

private def collatzFiMod : Module :=
  linkEntry collatzMod collatzFiFn collatzFiExtern

private def CollatzFiPost (bs1 : List UInt8) (rc : BitVec 64) : Prop :=
  (16 ≤ bs1.length → rc = 1#64 →
    collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat) ∧
  (bs1.length < 16 → rc = 0#64)

private def collatzFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, _po, _n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ R) m ∧
      ∀ rc : BitVec 64, CollatzFiPost bs1 rc → Q (rc, ()) m

private def collatzFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzFiFn collatzFiExtern collatzFiSpec

private theorem collatzFi_wf : collatzFiFn.Wf := by
  t_wf_reify

private theorem collatzFi_callsOk : collatzFiFn.callsOk [collatzFiExtern.sig] [] := by
  simp [Fn.callsOk, collatzFiFn, Expr.callsOk, collatzFiExtern, Extern.sig]

private theorem collatzFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzFiSpec xs m Q X → Func.wp Γ collatzFiFn.body xs m Q X := by
  rintro ⟨p1, len1, _p2, _len2, _po, _n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp collatzFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true at hlt
    rw [BitVec.ult, decide_eq_true_eq, hlen1, show (16#64 : BitVec 64).toNat = 16 from rfl] at hlt
    exact hQ 0#64 ⟨fun h16 _ => by omega, fun _ => rfl⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false at hge
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hge
    have h16 : 16 ≤ bs1.length := by omega
    have hld0 := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm
    refine ⟨readU64LE bs1 0, hld0, ?_⟩
    have hld8 := loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm
    refine ⟨readU64LE bs1 8, hld8, ?_⟩
    refine ⟨fun rs m' =>
        m' = m ∧ (rs.1 = 1#64 → collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · change Γ "collatz_check" [i64, i64] [i64] (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X
      exact hExt (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X (fun rc h => ⟨rfl, h⟩)
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, h⟩
      exact hQ rc ⟨fun _ h1 => h h1, fun hlt => by omega⟩

private theorem collatzFiMod_ok : ModuleOk collatzFiEnv collatzFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzFi_wf collatzFi_callsOk ?_
  refine collatzFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzFiFn collatzFiExtern collatzFiSpec _ xs m Q X hsp

private theorem collatzFi_spec6At :
    Spec6At collatzFiEnv collatzFiMod collatzFiFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => CollatzFiPost bs1 rc) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzFiFn ∈ collatzFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  exact collatzFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry ⟨bs1, bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n, rfl, rfl, by omega,
        sep_cast hm (by ac_rfl), fun _ h => h⟩⟩

private def collatzFi_verified6 {P : Prog}
    (hc : FastInterp.compile collatzFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec collatzFiMod_ok rfl
    (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc

/-! ## 1b. Verified `FiHdr` Base-0 BigNum Wrapper (`bignumFiMod`, `81`-fn) -/

private def decodeU64LEList : List UInt8 → List (BitVec 64)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    BitVec.ofInt 64 (Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7]) :: decodeU64LEList rest
  | _ => []

private theorem decodeU64LEList_length : ∀ (bs : List UInt8),
    (decodeU64LEList bs).length = bs.length / 8
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => by simp [decodeU64LEList]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => by
    simp [decodeU64LEList, decodeU64LEList_length rest]; omega

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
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
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by decide,
      Int.sub_emod_right, Int.emod_emod]

private theorem bytes_eq_array64_decode_aux (k : Nat) (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length = 8 * k) (h64 : 8 * k ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) := by
  induction k generalizing a bs with
  | zero =>
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hbs
    simp only [bytes, decodeU64LEList, array64_nil]
    rw [eq_nil_At a]
  | succ k ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
        ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals
      try (simp only [List.length_cons, List.length_nil] at hlen; omega)
    let bs1 : List UInt8 := [b0, b1, b2, b3, b4, b5, b6, b7]
    have h1 : bs1.length = 8 := rfl
    have hr : rest.length = 8 * k := by simp only [List.length_cons] at hlen; omega
    have hcat : bs1 ++ rest = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := rfl
    have hih := ih (a + 8#64) rest hr (by omega)
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    have hv : Int.toBytes 8 v.toInt = bs1 := by
      dsimp only [v]; rw [toBytes_ofInt64_eq, ← h1, Int.toBytes_ofBytes_all]
    have hcell : bytes a bs1 = cell64 a v := by unfold bytes cell64; rw [hv]
    have hsep : bytes a (bs1 ++ rest) = (bytes a bs1 ⋆ bytes (a + 8#64) rest) := by
      unfold bytes
      rw [eq_append_At a bs1 rest (by rw [h1, hr]; omega), h1]
    conv => lhs; rw [← hcat, hsep, hcell, hih]
    rfl

private theorem bytes_eq_array64_decode {a : BitVec 64} {bs : List UInt8}
    (h8 : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) :=
  bytes_eq_array64_decode_aux (bs.length / 8) a bs (by omega) (by omega)

private theorem bv64_and7_eq_zero_iff (x : BitVec 64) :
    (x &&& 7 = 0) ↔ x.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change (x.toNat &&& (2 ^ 3 - 1)) = 0 ↔ x.toNat % 8 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_lshr3 (x : BitVec 64) :
    x >>> ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (x.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.mod_eq_of_lt (show x.toNat / 8 < 2 ^ 64 by have := x.isLt; omega)]

private theorem bv64_shl3 {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat % 64 = 3 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private def bignumFiFn : Fn :=
  tqbe $bignum_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %b1 =l sub %len1, 16
      %m1 =l and %b1, 7
      %bad1 =b cnel %m1, 0
      jnz %bad1, { ret 0 }, {
        %m2 =l and %len2, 7
        %bad2 =b cnel %m2, 0
        jnz %bad2, { ret 0 }, {
          %po63 =l add %po, 63
          %w =l and %po63, 18446744073709551552
          %pad =l sub %w, %po
          %badn =b cultl %n, %pad
          jnz %badn, { ret 0 }, {
            %avail =l sub %n, %pad
            %cap =l shr %avail, 3
            %na =l shr %b1, 3
            %nb =l shr %len2, 3
            %a =l add %p1, 16
            %op =l load %p1
            %isMul =b ceql %op, 0
            jnz %isMul, {
              %need =l add %na, %nb
              %badOut =b cultl %cap, %need
              jnz %badOut, { ret 0 }, {
                %tn =l call $bn_mul(%a, %na, %p2, %nb, %w)
                ret %tn
              }
            }, {
              %isAdd =b ceql %op, 1
              jnz %isAdd, {
                %na1 =l add %na, 1
                %badA =b cultl %cap, %na1
                jnz %badA, { ret 0 }, {
                  %nb1 =l add %nb, 1
                  %badB =b cultl %cap, %nb1
                  jnz %badB, { ret 0 }, {
                    %tn =l call $bn_add(%a, %na, %p2, %nb, %w)
                    ret %tn
                  }
                }
              }, {
                %isDiv =b ceql %op, 2
                jnz %isDiv, {
                  %za =b ceql %na, 0
                  jnz %za, { ret 0 }, {
                    %zb =b ceql %nb, 0
                    jnz %zb, { ret 0 }, {
                      %need =l add %na, %nb
                      %badOut =b cultl %cap, %need
                      jnz %badOut, { ret 0 }, {
                        %nb1 =l sub %nb, 1
                        %offB =l shl %nb1, 3
                        %topPtr =l add %p2, %offB
                        %topB =l load %topPtr
                        %zeroTop =b ceql %topB, 0
                        jnz %zeroTop, { ret 0 }, {
                          %qOff =l shl %na, 3
                          %rPtr =l add %w, %qOff
                          call $bn_divmod(%a, %na, %p2, %nb, %w, %rPtr)
                          ret 1
                        }
                      }
                    }
                  }
                }, {
                  ret 0
                }
              }
            }
          }
        }
      }
    }
  }

private def bignumFiMod : Module :=
  { fns := rtC0CoreMod.fns ++ [bignumFiFn], externs := [], exits := rtC0CoreMod.exits }

private def BignumFiPost (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64)
    (m' : Mem 64) : Prop :=
  let pad := fiAlign64PadNat (bs1.length + bs2.length)
  let cap := (n - pad) / 8
  let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
  let aLimbs := decodeU64LEList (FiHdr.payload bs1)
  let bLimbs := decodeU64LEList bs2
  let na := aLimbs.length
  let nb := bLimbs.length
  let aVal := limbsVal aLimbs
  let bVal := limbsVal bLimbs
  if 16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧ pad ≤ n then
    let op := (readU64LE bs1 0).toNat
    if op = 0 ∧ na + nb ≤ cap then
      let prod := aVal * bVal
      let tn := limbLenNat prod
      rc = BitVec.ofNat 64 tn ∧
      ∃ outXs' R', outXs'.length = cap ∧ (array64 w outXs' ⋆ R') m' ∧
        limbsVal (outXs'.take tn) = prod
    else if op = 1 ∧ max na nb + 1 ≤ cap then
      let sum := aVal + bVal
      let tn := limbLenNat sum
      rc = BitVec.ofNat 64 tn ∧
      ∃ outXs' R', outXs'.length = cap ∧ (array64 w outXs' ⋆ R') m' ∧
        limbsVal (outXs'.take tn) = sum
    else if op = 2 ∧ 0 < na ∧ 0 < nb ∧ na + nb ≤ cap ∧ bLimbs[nb - 1]! ≠ 0#64 then
      rc = 1#64 ∧
      ∃ qXs' rXs' R', qXs'.length = na ∧ rXs'.length = cap - na ∧
        (array64 w qXs' ⋆ array64 (w + BitVec.ofNat 64 (8 * na)) rXs' ⋆ R') m' ∧
        limbsVal qXs' = aVal / bVal ∧
        limbsVal (rXs'.take nb) = aVal % bVal
    else rc = 0#64
  else rc = 0#64

private def bignumFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      p2 = fiPtr2 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      po = fiPtrOut bs1.length bs2.length ∧
      bs1.length + bs2.length + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R) m ∧
      ∀ rc : BitVec 64, ∀ m' : Mem 64, BignumFiPost bs1 bs2 n.toNat rc m' → Q (rc, ()) m'

private def bignumFiEnv : Env :=
  fun f as bs xs m Q X =>
    if f = "bignum_fi" then
      ∃ h : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64],
        bignumFiSpec (h.1 ▸ xs) m (fun r m' => Q (h.2 ▸ r) m') X
    else
      rtC0CoreEnv f as bs xs m Q X

private theorem bignumFi_wf : bignumFiFn.Wf := by
  t_wf_reify

private theorem bignumFi_callsOk :
    bignumFiFn.callsOk (rtC0CoreMod.fns.map Fn.sig) rtC0CoreMod.exits := by
  rw [← rtC0CoreSpecEntries_sigs]
  exact Fn.callsOk_of_checkCallsOk (by rfl)

private theorem sig_mem_rtC0CoreMod (s : SigEntry)
    (h : rtC0CoreSpecEntries.any (fun e => SigEntry.beq e.sig s) = true) :
    s ∈ rtC0CoreMod.fns.map Fn.sig := by
  rw [← rtC0CoreSpecEntries_sigs]
  rw [List.any_eq_true] at h
  rcases h with ⟨e, he, hbeq⟩
  rw [SigEntry.beq_iff_eq] at hbeq
  exact List.mem_map.mpr ⟨e, he, hbeq⟩

private theorem bignum_fi_fresh : "bignum_fi" ∉ rtC0CoreMod.fns.map Fn.name := by
  have hsigs : rtC0CoreMod.fns.map Fn.name = rtC0CoreSpecEntries.map SpecEntry.name := by
    have := congrArg (List.map Prod.fst) rtC0CoreSpecEntries_sigs.symm
    simpa [List.map_map, Function.comp_def, Fn.sig, SpecEntry.sig] using this
  intro hm
  rw [hsigs] at hm
  have hno : rtC0CoreSpecEntries.any (fun e => e.name == "bignum_fi") = false := rfl
  obtain ⟨e, he, hnm⟩ := List.mem_map.mp hm
  have : rtC0CoreSpecEntries.any (fun e => e.name == "bignum_fi") = true :=
    List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hnm⟩
  simp_all

private theorem split_snoc_elem {α : Type _} :
    ∀ {xs pre post : List α} {a fn : α},
      xs ++ [a] = pre ++ fn :: post →
      (∃ post₁, xs = pre ++ fn :: post₁ ∧ post = post₁ ++ [a]) ∨
      (pre = xs ∧ fn = a ∧ post = [])
  | [], [], [], a, fn, h => by simp at h; exact Or.inr ⟨rfl, h.symm, rfl⟩
  | [], _ :: _, _, _, _, h => by have := congrArg List.length h; simp at this
  | [], [], _ :: _, _, _, h => by have := congrArg List.length h; simp at this
  | _ :: xs, [], _, _, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨xs, by rw [h.1]; rfl, h.2.symm⟩
  | _ :: xs, _ :: pre, post, a, fn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_snoc_elem h.2 with ⟨post₁, hxs, hpost⟩ | ⟨hpre, hfn, hpost⟩
    · exact Or.inl ⟨post₁, by rw [h.1, hxs]; rfl, hpost⟩
    · exact Or.inr ⟨by rw [h.1, hpre], hfn, hpost⟩

private theorem bignumFi_wp (Γ : Env)
    (hMul : ∀ xs m Q X, bnMulSpec xs m Q X →
      Γ "bn_mul" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, bnAddSpec xs m Q X →
      Γ "bn_add" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hDiv : ∀ xs m Q X, bnDivModSpec xs m Q X →
      Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bignumFiSpec xs m Q X → Func.wp Γ bignumFiFn.body xs m Q X := by
  rintro ⟨_, _, _, _, _, n, ⟨⟩⟩ m Q X ⟨bs1, bs2, R, rfl, rfl, rfl, rfl, rfl, hfit, hm, hQ⟩
  have hbs1_lt : bs1.length < 2 ^ 64 := by omega
  have hbs2_lt : bs2.length < 2 ^ 64 := by omega
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat + n.toNat < 2 ^ 64 := by
    rw [hpo_nat]; exact hfit
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt]
  unfold Func.wp bignumFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2,
    i64, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true at hlt
    rw [BitVec.ult, decide_eq_true_eq, hlen1, show (16#64 : BitVec 64).toNat = 16 from rfl] at hlt
    exact hQ 0#64 m (by
      dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => by omega)])
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false at hge
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hge
    have h16 : 16 ≤ bs1.length := by omega
    have hb1_eq : BitVec.ofNat 64 bs1.length - 16 = BitVec.ofNat 64 (bs1.length - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlen1]; exact h16)), hlen1,
        show (16 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hb1_nat : (BitVec.ofNat 64 bs1.length - 16).toNat = bs1.length - 16 := by
      rw [hb1_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
    · rw [decide_eq_true_eq, ne_eq, bv64_and7_eq_zero_iff, hb1_nat] at hbad1
      exact hQ 0#64 m (by
        dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hbad1 h.2.1)])
    · rw [decide_eq_false_iff_not, ne_eq, Classical.not_not,
        bv64_and7_eq_zero_iff, hb1_nat] at hok1
      refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
      · rw [decide_eq_true_eq, ne_eq, bv64_and7_eq_zero_iff, hlen2] at hbad2
        exact hQ 0#64 m (by
          dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hbad2 h.2.2.1)])
      · rw [decide_eq_false_iff_not, ne_eq, Classical.not_not,
          bv64_and7_eq_zero_iff, hlen2] at hok2
        have hw_def : ((fiPtrOut bs1.length bs2.length + 63) &&& 18446744073709551552) =
            fiAlign64Bv (fiPtrOut bs1.length bs2.length) := rfl
        rw [hw_def]
        refine ⟨fun hbadn => ?_, fun hokn => ?_⟩
        · change BitVec.ult n (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) = true at hbadn
          rw [BitVec.ult, decide_eq_true_eq] at hbadn
          have hiff := fiAlign64Bv_sub_le_iff hpo_fit
          have hnot : ¬ fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := by
            rw [← hpo_nat]; omega
          exact hQ 0#64 m (by
            dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hnot h.2.2.2)])
        · change BitVec.ult n (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) = false at hokn
          rw [BitVec.ult, decide_eq_false_iff_not] at hokn
          have hle : (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length).toNat ≤ n.toNat := by omega
          have hpad_po : fiAlign64PadNat (fiPtrOut bs1.length bs2.length).toNat ≤ n.toNat :=
            (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
          have hpad : fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := by
            simpa [hpo_nat] using hpad_po
          have hsub_pad : n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) =
              BitVec.ofNat 64 (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) := by
            have hsn := fiAlign64Bv_sub_toNat_of_le hpo_fit hle
            have hleb : fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
                fiPtrOut bs1.length bs2.length ≤ n := BitVec.le_def.mpr hle
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le hleb, hsn, hpo_nat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := n.isLt; omega)]
          have hpay_len : (FiHdr.payload bs1).length = bs1.length - 16 := by
            simp [FiHdr.payload, fiHdrSize]
          have hpay_len8 : (FiHdr.payload bs1).length % 8 = 0 := by rw [hpay_len]; exact hok1
          let na := (bs1.length - 16) / 8
          let nb := bs2.length / 8
          let aLimbs := decodeU64LEList (FiHdr.payload bs1)
          let bLimbs := decodeU64LEList bs2
          have ha_len : aLimbs.length = na := by
            dsimp only [aLimbs, na]; rw [decodeU64LEList_length, hpay_len]
          have hb_len : bLimbs.length = nb := decodeU64LEList_length bs2
          have hcap_val : ((n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length)) >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 ((n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8) := by
            rw [hsub_pad, bv64_lshr3, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := n.isLt; omega)]
          have hna_val : ((BitVec.ofNat 64 bs1.length - 16) >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 ((bs1.length - 16) / 8) := by
            rw [hb1_eq, bv64_lshr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnb_val : (BitVec.ofNat 64 bs2.length >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 (bs2.length / 8) := by rw [bv64_lshr3, hlen2]
          let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
          let avail := n.toNat - fiAlign64PadNat (bs1.length + bs2.length)
          let cap := avail / 8
          have hcap_lt : cap < 2 ^ 64 := by
            dsimp only [cap, avail]; have := n.isLt; omega
          have hcap_nat : (BitVec.ofNat 64 cap).toNat = cap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
          have hna_nat : (BitVec.ofNat 64 na).toNat = na := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnb_nat : (BitVec.ofNat 64 nb).toNat = nb := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm_top : (bytes 0#64 bs1 ⋆ (bytes (fiPtr2 bs1.length) bs2 ⋆
              region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R)) m :=
            sep_cast hm (by ac_rfl)
          have hld_op := loadVal_bytes_u64_zero_readU64LE (base := 0#64) (bs := bs1)
            (by omega) (by omega) hm_top
          refine ⟨readU64LE bs1 0, hld_op, ?_⟩
          have hreg_split : region (fiPtrOut bs1.length bs2.length) n.toNat =
              (region (fiPtrOut bs1.length bs2.length)
                (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
                (region w (8 * cap) ⋆ region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8))) := by
            have h1 := region_align64_split hpo_fit hpad_po
            rw [hpo_nat] at h1
            have h2 : n.toNat - fiAlign64PadNat (bs1.length + bs2.length) =
                8 * cap + avail % 8 := by
              dsimp [avail, cap]; omega
            conv =>
              lhs
              rw [h1, h2, region_split (n1 := 8 * cap) (n2 := avail % 8) (by dsimp [cap]; omega)]
          let R_tail : Mem 64 → Prop :=
            bytes 0#64 (bs1.take 16) ⋆
              region (fiPtrOut bs1.length bs2.length) (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
              region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8) ⋆ R
          have hm_reg : (region w (8 * cap) ⋆
              (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail)) m := by
            rw [bytes_zero_split16 h16 (by omega),
              bytes_eq_array64_decode hpay_len8 (by omega),
              bytes_eq_array64_decode hok2 (by omega), hreg_split] at hm
            exact sep_cast hm (by dsimp only [R_tail]; ac_rfl)
          obtain ⟨bsOut, hOutLen, hm_sepOut⟩ := region_sep_elim hm_reg
          obtain ⟨outXs, hout_len, hout_arr⟩ :=
            region_to_array64 cap (by omega) ⟨bsOut, hOutLen, rfl⟩
          have hm_arrs : (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆
              array64 w outXs ⋆ R_tail) m := by
            have hm1 := sep_mono (fun _ hf => by subst hf; exact hout_arr) hm_sepOut
            exact sep_cast hm1 (by ac_rfl)
          have hbase : 16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
              fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := ⟨h16, hok1, hok2, hpad⟩
          refine ⟨fun hMulCond => ?_, fun hNotMul => ?_⟩
          · have hop0 : readU64LE bs1 0 = 0#64 := by simpa using hMulCond
            have hop0_nat : (readU64LE bs1 0).toNat = 0 := by rw [hop0]; rfl
            rw [hcap_val, hna_val, hnb_val]
            have hneed_nat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb).toNat = na + nb := by
              rw [BitVec.toNat_add, hna_nat, hnb_nat, Nat.mod_eq_of_lt (by omega)]
            refine ⟨fun hShort => ?_, fun hOk => ?_⟩
            · change BitVec.ult (BitVec.ofNat 64 cap)
                (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true at hShort
              rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hneed_nat] at hShort
              exact hQ 0#64 m (by
                dsimp only [BignumFiPost]
                rw [ite_eq_left hbase, ite_eq_right (by rw [ha_len, hb_len]; omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)])
            · change BitVec.ult (BitVec.ofNat 64 cap)
                (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false at hOk
              rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hneed_nat] at hOk
              have hleOut : na + nb ≤ cap := by omega
              have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
              rw [h16_eq]
              refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_, ?_,
                fun _ _ _ _ h => h⟩
              · change Γ "bn_mul" [i64, i64, i64, i64, i64] [i64]
                  (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb, w, ()) m _ X
                refine hMul _ m _ X ⟨aLimbs, bLimbs, outXs, R_tail, ?_, ?_, ?_, ?_, hm_arrs,
                  fun outXs' m' hlen' htn_le hval hm' => ?_⟩
                · rw [hna_nat, ha_len]; exact Nat.le_refl _
                · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                · rw [hna_nat, hnb_nat, hout_len]; exact hleOut
                · rw [hna_nat, hnb_nat]; omega
                · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                    rw [hna_nat, ← ha_len, List.take_length]
                  have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                    rw [hnb_nat, ← hb_len, List.take_length]
                  rw [ha_eq, hb_eq] at hval
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase,
                    ite_eq_left ⟨hop0_nat, by rw [ha_len, hb_len]; exact hleOut⟩]
                  exact ⟨by rw [ha_eq, hb_eq], outXs',
                    (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                    hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩
              · rintro ⟨rc, ⟨⟩⟩ m' hpost; exact hQ rc m' hpost
          · have hop_ne0 : readU64LE bs1 0 ≠ 0#64 := by simpa using hNotMul
            have hop_ne0_nat : (readU64LE bs1 0).toNat ≠ 0 :=
              fun h => hop_ne0 (BitVec.eq_of_toNat_eq (by simpa using h))
            refine ⟨fun hAddCond => ?_, fun hNotAdd => ?_⟩
            · have hop1 : readU64LE bs1 0 = 1#64 := by simpa using hAddCond
              have hop1_nat : (readU64LE bs1 0).toNat = 1 := by rw [hop1]; rfl
              rw [hcap_val, hna_val, hnb_val]
              have hna1_nat : (BitVec.ofNat 64 na + 1).toNat = na + 1 := by
                rw [BitVec.toNat_add, hna_nat, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hnb1_nat : (BitVec.ofNat 64 nb + 1).toNat = nb + 1 := by
                rw [BitVec.toNat_add, hnb_nat, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨fun hBadA => ?_, fun hOkA => ?_⟩
              · change BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = true at hBadA
                rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hna1_nat] at hBadA
                exact hQ 0#64 m (by
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase, ite_eq_right (by omega),
                    ite_eq_right (by rw [ha_len, hb_len]; omega), ite_eq_right (by omega)])
              · change BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = false at hOkA
                rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hna1_nat] at hOkA
                refine ⟨fun hBadB => ?_, fun hOkB => ?_⟩
                · change BitVec.ult (BitVec.ofNat 64 cap)
                    (BitVec.ofNat 64 nb + 1) = true at hBadB
                  rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hnb1_nat] at hBadB
                  exact hQ 0#64 m (by
                    dsimp only [BignumFiPost]
                    rw [ite_eq_left hbase, ite_eq_right (by omega),
                      ite_eq_right (by rw [ha_len, hb_len]; omega), ite_eq_right (by omega)])
                · change BitVec.ult (BitVec.ofNat 64 cap)
                    (BitVec.ofNat 64 nb + 1) = false at hOkB
                  rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hnb1_nat] at hOkB
                  have hleOut : max na nb + 1 ≤ cap := by omega
                  have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
                  rw [h16_eq]
                  refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_, ?_,
                    fun _ _ _ _ h => h⟩
                  · change Γ "bn_add" [i64, i64, i64, i64, i64] [i64]
                      (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length,
                        BitVec.ofNat 64 nb, w, ()) m _ X
                    refine hAdd _ m _ X ⟨aLimbs, bLimbs, outXs, R_tail, ?_, ?_, ?_, ?_, hm_arrs,
                      fun outXs' m' hlen' _ hval hm' => ?_⟩
                    · rw [hna_nat, ha_len]; exact Nat.le_refl _
                    · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                    · rw [hna_nat, hnb_nat, hout_len]; exact hleOut
                    · rw [hna_nat, hnb_nat]; omega
                    · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                        rw [hna_nat, ← ha_len, List.take_length]
                      have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                        rw [hnb_nat, ← hb_len, List.take_length]
                      rw [ha_eq, hb_eq] at hval
                      dsimp only [BignumFiPost]
                      rw [ite_eq_left hbase, ite_eq_right (by omega),
                        ite_eq_left ⟨hop1_nat, by rw [ha_len, hb_len]; exact hleOut⟩]
                      exact ⟨by rw [ha_eq, hb_eq], outXs',
                        (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                        hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩
                  · rintro ⟨rc, ⟨⟩⟩ m' hpost; exact hQ rc m' hpost
            · have hop_ne1 : readU64LE bs1 0 ≠ 1#64 := by simpa using hNotAdd
              have hop_ne1_nat : (readU64LE bs1 0).toNat ≠ 1 :=
                fun h => hop_ne1 (BitVec.eq_of_toNat_eq (by simpa using h))
              refine ⟨fun hDivCond => ?_, fun hNotDiv => ?_⟩
              · have hop2 : readU64LE bs1 0 = 2#64 := by simpa using hDivCond
                have hop2_nat : (readU64LE bs1 0).toNat = 2 := by rw [hop2]; rfl
                rw [hcap_val, hna_val, hnb_val]
                refine ⟨fun hZa => ?_, fun hNza => ?_⟩
                · have hna0 : na = 0 := by
                    have := congrArg BitVec.toNat (by simpa using hZa : BitVec.ofNat 64 na = 0#64)
                    simpa [hna_nat] using this
                  exact hQ 0#64 m (by
                    dsimp only [BignumFiPost]
                    rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by rw [ha_len]; omega)])
                · have hna_ne : BitVec.ofNat 64 na ≠ 0#64 := by simpa using hNza
                  have hna_pos : 0 < na := by
                    have hne : na ≠ 0 := fun h0 =>
                      hna_ne (BitVec.eq_of_toNat_eq (by rw [hna_nat, h0]; rfl))
                    omega
                  refine ⟨fun hZb => ?_, fun hNzb => ?_⟩
                  · have hnb0 : nb = 0 := by
                      have := congrArg BitVec.toNat
                        (by simpa using hZb : BitVec.ofNat 64 nb = 0#64)
                      simpa [hnb_nat] using this
                    exact hQ 0#64 m (by
                      dsimp only [BignumFiPost]
                      rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by rw [hb_len]; omega)])
                  · have hnb_ne : BitVec.ofNat 64 nb ≠ 0#64 := by simpa using hNzb
                    have hnb_pos : 0 < nb := by
                      have hne : nb ≠ 0 := fun h0 =>
                        hnb_ne (BitVec.eq_of_toNat_eq (by rw [hnb_nat, h0]; rfl))
                      omega
                    have hneed_nat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb).toNat = na + nb := by
                      rw [BitVec.toNat_add, hna_nat, hnb_nat, Nat.mod_eq_of_lt (by omega)]
                    refine ⟨fun hShort => ?_, fun hOk => ?_⟩
                    · change BitVec.ult (BitVec.ofNat 64 cap)
                        (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true at hShort
                      rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hneed_nat] at hShort
                      exact hQ 0#64 m (by
                        dsimp only [BignumFiPost]
                        rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by rw [ha_len, hb_len]; omega)])
                    · change BitVec.ult (BitVec.ofNat 64 cap)
                        (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false at hOk
                      rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hneed_nat] at hOk
                      have hleOut : na + nb ≤ cap := by omega
                      have hnb1_sub : BitVec.ofNat 64 nb - 1 = BitVec.ofNat 64 (nb - 1) := by
                        have h1_nat : (1 : BitVec 64).toNat = 1 := rfl
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_sub_of_le
                            (BitVec.le_def.mpr (by rw [hnb_nat, h1_nat]; omega)),
                          hnb_nat, h1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hoffB : (BitVec.ofNat 64 nb - 1) <<< ((3 : BitVec 64).toNat % 64) =
                          BitVec.ofNat 64 (8 * (nb - 1)) := by
                        rw [hnb1_sub]; exact bv64_shl3 (by omega)
                      have hm_b : (array64 (fiPtr2 bs1.length) bLimbs ⋆
                          (array64 16#64 aLimbs ⋆ array64 w outXs ⋆ R_tail)) m :=
                        sep_cast hm_arrs (by ac_rfl)
                      have hld_top := loadVal_array64 (i := nb - 1) (by rw [hb_len]; omega) hm_b
                      rw [← hoffB] at hld_top
                      refine ⟨bLimbs[nb - 1]'(by rw [hb_len]; omega), hld_top, ?_⟩
                      have hbang : bLimbs[nb - 1]! = bLimbs[nb - 1]'(by rw [hb_len]; omega) :=
                        getElem!_pos bLimbs (nb - 1) (by rw [hb_len]; omega)
                      refine ⟨fun hTopZ => ?_, fun hTopNz => ?_⟩
                      · have htop0 : bLimbs[nb - 1]! = 0#64 := by rw [hbang]; simpa using hTopZ
                        exact hQ 0#64 m (by
                          dsimp only [BignumFiPost]
                          rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by
                              rw [← hb_len] at htop0
                              exact fun h => h.2.2.2.2 htop0)])
                      · have htop_nz : bLimbs[nb - 1]! ≠ 0#64 := by rw [hbang]; simpa using hTopNz
                        let qXs := outXs.take na
                        let rXs := outXs.drop na
                        have hqr : outXs = qXs ++ rXs := (List.take_append_drop na outXs).symm
                        have hq_len : qXs.length = na :=
                          List.length_take_of_le (by rw [hout_len]; omega)
                        have hr_len : rXs.length = cap - na := by simp [rXs, hout_len]
                        have hm_div : (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆
                            array64 w qXs ⋆ array64 (w + BitVec.ofNat 64 (8 * na)) rXs ⋆
                            R_tail) m := by
                          have h1 := hm_arrs
                          rw [hqr, array64_append w qXs rXs, hq_len] at h1
                          exact sep_cast h1 (by ac_rfl)
                        have hrPtr : w + BitVec.ofNat 64 na <<< ((3 : BitVec 64).toNat % 64) =
                            w + BitVec.ofNat 64 (8 * na) := by
                          rw [bv64_shl3 (by omega)]
                        have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
                        rw [h16_eq, hrPtr]
                        refine ⟨fun _ m' => BignumFiPost bs1 bs2 n.toNat 1#64 m', X, ?_, ?_,
                          fun _ _ _ _ h => h⟩
                        · change Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] []
                            (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb,
                              w, w + BitVec.ofNat 64 (8 * na), ()) m _ X
                          refine hDiv _ m _ X ⟨aLimbs, bLimbs, qXs, rXs, R_tail, ?_, ?_, ?_, ?_,
                            ?_, ?_, ?_, hm_div, fun qXs' rXs' m' hql' hrl' hqv hrv hm' => ?_⟩
                          · rw [hna_nat]; exact hna_pos
                          · rw [hnb_nat]; exact hnb_pos
                          · rw [hna_nat, ha_len]; exact Nat.le_refl _
                          · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                          · rw [hna_nat, hq_len]; exact Nat.le_refl _
                          · rw [hnb_nat, hr_len]; omega
                          · rw [hnb_nat]; exact htop_nz
                          · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                              rw [hna_nat, ← ha_len, List.take_length]
                            have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                              rw [hnb_nat, ← hb_len, List.take_length]
                            have hq_take : qXs'.take (BitVec.ofNat 64 na).toNat = qXs' := by
                              rw [hna_nat, ← hq_len, ← hql', List.take_length]
                            rw [ha_eq, hb_eq, hq_take] at hqv
                            rw [ha_eq, hb_eq, hnb_nat] at hrv
                            dsimp only [BignumFiPost]
                            rw [ite_eq_left hbase, ite_eq_right (by omega),
                              ite_eq_right (by omega),
                              ite_eq_left ⟨hop2_nat, by rw [ha_len]; exact hna_pos,
                                by rw [hb_len]; exact hnb_pos,
                                by rw [ha_len, hb_len]; exact hleOut,
                                by have h := htop_nz; rw [← hb_len] at h; exact h⟩]
                            have hm'' : (array64 w qXs' ⋆
                                array64 (w + BitVec.ofNat 64 (8 * aLimbs.length)) rXs' ⋆
                                (array64 16#64 aLimbs ⋆
                                  array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail)) m' := by
                              rw [ha_len]
                              exact sep_cast hm' (by ac_rfl)
                            exact ⟨rfl, qXs', rXs',
                              (array64 16#64 aLimbs ⋆
                                array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                              by rw [ha_len]; exact hql'.trans hq_len,
                              by rw [ha_len]; exact hrl'.trans hr_len,
                              hm'', hqv, by rw [hb_len]; exact hrv⟩
                        · rintro ⟨⟩ m' hpost; exact hQ 1#64 m' hpost
              · have hop_ne2 : readU64LE bs1 0 ≠ 2#64 := by simpa using hNotDiv
                have hop_ne2_nat : (readU64LE bs1 0).toNat ≠ 2 :=
                  fun h => hop_ne2 (BitVec.eq_of_toNat_eq (by simpa using h))
                exact hQ 0#64 m (by
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase, ite_eq_right (fun h => hop_ne0_nat h.1),
                    ite_eq_right (fun h => hop_ne1_nat h.1),
                    ite_eq_right (fun h => hop_ne2_nat h.1)])

private theorem bignumFiMod_ok : ModuleOk bignumFiEnv bignumFiMod := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · change (rtC0CoreMod.fns.map Fn.name ++ [bignumFiFn.name] ++ []).Nodup
    rw [List.append_nil, List.nodup_append]
    have hcoreNd : (rtC0CoreMod.fns.map Fn.name).Nodup := by
      have h := rtC0CoreMod_moduleOk.nodup
      simpa [Module.namesNodup, Module.names, show rtC0CoreMod.externs = [] from rfl] using h
    refine ⟨hcoreNd, by simp, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst hab
    exact bignum_fi_fresh ha
  · change rtC0CoreMod.fns ++ [bignumFiFn] = pre ++ fn :: post at hsplit
    rcases split_snoc_elem hsplit with ⟨post₁, hcore, _⟩ | ⟨rfl, rfl, rfl⟩
    · have hfnOk := rtC0CoreMod_moduleOk.fnsOk pre fn post₁ hcore
      have hfnMem : fn ∈ rtC0CoreMod.fns := by rw [hcore]; simp
      have hne : fn.name ≠ "bignum_fi" := fun heq =>
        bignum_fi_fresh (heq ▸ List.mem_map_of_mem hfnMem)
      refine ⟨hfnOk.1, hfnOk.2.1, fun xs m Q X hs => ?_⟩
      change bignumFiEnv fn.name fn.as fn.rs xs m Q X at hs
      unfold bignumFiEnv at hs
      rw [ite_eq_right hne] at hs
      have hwp := hfnOk.2.2 xs m Q X hs
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg ys m' P' E hG => ?_) m hwp
      rw [show rtC0CoreMod.externs = [] from rfl, List.map_nil, List.append_nil] at hg
      have hg_name : g ∈ rtC0CoreMod.fns.map Fn.name := by
        have hg_sig : (g, as, bs) ∈ rtC0CoreMod.fns.map Fn.sig := by
          rw [hcore, List.map_append]
          exact List.mem_append_left _ hg
        obtain ⟨fn', hfn', hsig'⟩ := List.mem_map.mp hg_sig
        exact List.mem_map.mpr ⟨fn', hfn', congrArg Prod.fst hsig'⟩
      have hg_ne : g ≠ "bignum_fi" := fun heq => bignum_fi_fresh (heq ▸ hg_name)
      change bignumFiEnv g as bs ys m' P' E
      unfold bignumFiEnv
      rw [ite_eq_right hg_ne]
      exact hG
    · refine ⟨bignumFi_wf, bignumFi_callsOk, fun xs m Q X hs => ?_⟩
      change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at hs
      unfold bignumFiEnv at hs
      rw [ite_eq_left rfl] at hs
      obtain ⟨_, hsp⟩ := hs
      refine bignumFi_wp _ ?_ ?_ ?_ xs m Q X hsp
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_mul" [i64, i64, i64, i64, i64] [i64] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_mul rtC0CoreEnv_sat_bignum ys m' Q' X' hy
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_add" [i64, i64, i64, i64, i64] [i64] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_add rtC0CoreEnv_sat_bignum ys m' Q' X' hy
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_divmod" [i64, i64, i64, i64, i64, i64] [] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_divmod rtC0CoreEnv_sat_bignum ys m' Q' X' hy

private theorem bignumFi_spec6At :
    Spec6At bignumFiEnv bignumFiMod bignumFiFn (fun _ _ _ => True)
      (fun bs1 bs2 n rc m' => BignumFiPost bs1 bs2 n rc m') := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : bignumFiFn ∈ bignumFiMod.fns := List.mem_append_right _ List.mem_cons_self
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  change Func.wp (Env.ofModule bignumFiMod bignumFiEnv) bignumFiFn.body
    (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (fun r m' => BignumFiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False)
  refine bignumFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), ?_⟩
  change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64]
    (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (fun r m' => BignumFiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False)
  unfold bignumFiEnv
  rw [ite_eq_left rfl]
  refine ⟨⟨rfl, rfl⟩, bs1, bs2, emp, rfl, rfl, rfl, rfl, rfl,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sep_emp]; exact hm,
    fun rc m' h => ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact h

private def bignumFi_verified6 {P : Prog}
    (hc : FastInterp.compile bignumFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec bignumFiMod_ok rfl
    (List.mem_append_right _ List.mem_cons_self) bignumFi_spec6At hc

/-! ## 2. Timing Barrier, Split Verified Execution & Formatting Helpers -/

/-- Non-inlined `IO` strictness barrier carrying a propositional equality witness so pure
`compile`, `initMemRaw`, and `VM.runSafe` phases cannot float across `IO.monoNanosNow` calls while
preserving single-owner `RC = 1` on `ByteArray` linear memory. -/
@[noinline] private def ioBarrierEq {α : Type} (x : α) : IO { y : α // y = x } :=
  pure ⟨x, rfl⟩

/-- Non-inlined `IO` strictness barrier applying `f` to `x` inside `IO` so pure passes such as
`Verified6.fuse` cannot float outside `IO.monoNanosNow` timing brackets. -/
@[noinline] private def ioApplyBarrierEq {α β : Type} (f : α → β) (x : α) :
    IO { y : β // y = f x } :=
  pure ⟨f x, rfl⟩

/-- Universe-polymorphic `IO` strictness barrier for `Type u` passes (e.g. `fiPrepass` over
`Module : Type 1`) so pure optimization cannot float outside `IO.monoNanosNow` brackets. -/
@[noinline] private def ioApplyBarrierCPS {α : Type _} {β : Type _} {γ : Type}
    (f : α → β) (x : α) (k : (y : β) → y = f x → IO γ) : IO γ :=
  k (f x) rfl

/-- Optionally run `FastInterp.slotAlloc` on `P` inside `IO` with wall-clock timing, returning
the precomputed register-allocated `Prog` and equality witness for `Verified6.slotAllocWith`. -/
private def timedSlotAllocProg (doSlotAlloc : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.slotAlloc P }) := do
  if !doSlotAlloc then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Ps, hPs⟩ ← ioApplyBarrierEq FastInterp.slotAlloc P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Ps, hPs⟩)

private def applySlotAllocOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.slotAlloc V0.P }) : Verified6 :=
  match opt with
  | some ⟨Ps, hPs⟩ => V0.slotAllocWith Ps hPs
  | none => V0

private theorem applySlotAllocOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.slotAlloc V0.P }) :
    (applySlotAllocOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Optionally run `FastInterp.fuse` on `P` inside `IO` with wall-clock timing, returning the
precomputed fused `Prog` and propositional witness `P' = FastInterp.fuse P` for `Verified6.fuseWith`
(avoiding double fusion and staying in `Type 0`). -/
private def timedFuseProg (doFuse : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.fuse P }) := do
  if !doFuse then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Pf, hPf⟩ ← ioApplyBarrierEq FastInterp.fuse P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Pf, hPf⟩)

private def applyFuseOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) : Verified6 :=
  match opt with
  | some ⟨Pf, hPf⟩ => V0.fuseWith Pf hPf
  | none => V0

private theorem applyFuseOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) :
    (applyFuseOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Run `slotAlloc` (right BEFORE `fuse`, matching `FastInterpSlotAllocTest`) and `fuse` inside
timed `IO` barriers, passing `(slotNs, saIns, fuseNs, V, hPreEq)` CPS in `Type 0`. -/
private def prepareVerified6 {α : Type} (doSlotAlloc doFuse : Bool) (V0 : Verified6)
    (k : Nat → Nat → Nat → (V : Verified6) → V.Pre = V0.Pre → IO α) : IO α := do
  let (slotNs, saOpt) ← timedSlotAllocProg doSlotAlloc V0.P
  let V1 := applySlotAllocOpt V0 saOpt
  let (fuseNs, fuseOpt) ← timedFuseProg doFuse V1.P
  let V := applyFuseOpt V1 fuseOpt
  have hPre : V.Pre = V0.Pre :=
    (applyFuseOpt_pre V1 fuseOpt).trans (applySlotAllocOpt_pre V0 saOpt)
  k slotNs V1.P.code.size fuseNs V hPre

/-- Measured nanosecond timings for one or more verified `FastInterp` runs. -/
private structure RunStats where
  rc : UInt64
  initMemNs : Nat
  runSafeNs : Nat
  deriving Inhabited

/-- Compile `M` at runtime with wall-clock timing, returning the erased proof `compile M = .ok P`.
-/
private def timedCompile (M : Module) :
    IO (Except String (Nat × { P : Prog // FastInterp.compile M = .ok P })) := do
  let t0 ← IO.monoNanosNow
  let ⟨res, hres⟩ ← ioBarrierEq (FastInterp.compile M)
  let t1 ← IO.monoNanosNow
  match h : res with
  | .error e => pure (.error (reprStr e))
  | .ok P => pure (.ok (t1 - t0, ⟨P, hres.symm.trans h⟩))

/-- Execute `V : Verified6` via fuel-free `VM.runSafe` with exact nanosecond timing split between
`initMemRaw`/`initVMState` and `VM.runSafe`, passing `(rc, finalMem)` zero-copy to `k`. -/
private def runSplitWith {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (RunStats × α) := do
  let t0 ← IO.monoNanosNow
  let ⟨s0, hs0⟩ ← ioBarrierEq
    (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n))
  let t1 ← IO.monoNanosNow
  have hHaltsFast : VM.SafeHalts V.P
      (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n)) := by
    rw [initMemRawFast_eq]
    exact V.hHalts bs1 bs2 n hPre hFit
  let hs : VM.SafeHalts V.P s0 := hs0.symm ▸ hHaltsFast
  let ⟨res, _⟩ ← ioBarrierEq
    (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
  let t2 ← IO.monoNanosNow
  let rc := res.1.headD 0
  let out := k rc res.2
  pure (⟨rc, t1 - t0, t2 - t1⟩, out)

/-- Structural recursion helper running `iters` iterations of `runSplitWith`, accumulating total
`initMemNs` and `runSafeNs` and verifying deterministic `rc` across iterations. -/
private def runItersAux {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    Nat → Option UInt64 → Nat → Nat → Option α → IO (Except String (RunStats × α))
  | 0, some rc, initSum, runSum, some out =>
    pure (.ok (⟨rc, initSum, runSum⟩, out))
  | 0, _, _, _, _ =>
    pure (.error "iters must be >= 1")
  | rem + 1, prevRc, initSum, runSum, _ => do
    let (st, out) ← runSplitWith V bs1 bs2 n hPre hFit k
    match prevRc with
    | some r0 =>
      if st.rc != r0 then
        pure (.error s!"non-deterministic rc: expected {r0}, got {st.rc}")
      else
        runItersAux V bs1 bs2 n hPre hFit k rem (some r0)
          (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)
    | none =>
      runItersAux V bs1 bs2 n hPre hFit k rem (some st.rc)
        (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)

private def runItersWith {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n iters : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (Except String (RunStats × α)) :=
  runItersAux V bs1 bs2 n hPre hFit k (max 1 iters) none 0 0 none

/-- Format nanoseconds as fixed-3-decimal milliseconds (e.g. `12.345`). -/
private def fmtMs (ns : Nat) : String :=
  let whole := ns / 1000000
  let frac := (ns % 1000000) / 1000
  let fracStr :=
    if frac < 10 then s!"00{frac}"
    else if frac < 100 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{fracStr}"

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Extract Kissat's `2 * mv` SAT model bytes zero-copy directly from full linear memory `mem'`
(base `0`, inner 64-byte-aligned workspace at `fiInnerWorkPtrNat len1 len2`). -/
private def extractKissatModelFromMem (len1 len2 : Nat) (mem' : ByteArray) : ByteArray :=
  let workOff := fiInnerWorkPtrNat len1 len2
  if workOff + 2376 > mem'.size then
    ByteArray.empty
  else
    let workPtr := UInt64.ofNat workOff
    let mv := (fiReadU64LEBA mem' (workOff + 2304)).toNat
    let valsPtr := fiReadU64LEBA mem' (workOff + 2368)
    if mv == 0 || valsPtr < workPtr then
      ByteArray.empty
    else
      let valsOff := (valsPtr - workPtr).toNat
      let start := workOff + valsOff
      let stop := start + 2 * mv
      if stop ≤ mem'.size then mem'.extract start stop else ByteArray.empty

/-! ## 3. Built-In Test Vectors & DIMACS Generators -/

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

private def sat3DimacsStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

/-- Build a standard DIMACS Pigeonhole Principle CNF `PHP(pigeons, holes)` (UNSAT when
`pigeons > holes`). -/
private def mkPhpDimacs (pigeons holes : Nat) : String :=
  let nvars := pigeons * holes
  let atLeastOne : List String :=
    (List.range pigeons).map fun i =>
      let lits := (List.range holes).map fun j => s!"{i * holes + j + 1}"
      String.intercalate " " lits ++ " 0"
  let atMostOne : List String :=
    (List.range holes).flatMap fun j =>
      (List.range pigeons).flatMap fun i1 =>
        (List.range pigeons).filterMap fun i2 =>
          if i1 < i2 then
            some s!"-{i1 * holes + j + 1} -{i2 * holes + j + 1} 0"
          else none
  let cls := atLeastOne ++ atMostOne
  s!"p cnf {nvars} {cls.length}\n" ++ String.intercalate "\n" cls ++ "\n"

/-! ## 4. CLI Parsing (Total / Structural Recursion, Zero `partial`) -/

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag} expects a non-negative integer, got '{val}'"

private def parseU64Arg (flag val : String) : Except String UInt64 :=
  match val.toNat? with
  | some n => .ok (UInt64.ofNat n)
  | none => .error s!"{flag} expects an unsigned integer, got '{val}'"

private structure CollatzCfg where
  n : UInt64 := 27
  fuel : UInt64 := 200
  iters : Nat := 1

private def parseCollatzArgs : List String → CollatzCfg → Except String CollatzCfg
  | [], cfg => .ok cfg
  | "--n" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with n := ← parseU64Arg "--n" v }
  | "--fuel" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"collatz: unexpected argument '{a}'"

private structure LratCfg where
  cnfPath : Option String := none
  lratPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseLratArgs : List String → LratCfg → Except String LratCfg
  | [], cfg => .ok cfg
  | "--cnf" :: v :: rest, cfg => parseLratArgs rest { cfg with cnfPath := some v }
  | "--lrat" :: v :: rest, cfg => parseLratArgs rest { cfg with lratPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"lrat: unexpected argument '{a}'"

private structure AriscaCfg where
  aigPath : Option String := none
  artPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseAriscaArgs : List String → AriscaCfg → Except String AriscaCfg
  | [], cfg => .ok cfg
  | "--aig" :: v :: rest, cfg => parseAriscaArgs rest { cfg with aigPath := some v }
  | "--art" :: v :: rest, cfg => parseAriscaArgs rest { cfg with artPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"arisca: unexpected argument '{a}'"

private structure BvCfg where
  progPath : Option String := none
  fuel : UInt64 := 1000000
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseBvArgs : List String → BvCfg → Except String BvCfg
  | [], cfg => .ok cfg
  | "--prog" :: v :: rest, cfg => parseBvArgs rest { cfg with progPath := some v }
  | "--fuel" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"bv: unexpected argument '{a}'"

private structure KissatCfg where
  cnfPaths : List String := []
  workBytes : Nat := 4 * 1024 * 1024
  fuel : UInt64 := 1000000000
  iters : Nat := 1
  checkModel : Bool := true

private def parseKissatArgs : List String → KissatCfg → Except String KissatCfg
  | [], cfg => .ok { cfg with cnfPaths := cfg.cnfPaths.reverse }
  | "--cnf" :: v :: rest, cfg =>
    parseKissatArgs rest { cfg with cnfPaths := v :: cfg.cnfPaths }
  | "--work-mib" :: v :: rest, cfg => do
    let mib ← parseNatArg "--work-mib" v
    parseKissatArgs rest { cfg with workBytes := mib * 1024 * 1024 }
  | "--work-bytes" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with workBytes := ← parseNatArg "--work-bytes" v }
  | "--fuel" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | "--check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := true }
  | "--no-check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := false }
  | a :: rest, cfg =>
    if a.startsWith "-" then .error s!"kissat: unexpected flag '{a}'"
    else parseKissatArgs rest { cfg with cnfPaths := a :: cfg.cnfPaths }

private structure BigNumCfg where
  caseFilter : String := "all"
  itersOverride : Option Nat := none

private def parseBigNumArgs : List String → BigNumCfg → Except String BigNumCfg
  | [], cfg => .ok cfg
  | "--case" :: v :: rest, cfg => parseBigNumArgs rest { cfg with caseFilter := v }
  | "--iters" :: v :: rest, cfg => do
    parseBigNumArgs rest { cfg with itersOverride := some (← parseNatArg "--iters" v) }
  | a :: _, _ => .error s!"bignum: unexpected argument '{a}'"

/-! ## 5. Subcommand Implementations -/

private def runCollatzCmd (doSlotAlloc doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseCollatzArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  match ← timedCompile collatzFiMod with
  | .error e => IO.eprintln s!"ERROR: compile collatzFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs _saIns fuseNs V hPreEq => do
      let compNs := rawCompNs + slotNs + fuseNs
      let bs1 := mkFiInput1 cfg.n cfg.fuel ByteArray.empty
      let bs2 := ByteArray.empty
      if hFit : bs1.size + bs2.size + 0 < USize.size then
        match ← runItersWith V bs1 bs2 0 cfg.iters (hPreEq ▸ trivial) hFit (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=collatz n={cfg.n} fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} " ++
            s!"slot_alloc={doSlotAlloc} fused={doFuse} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: collatz buffer exceeds USize.size"
        return 1

private def runLratCmd (doSlotAlloc doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseLratArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
    | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
    | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
    | _, _ =>
      IO.eprintln "ERROR: lrat requires both --cnf and --lrat (or neither for built-in vector)"
      return 2
  let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
  match ← timedCompile lratBytesModule with
  | .error e => IO.eprintln s!"ERROR: compile lratBytesModule failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := lratBytes_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs _saIns fuseNs V hPreEq => do
      let compNs := rawCompNs + slotNs + fuseNs
      if hFit : cnf.size + prf.size + workBytes < USize.size then
        match ← runItersWith V cnf prf workBytes cfg.iters (hPreEq ▸ trivial) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=lrat cnf_bytes={cnf.size} prf_bytes={prf.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"slot_alloc={doSlotAlloc} fused={doFuse} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: lrat buffer exceeds USize.size"
        return 1

private def runAriscaCmd (doSlotAlloc doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseAriscaArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (aig, art) ← match cfg.aigPath, cfg.artPath with
    | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
    | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
    | _, _ =>
      IO.eprintln "ERROR: arisca requires both --aig and --art (or neither for built-in 2x2 mul)"
      return 2
  let bs1 := ariscaFiInput1 aig
  let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
  match ← timedCompile ariscaFiMod with
  | .error e => IO.eprintln s!"ERROR: compile ariscaFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := ariscaFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs _saIns fuseNs V hPreEq => do
      let compNs := rawCompNs + slotNs + fuseNs
      if hFit : bs1.size + art.size + workBytes < USize.size then
        match ← runItersWith V bs1 art workBytes cfg.iters (hPreEq ▸ trivial) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=arisca aig_bytes={aig.size} art_bytes={art.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"slot_alloc={doSlotAlloc} fused={doFuse} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: arisca buffer exceeds USize.size"
        return 1

private def runBvCmd (doSlotAlloc doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseBvArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (prog, defWork) ← match cfg.progPath with
    | some pp =>
      let bs ← IO.FS.readBinFile pp
      pure (bs, fiBitblastOutlenPolicy.sizeFor bs.size)
    | none => pure (toBA trivUnsatProgBytes, 4096)
  let workBytes := cfg.workBytes.getD defWork
  let bs1 := bvFiInput1 cfg.fuel prog
  let bs2 := ByteArray.empty
  match ← timedCompile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error e => IO.eprintln s!"ERROR: compile bvFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := bvFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs _saIns fuseNs V hPreEq => do
      let compNs := rawCompNs + slotNs + fuseNs
      if hFit : bs1.size + bs2.size + workBytes < USize.size then
        match ← runItersWith V bs1 bs2 workBytes cfg.iters (hPreEq ▸ trivial) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=bv prog_bytes={prog.size} fuel={cfg.fuel} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"slot_alloc={doSlotAlloc} fused={doFuse} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: bv buffer exceeds USize.size"
        return 1

private def withPreparedKissat (doPrepass doSlotAlloc doFuse : Bool) (onErr : String → IO UInt32)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      (∀ a b c, V.Pre a b c) → IO UInt32) : IO UInt32 := do
  if doPrepass then
    let t0 ← IO.monoNanosNow
    ioApplyBarrierCPS
      (fiPrepass LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan) kissatFiMod
      fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile M' with
        | .error e => onErr s!"compile kissatFiOptDualMod failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let V0 := kissatFiOptDual_verified6_of hM' hc
          prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq =>
            k optNs rawCompNs slotNs fuseNs V0.P.code.size saIns V
              (fun _ _ _ => hPreEq ▸ trivial)
  else
    match ← timedCompile kissatFiMod with
    | .error e => onErr s!"compile kissatFiMod failed: {e}"
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := kissatFiDual_full_verified6 hc
      prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq =>
        k 0 rawCompNs slotNs fuseNs V0.P.code.size saIns V (fun _ _ _ => hPreEq ▸ trivial)

private def runKissatOne (V : Verified6) (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse : Bool) (optNs compNs slotNs fuseNs : Nat)
    (cfg : KissatCfg) (path : String) : IO UInt32 := do
  let cnf ← IO.FS.readBinFile path
  let bs1 := kissatFiInput1 cfg.fuel cnf
  let bs2 := ByteArray.empty
  if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
    let res ← runItersWith V bs1 bs2 cfg.workBytes cfg.iters (hPre _ _ _) hFit fun rc mem' =>
      if rc == 10 && cfg.checkModel then
        let model := extractKissatModelFromMem bs1.size bs2.size mem'
        some (kissatFiRecheckModelBA cnf model)
      else
        none
    match res with
    | .error e => IO.eprintln s!"ERROR ({path}): {e}"; return 1
    | .ok (st, modelChk) =>
      let runNs := st.initMemNs + st.runSafeNs
      let modelStr := match modelChk with
        | some true => "ok"
        | some false => "FAIL"
        | none => "na"
      IO.println (s!"bench=kissat file={path} cnf_bytes={cnf.size} work_bytes={cfg.workBytes} " ++
        s!"fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} model={modelStr} " ++
        s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} ins={V.P.code.size} " ++
        s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
        s!"fuse_ms={fmtMs fuseNs} initMem_ms={fmtMs st.initMemNs} " ++
        s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
      if modelChk == some false then
        IO.eprintln s!"ERROR ({path}): SAT model re-check failed!"
        return 1
      return 0
  else
    IO.eprintln s!"ERROR ({path}): kissat buffer exceeds USize.size"
    return 1

private def runKissatFiles (V : Verified6) (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse : Bool) (optNs compNs slotNs fuseNs : Nat) (cfg : KissatCfg) :
    List String → IO UInt32
  | [] => pure 0
  | p :: rest => do
    let rc ← runKissatOne V hPre doPrepass doSlotAlloc doFuse optNs compNs slotNs fuseNs cfg p
    if rc != 0 then pure rc
    else runKissatFiles V hPre doPrepass doSlotAlloc doFuse optNs compNs slotNs fuseNs cfg rest

private def runKissatCmd (doPrepass doSlotAlloc doFuse : Bool) (args : List String) :
    IO UInt32 := do
  let cfg ← match parseKissatArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  if cfg.cnfPaths.isEmpty then
    IO.eprintln "ERROR: kissat requires at least one DIMACS .cnf file"
    return 2
  withPreparedKissat doPrepass doSlotAlloc doFuse
    (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs _rawIns _saIns V hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs
      runKissatFiles V hPre doPrepass doSlotAlloc doFuse optNs compNs slotNs fuseNs cfg cfg.cnfPaths

/-! ## 5b. `LcnfC0BigNum` Benchmark & Oracle Helpers (`bignum`) -/

private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * xs.length)
  for v in xs do
    for j in [:8] do
      out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private def natToU64Limbs : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, v => UInt64.ofNat v :: natToU64Limbs k (v >>> 64)

private def xorLimbsChecksum (xs : List UInt64) : UInt64 :=
  xs.foldl (fun acc x => acc ^^^ x) 0

private def fmtHexU64 (x : UInt64) : String :=
  let ds := Nat.toDigits 16 x.toNat
  "0x" ++ String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

private def readOutLimbs (len1 len2 count : Nat) (mem' : ByteArray) : Option (List UInt64) :=
  let wOff := fiAlign64Nat (len1 + len2)
  if wOff + 8 * count > mem'.size then none
  else some ((List.range count).map fun i => fiReadU64LEBA mem' (wOff + 8 * i))

private def runBigNumCase (V : Verified6) (hPre : ∀ a b c, V.Pre a b c)
    (doSlotAlloc doFuse : Bool) (rawIns saIns compNs slotNs fuseNs : Nat)
    (name : String) (op : UInt64) (aLimbs bLimbs : List UInt64) (iters : Nat) : IO UInt32 := do
  let aVal := limbsToNat aLimbs
  let bVal := limbsToNat bLimbs
  let na := aLimbs.length
  let nb := bLimbs.length
  let (expRc, expLimbs) :=
    if op == 0 then
      let prod := aVal * bVal
      let tn := limbLenNat prod
      (UInt64.ofNat tn, natToU64Limbs tn prod)
    else if op == 1 then
      let sum := aVal + bVal
      let tn := limbLenNat sum
      (UInt64.ofNat tn, natToU64Limbs tn sum)
    else
      (1, natToU64Limbs na (aVal / bVal) ++ natToU64Limbs nb (aVal % bVal))
  let bs1 := mkFiInput1 op 0 (encodeU64LimbsBA aLimbs)
  let bs2 := encodeU64LimbsBA bLimbs
  let workBytes := 64 + 8 * (na + nb + 2)
  if hFit : bs1.size + bs2.size + workBytes < USize.size then
    let res ← runItersWith V bs1 bs2 workBytes iters (hPre _ _ _) hFit fun rc mem' =>
      let got? := readOutLimbs bs1.size bs2.size expLimbs.length mem'
      (rc == expRc && got? == some expLimbs, got?)
    match res with
    | .error e => IO.eprintln s!"ERROR ({name}): {e}"; return 1
    | .ok (st, (verified, got?)) =>
      let chk := xorLimbsChecksum expLimbs
      let gotChk := (got?.getD []).foldl (fun acc x => acc ^^^ x) 0
      let runNs := st.initMemNs + st.runSafeNs
      let statusStr := if verified then "ok" else "FAIL"
      IO.println (s!"bench=bignum case={name} na={na} nb={nb} iters={iters} " ++
        s!"rc={st.rc} exp_rc={expRc} chk={fmtHexU64 chk} got_chk={fmtHexU64 gotChk} " ++
        s!"status={statusStr} slot_alloc={doSlotAlloc} fused={doFuse} " ++
        s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
        s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
        s!"run_ms={fmtMs runNs}")
      if !verified then
        IO.eprintln (s!"ERROR ({name}): mismatch " ++
          s!"(got rc={st.rc}, chk={fmtHexU64 gotChk})")
        return 1
      return 0
  else
    IO.eprintln s!"ERROR ({name}): bignum buffer exceeds USize.size"
    return 1

private def runBigNumCmd (doSlotAlloc doFuse : Bool) (args : List String) : IO UInt32 := do
  let cfg ← match parseBigNumArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  match ← timedCompile bignumFiMod with
  | .error e => IO.eprintln s!"ERROR: compile bignumFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := bignumFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
      let compNs := rawCompNs + slotNs + fuseNs
      let hPre : ∀ a b c, V.Pre a b c := fun _ _ _ => hPreEq ▸ trivial
      let allCases : List (String × UInt64 × List UInt64 × List UInt64 × Nat) :=
        [ ("bn_mul_16", 0,
            mkDetLimbs 16 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 16 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 1000)
        , ("bn_mul_64", 0,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 100)
        , ("bn_add_64", 1,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 2000)
        , ("bn_divmod_64_32", 2,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 32 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 100) ]
      let selected :=
        if cfg.caseFilter == "all" then allCases
        else allCases.filter (fun (nm, _, _, _, _) => nm == cfg.caseFilter)
      if selected.isEmpty then
        IO.eprintln (s!"ERROR: unknown --case '{cfg.caseFilter}' " ++
          "(expected all|bn_mul_16|bn_mul_64|bn_add_64|bn_divmod_64_32)")
        return 2
      for (nm, op, aLimbs, bLimbs, iters) in selected do
        let rc ← runBigNumCase V hPre doSlotAlloc doFuse V0.P.code.size saIns compNs slotNs
          fuseNs nm op aLimbs bLimbs iters
        if rc != 0 then return rc
      return 0

/-! ## 6. End-to-End Verified `self-test` Subcommand -/

private def checkEq (label : String) (got exp : UInt64) : IO Bool := do
  if got == exp then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]: expected rc={exp}, got rc={got}"
    pure false

private def runSelfTest (doPrepass doSlotAlloc doFuse : Bool) : IO UInt32 := do
  let mut ok := true
  -- 1. Collatz (`Verified6.ofSpec` + optional `slotAlloc` + `fuse` + `runFastInterpRc`).
  let rc1 ← match ← timedCompile collatzFiMod with
  | .error e => IO.eprintln s!"FAIL [collatz compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
      let mut ok1 := ok
      let compNs := rawCompNs + slotNs + fuseNs
      let cases : List (String × UInt64 × UInt64 × UInt64) :=
        [ ("collatz(6,8)", 6, 8, 1)
        , ("collatz(27,200)", 27, 200, 1)
        , ("collatz(27,50)", 27, 50, 0)
        , ("collatz(837799,1000)", 837799, 1000, 1) ]
      for (lbl, n, fuel, exp) in cases do
        let bs1 := mkFiInput1 n fuel ByteArray.empty
        if hFit : bs1.size + ByteArray.empty.size + 0 < USize.size then
          let rcDirect := runFastInterpRc V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
          let (st, _) ← runSplitWith V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
            (fun _ _ => ())
          ok1 := ok1 && (← checkEq s!"{lbl} direct" rcDirect exp)
          ok1 := ok1 && (← checkEq s!"{lbl} split" st.rc exp)
          IO.println (s!"self-test {lbl}: rc={st.rc} (expected {exp}) " ++
            s!"slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
        else
          IO.eprintln s!"FAIL [{lbl}]: fit"; ok1 := false
      pure ok1
  ok := ok && rc1

  -- 2. LRAT (`lratBytes_verified6` + optional `slotAlloc` + `fuse` + `runFastInterpRc/With`).
  let rc2 ← match ← timedCompile lratBytesModule with
  | .error e => IO.eprintln s!"FAIL [lrat compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := lratBytes_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
      let mut ok2 := ok
      let compNs := rawCompNs + slotNs + fuseNs
      let cnf := toBA nvDimacsBytes
      let prfOk := toBA nvLratAcceptBytes
      let prfBad := toBA nvLratRejectBytes
      if hOk : cnf.size + prfOk.size + 512 < USize.size then
        let withOk := runFastInterpWith V cnf prfOk 512 (hPreEq ▸ trivial) hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        let (stOk, _) ← runSplitWith V cnf prfOk 512 (hPreEq ▸ trivial) hOk (fun _ _ => ())
        if !withOk then IO.eprintln "FAIL [lrat accept runFastInterpWith]"; ok2 := false
        ok2 := ok2 && (← checkEq "lrat(accept)" stOk.rc 1)
        IO.println (s!"self-test lrat(accept): rc={stOk.rc} (expected 1) " ++
          s!"slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"initMem_ms={fmtMs stOk.initMemNs} runSafe_ms={fmtMs stOk.runSafeNs}")
      else
        IO.eprintln "FAIL [lrat accept]: fit"; ok2 := false
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let rcBad := runFastInterpRc V cnf prfBad 512 (hPreEq ▸ trivial) hBad
        ok2 := ok2 && (← checkEq "lrat(reject)" rcBad 0)
        IO.println s!"self-test lrat(reject): rc={rcBad} (expected 0)"
      else
        IO.eprintln "FAIL [lrat reject]: fit"; ok2 := false
      pure ok2
  ok := ok && rc2

  -- 3. Arisca (`ariscaFi_verified6` + optional `slotAlloc` + `fuse` on `2×2` multiplier -> `20`).
  let rc3 ← match ← timedCompile ariscaFiMod with
  | .error e => IO.eprintln s!"FAIL [arisca compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := ariscaFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
      let mut ok3 := ok
      let compNs := rawCompNs + slotNs + fuseNs
      let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
      let bs2 := toBA mul2ArtBytes
      if hFit : bs1.size + bs2.size + 16384 < USize.size then
        let rcDirect := runFastInterpRc V bs1 bs2 16384 (hPreEq ▸ trivial) hFit
        let (st, _) ← runSplitWith V bs1 bs2 16384 (hPreEq ▸ trivial) hFit (fun _ _ => ())
        ok3 := ok3 && (← checkEq "arisca(mul2) direct" rcDirect 20)
        ok3 := ok3 && (← checkEq "arisca(mul2) split" st.rc 20)
        IO.println (s!"self-test arisca(mul2): rc={st.rc} (expected 20) " ++
          s!"slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [arisca mul2]: fit"; ok3 := false
      pure ok3
  ok := ok && rc3

  -- 4. Bitblast (`486`-fn `bvFi_verified6` + `slotAlloc` + `fuse` on `BCONST false` -> `20`).
  let rc4 ← match ← timedCompile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error e => IO.eprintln s!"FAIL [bv compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := bvFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
      let mut ok4 := ok
      let compNs := rawCompNs + slotNs + fuseNs
      let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
      if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
        let rcDirect := runFastInterpRc V bs1 ByteArray.empty 4096 (hPreEq ▸ trivial) hFit
        let (st, _) ← runSplitWith V bs1 ByteArray.empty 4096 (hPreEq ▸ trivial) hFit
          (fun _ _ => ())
        ok4 := ok4 && (← checkEq "bv(BCONST false) direct" rcDirect 20)
        ok4 := ok4 && (← checkEq "bv(BCONST false) split" st.rc 20)
        IO.println (s!"self-test bv(BCONST false): rc={st.rc} (expected 20) " ++
          s!"slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [bv BCONST false]: fit"; ok4 := false
      pure ok4
  ok := ok && rc4

  -- 5. Kissat (`422`-fn `kissatFiMod` + optional `fiPrepass` + `slotAlloc` + `fuse` on SAT + PHP).
  let kissatRc ← withPreparedKissat doPrepass doSlotAlloc doFuse
    (fun e => do IO.eprintln s!"FAIL [kissat compile]: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs rawIns saIns V hPre => do
      let mut ok := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs
      let workLen := 1 * 1024 * 1024
      let fuel : UInt64 := 100000000
      let satCnf := sat3DimacsStr.toUTF8
      let satBs1 := kissatFiInput1 fuel satCnf
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        let (st, modelOk) ← runSplitWith V satBs1 ByteArray.empty workLen (hPre _ _ _) hSat
          fun rc mem' =>
            rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
        ok := ok && (← checkEq "kissat(sat3)" st.rc 10)
        if !modelOk then
          IO.eprintln "FAIL [kissat(sat3)]: model re-check returned false"; ok := false
        IO.println (s!"self-test kissat(sat3): rc={st.rc} model_ok={modelOk} (expected 10) " ++
          s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [kissat(sat3)]: fit"; ok := false
      for (lbl, cnfStr) in [("php(3,2)", mkPhpDimacs 3 2), ("php(4,3)", mkPhpDimacs 4 3)] do
        let cnf := cnfStr.toUTF8
        let bs1 := kissatFiInput1 fuel cnf
        if hFit : bs1.size + ByteArray.empty.size + workLen < USize.size then
          let (st, _) ← runSplitWith V bs1 ByteArray.empty workLen (hPre _ _ _) hFit
            (fun _ _ => ())
          ok := ok && (← checkEq s!"kissat({lbl})" st.rc 20)
          IO.println (s!"self-test kissat({lbl}): rc={st.rc} (expected 20) " ++
            s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
        else
          IO.eprintln s!"FAIL [kissat({lbl})]: fit"; ok := false
      if ok then return 0 else return 1

  -- 6. BigNum (`81`-fn `bignumFiMod` + optional `slotAlloc` + `fuse` on mul/add/divmod).
  let bnRc ← match ← timedCompile bignumFiMod with
    | .error e => IO.eprintln s!"FAIL [bignum compile]: {e}"; pure (1 : UInt32)
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := bignumFi_verified6 hc
      prepareVerified6 doSlotAlloc doFuse V0 fun slotNs saIns fuseNs V hPreEq => do
        let compNs := rawCompNs + slotNs + fuseNs
        let hPre : ∀ a b c, V.Pre a b c := fun _ _ _ => hPreEq ▸ trivial
        let a4 := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
        let b4 := mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9
        let b2 := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
        let r1 ← runBigNumCase V hPre doSlotAlloc doFuse V0.P.code.size saIns compNs slotNs fuseNs
          "self_mul4" 0 a4 b4 1
        let r2 ← runBigNumCase V hPre doSlotAlloc doFuse V0.P.code.size saIns compNs slotNs fuseNs
          "self_add4" 1 a4 b4 1
        let r3 ← runBigNumCase V hPre doSlotAlloc doFuse V0.P.code.size saIns compNs slotNs fuseNs
          "self_divmod4_2" 2 a4 b2 1
        if r1 == 0 && r2 == 0 && r3 == 0 then pure (0 : UInt32) else pure (1 : UInt32)

  if ok && kissatRc == 0 && bnRc == 0 then
    IO.println (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse}): ALL PASSED")
    return 0
  else
    IO.eprintln (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse}): FAILED")
    return 1

private def usageText : String :=
  "usage: fastinterp_bench [--no-prepass | --prepass] [--no-slot-alloc | --slot-alloc] " ++
  "[--no-fuse | --fuse] <subcommand>\n" ++
  "  self-test [--no-prepass] [--no-slot-alloc] [--no-fuse]\n" ++
  "  collatz   [--no-slot-alloc] [--no-fuse] [--n <N>] [--fuel <F>] [--iters <K>]\n" ++
  "  lrat      [--no-slot-alloc] [--no-fuse] [--cnf <f> --lrat <f>] " ++
  "[--work-bytes <B>] [--iters <K>]\n" ++
  "  arisca    [--no-slot-alloc] [--no-fuse] [--aig <f> --art <f>] " ++
  "[--work-bytes <B>] [--iters <K>]\n" ++
  "  bv        [--no-slot-alloc] [--no-fuse] [--prog <f>] [--fuel <F>] " ++
  "[--work-bytes <B>] [--iters <K>]\n" ++
  "  bignum    [--no-slot-alloc] [--no-fuse] [--case <name>] [--iters <K>]\n" ++
  "  kissat    [--no-prepass] [--no-slot-alloc] [--no-fuse] " ++
  "[--work-mib <M> | --work-bytes <B>]\n" ++
  "            [--fuel <F>] [--iters <K>] [--check-model | --no-check-model] <cnf-file>..."

private def extractModeFlags :
    List String → Bool → Bool → Bool → List String → Bool × Bool × Bool × List String
  | [], doPrepass, doSlotAlloc, doFuse, acc => (doPrepass, doSlotAlloc, doFuse, acc.reverse)
  | "--no-prepass" :: rest, _, doSA, doFuse, acc =>
    extractModeFlags rest false doSA doFuse acc
  | "--prepass" :: rest, _, doSA, doFuse, acc =>
    extractModeFlags rest true doSA doFuse acc
  | "--no-slot-alloc" :: rest, doPre, _, doFuse, acc =>
    extractModeFlags rest doPre false doFuse acc
  | "--slot-alloc" :: rest, doPre, _, doFuse, acc =>
    extractModeFlags rest doPre true doFuse acc
  | "--no-fuse" :: rest, doPre, doSA, _, acc =>
    extractModeFlags rest doPre doSA false acc
  | "--fuse" :: rest, doPre, doSA, _, acc =>
    extractModeFlags rest doPre doSA true acc
  | a :: rest, doPre, doSA, doFuse, acc =>
    extractModeFlags rest doPre doSA doFuse (a :: acc)

private def runMain (args : List String) : IO UInt32 := do
  let (doPrepass, doSlotAlloc, doFuse, restArgs) := extractModeFlags args true true true []
  match restArgs with
  | [] | ["-h"] | ["--help"] =>
    IO.println usageText
    return 0
  | "self-test" :: [] => runSelfTest doPrepass doSlotAlloc doFuse
  | "self-test" :: bad :: _ =>
    IO.eprintln s!"ERROR: self-test: unexpected argument '{bad}'"
    return 2
  | "collatz" :: rest => runCollatzCmd doSlotAlloc doFuse rest
  | "lrat" :: rest => runLratCmd doSlotAlloc doFuse rest
  | "arisca" :: rest => runAriscaCmd doSlotAlloc doFuse rest
  | "bv" :: rest => runBvCmd doSlotAlloc doFuse rest
  | "bignum" :: rest => runBigNumCmd doSlotAlloc doFuse rest
  | "kissat" :: rest => runKissatCmd doPrepass doSlotAlloc doFuse rest
  | cmd :: _ =>
    IO.eprintln s!"ERROR: unknown subcommand '{cmd}'"
    IO.eprintln usageText
    return 2

end LeanQbe.T.FastInterp.BenchMain

/-- Standalone executable entrypoint for `fastinterp_bench`. -/
public def main (args : List String) : IO UInt32 :=
  LeanQbe.T.FastInterp.BenchMain.runMain args
