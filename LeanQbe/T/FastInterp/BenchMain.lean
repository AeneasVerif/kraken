/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.UnionFindLemmas
import LeanQbe.T.Examples.Cec.Proofs.FullNv
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Notation

/-!
# Verified Fuel-Free FastInterp Real-Solver Benchmark Executable (`FastInterp.BenchMain`)

Standalone compiled native Lean binary (`fastinterp_bench`) exercising our `100%` verified
(`<= std3`, `0` `sorry`/`unsafe`/`partial`), fuel-free, base-0 `FastInterp` runtime
(`Verified6.ofSpec` + `fiPrepass` for `lrat`, `arisca`, `bv`, `bignum`, and `kissat` by
default via `--inl-tuned`, `--inl-{def40,b5,none}` or `--no-prepass` to configure +
`Verified6.slotAlloc` by default, `--no-slot-alloc` to disable + `Verified6.fuse` by default,
`--no-fuse` to disable + `runFastInterpWith` / `runFastInterpRc` / `VM.runSafe`) on real solver
workloads with nanosecond wall-clock timing split into `compile_ms` (with `opt_ms`, `slot_ms`,
and `fuse_ms` breakouts), `initMem_ms`, and `runSafe_ms`:

- `collatz`: `collatzMod` wrapped via `FiHdr` (`[u64 n][u64 fuel]`), plus `--sweep` long-loop mode
  inlining `collatz_check` across `1..n` to measure pure-register loop throughput.
- `uf`: `ufModule` (`find`, `union`, `unionInline`) driven by a verified `splitmix64` harness
  matching `bench/uf_bench.c` (`N = 65536, rounds = 40`, exact `64`-bit checksum).
- `lrat`: `lratBytesModule` on built-in accept/reject vectors or `--cnf` + `--lrat` files.
- `arisca`: `ariscaFiMod` on built-in `2×2` unsigned multiplier or `--aig` + `--art` files.
- `bv`: `519`-fn `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` on `BCONST false` or `--prog` file.
- `cec`: `557`-fn `cecFiModOf cecPlanLinkedMod` on built-in `nvProbBs` or `--prob` + `--hints`.
- `kissat`: `455`-fn `kissatFiMod` on one or more DIMACS `.cnf` files (`--work-mib`, `--fuel`,
  `--iters`, optional linear-time SAT model re-check via `kissatFiRecheckModelBA`).
- `bignum`: `81`-fn `bignumFiMod` (`rtC0CoreMod` + `bignum_fi`) exercising `bn_mul` (`n=16, 64`),
  `bn_add` (`n=64`), and `bn_divmod` (`64/32`) against pure Lean `Nat` oracles & checksums.
- `profile`: static + dynamic total `VM.stepSafe` instruction/call/jump profiler.
- `self-test`: end-to-end verified check across all solver suites + uf/cec/bignum asserting `rc`.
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
open LeanQbe.T.Examples.UnionFind
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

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

/-! ## 1b. Verified Long-Loop Collatz Sweep Wrapper (`collatzSweepFiMod`) -/

private def collatzSweepFiFn : Fn :=
  tqbe $collatz_sweep_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %lim =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      loop @sw(%k:l = %lim) {
        %done =b ceql %k, 0
        jnz %done, { ret 1 }, {
          %r =l call $collatz_check(%k, %fuel)
          %bad =b ceql %r, 0
          jnz %bad, { ret 0 }, {
            %k1 =l sub %k, 1
            continue @sw(%k1)
          }
        }
      }
    }
  }

private def collatzSweepFiMod : Module :=
  linkEntry collatzMod collatzSweepFiFn collatzFiExtern

private def collatzSweepFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, _po, _n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ R) m ∧
      ∀ rc : BitVec 64, Q (rc, ()) m

private def collatzSweepFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzSweepFiFn collatzFiExtern collatzSweepFiSpec

private theorem collatzSweepFi_wf : collatzSweepFiFn.Wf := by
  t_wf_reify

private theorem collatzSweepFi_callsOk : collatzSweepFiFn.callsOk [collatzFiExtern.sig] [] := by
  simp [Fn.callsOk, collatzSweepFiFn, Expr.callsOk, Blocks.callsOk, collatzFiExtern, Extern.sig]

private theorem collatzSweepFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzSweepFiSpec xs m Q X → Func.wp Γ collatzSweepFiFn.body xs m Q X := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp collatzSweepFiFn
  wp_unfold
  refine ⟨fun _ => hQ 0#64, fun hge => ?_⟩
  have h16 : 16 ≤ bs1.length := by simpa [BitVec.ult, hlen1] using hge
  refine ⟨readU64LE bs1 0, loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm, ?_⟩
  refine ⟨readU64LE bs1 8, loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm, ?_⟩
  refine wp_loop_group (fun j (xs : Tup Val [i64]) m' => m' = m ∧ xs.1.toNat = j) ?_ (fun J hJ => by
    wp_unfold; exact hJ (readU64LE bs1 0).toNat (readU64LE bs1 0, ()) m ⟨rfl, rfl⟩)
  intro J j ⟨k, ⟨⟩⟩ m' hlt ⟨hm', hkj⟩
  cases hm'; dsimp only [Blocks.get_here] at *; wp_unfold
  refine ⟨fun _ => hQ 1#64, fun hk0 => ?_⟩
  have hkpos : 0 < k.toNat := Nat.pos_of_ne_zero (fun h => hk0 (BitVec.eq_of_toNat_eq h))
  refine ⟨fun _ m1 => m1 = m, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hExt (k, readU64LE bs1 8, ()) m _ X (fun _ _ => rfl)
  · rintro ⟨rc, ⟨⟩⟩ m1 rfl
    wp_unfold
    refine ⟨fun _ => hQ 0#64, fun _ => ?_⟩
    have hsub : (k - 1).toNat < j := by
      rw [← hkj, BitVec.toNat_sub_of_le (by exact hkpos)]; simp; omega
    exact hlt (k - 1).toNat (k - 1, ()) m1 hsub ⟨rfl, rfl⟩

private theorem collatzSweepFiMod_ok : ModuleOk collatzSweepFiEnv collatzSweepFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzSweepFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzSweepFi_wf collatzSweepFi_callsOk ?_
  refine collatzSweepFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzSweepFiFn collatzFiExtern collatzSweepFiSpec _ xs m Q X hsp

private theorem collatzSweepFi_spec6At :
    Spec6At collatzSweepFiEnv collatzSweepFiMod collatzSweepFiFn (fun _ _ _ => True)
      (fun _ _ _ _ _ => True) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzSweepFiFn ∈ collatzSweepFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzSweepFiFn collatzFiExtern
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  exact collatzSweepFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry ⟨bs1, bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n, rfl, rfl, by omega,
        sep_cast hm (by ac_rfl), fun _ => trivial⟩⟩

private def collatzSweepPlan : InlPlan :=
  [("collatz_sweep_fi", ["collatz_check"])]

private def collatzSweepFi_verified6 {P : Prog}
    (hc : FastInterp.compile collatzSweepFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec collatzSweepFiMod_ok rfl
    (entry_mem_linkEntry collatzMod collatzSweepFiFn collatzFiExtern) collatzSweepFi_spec6At hc

private def collatzSweepOpt_verified6 {M' : Module}
    (hEq : M' = fiPrepass collatzSweepPlan collatzSweepFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq collatzSweepPlan (M' := M') hEq
    collatzSweepFiMod_ok rfl
    (entry_mem_linkEntry collatzMod collatzSweepFiFn collatzFiExtern) collatzSweepFi_spec6At hc

/-! ## 1c. Verified Union-Find Wrapper (`ufFiMod`, `find` / `union` / `unionInline`) -/

private def ufSplitMixIdxK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (seed mask : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %ns =l add %seed, 0x9e3779b97f4a7c15
    %t1 =l shr %ns, 30
    %t2 =l xor %ns, %t1
    %t3 =l mul %t2, 0xbf58476d1ce4e5b9
    %t4 =l shr %t3, 27
    %t5 =l xor %t3, %t4
    %t6 =l mul %t5, 0x94d049bb133111eb
    %t7 =l shr %t6, 31
    %z =l xor %t6, %t7
    %idx =l and %z, %mask
    ⟨k ns idx⟩
  }

private def ufFiFn : Fn :=
  tqbe $uf_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 24
    jnz %short, { ret 0 }, {
      %cnt =l load %p1
      %p1_8 =l add %p1, 8
      %rounds =l load %p1_8
      %p1_16 =l add %p1, 16
      %use_inl =l load %p1_16
      %zcnt =b ceql %cnt, 0
      jnz %zcnt, { ret 0 }, {
        %mask =l sub %cnt, 1
        %p2chk =l and %cnt, %mask
        %notp2 =b cnel %p2chk, 0
        jnz %notp2, { ret 0 }, {
          %cap =l shr %n, 3
          %badCap =b cultl %cap, %cnt
          jnz %badCap, { ret 0 }, {
            %pairs =l shr %cnt, 1
            %queries =l shl %cnt, 1
            loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
              %rdone =b ceql %remR, 0
              jnz %rdone, { ret %chk }, {
                loop @ilp(%i:l = 0) {
                  %ilt =b cultl %i, %cnt
                  jnz %ilt, {
                    %ioff =l shl %i, 3
                    %ia =l add %po, %ioff
                    store %i, %ia
                    %i1 =l add %i, 1
                    continue @ilp(%i1)
                  }, {
                    loop @ulp(%remU:l = %pairs, %sU:l = %seed) {
                      %udone =b ceql %remU, 0
                      jnz %udone, {
                        loop @flp(%remF:l = %queries, %sF:l = %sU, %cF:l = %chk) {
                          %fdone =b ceql %remF, 0
                          jnz %fdone, {
                            %remR1 =l sub %remR, 1
                            continue @rlp(%remR1, %sF, %cF)
                          }, {
                            %nsF:l, %x:l <- ufSplitMixIdxK(%sF, %mask)
                            %root =l call $find(%po, %x)
                            %cm =l mul %cF, 1315423911
                            %cF1 =l xor %cm, %root
                            %remF1 =l sub %remF, 1
                            continue @flp(%remF1, %nsF, %cF1)
                          }
                        }
                      }, {
                        %s1:l, %a:l <- ufSplitMixIdxK(%sU, %mask)
                        %s2:l, %b:l <- ufSplitMixIdxK(%s1, %mask)
                        %remU1 =l sub %remU, 1
                        %isinl =b cnel %use_inl, 0
                        jnz %isinl, {
                          call $unionInline(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }, {
                          call $union(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

private def ufFiMod : Module :=
  { fns := ufFns ++ [ufFiFn], externs := [], exits := [] }

private def ufFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ rc m', Q (rc, ()) m'

private def ufFiEnv : Env
  | "find", [.bits 64, .bits 64], [.bits 64] => findSpec
  | "union", [.bits 64, .bits 64, .bits 64], [] => unionSpec
  | "unionInline", [.bits 64, .bits 64, .bits 64], [] => unionSpec
  | "uf_fi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => ufFiSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem ufFiFn_wf : ufFiFn.Wf := by
  t_wf_reify

private theorem ufFiMod_acyclic : ufFiMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem bv64_and_sub1_lt {z cnt : BitVec 64} (hpos : 0 < cnt.toNat) :
    (z &&& (cnt - 1)).toNat < cnt.toNat := by
  have hm : (cnt - 1).toNat = cnt.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by exact hpos)]; simp
  have ha : (z &&& (cnt - 1)).toNat ≤ (cnt - 1).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

private theorem list_eq_init_of_prefix {n : Nat} {xs : List (BitVec 64)}
    (hlen : xs.length = n)
    (hp : ∀ j, j < n → xs[j]? = some (BitVec.ofNat 64 j)) :
    xs = Examples.UnionFind.init n := by
  apply List.ext_getElem
  · simp [Examples.UnionFind.init, hlen]
  · intro j hj1 hj2
    have hj : j < n := hlen ▸ hj1
    have h := hp j hj
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at h
    simp [Examples.UnionFind.init, h]

private theorem ufFi_wp (Γ : Env)
    (hFind : ∀ xs m Q X, findSpec xs m Q X → Γ "find" [i64, i64] [i64] xs m Q X)
    (hUnion : ∀ xs m Q X, unionSpec xs m Q X → Γ "union" [i64, i64, i64] [] xs m Q X)
    (hUnionInl : ∀ xs m Q X, unionSpec xs m Q X →
      Γ "unionInline" [i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, ufFiSpec xs m Q X → Func.wp Γ ufFiFn.body xs m Q X := by
  rintro ⟨_, _, _, _, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp ufFiFn ufSplitMixIdxK
  wp_unfold
  refine ⟨fun _ => hQ 0#64 m, fun hge => ?_⟩
  have h24 : 24 ≤ bs1.length := by simpa [BitVec.ult, hlen1] using hge
  have hm0 : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  refine ⟨readU64LE bs1 0, loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm0, ?_⟩
  refine ⟨readU64LE bs1 8, loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm0, ?_⟩
  refine ⟨readU64LE bs1 16, loadVal_bytes_u64_readU64LE (off := 16) (by omega) (by omega) hm0, ?_⟩
  let cnt := readU64LE bs1 0
  let rounds := readU64LE bs1 8
  refine ⟨fun _ => hQ 0#64 m, fun hcnt0 => ?_⟩
  have hcnt_pos : 0 < cnt.toNat := Nat.pos_of_ne_zero (fun h => hcnt0 (BitVec.eq_of_toNat_eq h))
  refine ⟨fun _ => hQ 0#64 m, fun _ => ?_⟩
  refine ⟨fun _ => hQ 0#64 m, fun hcapOk => ?_⟩
  have hcap_ge : cnt.toNat ≤ (n >>> ((3 : BitVec 64).toNat % 64)).toNat := by
    simpa [BitVec.ult] using hcapOk
  have hn_shr : (n >>> ((3 : BitVec 64).toNat % 64)).toNat = n.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hcnt_le : 8 * cnt.toNat ≤ n.toNat := by omega
  have hreg : region po n.toNat =
      (region po (8 * cnt.toNat) ⋆
        region (po + BitVec.ofNat 64 (8 * cnt.toNat)) (n.toNat - 8 * cnt.toNat)) := by
    conv => lhs; rw [show n.toNat = 8 * cnt.toNat + (n.toNat - 8 * cnt.toNat) by omega,
      region_split (n1 := 8 * cnt.toNat) (by omega)]
  let Rf : Mem 64 → Prop :=
    bytes 0#64 bs1 ⋆ region (po + BitVec.ofNat 64 (8 * cnt.toNat)) (n.toNat - 8 * cnt.toNat) ⋆ R
  have hm_reg : (region po (8 * cnt.toNat) ⋆ Rf) m := by
    rw [hreg] at hm; exact sep_cast hm (by dsimp only [Rf]; ac_rfl)
  obtain ⟨bsOut, hOutLen, hm_sep⟩ := region_sep_elim hm_reg
  obtain ⟨xs0, hxs0_len, hxs0_arr⟩ :=
    region_to_array64 cnt.toNat (by omega) ⟨bsOut, hOutLen, rfl⟩
  have hm_arr0 : (array64 po xs0 ⋆ Rf) m :=
    sep_mono (fun _ hf => by subst hf; exact hxs0_arr) hm_sep
  refine wp_loop_group
    (fun kR (xs : Tup Val [i64, i64, i64]) mR =>
      xs.1.toNat = kR ∧ ∃ arr, arr.length = cnt.toNat ∧ (array64 po arr ⋆ Rf) mR)
    ?_ (fun JR hJR => by
      wp_unfold
      exact hJR rounds.toNat (rounds, 0x123456789abcdef0#64, 0#64, ()) m
        ⟨rfl, xs0, hxs0_len, hm_arr0⟩)
  intro JR kR ⟨remR, seed, chk, ⟨⟩⟩ mR hltR ⟨hkR, xsR, hxsR_len, hmR⟩
  dsimp only [Blocks.get_here] at *; wp_unfold
  refine ⟨fun _ => hQ chk mR, fun hremR0 => ?_⟩
  have hremR_pos : 0 < remR.toNat :=
    Nat.pos_of_ne_zero (fun h => hremR0 (BitVec.eq_of_toNat_eq h))
  refine wp_loop_group
    (fun kI (xs : Tup Val [i64]) mI =>
      cnt.toNat - xs.1.toNat = kI ∧ xs.1.toNat ≤ cnt.toNat ∧
        ∃ arr, arr.length = cnt.toNat ∧
          (∀ j, j < xs.1.toNat → arr[j]? = some (BitVec.ofNat 64 j)) ∧
          (array64 po arr ⋆ Rf) mI)
    ?_ (fun JI hJI => by
      dsimp only [wp, Arg.val, vals]
      exact hJI cnt.toNat (0#64, ()) mR
        ⟨by simp, Nat.zero_le _, xsR, hxsR_len, fun _ hj => by simp at hj, hmR⟩)
  intro JI kI ⟨i, ⟨⟩⟩ mI hltI ⟨hkI, hi_le, xsI, hxsI_len, hxsI_pref, hmI⟩
  dsimp only [Blocks.get_here] at *; wp_unfold
  refine ⟨fun hilt => ?_, fun hige => ?_⟩
  · have hi_lt : i.toNat < cnt.toNat := by simpa [BitVec.ult] using hilt
    have hi_len : i.toNat < xsI.length := hxsI_len ▸ hi_lt
    refine store_array64_step po i.toNat i hi_len hmI (hk := fun _ hmI' => ?_)
    have hi1_nat : (i + 1).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := cnt.isLt; omega)]
    have hi_dec : cnt.toNat - (i + 1).toNat < kI := by
      change cnt.toNat - i.toNat = kI at hkI; omega
    refine hltI (cnt.toNat - (i + 1).toNat) (i + 1, ()) _ hi_dec
      ⟨rfl, by rw [hi1_nat]; omega, xsI.set i.toNat i, by simp [hxsI_len], ?_, hmI'⟩
    intro j hj
    rw [hi1_nat] at hj
    by_cases hje : j = i.toNat
    · subst hje
      rw [List.getElem?_set_self hi_len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [List.getElem?_set_ne (Ne.symm hje)]
      exact hxsI_pref j (by omega)
  · have hi_ge : cnt.toNat ≤ i.toNat := by simpa [BitVec.ult] using hige
    have hxs_init : xsI = Examples.UnionFind.init cnt.toNat :=
      list_eq_init_of_prefix hxsI_len (fun j hj => hxsI_pref j (by omega))
    subst hxs_init
    have huf0 : (uf po cnt.toNat id ⋆ Rf) mI :=
      uf_sep.mpr ⟨Examples.UnionFind.init cnt.toNat, fun _ => 0,
        forest_init (by have := cnt.isLt; omega), hmI⟩
    refine wp_loop_group
      (fun kU (xs : Tup Val [i64, i64]) mU =>
        xs.1.toNat = kU ∧ ∃ rep, (uf po cnt.toNat rep ⋆ Rf) mU)
      ?_ (fun JU hJU => by
        dsimp only [wp, Arg.val, vals]
        exact hJU (cnt >>> ((1 : BitVec 64).toNat % 64)).toNat
          (cnt >>> ((1 : BitVec 64).toNat % 64), seed, ()) mI ⟨rfl, id, huf0⟩)
    intro JU kU ⟨remU, sU, ⟨⟩⟩ mU hltU ⟨hkU, repU, hmU⟩
    dsimp only [Blocks.get_here] at *; wp_unfold
    refine ⟨fun _ => ?_, fun hremU0 => ?_⟩
    · refine wp_loop_group
        (fun kF (xs : Tup Val [i64, i64, i64]) mF =>
          xs.1.toNat = kF ∧ ∃ rep, (uf po cnt.toNat rep ⋆ Rf) mF)
        ?_ (fun JF hJF => by
          dsimp only [wp, Arg.val, vals]
          exact hJF (cnt <<< ((1 : BitVec 64).toNat % 64)).toNat
            (cnt <<< ((1 : BitVec 64).toNat % 64), sU, chk, ()) mU ⟨rfl, repU, hmU⟩)
      intro JF kF ⟨remF, sF, cF, ⟨⟩⟩ mF hltF ⟨hkF, repF, hmF⟩
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine ⟨fun _ => ?_, fun hremF0 => ?_⟩
      · obtain ⟨parent, _rk, hF, hmF_arr⟩ := uf_sep.mp hmF
        have hremR_dec : (remR - 1).toNat < kR := by
          rw [← hkR, BitVec.toNat_sub_of_le (by exact hremR_pos)]; simp; omega
        exact hltR (remR - 1).toNat (remR - 1, sF, cF, ()) mF hremR_dec
          ⟨rfl, parent, hF.len, hmF_arr⟩
      · have hremF_pos : 0 < remF.toNat :=
          Nat.pos_of_ne_zero (fun h => hremF0 (BitVec.eq_of_toNat_eq h))
        apply wp_call_of_spec
        apply hFind
        refine ⟨cnt.toNat, repF, Rf, hmF, bv64_and_sub1_lt hcnt_pos, fun mF' hmF' => ?_⟩
        dsimp only; wp_unfold
        have hremF_dec : (remF - 1).toNat < kF := by
          rw [← hkF, BitVec.toNat_sub_of_le (by exact hremF_pos)]; simp; omega
        exact hltF (remF - 1).toNat _ mF' hremF_dec ⟨rfl, repF, hmF'⟩
    · have hremU_pos : 0 < remU.toNat :=
        Nat.pos_of_ne_zero (fun h => hremU0 (BitVec.eq_of_toNat_eq h))
      have hremU_dec : (remU - 1).toNat < kU := by
        rw [← hkU, BitVec.toNat_sub_of_le (by exact hremU_pos)]; simp; omega
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · apply wp_call_of_spec
        apply hUnionInl
        refine ⟨cnt.toNat, repU, Rf, hmU, bv64_and_sub1_lt hcnt_pos,
          bv64_and_sub1_lt hcnt_pos, fun mU' hmU' => ?_⟩
        dsimp only; wp_unfold
        exact hltU (remU - 1).toNat _ mU' hremU_dec ⟨rfl, _, hmU'⟩
      · apply wp_call_of_spec
        apply hUnion
        refine ⟨cnt.toNat, repU, Rf, hmU, bv64_and_sub1_lt hcnt_pos,
          bv64_and_sub1_lt hcnt_pos, fun mU' hmU' => ?_⟩
        dsimp only; wp_unfold
        exact hltU (remU - 1).toNat _ mU' hremU_dec ⟨rfl, _, hmU'⟩

private theorem ufFiMod_ok : ModuleOk ufFiEnv ufFiMod := by
  refine Module.moduleOk_of_checkAcyclic ufFiMod_acyclic ?_ ?_
  · intro f hf
    simp only [ufFiMod, ufFns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl) | rfl
    · exact find_wf
    · exact union_wf
    · exact unionInline_wf
    · exact ufFiFn_wf
  · intro f hf xs m Q X hsp
    simp only [ufFiMod, ufFns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl) | rfl
    · exact find_correct ufFiEnv xs m Q X hsp
    · exact union_correct ufFiEnv (fun a m' Q' X' h => h) xs m Q X hsp
    · exact unionInline_correct ufFiEnv xs m Q X hsp
    · exact ufFi_wp ufFiEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) xs m Q X hsp

private theorem ufFiFn_mem : ufFiFn ∈ ufFiMod.fns := by
  simp [ufFiMod]

private theorem ufFi_spec6At :
    Spec6At ufFiEnv ufFiMod ufFiFn (fun _ _ _ => True) (fun _ _ _ _ _ => True) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  have hpo_nat : (po bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold po; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_nat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ufFiMod_ok.ofModule.wp_mem ufFiFn_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem ufFiFn_mem),
      ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
        by rw [hpo_nat, hn_nat]; omega,
        by rw [hn_nat]; exact sep_cast hm (by unfold fiPtrOut at hm; ac_rfl),
        fun _ _ => trivial⟩⟩

private def ufFi_verified6 {P : Prog}
    (hc : FastInterp.compile ufFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec ufFiMod_ok rfl ufFiFn_mem ufFi_spec6At hc

private def ufFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl ufFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq ufFiMod_ok rfl ufFiFn_mem ufFi_spec6At hc

private def ufFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan ufFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq ufFiMod_ok rfl ufFiFn_mem ufFi_spec6At hc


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

private def runSlotAllocMode (doParallel : Bool) (P : Prog) : Prog :=
  if doParallel then slotAllocPar P else FastInterp.slotAlloc P

private theorem runSlotAllocMode_eq (doParallel : Bool) (P : Prog) :
    runSlotAllocMode doParallel P = FastInterp.slotAlloc P := by
  cases doParallel <;> simp [runSlotAllocMode, slotAllocPar_eq]

private def runFuseMode (doParallel : Bool) (P : Prog) : Prog :=
  if doParallel then fusePar P else FastInterp.fuse P

private theorem runFuseMode_eq (doParallel : Bool) (P : Prog) :
    runFuseMode doParallel P = FastInterp.fuse P := by
  cases doParallel <;> simp [runFuseMode, fusePar_eq]

private def runCompileMode (doParallel : Bool) (M : Module) : Except CompileError Prog :=
  if doParallel then compilePar M else FastInterp.compile M

private theorem runCompileMode_eq (doParallel : Bool) (M : Module) :
    runCompileMode doParallel M = FastInterp.compile M := by
  cases doParallel <;> simp [runCompileMode, compilePar_eq]

/-- Optionally run `FastInterp.slotAlloc` on `P` inside `IO` with wall-clock timing, returning
the precomputed register-allocated `Prog` and equality witness for `Verified6.slotAllocWith`. -/
private def timedSlotAllocProg (doSlotAlloc doParallel : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.slotAlloc P }) := do
  if !doSlotAlloc then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Ps, hPs⟩ ← ioApplyBarrierEq (runSlotAllocMode doParallel) P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Ps, hPs.trans (runSlotAllocMode_eq doParallel P)⟩)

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
private def timedFuseProg (doFuse doParallel : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.fuse P }) := do
  if !doFuse then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Pf, hPf⟩ ← ioApplyBarrierEq (runFuseMode doParallel) P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Pf, hPf.trans (runFuseMode_eq doParallel P)⟩)

private def applyFuseOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) : Verified6 :=
  match opt with
  | some ⟨Pf, hPf⟩ => V0.fuseWith Pf hPf
  | none => V0

private theorem applyFuseOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) :
    (applyFuseOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Optionally pack `P` into an 8-byte `ByteArray` `PackedProg` and validate via `checkPacked`
once outside timing loops. -/
private def timedPackProg (doPack64 : Bool) (P : Prog) :
    IO (Except String (Nat × Option { pp : PackedProg // checkPacked P pp = true })) := do
  if !doPack64 then
    pure (.ok (0, none))
  else
    let t0 ← IO.monoNanosNow
    let ⟨pp, _⟩ ← ioApplyBarrierEq packProg P
    let ok := checkPacked P pp
    let t1 ← IO.monoNanosNow
    match h : ok with
    | true => pure (.ok (t1 - t0, some ⟨pp, h⟩))
    | false => pure (.error "checkPacked validation failed")

/-- Run `slotAlloc` (right BEFORE `fuse`, matching `FastInterpSlotAllocTest`) and `fuse` inside
timed `IO` barriers, passing `(slotNs, saIns, fuseNs, packNs, V, packOpt, hPreEq)` CPS. -/
private def prepareVerified6 {α : Type} (doSlotAlloc doFuse doParallel doPack64 : Bool)
    (V0 : Verified6) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } → V.Pre = V0.Pre → IO α) :
    IO α := do
  let (slotNs, saOpt) ← timedSlotAllocProg doSlotAlloc doParallel V0.P
  let V1 := applySlotAllocOpt V0 saOpt
  let (fuseNs, fuseOpt) ← timedFuseProg doFuse doParallel V1.P
  let V := applyFuseOpt V1 fuseOpt
  match ← timedPackProg doPack64 V.P with
  | .error e => onErr e
  | .ok (packNs, packOpt) =>
    have hPre : V.Pre = V0.Pre :=
      (applyFuseOpt_pre V1 fuseOpt).trans (applySlotAllocOpt_pre V0 saOpt)
    k slotNs V1.P.code.size fuseNs packNs V packOpt hPre

/-- Measured nanosecond timings for one or more verified `FastInterp` runs. -/
private structure RunStats where
  rc : UInt64
  initMemNs : Nat
  runSafeNs : Nat
  deriving Inhabited

/-- Compile `M` at runtime with wall-clock timing, returning the erased proof `compile M = .ok P`.
-/
private def timedCompile (doParallel : Bool) (M : Module) :
    IO (Except String (Nat × { P : Prog // FastInterp.compile M = .ok P })) := do
  let t0 ← IO.monoNanosNow
  let ⟨res, hres⟩ ← ioBarrierEq (runCompileMode doParallel M)
  let t1 ← IO.monoNanosNow
  match h : res with
  | .error e => pure (.error (reprStr e))
  | .ok P =>
    pure (.ok (t1 - t0, ⟨P, (runCompileMode_eq doParallel M).symm.trans (hres.symm.trans h)⟩))

private def lratBytesOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl lratBytesModule) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc

private def ariscaFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl ariscaFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc

private def bvFiConcreteMod : Module :=
  bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)

private def cecConcreteMod : Module :=
  cecFiModOf cecPlanLinkedMod

private def bvFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl bvFiConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    kbFiMod_moduleOk rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg))
    bvFi_spec6At hc

private def cecFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl cecConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    cecPlanFiMod_moduleOk rfl (cecFiModOf_entry_mem cecPlanLinkedMod) cecFi_spec6At hc

private def fiPrepassPolicy (policy : InlinePolicy) (M : Module) : Module :=
  fiPrepass (policyToInlPlan policy M) M

private def fiPrepassPolicyPar (policy : InlinePolicy) (M : Module) : Module :=
  fiPrepassPar (policyToInlPlan policy M) M

private theorem fiPrepassPolicyPar_eq (policy : InlinePolicy) (M : Module) :
    fiPrepassPolicyPar policy M = fiPrepassPolicy policy M :=
  fiPrepassPar_eq (policyToInlPlan policy M) M

private def lratBytesOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan lratBytesModule) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc

private def ariscaFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan ariscaFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc

private def bvFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan bvFiConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    kbFiMod_moduleOk rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg))
    bvFi_spec6At hc

private def cecFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan cecConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    cecPlanFiMod_moduleOk rfl (cecFiModOf_entry_mem cecPlanLinkedMod) cecFi_spec6At hc

private def ariscaFiExtraPlan : InlPlan :=
  [ ("ar_parse_art_header_and_tables", ["ar_next_word"])
  , ("ar_sort_combine", ["ar_mcmp"])
  , ("ar_gallop", ["ar_mcmp"])
  , ("ar_merge_products", ["ar_gallop", "ar_mcmp"])
  , ("ar_apply", ["ar_cmul", "ar_munion", "ar_mvanish"])
  , ("ar_build_R", ["ar_mcmp"])
  , ("ar_dmul", ["ar_dzero"])
  , ("ar_dcanon", ["ar_mcmp"])
  , ("ar_install_rule", ["ar_mvanish"])
  , ("ar_do_gate", ["ar_next_word", "ar_dmul"])
  , ("ar_do_cone", ["ar_next_word"])
  , ("arisca_check_aig", ["ar_next_word"])
  ]

private def lratFiPlan : InlPlan :=
  policyToInlPlan InlinePolicy.b5 lratBytesModule

private def ariscaFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) ariscaFiMod) ariscaFiExtraPlan

private def bvFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) bvFiConcreteMod)
    [("bv_dimacs_write", ["bv_write_lit"])]

private def cecFiPlan : InlPlan :=
  policyToInlPlan (InlinePolicy.const 40) cecConcreteMod

private def withPreparedMod {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (M : Module) (prepassFn parPrepassFn : Module → Module)
    (hParPre : parPrepassFn M = prepassFn M)
    (vRaw : ∀ {P : Prog}, FastInterp.compile M = .ok P → Verified6)
    (hPreRaw : ∀ {P : Prog} (hc : FastInterp.compile M = .ok P) a b c, (vRaw hc).Pre a b c)
    (vOpt : ∀ {M' : Module}, M' = prepassFn M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOpt : ∀ {M' : Module} (hEq : M' = prepassFn M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOpt hEq hc).Pre a b c)
    (lbl : String) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α := do
  if doPrepass then
    let t0 ← IO.monoNanosNow
    if doParallel then
      ioApplyBarrierCPS parPrepassFn M fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile true M' with
        | .error e => onErr s!"compile {lbl} (prepass) failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let hM'Seq : M' = prepassFn M := hM'.trans hParPre
          let V0 := vOpt hM'Seq hc
          prepareVerified6 doSlotAlloc doFuse true doPack64 V0 onErr
            fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
              k optNs rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
                (fun a b c => hPreEq ▸ hPreOpt hM'Seq hc a b c)
    else
      ioApplyBarrierCPS prepassFn M fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile false M' with
        | .error e => onErr s!"compile {lbl} (prepass) failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let V0 := vOpt hM' hc
          prepareVerified6 doSlotAlloc doFuse false doPack64 V0 onErr
            fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
              k optNs rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
                (fun a b c => hPreEq ▸ hPreOpt hM' hc a b c)
  else
    match ← timedCompile doParallel M with
    | .error e => onErr s!"compile {lbl} failed: {e}"
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := vRaw hc
      prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0 onErr
        fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
          k 0 rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
            (fun a b c => hPreEq ▸ hPreRaw hc a b c)

/-- Execute `V : Verified6` via fuel-free `runPackedSafe` (when `packOpt` is `some`) or
`VM.runSafe` with exact nanosecond timing split between `initMemRawFast`/`initVMState` and VM
execution, passing `(rc, finalMem)` zero-copy to `k`. -/
private def runSplitWith {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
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
  let res ←
    match packOpt with
    | some ⟨pp, hchk⟩ =>
      if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then do
        let ⟨r, _⟩ ← ioBarrierEq
          (runPackedSafe V.P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
        pure r
      else do
        let ⟨r, _⟩ ← ioBarrierEq (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
        pure r
    | none => do
      let ⟨r, _⟩ ← ioBarrierEq (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
      pure r
  let t2 ← IO.monoNanosNow
  let rc := res.1.headD 0
  let out := k rc res.2
  pure (⟨rc, t1 - t0, t2 - t1⟩, out)

/-- Structural recursion helper running `iters` iterations of `runSplitWith`, accumulating total
`initMemNs` and `runSafeNs` and verifying deterministic `rc` across iterations. -/
private def runItersAux {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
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
    let (st, out) ← runSplitWith V packOpt bs1 bs2 n hPre hFit k
    match prevRc with
    | some r0 =>
      if st.rc != r0 then
        pure (.error s!"non-deterministic rc: expected {r0}, got {st.rc}")
      else
        runItersAux V packOpt bs1 bs2 n hPre hFit k rem (some r0)
          (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)
    | none =>
      runItersAux V packOpt bs1 bs2 n hPre hFit k rem (some st.rc)
        (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)

private def runRepsAux {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (bs1 bs2 : ByteArray) (n iters : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    Nat → Option (RunStats × α) → IO (Except String (RunStats × α))
  | 0, some best => pure (.ok best)
  | 0, none => pure (.error "reps must be >= 1")
  | rem + 1, prevBest => do
    match ← runItersAux V packOpt bs1 bs2 n hPre hFit k (max 1 iters) none 0 0 none with
    | .error e => pure (.error e)
    | .ok (st, out) =>
      match prevBest with
      | none => runRepsAux V packOpt bs1 bs2 n iters hPre hFit k rem (some (st, out))
      | some (bSt, bOut) =>
        if st.rc != bSt.rc then
          pure (.error s!"non-deterministic rc across reps: expected {bSt.rc}, got {st.rc}")
        else
          let nextBest := if st.runSafeNs < bSt.runSafeNs then (st, out) else (bSt, bOut)
          runRepsAux V packOpt bs1 bs2 n iters hPre hFit k rem (some nextBest)

private def runItersWith {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (bs1 bs2 : ByteArray) (n iters : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) (reps : Nat := 1) : IO (Except String (RunStats × α)) :=
  runRepsAux V packOpt bs1 bs2 n iters hPre hFit k (max 1 reps) none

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

private def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * xs.length)
  for v in xs do
    for j in [:8] do
      out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private def fmtHexU64 (x : UInt64) : String :=
  let ds := Nat.toDigits 16 x.toNat
  "0x" ++ String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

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
  sweep : Bool := false

private def parseCollatzArgs : List String → CollatzCfg → Except String CollatzCfg
  | [], cfg => .ok cfg
  | "--sweep" :: rest, cfg => parseCollatzArgs rest { cfg with sweep := true }
  | "--n" :: v :: rest, cfg => do parseCollatzArgs rest { cfg with n := ← parseU64Arg "--n" v }
  | "--fuel" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"collatz: unexpected argument '{a}'"

private structure UfCfg where
  n : UInt64 := 65536
  rounds : UInt64 := 40
  mode : String := "call"
  iters : Nat := 1

private def parseUfArgs : List String → UfCfg → Except String UfCfg
  | [], cfg => .ok cfg
  | "--mode" :: v :: rest, cfg =>
    if v == "call" || v == "inline" then parseUfArgs rest { cfg with mode := v }
    else .error s!"uf: --mode expects call|inline, got '{v}'"
  | "--n" :: v :: rest, cfg => do parseUfArgs rest { cfg with n := ← parseU64Arg "--n" v }
  | "--rounds" :: v :: rest, cfg => do
    parseUfArgs rest { cfg with rounds := ← parseU64Arg "--rounds" v }
  | "--iters" :: v :: rest, cfg => do
    parseUfArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"uf: unexpected argument '{a}'"

private structure CecCfg where
  probPath : Option String := none
  hintsPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseCecArgs : List String → CecCfg → Except String CecCfg
  | [], cfg => .ok cfg
  | "--prob" :: v :: rest, cfg => parseCecArgs rest { cfg with probPath := some v }
  | "--hints" :: v :: rest, cfg => parseCecArgs rest { cfg with hintsPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseCecArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseCecArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"cec: unexpected argument '{a}'"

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

private def runCollatzCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseCollatzArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let bs1 := mkFiInput1 cfg.n cfg.fuel ByteArray.empty
  let bs2 := ByteArray.empty
  if cfg.sweep then
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 collatzSweepFiMod
      (fiPrepass collatzSweepPlan) (fun m => fiPrepassPar collatzSweepPlan m)
      (fiPrepassPar_eq collatzSweepPlan collatzSweepFiMod)
      collatzSweepFi_verified6 (by intros; trivial)
      collatzSweepOpt_verified6 (by intros; trivial) "collatzSweepFiMod"
      (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs packNs _ _ V packOpt hPre => do
        let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
        if hFit : bs1.size + bs2.size + 0 < USize.size then
          match ← runItersWith V packOpt bs1 bs2 0 cfg.iters (hPre _ _ _) hFit
              (fun _ _ => ()) reps with
          | .error e => IO.eprintln s!"ERROR: {e}"; return 1
          | .ok (st, _) =>
            let runNs := st.initMemNs + st.runSafeNs
            IO.println (s!"bench=collatz mode=sweep n={cfg.n} fuel={cfg.fuel} iters={cfg.iters} " ++
              s!"reps={reps} rc={st.rc} prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
              s!"fused={doFuse} pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
              s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
              s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
              s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
            return 0
        else IO.eprintln "ERROR: collatz buffer exceeds USize.size"; return 1
  else
    match ← timedCompile doParallel collatzFiMod with
    | .error e => IO.eprintln s!"ERROR: compile collatzFiMod failed: {e}"; return 1
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := collatzFi_verified6 hc
      prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0
        (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
        fun slotNs _saIns fuseNs packNs V packOpt hPreEq => do
          let compNs := rawCompNs + slotNs + fuseNs + packNs
          if hFit : bs1.size + bs2.size + 0 < USize.size then
            match ← runItersWith V packOpt bs1 bs2 0 cfg.iters (hPreEq ▸ trivial) hFit
                (fun _ _ => ()) reps with
            | .error e => IO.eprintln s!"ERROR: {e}"; return 1
            | .ok (st, _) =>
              let runNs := st.initMemNs + st.runSafeNs
              IO.println (s!"bench=collatz n={cfg.n} fuel={cfg.fuel} iters={cfg.iters} " ++
                s!"reps={reps} rc={st.rc} slot_alloc={doSlotAlloc} fused={doFuse} " ++
                s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
                s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
                s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
                s!"run_ms={fmtMs runNs}")
              return 0
          else IO.eprintln "ERROR: collatz buffer exceeds USize.size"; return 1

private def withPreparedModInl {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool) (inlMode : String)
    (M : Module) (tunedPlan : InlPlan)
    (vRaw : ∀ {P : Prog}, FastInterp.compile M = .ok P → Verified6)
    (hPreRaw : ∀ {P : Prog} (hc : FastInterp.compile M = .ok P) a b c, (vRaw hc).Pre a b c)
    (vOptNoInl : ∀ {M' : Module}, M' = fiPrepassNoInl M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOptNoInl : ∀ {M' : Module} (hEq : M' = fiPrepassNoInl M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOptNoInl hEq hc).Pre a b c)
    (vOptPlan : ∀ (plan : InlPlan) {M' : Module}, M' = fiPrepass plan M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOptPlan : ∀ (plan : InlPlan) {M' : Module} (hEq : M' = fiPrepass plan M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOptPlan plan hEq hc).Pre a b c)
    (lbl : String) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α :=
  match inlMode with
  | "def40" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepassPolicy (InlinePolicy.const 40)) (fiPrepassPolicyPar (InlinePolicy.const 40))
      (fiPrepassPolicyPar_eq (InlinePolicy.const 40) M)
      vRaw hPreRaw
      (fun hEq => vOptPlan (policyToInlPlan (InlinePolicy.const 40) M) hEq)
      (fun hEq => hPreOptPlan (policyToInlPlan (InlinePolicy.const 40) M) hEq)
      lbl onErr k
  | "b5" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepassPolicy InlinePolicy.b5) (fiPrepassPolicyPar InlinePolicy.b5)
      (fiPrepassPolicyPar_eq InlinePolicy.b5 M)
      vRaw hPreRaw
      (fun hEq => vOptPlan (policyToInlPlan InlinePolicy.b5 M) hEq)
      (fun hEq => hPreOptPlan (policyToInlPlan InlinePolicy.b5 M) hEq)
      lbl onErr k
  | "tuned" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepass tunedPlan) (fun m => fiPrepassPar tunedPlan m)
      (fiPrepassPar_eq tunedPlan M)
      vRaw hPreRaw
      (fun hEq => vOptPlan tunedPlan hEq)
      (fun hEq => hPreOptPlan tunedPlan hEq)
      lbl onErr k
  | _ =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      fiPrepassNoInl (fun m => fiPrepassNoInlPar m) (fiPrepassNoInlPar_eq M)
      vRaw hPreRaw vOptNoInl hPreOptNoInl lbl onErr k

private def runLratCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseLratArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
    | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
    | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
    | _, _ =>
      IO.eprintln "ERROR: lrat requires both --cnf and --lrat (or neither for built-in vector)"
      return 2
  let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode lratBytesModule
    lratFiPlan lratBytes_verified6 (by intros; trivial)
    lratBytesOptNoInl_verified6 (by intros; trivial)
    lratBytesOpt_verified6 (by intros; trivial)
    "lratBytesModule" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : cnf.size + prf.size + workBytes < USize.size then
        match ← runItersWith V packOpt cnf prf workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) reps with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=lrat cnf_bytes={cnf.size} prf_bytes={prf.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} reps={reps} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
          return 0
      else IO.eprintln "ERROR: lrat buffer exceeds USize.size"; return 1

private def runAriscaCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseAriscaArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (aig, art) ← match cfg.aigPath, cfg.artPath with
    | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
    | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
    | _, _ =>
      IO.eprintln "ERROR: arisca requires both --aig and --art (or neither for built-in 2x2 mul)"
      return 2
  let bs1 := ariscaFiInput1 aig
  let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode ariscaFiMod
    ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
    ariscaFiOptNoInl_verified6 (by intros; trivial)
    ariscaFiOpt_verified6 (by intros; trivial)
    "ariscaFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + art.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 art workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) reps with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=arisca aig_bytes={aig.size} art_bytes={art.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} reps={reps} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
          return 0
      else IO.eprintln "ERROR: arisca buffer exceeds USize.size"; return 1

private def runBvCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseBvArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (prog, defWork) ← match cfg.progPath with
    | some pp =>
      let bs ← IO.FS.readBinFile pp
      pure (bs, fiBitblastOutlenPolicy.sizeFor bs.size)
    | none => pure (toBA trivUnsatProgBytes, 4096)
  let workBytes := cfg.workBytes.getD defWork
  let bs1 := bvFiInput1 cfg.fuel prog
  let bs2 := ByteArray.empty
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode bvFiConcreteMod
    bvFiPlan bvFi_verified6 (by intros; trivial)
    bvFiOptNoInl_verified6 (by intros; trivial)
    bvFiOpt_verified6 (by intros; trivial)
    "bvFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + bs2.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 bs2 workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) reps with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=bv prog_bytes={prog.size} fuel={cfg.fuel} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} reps={reps} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
          return 0
      else IO.eprintln "ERROR: bv buffer exceeds USize.size"; return 1

private def runCecCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseCecArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (prob, hints, defWork) ← match cfg.probPath, cfg.hintsPath with
    | some pp, some hp =>
      let pb ← IO.FS.readBinFile pp
      let hb ← IO.FS.readBinFile hp
      pure (pb, hb, max (4 * 1024 * 1024) (64 * (pb.size + hb.size)))
    | none, none => pure (toBA nvProbBs, ByteArray.empty, 4096)
    | _, _ =>
      IO.eprintln "ERROR: cec requires both --prob and --hints (or neither for built-in vector)"
      return 2
  let workBytes := cfg.workBytes.getD defWork
  let bs1 := cecFiInput1 prob
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode cecConcreteMod
    cecFiPlan cecFi_verified6 (by intros; trivial)
    cecFiOptNoInl_verified6 (by intros; trivial)
    cecFiOpt_verified6 (by intros; trivial)
    "cecFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + hints.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 hints workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) reps with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=cec prob_bytes={prob.size} hints_bytes={hints.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} reps={reps} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
          return 0
      else IO.eprintln "ERROR: cec buffer exceeds USize.size"; return 1

private def runUfCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseUfArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let useInl : UInt64 := if cfg.mode == "inline" then 1 else 0
  let bs1 := encodeU64LimbsBA [cfg.n, cfg.rounds, useInl, 0, 0, 0, 0, 0]
  let workBytes := 8 * cfg.n.toNat + 64
  let effInl := if inlMode == "tuned" then "none" else inlMode
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 effInl ufFiMod
    [] ufFi_verified6 (by intros; trivial)
    ufFiOptNoInl_verified6 (by intros; trivial)
    ufFiOpt_verified6 (by intros; trivial)
    "ufFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + ByteArray.empty.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 ByteArray.empty workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) reps with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=uf mode={cfg.mode} n={cfg.n} rounds={cfg.rounds} " ++
            s!"iters={cfg.iters} reps={reps} rc={st.rc} chk={fmtHexU64 st.rc} " ++
            s!"prepass={doPrepass} inl={effInl} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
          return 0
      else IO.eprintln "ERROR: uf buffer exceeds USize.size"; return 1

private def withPreparedKissat {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α :=
  withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 kissatFiMod
    (fiPrepass kissatFiPlan) (fun m => fiPrepassPar kissatFiPlan m)
    (fiPrepassPar_eq kissatFiPlan kissatFiMod)
    kissatFiDual_full_verified6 (by intros; trivial)
    kissatFiOptDual_verified6_of (by intros; trivial)
    "kissatFiMod" onErr k

private def runKissatOne (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (optNs compNs slotNs fuseNs packNs reps : Nat)
    (cfg : KissatCfg) (path : String) : IO UInt32 := do
  let cnf ← IO.FS.readBinFile path
  let bs1 := kissatFiInput1 cfg.fuel cnf
  let bs2 := ByteArray.empty
  if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
    let res ← runItersWith V packOpt bs1 bs2 cfg.workBytes cfg.iters (hPre _ _ _) hFit
      (fun rc mem' =>
        if rc == 10 && cfg.checkModel then
          some (kissatFiRecheckModelBA cnf (extractKissatModelFromMem bs1.size bs2.size mem'))
        else none) reps
    match res with
    | .error e => IO.eprintln s!"ERROR ({path}): {e}"; return 1
    | .ok (st, modelChk) =>
      let runNs := st.initMemNs + st.runSafeNs
      let modelStr := match modelChk with | some true => "ok" | some false => "FAIL" | none => "na"
      IO.println (s!"bench=kissat file={path} cnf_bytes={cnf.size} work_bytes={cfg.workBytes} " ++
        s!"fuel={cfg.fuel} iters={cfg.iters} reps={reps} rc={st.rc} model={modelStr} " ++
        s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
        s!"ins={V.P.code.size} compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} " ++
        s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
      if modelChk == some false then
        IO.eprintln s!"ERROR ({path}): SAT model re-check failed!"; return 1
      return 0
  else IO.eprintln s!"ERROR ({path}): kissat buffer exceeds USize.size"; return 1

private def runKissatFiles (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (optNs compNs slotNs fuseNs packNs reps : Nat) (cfg : KissatCfg) :
    List String → IO UInt32
  | [] => pure 0
  | p :: rest => do
    let rc ← runKissatOne V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
      optNs compNs slotNs fuseNs packNs reps cfg p
    if rc != 0 then pure rc
    else
      runKissatFiles V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
        optNs compNs slotNs fuseNs packNs reps cfg rest

private def runKissatCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseKissatArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  if cfg.cnfPaths.isEmpty then
    IO.eprintln "ERROR: kissat requires at least one DIMACS .cnf file"; return 2
  withPreparedKissat doPrepass doSlotAlloc doFuse doParallel doPack64
    (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      runKissatFiles V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
        optNs compNs slotNs fuseNs packNs reps cfg cfg.cnfPaths

/-! ## 5b. `LcnfC0BigNum` Benchmark & Oracle Helpers (`bignum`) -/

private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private def natToU64Limbs : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, v => UInt64.ofNat v :: natToU64Limbs k (v >>> 64)

private def xorLimbsChecksum (xs : List UInt64) : UInt64 :=
  xs.foldl (fun acc x => acc ^^^ x) 0

private def readOutLimbs (len1 len2 count : Nat) (mem' : ByteArray) : Option (List UInt64) :=
  let wOff := fiAlign64Nat (len1 + len2)
  if wOff + 8 * count > mem'.size then none
  else some ((List.range count).map fun i => fiReadU64LEBA mem' (wOff + 8 * i))

private def runBigNumCase (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (rawIns saIns optNs compNs slotNs fuseNs packNs : Nat)
    (name : String) (op : UInt64) (aLimbs bLimbs : List UInt64)
    (iters : Nat) (reps : Nat := 1) : IO UInt32 := do
  let aVal := limbsToNat aLimbs
  let bVal := limbsToNat bLimbs
  let na := aLimbs.length
  let nb := bLimbs.length
  let (expRc, expLimbs) :=
    if op == 0 then
      let prod := aVal * bVal; let tn := limbLenNat prod; (UInt64.ofNat tn, natToU64Limbs tn prod)
    else if op == 1 then
      let sum := aVal + bVal; let tn := limbLenNat sum; (UInt64.ofNat tn, natToU64Limbs tn sum)
    else (1, natToU64Limbs na (aVal / bVal) ++ natToU64Limbs nb (aVal % bVal))
  let bs1 := mkFiInput1 op 0 (encodeU64LimbsBA aLimbs)
  let bs2 := encodeU64LimbsBA bLimbs
  let workBytes := 64 + 8 * (na + nb + 2)
  if hFit : bs1.size + bs2.size + workBytes < USize.size then
    let res ← runItersWith V packOpt bs1 bs2 workBytes iters (hPre _ _ _) hFit
      (fun rc mem' =>
        let got? := readOutLimbs bs1.size bs2.size expLimbs.length mem'
        (rc == expRc && got? == some expLimbs, got?)) reps
    match res with
    | .error e => IO.eprintln s!"ERROR ({name}): {e}"; return 1
    | .ok (st, (verified, got?)) =>
      let chk := xorLimbsChecksum expLimbs
      let gotChk := (got?.getD []).foldl (fun acc x => acc ^^^ x) 0
      let runNs := st.initMemNs + st.runSafeNs
      let statusStr := if verified then "ok" else "FAIL"
      IO.println (s!"bench=bignum case={name} na={na} nb={nb} iters={iters} reps={reps} " ++
        s!"rc={st.rc} exp_rc={expRc} chk={fmtHexU64 chk} got_chk={fmtHexU64 gotChk} " ++
        s!"status={statusStr} prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} " ++
        s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} " ++
        s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
        s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
      if !verified then
        IO.eprintln s!"ERROR ({name}): mismatch (got rc={st.rc}, chk={fmtHexU64 gotChk})"
        return 1
      return 0
  else IO.eprintln s!"ERROR ({name}): bignum buffer exceeds USize.size"; return 1

private def runBigNumCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (reps : Nat) (args : List String) : IO UInt32 := do
  let cfg ← match parseBigNumArgs args {} with
    | .ok c => pure c | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 bignumFiMod
    (fiPrepass bignumFiPlan) (fun m => fiPrepassPar bignumFiPlan m)
    (fiPrepassPar_eq bignumFiPlan bignumFiMod)
    bignumFi_verified6 (by intros; trivial)
    bignumFiOpt_verified6_of (by intros; trivial)
    "bignumFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let allCases : List (String × UInt64 × List UInt64 × List UInt64 × Nat) :=
        [ ("bn_mul_16", 0, mkDetLimbs 16 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 16 0xfedcba9876543210 0xbf58476d1ce4e5b9, cfg.itersOverride.getD 1000)
        , ("bn_mul_64", 0, mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9, cfg.itersOverride.getD 100)
        , ("bn_add_64", 1, mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9, cfg.itersOverride.getD 2000)
        , ("bn_divmod_64_32", 2, mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 32 0xfedcba9876543210 0xbf58476d1ce4e5b9, cfg.itersOverride.getD 100) ]
      let selected :=
        if cfg.caseFilter == "all" then allCases
        else allCases.filter (fun (nm, _, _, _, _) => nm == cfg.caseFilter)
      if selected.isEmpty then
        IO.eprintln (s!"ERROR: unknown --case '{cfg.caseFilter}' " ++
          "(expected all|bn_mul_16|bn_mul_64|bn_add_64|bn_divmod_64_32)")
        return 2
      for (nm, op, aLimbs, bLimbs, iters) in selected do
        let rc ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
          rawIns saIns optNs compNs slotNs fuseNs packNs nm op aLimbs bLimbs iters reps
        if rc != 0 then return rc
      return 0

/-! ## 6. End-to-End Verified `self-test` Subcommand -/

private def checkEq (label : String) (got exp : UInt64) : IO Bool := do
  if got == exp then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]: expected rc={exp}, got rc={got}"
    pure false

private def runSelfTest (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String := "tuned") : IO UInt32 := do
  let mut ok := true
  -- 1. Collatz (`Verified6.ofSpec` + optional `slotAlloc` + `fuse` + `pack64` + `runFastInterpRc`).
  let rc1 ← match ← timedCompile doParallel collatzFiMod with
  | .error e => IO.eprintln s!"FAIL [collatz compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0
      (fun e => do IO.eprintln s!"FAIL [collatz pack]: {e}"; return false)
      fun slotNs saIns fuseNs packNs V packOpt hPreEq => do
        let mut ok1 := ok
        let compNs := rawCompNs + slotNs + fuseNs + packNs
        let cases : List (String × UInt64 × UInt64 × UInt64) :=
          [ ("collatz(6,8)", 6, 8, 1)
          , ("collatz(27,200)", 27, 200, 1)
          , ("collatz(27,50)", 27, 50, 0)
          , ("collatz(837799,1000)", 837799, 1000, 1) ]
        for (lbl, n, fuel, exp) in cases do
          let bs1 := mkFiInput1 n fuel ByteArray.empty
          if hFit : bs1.size + ByteArray.empty.size + 0 < USize.size then
            let rcDirect := runFastInterpRc V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
            let rcPacked := runFastInterpPackedRc V
              (match packOpt with | some ⟨pp, _⟩ => pp | none => V.pack64)
              bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
            let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
              (fun _ _ => ())
            ok1 := ok1 && (← checkEq s!"{lbl} direct" rcDirect exp)
            ok1 := ok1 && (← checkEq s!"{lbl} packed" rcPacked exp)
            ok1 := ok1 && (← checkEq s!"{lbl} split" st.rc exp)
            IO.println (s!"self-test {lbl}: rc={st.rc} (expected {exp}) " ++
              s!"slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
              s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
              s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
              s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
          else
            IO.eprintln s!"FAIL [{lbl}]: fit"; ok1 := false
        pure ok1
  ok := ok && rc1

  -- 2. LRAT (`lratBytes_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let rc2 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    lratBytesModule lratFiPlan lratBytes_verified6 (by intros; trivial)
    lratBytesOptNoInl_verified6 (by intros; trivial)
    lratBytesOpt_verified6 (by intros; trivial)
    "lratBytesModule" (fun e => do IO.eprintln s!"FAIL [lrat compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok2 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let cnf := toBA nvDimacsBytes
      let prfOk := toBA nvLratAcceptBytes
      let prfBad := toBA nvLratRejectBytes
      if hOk : cnf.size + prfOk.size + 512 < USize.size then
        let withOk := runFastInterpWith V cnf prfOk 512 (hPre _ _ _) hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        let (stOk, _) ← runSplitWith V packOpt cnf prfOk 512 (hPre _ _ _) hOk (fun _ _ => ())
        if !withOk then IO.eprintln "FAIL [lrat accept runFastInterpWith]"; ok2 := false
        ok2 := ok2 && (← checkEq "lrat(accept)" stOk.rc 1)
        IO.println (s!"self-test lrat(accept): rc={stOk.rc} (expected 1) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs stOk.initMemNs} " ++
          s!"runSafe_ms={fmtMs stOk.runSafeNs}")
      else
        IO.eprintln "FAIL [lrat accept]: fit"; ok2 := false
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let rcBad := runFastInterpPackedRc V
          (match packOpt with | some ⟨pp, _⟩ => pp | none => V.pack64)
          cnf prfBad 512 (hPre _ _ _) hBad
        ok2 := ok2 && (← checkEq "lrat(reject)" rcBad 0)
        IO.println s!"self-test lrat(reject): rc={rcBad} (expected 0)"
      else
        IO.eprintln "FAIL [lrat reject]: fit"; ok2 := false
      pure ok2
  ok := ok && rc2

  -- 3. Arisca (`ariscaFi_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let rc3 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    ariscaFiMod ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
    ariscaFiOptNoInl_verified6 (by intros; trivial)
    ariscaFiOpt_verified6 (by intros; trivial)
    "ariscaFiMod" (fun e => do IO.eprintln s!"FAIL [arisca compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok3 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
      let bs2 := toBA mul2ArtBytes
      if hFit : bs1.size + bs2.size + 16384 < USize.size then
        let rcDirect := runFastInterpRc V bs1 bs2 16384 (hPre _ _ _) hFit
        let (st, _) ← runSplitWith V packOpt bs1 bs2 16384 (hPre _ _ _) hFit (fun _ _ => ())
        ok3 := ok3 && (← checkEq "arisca(mul2) direct" rcDirect 20)
        ok3 := ok3 && (← checkEq "arisca(mul2) split" st.rc 20)
        IO.println (s!"self-test arisca(mul2): rc={st.rc} (expected 20) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [arisca mul2]: fit"; ok3 := false
      pure ok3
  ok := ok && rc3

  -- 4. Bitblast (`519`-fn `bvFi_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse`).
  let rc4 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    bvFiConcreteMod bvFiPlan bvFi_verified6 (by intros; trivial)
    bvFiOptNoInl_verified6 (by intros; trivial)
    bvFiOpt_verified6 (by intros; trivial)
    "bvFiMod" (fun e => do IO.eprintln s!"FAIL [bv compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok4 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
      if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
        let rcDirect := runFastInterpRc V bs1 ByteArray.empty 4096 (hPre _ _ _) hFit
        let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty 4096 (hPre _ _ _) hFit
          (fun _ _ => ())
        ok4 := ok4 && (← checkEq "bv(BCONST false) direct" rcDirect 20)
        ok4 := ok4 && (← checkEq "bv(BCONST false) split" st.rc 20)
        IO.println (s!"self-test bv(BCONST false): rc={st.rc} (expected 20) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [bv BCONST false]: fit"; ok4 := false
      pure ok4
  ok := ok && rc4

  -- 5. Kissat (`455`-fn `kissatFiMod` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let kissatRc ← withPreparedKissat doPrepass doSlotAlloc doFuse doParallel doPack64
    (fun e => do IO.eprintln s!"FAIL [kissat compile]: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let workLen := 1 * 1024 * 1024
      let fuel : UInt64 := 100000000
      let satCnf := sat3DimacsStr.toUTF8
      let satBs1 := kissatFiInput1 fuel satCnf
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        let (st, modelOk) ← runSplitWith V packOpt satBs1 ByteArray.empty workLen (hPre _ _ _)
          hSat fun rc mem' =>
            rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
        ok := ok && (← checkEq "kissat(sat3)" st.rc 10)
        if !modelOk then
          IO.eprintln "FAIL [kissat(sat3)]: model re-check returned false"; ok := false
        IO.println (s!"self-test kissat(sat3): rc={st.rc} model_ok={modelOk} (expected 10) " ++
          s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
          s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [kissat(sat3)]: fit"; ok := false
      for (lbl, cnfStr) in [("php(3,2)", mkPhpDimacs 3 2), ("php(4,3)", mkPhpDimacs 4 3)] do
        let cnf := cnfStr.toUTF8
        let bs1 := kissatFiInput1 fuel cnf
        if hFit : bs1.size + ByteArray.empty.size + workLen < USize.size then
          let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty workLen (hPre _ _ _) hFit
            (fun _ _ => ())
          ok := ok && (← checkEq s!"kissat({lbl})" st.rc 20)
          IO.println (s!"self-test kissat({lbl}): rc={st.rc} (expected 20) " ++
            s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
            s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs}")
        else
          IO.eprintln s!"FAIL [kissat({lbl})]: fit"; ok := false
      if ok then return 0 else return 1

  -- 6. BigNum (`81`-fn `bignumFiMod` + optional `fiPrepass bignumFiPlan` + `slotAlloc` + `fuse`).
  let bnRc ← withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 bignumFiMod
    (fiPrepass bignumFiPlan) (fun m => fiPrepassPar bignumFiPlan m)
    (fiPrepassPar_eq bignumFiPlan bignumFiMod)
    bignumFi_verified6 (by intros; trivial)
    bignumFiOpt_verified6_of (by intros; trivial)
    "bignumFiMod" (fun e => do IO.eprintln s!"FAIL [bignum compile]: {e}"; pure (1 : UInt32))
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let a4 := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
      let b4 := mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9
      let b2 := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
      let r1 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_mul4" 0 a4 b4 1
      let r2 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_add4" 1 a4 b4 1
      let r3 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_divmod4_2" 2 a4 b2 1
      if r1 == 0 && r2 == 0 && r3 == 0 then pure (0 : UInt32) else pure (1 : UInt32)

  -- 7. UnionFind (`ufFiMod` call == inline parity) & CEC (`cecConcreteMod` `nvProbBs` -> `20`).
  let ufRc ← runUfCmd doPrepass doSlotAlloc doFuse doParallel doPack64 "none" 1
    ["--mode", "call", "--n", "256", "--rounds", "2"]
  let cecRc ← runCecCmd doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode 1 []

  if ok && kissatRc == 0 && bnRc == 0 && ufRc == 0 && cecRc == 0 then
    IO.println (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse} parallel={doParallel} pack64={doPack64}): ALL PASSED")
    return 0
  else
    IO.eprintln (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse} parallel={doParallel} pack64={doPack64}): FAILED")
    return 1

/-! ## 6b. Static & Dynamic FastInterp Profiler (`profile`) -/

private def fmtPct (num den : Nat) : String :=
  if den == 0 then "0.00%"
  else
    let bp := (num * 10000 + den / 2) / den
    let whole := bp / 100
    let frac := bp % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}%"

private def condBranchTgt : Instr → Option UInt32
  | .jnz _ t | .jeq _ _ t | .jne _ _ t | .jult _ _ t | .juge _ _ t
  | .jeqI _ _ t | .jneI _ _ t | .jtst _ _ t | .jntst _ _ t
  | .jvgt _ _ t | .jvge _ _ t | .jsgt8 _ t | .jslt8 _ t
  | .incjlt _ _ t => some t
  | _ => none

private def isMemInstr : Instr → Bool
  | .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
  | .st1 .. | .st2 .. | .st4 .. | .st8 ..
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x ..
  | .ld8d .. | .st8d .. => true
  | _ => false

private def isFusedInstr : Instr → Bool
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x .. | .ld8d .. | .st8d ..
  | .jeq .. | .jne .. | .jult .. | .juge ..
  | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt .. => true
  | _ => false

private def isJmpTarget (code : Array Instr) (tgt : UInt32) : Bool :=
  match code[tgt.toNat]? with
  | some (.jmp _) => true
  | _ => false

private structure StaticProgStats where
  ins : Nat := 0
  jmps : Nat := 0
  jmpFt : Nat := 0
  jmpChain : Nat := 0
  condBr : Nat := 0
  condFt : Nat := 0
  condToJmp : Nat := 0
  calls : Nat := 0
  rets : Nat := 0
  memOps : Nat := 0
  fusedOps : Nat := 0

private def collectStaticProgStats (P : Prog) : StaticProgStats := Id.run do
  let code := P.code
  let mut st : StaticProgStats := { ins := code.size }
  for i in [:code.size] do
    let ins := code[i]!
    match ins with
    | .jmp tgt =>
      st := { st with
        jmps := st.jmps + 1
        jmpFt := if tgt.toNat == i + 1 then st.jmpFt + 1 else st.jmpFt
        jmpChain := if isJmpTarget code tgt then st.jmpChain + 1 else st.jmpChain }
    | .call .. => st := { st with calls := st.calls + 1 }
    | .ret _ => st := { st with rets := st.rets + 1 }
    | _ =>
      match condBranchTgt ins with
      | some tgt =>
        st := { st with
          condBr := st.condBr + 1
          condFt := if tgt.toNat == i + 1 then st.condFt + 1 else st.condFt
          condToJmp := if isJmpTarget code tgt then st.condToJmp + 1 else st.condToJmp }
      | none => pure ()
    if isMemInstr ins then st := { st with memOps := st.memOps + 1 }
    if isFusedInstr ins then st := { st with fusedOps := st.fusedOps + 1 }
  return st

private def findFnIdxByPc (fns : Array FnInfo) (pc : USize) : Nat :=
  let pcn := pc.toNat
  let rec go (i : Nat) : Nat :=
    if h : i < fns.size then
      let f := fns[i]
      if f.entry.toNat ≤ pcn && pcn < f.entry.toNat + f.codeLen.toNat then i
      else go (i + 1)
    else 0
  go 0

private def arrU64At (a : Array UInt64) (i : Nat) : UInt64 :=
  if h : i < a.size then a[i] else 0

private def incArrU64 (a : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < a.size then
    let v := a[i] + 1
    a.set i v
  else a

private def incEdgeList (callee : Nat) : List (Nat × UInt64) → List (Nat × UInt64)
  | [] => [(callee, 1)]
  | (k, n) :: rest =>
    if k == callee then (k, n + 1) :: rest
    else (k, n) :: incEdgeList callee rest

private def incEdges (edges : Array (List (Nat × UInt64))) (caller callee : Nat) :
    Array (List (Nat × UInt64)) :=
  if caller < edges.size then
    edges.modify caller (incEdgeList callee)
  else edges

private structure ProfResult where
  rc : UInt64
  steps : UInt64
  calls : UInt64
  rets : UInt64
  jmps : UInt64
  jmpFt : UInt64
  jmpChain : UInt64
  condBr : UInt64
  condTaken : UInt64
  condToJmp : UInt64
  memOps : UInt64
  fusedOps : UInt64
  fnSteps : Array UInt64
  callCounts : Array UInt64
  edges : Array (List (Nat × UInt64))
  opCounts : Array UInt64
  biCounts : Array UInt64
  triCounts : Array UInt64

private def profNOps : Nat := 87

private def profOpNames : Array String :=
  #[ "jmp", "jnz", "jeq", "jne", "jult", "juge", "jeqI", "jneI", "jtst", "jntst"
   , "jvgt", "jvge", "jsgt8", "jslt8", "incjlt", "call", "ret", "trap"
   , "addM64", "addM32", "subM64", "subM32", "mulM64", "mulM32", "negM", "notM"
   , "addI64", "addI32", "subI64", "subI32", "mulI64", "mulI32"
   , "and", "or", "xor", "andI", "orI", "xorI"
   , "shlM", "lshr", "ashr", "rotl", "rotr"
   , "shlI64_3", "shlI64_o", "shlI32", "lshrI", "ashrI", "rotlI", "rotrI"
   , "mov", "movI", "cmp", "cmpI", "select", "zext", "sext", "trunc"
   , "addc", "subb", "umulw", "smulw", "udiv", "sdiv", "urem", "srem", "udiv0", "sdiv0"
   , "clz", "ctz", "popcnt", "bswap"
   , "ld1", "ld2", "ld4", "ld8", "ldBool", "st1", "st2", "st4", "st8"
   , "ld4x", "st4x", "ld1x", "st1x", "ld8d", "st8d" ]

private def profOpId (ins : Instr) : Nat :=
  let m64 : UInt64 := 0xffffffffffffffff
  match ins with
  | .jmp _ => 0 | .jnz .. => 1 | .jeq .. => 2 | .jne .. => 3 | .jult .. => 4
  | .juge .. => 5 | .jeqI .. => 6 | .jneI .. => 7 | .jtst .. => 8 | .jntst .. => 9
  | .jvgt .. => 10 | .jvge .. => 11 | .jsgt8 .. => 12 | .jslt8 .. => 13 | .incjlt .. => 14
  | .call .. => 15 | .ret _ => 16 | .trap => 17
  | .addM _ _ _ m => if m == m64 then 18 else 19
  | .subM _ _ _ m => if m == m64 then 20 else 21
  | .mulM _ _ _ m => if m == m64 then 22 else 23
  | .negM .. => 24 | .notM .. => 25
  | .addI _ _ _ m => if m == m64 then 26 else 27
  | .subI _ _ _ m => if m == m64 then 28 else 29
  | .mulI _ _ _ m => if m == m64 then 30 else 31
  | .and .. => 32 | .or .. => 33 | .xor .. => 34
  | .andI .. => 35 | .orI .. => 36 | .xorI .. => 37
  | .shlM .. => 38 | .lshr .. => 39 | .ashr .. => 40 | .rotl .. => 41 | .rotr .. => 42
  | .shlI _ _ amt m => if m == m64 then (if amt == 3 then 43 else 44) else 45
  | .lshrI .. => 46 | .ashrI .. => 47 | .rotlI .. => 48 | .rotrI .. => 49
  | .mov .. => 50 | .movI .. => 51 | .cmp .. => 52 | .cmpI .. => 53
  | .select .. => 54 | .zext .. => 55 | .sext .. => 56 | .trunc .. => 57
  | .addc .. => 58 | .subb .. => 59 | .umulw .. => 60 | .smulw .. => 61
  | .udiv .. => 62 | .sdiv .. => 63 | .urem .. => 64 | .srem .. => 65
  | .udiv0 .. => 66 | .sdiv0 .. => 67
  | .clz .. => 68 | .ctz .. => 69 | .popcnt .. => 70 | .bswap .. => 71
  | .ld1 .. => 72 | .ld2 .. => 73 | .ld4 .. => 74 | .ld8 .. => 75 | .ldBool .. => 76
  | .st1 .. => 77 | .st2 .. => 78 | .st4 .. => 79 | .st8 .. => 80
  | .ld4x .. => 81 | .st4x .. => 82 | .ld1x .. => 83 | .st1x .. => 84
  | .ld8d .. => 85 | .st8d .. => 86

private def isCtrlBreak : Instr → Bool
  | .jmp _ | .call .. | .ret _ | .trap => true
  | ins => (condBranchTgt ins).isSome

private def runProfileLoop (P : Prog) (s : VM.State) (h : VM.SafeHalts P s)
    (curFn : Nat) (fnStk : List Nat)
    (steps calls rets jmps jmpFt jmpChain condBr condTaken condToJmp memOps fusedOps : UInt64)
    (fnSteps callCounts : Array UInt64) (edges : Array (List (Nat × UInt64)))
    (hasP1 hasP2 : Bool) (prevPc prevOp1 prevOp2 : Nat)
    (opCounts biCounts triCounts : Array UInt64) :
    ProfResult :=
  let pc := s.pc
  let ins := P.code.uget pc h.safeStep.hpc
  let steps' := steps + 1
  let fnSteps' := incArrU64 fnSteps curFn
  let memOps' := if isMemInstr ins then memOps + 1 else memOps
  let fusedOps' := if isFusedInstr ins then fusedOps + 1 else fusedOps
  let curOp := profOpId ins
  let opCounts' := incArrU64 opCounts curOp
  let seqOk1 := hasP1 && pc.toNat == prevPc + 1
  let biCounts' :=
    if seqOk1 then incArrU64 biCounts (prevOp1 * profNOps + curOp) else biCounts
  let triCounts' :=
    if seqOk1 && hasP2 then
      incArrU64 triCounts ((prevOp2 * profNOps + prevOp1) * profNOps + curOp)
    else triCounts
  let (calls', rets', jmps', jmpFt', jmpChain', condBr', callCounts', edges', curFn', fnStk') :=
    match ins with
    | .call fnIdx _ _ =>
      let ci := fnIdx.toNat
      (calls + 1, rets, jmps, jmpFt, jmpChain, condBr,
        incArrU64 callCounts ci, incEdges edges curFn ci, ci, curFn :: fnStk)
    | .ret _ =>
      let (nextFn, nextStk) := match fnStk with
        | [] => (curFn, [])
        | caller :: rest => (caller, rest)
      (calls, rets + 1, jmps, jmpFt, jmpChain, condBr,
        callCounts, edges, nextFn, nextStk)
    | .jmp tgt =>
      let isFt := tgt.toNat == pc.toNat + 1
      let isCh := isJmpTarget P.code tgt
      (calls, rets, jmps + 1,
        (if isFt then jmpFt + 1 else jmpFt),
        (if isCh then jmpChain + 1 else jmpChain),
        condBr, callCounts, edges, curFn, fnStk)
    | _ =>
      let isCb := (condBranchTgt ins).isSome
      (calls, rets, jmps, jmpFt, jmpChain,
        (if isCb then condBr + 1 else condBr),
        callCounts, edges, curFn, fnStk)
  match hres : VM.stepSafe P s h.safeStep with
  | .done rs _mem' =>
    { rc := rs.headD 0
      steps := steps'
      calls := calls'
      rets := rets'
      jmps := jmps'
      jmpFt := jmpFt'
      jmpChain := jmpChain'
      condBr := condBr'
      condTaken := condTaken
      condToJmp := condToJmp
      memOps := memOps'
      fusedOps := fusedOps'
      fnSteps := fnSteps'
      callCounts := callCounts'
      edges := edges'
      opCounts := opCounts'
      biCounts := biCounts'
      triCounts := triCounts' }
  | .next s' =>
    let (condTaken', condToJmp') :=
      match condBranchTgt ins with
      | some tgt =>
        let taken := s'.pc == tgt.toUSize && s'.pc != pc + 1
        let toJmp := if taken then isJmpTarget P.code tgt else false
        (if taken then condTaken + 1 else condTaken,
         if toJmp then condToJmp + 1 else condToJmp)
      | none => (condTaken, condToJmp)
    let keepSeq := !(isCtrlBreak ins) && s'.pc.toNat == pc.toNat + 1
    runProfileLoop P s' (h.next hres) curFn' fnStk'
      steps' calls' rets' jmps' jmpFt' jmpChain' condBr' condTaken' condToJmp'
      memOps' fusedOps' fnSteps' callCounts' edges'
      keepSeq (if keepSeq then seqOk1 else false) pc.toNat curOp prevOp1
      opCounts' biCounts' triCounts'
termination_by (⟨s, h⟩ : { s : VM.State // VM.SafeHalts P s })
decreasing_by exact hres

private def insertDescBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≥ key y then x :: y :: ys else y :: insertDescBy key x ys

private def sortDescBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertDescBy key x (sortDescBy key xs)

private structure FnMeta where
  name : Sym
  size : Nat
  isLeaf : Bool
  numCalls : Nat
  numLoops : Nat
  sites : Nat
  loopSites : Nat

private def collectModuleMeta (M : Module) : List FnMeta :=
  let sites := fnsCallSites M.fns
  let loopSites := fnsLoopCallSites M.fns
  M.fns.map fun fn =>
    { name := fn.name
      size := fn.size
      isLeaf := fn.isLeaf
      numCalls := fn.numCalls
      numLoops := fn.numLoops
      sites := lookupCallSite sites fn.name
      loopSites := lookupCallSite loopSites fn.name }

private def findFnMeta? (ms : List FnMeta) (nm : String) : Option FnMeta :=
  ms.find? (·.name == nm)

private def countPlanInCallers (plan : InlPlan) (callee : Sym) : Nat :=
  plan.foldl (fun acc (_, cs) => if cs.contains callee then acc + 1 else acc) 0

private def reportProfile (lbl : String) (doPrepass doSlotAlloc doFuse : Bool)
    (optNs rawCompNs slotNs fuseNs : Nat) (M : Module) (V : Verified6)
    (bs1 bs2 : ByteArray) (workBytes : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList workBytes)
    (hFit : bs1.size + bs2.size + workBytes < USize.size) : IO UInt32 := do
  let P := V.P
  let metas := collectModuleMeta M
  let planDef := policyToInlPlan (InlinePolicy.const 40) M
  let planB5 := policyToInlPlan InlinePolicy.b5 M
  let sStats := collectStaticProgStats P
  let ⟨s0, hs0⟩ ← ioBarrierEq
    (initVMState V.entryInfo (canonArgsList bs1.size bs2.size workBytes)
      (initMemRawFast bs1 bs2 workBytes))
  have hHaltsFast : VM.SafeHalts V.P
      (initVMState V.entryInfo (canonArgsList bs1.size bs2.size workBytes)
        (initMemRawFast bs1 bs2 workBytes)) := by
    rw [initMemRawFast_eq]
    exact V.hHalts bs1 bs2 workBytes hPre hFit
  let hs : VM.SafeHalts V.P s0 := hs0.symm ▸ hHaltsFast
  let curFn0 := findFnIdxByPc P.fns s0.pc
  let nFns := P.fns.size
  let zeros := Array.mk (List.replicate nFns (0 : UInt64))
  let emptyEdges := Array.mk (List.replicate nFns ([] : List (Nat × UInt64)))
  let zOp := Array.replicate profNOps (0 : UInt64)
  let zBi := Array.replicate (profNOps * profNOps) (0 : UInt64)
  let zTri := Array.replicate (profNOps * profNOps * profNOps) (0 : UInt64)
  let pr := runProfileLoop P s0 hs curFn0 [] 0 0 0 0 0 0 0 0 0 0 0 zeros zeros emptyEdges
    false false 0 0 0 zOp zBi zTri
  let tot := pr.steps.toNat
  let callsNat := pr.calls.toNat
  let compNs := optNs + rawCompNs + slotNs + fuseNs
  IO.println (s!"PROFILE {lbl}: rc={pr.rc} prepass={doPrepass} " ++
    s!"slot_alloc={doSlotAlloc} fused={doFuse}")
  IO.println (s!"  compile_ms={fmtMs compNs} " ++
    s!"(opt={fmtMs optNs} raw={fmtMs rawCompNs} slot={fmtMs slotNs} fuse={fmtMs fuseNs})")
  IO.println (s!"  static: mod_fns={M.fns.length} prog_fns={P.fns.size} ins={sStats.ins} " ++
    s!"jmp={sStats.jmps} ({fmtPct sStats.jmps sStats.ins}, ft={sStats.jmpFt}, " ++
    s!"chain={sStats.jmpChain}) cond={sStats.condBr} (ft={sStats.condFt}, " ++
    s!"to_jmp={sStats.condToJmp}) call={sStats.calls} ret={sStats.rets} " ++
    s!"mem={sStats.memOps} fused={sStats.fusedOps}")
  IO.println s!"  static_plans: const40_callers={planDef.length} b5_callers={planB5.length}"
  IO.println (s!"  dynamic: dispatches={tot} calls={callsNat} ({fmtPct callsNat tot}) " ++
    s!"rets={pr.rets} ({fmtPct pr.rets.toNat tot}) " ++
    s!"jmps={pr.jmps} ({fmtPct pr.jmps.toNat tot}, " ++
    s!"ft={pr.jmpFt} [{fmtPct pr.jmpFt.toNat tot}], " ++
    s!"chain={pr.jmpChain} [{fmtPct pr.jmpChain.toNat tot}]) " ++
    s!"cond={pr.condBr} ({fmtPct pr.condBr.toNat tot}, taken={pr.condTaken}, " ++
    s!"to_jmp={pr.condToJmp}) mem={pr.memOps} ({fmtPct pr.memOps.toNat tot}) " ++
    s!"fused={pr.fusedOps} ({fmtPct pr.fusedOps.toNat tot})")
  let opRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps] do
      let c := (arrU64At pr.opCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_opcodes:"
  for (opId, cnt) in opRows.take 25 do
    IO.println s!"    {profOpNames.getD opId "?"}: {cnt} ({fmtPct cnt tot})"
  let biRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps * profNOps] do
      let c := (arrU64At pr.biCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_2op:"
  for (idx, cnt) in biRows.take 25 do
    let a := idx / profNOps
    let b := idx % profNOps
    let nmA := profOpNames.getD a "?"
    let nmB := profOpNames.getD b "?"
    IO.println s!"    {nmA} -> {nmB}: {cnt} ({fmtPct cnt tot})"
  let triRows := sortDescBy (·.2) (Id.run do
    let mut rows : List (Nat × Nat) := []
    for i in [:profNOps * profNOps * profNOps] do
      let c := (arrU64At pr.triCounts i).toNat
      if c > 0 then rows := (i, c) :: rows
    return rows)
  IO.println "  top_3op:"
  for (idx, cnt) in triRows.take 25 do
    let ab := idx / profNOps
    let c := idx % profNOps
    let a := ab / profNOps
    let b := ab % profNOps
    let nmA := profOpNames.getD a "?"
    let nmB := profOpNames.getD b "?"
    let nmC := profOpNames.getD c "?"
    IO.println s!"    {nmA} -> {nmB} -> {nmC}: {cnt} ({fmtPct cnt tot})"
  let fnRows := (List.range nFns).filterMap fun i =>
    let dc := (arrU64At pr.callCounts i).toNat
    let ds := (arrU64At pr.fnSteps i).toNat
    if dc > 0 || ds > 0 then some (i, dc, ds) else none
  let topCallees := sortDescBy (fun (_, dc, ds) => dc * 1000000000 + ds) fnRows |>.take 40
  IO.println "  top_fns (by dyn_calls then self_steps):"
  for (i, dc, ds) in topCallees do
    let nm := P.fnNames[i]?.getD "?"
    let fi := P.fns[i]!
    let metaStr := match findFnMeta? metas nm with
      | some m =>
        let defC := countPlanInCallers planDef nm
        let b5C := countPlanInCallers planB5 nm
        s!"ir={m.size} leaf={m.isLeaf} loops={m.numLoops} scalls={m.numCalls} " ++
          s!"sites={m.sites}(lp={m.loopSites}) def40={defC} b5={b5C}"
      | none => "ir=?"
    let avgSteps := if dc == 0 then 0 else ds / dc
    IO.println (s!"    [{i}] {nm}: calls={dc} ({fmtPct dc callsNat}) " ++
      s!"self_steps={ds} ({fmtPct ds tot}) avg_steps={avgSteps} " ++
      s!"codeLen={fi.codeLen} slots={fi.numSlots} {metaStr}")
  let mut allEdges : List (Nat × Nat × Nat) := []
  for caller in [:nFns] do
    for (callee, cnt) in pr.edges[caller]! do
      allEdges := (caller, callee, cnt.toNat) :: allEdges
  let topEdges := sortDescBy (fun (_, _, cnt) => cnt) allEdges |>.take 40
  IO.println "  top_edges (caller -> callee):"
  for (caller, callee, cnt) in topEdges do
    let crNm := P.fnNames[caller]?.getD "?"
    let ceNm := P.fnNames[callee]?.getD "?"
    let crIr := (findFnMeta? metas crNm).map (·.size) |>.getD 0
    let ceMeta := findFnMeta? metas ceNm
    let ceIr := ceMeta.map (·.size) |>.getD 0
    let ceLeaf := ceMeta.map (·.isLeaf) |>.getD false
    let inD := (planFor planDef crNm).contains ceNm
    let inB := (planFor planB5 crNm).contains ceNm
    IO.println (s!"    {crNm}(ir={crIr}) -> {ceNm}(ir={ceIr},leaf={ceLeaf}): " ++
      s!"calls={cnt} ({fmtPct cnt callsNat}) def40={inD} b5={inB}")
  return 0

private def runProfileCmd (doPrepass doSlotAlloc doFuse doParallel : Bool)
    (inlMode : String) (args : List String) : IO UInt32 := do
  match args with
  | "lrat" :: rest =>
    let cfg ← match parseLratArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
      | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
      | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
      | _, _ => IO.eprintln "ERROR: lrat requires both --cnf and --lrat"; return 2
    let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode lratBytesModule
      lratFiPlan lratBytes_verified6 (by intros; trivial)
      lratBytesOptNoInl_verified6 (by intros; trivial)
      lratBytesOpt_verified6 (by intros; trivial)
      "lratBytesModule" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : cnf.size + prf.size + workBytes < USize.size then
          reportProfile s!"lrat(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs lratBytesModule V cnf prf workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: lrat buffer exceeds USize.size"; return 1
  | "arisca" :: rest =>
    let cfg ← match parseAriscaArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let (aig, art) ← match cfg.aigPath, cfg.artPath with
      | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
      | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
      | _, _ => IO.eprintln "ERROR: arisca requires both --aig and --art"; return 2
    let bs1 := ariscaFiInput1 aig
    let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode ariscaFiMod
      ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
      ariscaFiOptNoInl_verified6 (by intros; trivial)
      ariscaFiOpt_verified6 (by intros; trivial)
      "ariscaFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + art.size + workBytes < USize.size then
          reportProfile s!"arisca(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs ariscaFiMod V bs1 art workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: arisca buffer exceeds USize.size"; return 1
  | "bv" :: rest =>
    let cfg ← match parseBvArgs rest {} with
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
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode bvFiConcreteMod
      bvFiPlan bvFi_verified6 (by intros; trivial)
      bvFiOptNoInl_verified6 (by intros; trivial)
      bvFiOpt_verified6 (by intros; trivial)
      "bvFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + bs2.size + workBytes < USize.size then
          reportProfile s!"bv(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs bvFiConcreteMod V bs1 bs2 workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: bv buffer exceeds USize.size"; return 1
  | "kissat" :: rest =>
    let cfg ← match parseKissatArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let path ← match cfg.cnfPaths with
      | p :: _ => pure p
      | [] => IO.eprintln "ERROR: profile kissat requires a .cnf path"; return 2
    let cnf ← IO.FS.readBinFile path
    let bs1 := kissatFiInput1 cfg.fuel cnf
    let bs2 := ByteArray.empty
    withPreparedKissat doPrepass doSlotAlloc doFuse doParallel false
      (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
          reportProfile s!"kissat:{path}" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs kissatFiMod V bs1 bs2 cfg.workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: kissat buffer exceeds USize.size"; return 1
  | other :: _ =>
    IO.eprintln s!"ERROR: profile: unknown target '{other}' (expected lrat|arisca|bv|kissat)"
    return 2
  | [] =>
    IO.eprintln "ERROR: profile requires a target (lrat|arisca|bv|kissat)"
    return 2

private def usageText : String :=
  "usage: fastinterp_bench [--no-prepass | --prepass] " ++
  "[--inl-tuned | --inl-def40 | --inl-b5 | --inl-none]\n" ++
  "       [--no-slot-alloc | --slot-alloc] [--no-fuse | --fuse] " ++
  "[--parallel | --serial] [--no-pack64 | --pack64] [--reps <R>] <subcommand>\n" ++
  "  self-test\n" ++
  "  collatz   [--sweep] [--n <N>] [--fuel <F>] [--iters <K>]\n" ++
  "  uf        [--mode call|inline] [--n <N>] [--rounds <R>] [--iters <K>]\n" ++
  "  lrat      [--cnf <f> --lrat <f>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  arisca    [--aig <f> --art <f>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  bv        [--prog <f>] [--fuel <F>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  cec       [--prob <f> --hints <f>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  bignum    [--case <name>] [--iters <K>]\n" ++
  "  kissat    [--work-mib <M> | --work-bytes <B>] [--fuel <F>] [--iters <K>]\n" ++
  "            [--check-model | --no-check-model] <cnf-file>...\n" ++
  "  profile   <lrat|arisca|bv|kissat> [target-args]"

private structure ModeFlags where
  doPrepass : Bool := true
  doSlotAlloc : Bool := true
  doFuse : Bool := true
  doParallel : Bool := true
  doPack64 : Bool := true
  inlMode : String := "tuned"
  reps : Nat := 1

private def extractModeFlags : List String → ModeFlags → List String → ModeFlags × List String
  | [], m, acc => (m, acc.reverse)
  | "--no-prepass" :: r, m, a => extractModeFlags r { m with doPrepass := false } a
  | "--prepass" :: r, m, a => extractModeFlags r { m with doPrepass := true } a
  | "--no-slot-alloc" :: r, m, a => extractModeFlags r { m with doSlotAlloc := false } a
  | "--slot-alloc" :: r, m, a => extractModeFlags r { m with doSlotAlloc := true } a
  | "--no-fuse" :: r, m, a => extractModeFlags r { m with doFuse := false } a
  | "--fuse" :: r, m, a => extractModeFlags r { m with doFuse := true } a
  | "--serial" :: r, m, a => extractModeFlags r { m with doParallel := false } a
  | "--parallel" :: r, m, a => extractModeFlags r { m with doParallel := true } a
  | "--no-pack64" :: r, m, a => extractModeFlags r { m with doPack64 := false } a
  | "--pack64" :: r, m, a => extractModeFlags r { m with doPack64 := true } a
  | "--inl-none" :: r, m, a => extractModeFlags r { m with inlMode := "none" } a
  | "--inl-def40" :: r, m, a => extractModeFlags r { m with inlMode := "def40" } a
  | "--inl-b5" :: r, m, a => extractModeFlags r { m with inlMode := "b5" } a
  | "--inl-tuned" :: r, m, a => extractModeFlags r { m with inlMode := "tuned" } a
  | "--reps" :: v :: r, m, a =>
    extractModeFlags r { m with reps := max 1 (v.toNat?.getD 1) } a
  | x :: r, m, a => extractModeFlags r m (x :: a)

private def runMain (args : List String) : IO UInt32 := do
  let (m, restArgs) := extractModeFlags args {} []
  match restArgs with
  | [] | ["-h"] | ["--help"] => IO.println usageText; return 0
  | "self-test" :: [] =>
    runSelfTest m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode
  | "self-test" :: bad :: _ =>
    IO.eprintln s!"ERROR: self-test: unexpected argument '{bad}'"; return 2
  | "collatz" :: r =>
    runCollatzCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.reps r
  | "uf" :: r =>
    runUfCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode m.reps r
  | "lrat" :: r =>
    runLratCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode m.reps r
  | "arisca" :: r =>
    runAriscaCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode m.reps r
  | "bv" :: r =>
    runBvCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode m.reps r
  | "cec" :: r =>
    runCecCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.inlMode m.reps r
  | "bignum" :: r =>
    runBigNumCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.reps r
  | "kissat" :: r =>
    runKissatCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.doPack64 m.reps r
  | "profile" :: r =>
    runProfileCmd m.doPrepass m.doSlotAlloc m.doFuse m.doParallel m.inlMode r
  | cmd :: _ =>
    IO.eprintln s!"ERROR: unknown subcommand '{cmd}'"; IO.eprintln usageText; return 2

end LeanQbe.T.FastInterp.BenchMain

/-- Standalone executable entrypoint for `fastinterp_bench`. -/
public def main (args : List String) : IO UInt32 :=
  LeanQbe.T.FastInterp.BenchMain.runMain args
