/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Wf
import LeanQbe.T.WfLemmas
import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.CompileSound
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Cell
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.Cell
meta import LeanQbe.T.Logic.FrameCalc.Std.Bytes
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Shared Arch-Free SA-2 C0 & C++0 `.memOnly` Local Struct/Array Module & WP Proofs

Compiles genuine C0 (`c0_sa2_arr_struct`: stack array `u64 arr[4] = {0}` + `>8B` `struct Quad64`
passed by pointer/decayed array to `static inline` helper + compound field assignment) and C++0
(`cpp0_sa2_memonly_raii`: `>7`-field `64B` `.memOnly` class `Big8Acc` + `const Big8Acc &` reference
ABI + local array `u64 slot[1]` + inner-scope `.memOnly` fixed-array RAII guard `ArrGuard` running
`~ArrGuard()` before inner `Expr.stackalloc` frame reclamation) onto verified `Expr.stackalloc`,
and proves `Func.Wf`, `Func.wp` (`m' = m`: caller memory preserved & all stack allocations
reclaimed), `ModuleOk`, `QbeUnit`, `QbeCallSpec`, and `NativeProc` (`<= std3`, `0` ISA imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Common.StackallocC0Sa2Common

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open FC.Head
open scoped LeanQbe.T.FC

/-! ## 1. C0 `.memOnly` Stack Array & `>8B` Local Struct (`c0_decl!`) -/

run_cmd elabC0Module (some `c0_sa2) (forceExpose := true) (emitWf := true) (pruneInline := true) "
struct Quad64 {
  u64 a;
  u64 b;
  u64 c;
  u64 d;
};

static inline void quad_fill(struct Quad64 * q, const u64 * arr, u64 seed) {
  q->a = arr[0] + seed;
  q->b = arr[1] + 2ULL;
  q->c = arr[2] + 3ULL;
  q->d = arr[3];
}

u64 c0_sa2_arr_struct(u64 x) {
  u64 arr[4] = {0};
  arr[0] = x;
  arr[1] = x * 2ULL;
  arr[2] = 10ULL;
  struct Quad64 q = {0};
  quad_fill(&q, arr, 5ULL);
  q.d += 7ULL;
  return q.a + q.b + q.c + q.d;
}
"

/-! ## 2. C++0 `.memOnly` `>7`-Field Class, Local Array, & Scoped RAII Guard (`cpp0_decl!`) -/

run_cmd
  elabCpp0Module (some `cpp0_sa2) (forceExpose := true) (emitWf := true) (pruneInline := true) "
class Big8Acc {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
public:
  inline Big8Acc(u64 base)
    : f0(base), f1(1ULL), f2(2ULL), f3(3ULL),
      f4(4ULL), f5(5ULL), f6(6ULL), f7(7ULL) {}
  inline void bump_ends(u64 d) {
    f0 += d;
    f7 += d;
  }
  inline u64 total(void) const {
    return f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7;
  }
};

class ArrGuard {
  u64 * m_target;
  u64 m_buf[2];
public:
  inline ArrGuard(u64 * tgt, u64 v) : m_target(tgt) {
    m_buf[0] = v;
    m_buf[1] = 9ULL;
    *m_target = m_buf[0];
  }
  inline ~ArrGuard() {
    *m_target += m_buf[1];
  }
};

static inline u64 read_big_const_ref(const Big8Acc & r) {
  return r.total();
}

extern \"C\" u64 cpp0_sa2_memonly_raii(u64 x) {
  Big8Acc acc(x);
  u64 slot[1] = {0};
  {
    ArrGuard g(&slot[0], x);
    acc.bump_ends(3ULL);
  }
  return read_big_const_ref(acc) + slot[0];
}
"

@[expose] public section

def sa2C0Fn : Fn := c0_sa2_arr_struct
def sa2Cpp0Fn : Fn := cpp0_sa2_memonly_raii

def sa2Mod : Module := ⟨[sa2C0Fn, sa2Cpp0Fn], [], [], []⟩

def sa2Env : Env
  | "c0_sa2_arr_struct", [.bits 64], [.bits 64] =>
    fun (x, ()) m Q _ => Q (3#64 * x + 27#64, ()) m
  | "cpp0_sa2_memonly_raii", [.bits 64], [.bits 64] =>
    fun (x, ()) m Q _ => Q (2#64 * x + 43#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

def sa2Abi (x : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm x]

def sa2Dom (x : UInt64) : NativeDom :=
  nativeArenaDom (sa2Abi x)

def sa2C0Post (x : UInt64) : NativePost :=
  fun _ obs => obs.rc = 3#64 * x.toBitVec + 27#64 ∧ obs.outs = #[]

def sa2Cpp0Post (x : UInt64) : NativePost :=
  fun _ obs => obs.rc = 2#64 * x.toBitVec + 43#64 ∧ obs.outs = #[]

abbrev sa2Exports : List Sym := ["c0_sa2_arr_struct", "cpp0_sa2_memonly_raii"]

end

public theorem sa2Dom_empty (x : UInt64) : sa2Dom x #[] = true := rfl
public theorem sa2C0_wf : sa2C0Fn.Wf := c0_sa2_arr_struct_wf
public theorem sa2Cpp0_wf : sa2Cpp0Fn.Wf := cpp0_sa2_memonly_raii_wf
public theorem sa2Mod_acyclic : sa2Mod.checkAcyclic = true := by t_kernel_rfl

private def Cells64Aux : (k : Nat) → BitVec 64 → BitVec 64 →
    Tup (fun _ => BitVec 64) (List.replicate k ()) → Mem 64 → Prop
  | 0, p, v, () => cell64 p v
  | k + 1, p, v, (v', vs) => cell64 p v ⋆ Cells64Aux k (p + 8#64) v' vs
termination_by structural k => k

private def Cells64 : (k : Nat) → BitVec 64 →
    Tup (fun _ => BitVec 64) (List.replicate k ()) → Mem 64 → Prop
  | 0, p, () => bytes p []
  | k + 1, p, (v, vs) => Cells64Aux k p v vs

private theorem bytes_to_cells64 :
    ∀ (k : Nat) {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64},
      k ≤ 16 → bs.length = 8 * k → (R ⋆ bytes p bs) m →
      ∃ vs : Tup (fun _ => BitVec 64) (List.replicate k ()), (R ⋆ Cells64 k p vs) m
  | 0, _, bs, _, _, _, hlen, hm => by
    have hbs := List.eq_nil_of_length_eq_zero hlen; subst hbs; exact ⟨(), hm⟩
  | 1, p, bs, _, _, _, hlen, hm =>
    ⟨(BitVec.ofInt 64 (Int.ofBytes bs), ()),
      Std.ExtHashMap.sep_mono (fun _ h => h) (FC.cell64_of_bytes p bs hlen) hm⟩
  | k + 2, p, bs, R, m, _, hlen, hm => by
    have hsplit := FC.bytes_prefix p bs 8 (by omega) (by omega)
    have ht : (bs.take 8).length = 8 := List.length_take_of_le (by omega)
    have hd : (bs.drop 8).length = 8 * (k + 1) := by rw [List.length_drop]; omega
    rw [hsplit] at hm
    have hm1 : ((R ⋆ cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8)))) ⋆
        bytes (p + 8#64) (bs.drop 8)) m := by
      sep_frame hm using [FC.cell64_of_bytes p (bs.take 8) ht]
    obtain ⟨vs, hm2⟩ := bytes_to_cells64 (k + 1) (by omega) hd hm1
    refine ⟨(BitVec.ofInt 64 (Int.ofBytes (bs.take 8)), vs), ?_⟩
    show (R ⋆ (cell64 p _ ⋆ Cells64 (k + 1) (p + 8#64) vs)) m; fperm hm2

private theorem cells64_to_bytes :
    ∀ (k : Nat) {p : BitVec 64}
      (vs : Tup (fun _ => BitVec 64) (List.replicate k ()))
      {R : Mem 64 → Prop} {m : Mem 64},
      k ≤ 16 → (R ⋆ Cells64 k p vs) m →
      ∃ bs : List UInt8, bs.length = 8 * k ∧ (R ⋆ bytes p bs) m
  | 0, _, (), _, _, _, hm => ⟨[], rfl, hm⟩
  | 1, _, (v, ()), _, _, _, hm => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hm⟩
  | k + 2, p, (v, vs), R, m, _, hm => by
    have hm0 : (R ⋆ (cell64 p v ⋆ Cells64 (k + 1) (p + 8#64) vs)) m := hm
    have hm1 : ((R ⋆ bytes p (Int.toBytes 8 v.toInt)) ⋆ Cells64 (k + 1) (p + 8#64) vs) m := by
      fperm [cell64, bytes] hm0
    obtain ⟨bsRest, hlenR, hm2⟩ := cells64_to_bytes (k + 1) vs (by omega) hm1
    refine ⟨Int.toBytes 8 v.toInt ++ bsRest, by simp [Int.toBytes_length, hlenR]; omega, ?_⟩
    have hm3 : (R ⋆ (bytes p (Int.toBytes 8 v.toInt) ⋆ bytes (p + 8#64) bsRest)) m := by
      fperm hm2
    exact Std.ExtHashMap.sep_mono (fun _ h => h)
      (FC.bytes_append_imp_len p (Int.toBytes 8 v.toInt) bsRest 8
        (Int.toBytes_length 8 v.toInt) (by simp [Int.toBytes_length, hlenR]; omega)) hm3

private theorem reclaim_cells64 (k : Nat) {p : BitVec 64}
    (vs : Tup (fun _ => BitVec 64) (List.replicate k ()))
    {H' Goal : Mem 64 → Prop} {m_out : Mem 64}
    (hle : k ≤ 16) (hm : (H' ⋆ Cells64 k p vs) m_out)
    (hcont : ∀ m', H' m' → Goal m') :
    ∃ m', (Eq m' ⋆ region p (8 * k)) m_out ∧ Goal m' := by
  obtain ⟨bs, hlen, hmb⟩ := cells64_to_bytes k vs hle hm
  exact reclaim_memOnly_frame hmb hlen hcont

public theorem sa2C0_wp (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (3#64 * x + 27#64, ()) m) :
    Func.wp Γ sa2C0Fn.body (x, ()) m Q X := by
  dsimp only [Func.wp, sa2C0Fn, c0_sa2_arr_struct, c0_sa2_arr_struct_body]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pArr bsArr _ hlenArr m1 hm1 doneArr hdoneArr
  obtain ⟨⟨a0, a1, a2, a3, ⟨⟩⟩, hmArr⟩ := bytes_to_cells64 4 (by decide) hlenArr hm1
  clear hm1; dsimp only [Cells64, Cells64Aux] at hmArr
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      refine head_wp_stackalloc (size := 32) (align := 8)
        (by assumption) (checkStackAllocOk_iff.mp rfl) ?_
      intro pQ bsQ _ hlenQ m2 hm2 doneQ hdoneQ
      obtain ⟨⟨q0, q1, q2, q3, ⟨⟩⟩, hmQ⟩ := bytes_to_cells64 4 (by decide) hlenQ hm2
      clear hm2; dsimp only [Cells64, Cells64Aux] at hmQ
      sym =>
        fsteps
        tactic =>
          rename_i mOut hmOut
          refine reclaim_cells64 4 (x + 5#64, x * 2#64 + 2#64, 13#64, 7#64, ())
            (H' := Eq m ⋆ Cells64 4 pArr (x, x * 2#64, 10#64, 0#64, ())) (m_out := mOut)
            (by decide) (by
              dsimp only [Cells64, Cells64Aux]
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmOut ⊢
              fperm hmOut) ?_
          intro m3 hm3; apply hdoneArr
          refine reclaim_cells64 4 (x, x * 2#64, 10#64, 0#64, ()) (H' := Eq m) (by decide) hm3 ?_
          intro m4 hm4; subst hm4; dsimp only [wp, vals, Arg.val]
          have hres : x + 5#64 + (x * 2#64 + 2#64) + 13#64 + 7#64 = 3#64 * x + 27#64 := by
            wnf_omega
          simpa [hres] using hQ

public theorem sa2Cpp0_wp (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (2#64 * x + 43#64, ()) m) :
    Func.wp Γ sa2Cpp0Fn.body (x, ()) m Q X := by
  dsimp only [Func.wp, sa2Cpp0Fn, cpp0_sa2_memonly_raii, cpp0_sa2_memonly_raii_body]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pAcc bsAcc _ hlenAcc m1 hm1 doneAcc hdoneAcc
  obtain ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, ⟨⟩⟩, hmAcc⟩ :=
    bytes_to_cells64 8 (by decide) hlenAcc hm1
  clear hm1; dsimp only [Cells64, Cells64Aux] at hmAcc
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    tactic =>
      refine head_wp_stackalloc (size := 8) (align := 8)
        (by assumption) (checkStackAllocOk_iff.mp rfl) ?_
      intro pSlot bsSlot _ hlenSlot m2 hm2 doneSlot hdoneSlot
      obtain ⟨⟨s0, ⟨⟩⟩, hmSlot⟩ := bytes_to_cells64 1 (by decide) hlenSlot hm2
      clear hm2; dsimp only [Cells64, Cells64Aux] at hmSlot
      sym =>
        fstep
        tactic =>
          refine head_wp_stackalloc (size := 24) (align := 8)
            (by assumption) (checkStackAllocOk_iff.mp rfl) ?_
          intro pG bsG _ hlenG m3 hm3 doneG hdoneG
          obtain ⟨⟨g0, g1, g2, ⟨⟩⟩, hmG⟩ := bytes_to_cells64 3 (by decide) hlenG hm3
          clear hm3; dsimp only [Cells64, Cells64Aux] at hmG
          sym =>
            fsteps
            tactic =>
              rename_i mOut1 hmOut1
              refine reclaim_cells64 3 (pSlot, x, 9#64, ())
                (H' := Eq m ⋆
                  Cells64 8 pAcc (x + 3#64, 1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 10#64, ()) ⋆
                  Cells64 1 pSlot (x + 9#64, ())) (m_out := mOut1)
                (by decide) (by
                  dsimp only [Cells64, Cells64Aux]
                  simp only [BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd] at hmOut1 ⊢
                  fperm hmOut1) ?_
              intro m4 hm4; dsimp only [Cells64, Cells64Aux] at hm4
              sym =>
                fsteps
                tactic =>
                  refine reclaim_cells64 1 (x + 9#64, ())
                    (H' := Eq m ⋆
                      Cells64 8 pAcc (x + 3#64, 1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 10#64, ()))
                    (m_out := m4) (by decide) (by
                      dsimp only [Cells64, Cells64Aux]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm4 ⊢
                      fperm hm4) ?_
                  intro m5 hm5; apply hdoneAcc
                  refine reclaim_cells64 8
                    (x + 3#64, 1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 10#64, ())
                    (H' := Eq m) (by decide) hm5 ?_
                  intro m6 hm6; subst hm6; dsimp only [wp, vals, Arg.val]
                  have hres : (x + 3#64 + 1#64 + 2#64 + 3#64 + 4#64 + 5#64 + 6#64 + 10#64) +
                      (x + 9#64) = 2#64 * x + 43#64 := by wnf_omega
                  simpa [hres] using hQ

public theorem sa2Mod_moduleOk : ModuleOk sa2Env sa2Mod := by
  refine Module.moduleOk_of_checkAcyclic sa2Mod_acyclic ?_ ?_
  · intro fn hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact sa2C0_wf
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact sa2Cpp0_wf
      · nomatch hmem
  · intro fn hmem xs m Q X hspec
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases xs with ⟨x, ⟨⟩⟩
      exact sa2C0_wp sa2Env x m Q X hspec
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · rcases xs with ⟨x, ⟨⟩⟩
        exact sa2Cpp0_wp sa2Env x m Q X hspec
      · nomatch hmem

@[expose] public def sa2Unit : QbeUnit where
  mod := sa2Mod
  env := sa2Env
  modOk := sa2Mod_moduleOk

public theorem sa2C0_callSpec (x : UInt64) :
    QbeCallSpec sa2Unit "c0_sa2_arr_struct" (sa2Abi x) (sa2Dom x) (sa2C0Post x) := by
  refine ⟨sa2C0Fn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  refine sa2C0_wp sa2Env x.toBitVec m _ _ ?_
  exact ⟨#[], ArenaReadsOuts.empty, rfl, rfl⟩

public theorem sa2Cpp0_callSpec (x : UInt64) :
    QbeCallSpec sa2Unit "cpp0_sa2_memonly_raii" (sa2Abi x) (sa2Dom x) (sa2Cpp0Post x) := by
  refine ⟨sa2Cpp0Fn.body, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  refine sa2Cpp0_wp sa2Env x.toBitVec m _ _ ?_
  exact ⟨#[], ArenaReadsOuts.empty, rfl, rfl⟩

@[expose] public def sa2C0Proc (x : UInt64) : NativeProc :=
  ⟨sa2Unit, "c0_sa2_arr_struct", sa2Abi x, sa2Dom x, sa2C0Post x, sa2C0_callSpec x⟩

@[expose] public def sa2Cpp0Proc (x : UInt64) : NativeProc :=
  ⟨sa2Unit, "cpp0_sa2_memonly_raii", sa2Abi x, sa2Dom x, sa2Cpp0Post x, sa2Cpp0_callSpec x⟩

end LeanQbeTest.T.Common.StackallocC0Sa2Common
