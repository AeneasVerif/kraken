module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
open LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
open LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0

noncomputable section

private theorem vg_rd32_step {Γ : Env} (hFn : Γ.Has "vg_rd32" vgRd32Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {m : Mem 64} {ts : List Ty}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [i32] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : wp Γ Q X (k (rdU32At wmem off.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m := by
  have _ := hInv
  exact wp_call_of_spec (as := [i64, i64]) (bs := [i32]) _ k
    (hFn _ _ _ _ ⟨wmem, FullM6HdrMem c ext s ⋆ R, hoff, hw64, sep_cast hm (by ac_rfl), hk⟩)

public theorem vg_rd16_step {Γ : Env} (hFn : Γ.Has "vg_rd16" vgRd16Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {m : Mem 64} {ts : List Ty}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [i32] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : wp Γ Q X (k (rdU16At wmem off.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "vg_rd16" (Arg.var memBase, Arg.var off, ()) k) m := by
  have _ := hInv
  exact wp_call_of_spec (as := [i64, i64]) (bs := [i32]) _ k
    (hFn _ _ _ _ ⟨wmem, FullM6HdrMem c ext s ⋆ R, hoff, hw64, sep_cast hm (by ac_rfl), hk⟩)

public theorem vg_rd8_step {Γ : Env} (hFn : Γ.Has "vg_rd8" vgRd8Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {m : Mem 64} {ts : List Ty}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [i32] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m := by
  have _ := hInv
  exact wp_call_of_spec (as := [i64, i64]) (bs := [i32]) _ k
    (hFn _ _ _ _ ⟨wmem, FullM6HdrMem c ext s ⋆ R, hoff, hw64, sep_cast hm (by ac_rfl), hk⟩)

public theorem vg_wr8_step {Γ : Env} (hFn : Γ.Has "vg_wr8" vgWr8Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {v : BitVec 32}
    {m : Mem 64} {ts : List Ty} (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : ∀ wmem' m', wmem'.length = wmem.length →
      rdU8 wmem' off.toNat = { toBitVec := BitVec.truncate 8 v } →
      (∀ i < wmem.length, i ≠ off.toNat → wmem'[i]? = wmem[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) "vg_wr8" (Arg.var memBase, Arg.var off, Arg.var v, ()) k)
      m := by
  have _ := hInv
  exact wp_call_of_spec (as := [i64, i64, i32]) (bs := []) _ k
    (hFn _ _ _ _ ⟨wmem, FullM6HdrMem c ext s ⋆ R, hoff, hw64, sep_cast hm (by ac_rfl),
      fun w' m' hl hr hfr hm' => hk w' m' hl hr hfr (sep_cast hm' (by ac_rfl))⟩)

public theorem vg_wr32_step {Γ : Env} (hFn : Γ.Has "vg_wr32" vgWr32Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {v : BitVec 32}
    {m : Mem 64} {ts : List Ty} (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : ∀ wmem' m', wmem'.length = wmem.length → rdU32At wmem' off.toNat = v →
      (∀ i < wmem.length, i < off.toNat ∨ off.toNat + 4 ≤ i → wmem'[i]? = wmem[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) "vg_wr32" (Arg.var memBase, Arg.var off, Arg.var v, ()) k)
      m := by
  have _ := hInv
  exact wp_call_of_spec (as := [i64, i64, i32]) (bs := []) _ k
    (hFn _ _ _ _ ⟨wmem, FullM6HdrMem c ext s ⋆ R, hoff, hw64, sep_cast hm (by ac_rfl),
      fun w' m' hl hr hfr hm' => hk w' m' hl hr hfr (sep_cast hm' (by ac_rfl))⟩)

public theorem vg_popcnt32_step {Γ : Env} (hFn : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {x : BitVec 32} {m : Mem 64} {ts : List Ty} {k : Tup Val [i32] → Expr Val Cont ts}
    {Q : Post ts} {X : XPost} (hk : wp Γ Q X (k (swarPopcnt32 x, ())) m) :
    wp Γ Q X (Expr.call (as := [i32]) "vg_popcnt32" (Arg.var x, ()) k) m :=
  wp_call_of_spec (as := [i32]) (bs := [i32]) _ k (hFn _ _ _ _ hk)

public theorem vg_full_has_bin_step {Γ : Env} (hFn : Γ.Has "kissat_has_binary" fullHasBinSpec)
    {c F0 F_cur ext s wmem R} {memBase : BitVec 64} {la lb : BitVec 32}
    {m : Mem 64} {ts : List Ty} (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [Ty.bool] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : ∀ ok : Bool, (ok = true → la.toNat < 2 * s.core.cur_vars ∧
      lb.toNat < 2 * s.core.cur_vars ∧ la ≠ lb ∧ la ≠ lb ^^^ 1#32 ∧
      (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
        (Kissat.Ref.cnfClause [la.toNat, lb.toNat])) →
      wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) "kissat_has_binary"
        (Arg.var c.hdr, Arg.var la, Arg.var lb, ()) k) m := by
  have hm' : (FullMem c s ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
    unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
  exact wp_call_of_spec (as := [i64, i32, i32]) (bs := [Ty.bool]) _ k
    (hFn _ _ _ _ ⟨c, F0, F_cur, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R,
      rfl, hInv.sparseW.1, ⟨s.core.oom, hInv.sparseW.2.1⟩, hm', hk⟩)

public theorem vg_full_has_ternary_step {Γ : Env}
    (hFn : Γ.Has "kissat_has_ternary" fullHasTernarySpec)
    {c F0 F_cur ext s wmem R} {memBase : BitVec 64} {la lb lc : BitVec 32}
    {m : Mem 64} {ts : List Ty} (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hLev : s.core.cur_level = 0) (hla : la.toNat < 2 * s.core.cur_vars)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [Ty.bool] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : ∀ ok : Bool, (ok = true → la ≠ lb → la ≠ lc → lb ≠ lc →
      (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
        (Kissat.Ref.cnfClause [la.toNat, lb.toNat, lc.toNat])) →
      wp Γ Q X (k (ok, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_has_ternary"
      (Arg.var c.hdr, Arg.var la, Arg.var lb, Arg.var lc, ()) k) m := by
  have hm' : (FullMem c s ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
    unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
  exact wp_call_of_spec (as := [i64, i32, i32, i32]) (bs := [Ty.bool]) _ k
    (hFn _ _ _ _ ⟨c, F0, F_cur, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R,
      rfl, hInv.sparseW.1, hInv.sparseW.2.1, hInv.sparseW.2.2.2.1, hLev, hla, hm', hk⟩)

private theorem store_wasmBytes_u8 (memBase : BitVec 64) (wmem : List UInt8) (i : Nat)
    (v : BitVec 8) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i < wmem.length) (hw64 : wmem.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m) :
    storeOk m i8 (memBase + BitVec.ofNat 64 i) ∧
      (wasmMemBytes memBase (wmem.set i (UInt8.ofBitVec v)) ⋆ R)
        (storeMem m i8 (memBase + BitVec.ofNat 64 i) v) := by
  have hbyte : ∀ u : BitVec 8,
      Int.toBytes (Ty.bits 8).bytes (u.toNat : Int) = [UInt8.ofBitVec u] := by
    intro u
    rw [show (Ty.bits 8).bytes = 1 from rfl, Int.toBytes]
    simp only [Int.toBytes, List.cons.injEq, and_true]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    rcases u with ⟨x, hx⟩
    simp [Int.take]
    omega
  have hbyteU : ∀ b : UInt8, Int.toBytes (Ty.bits 8).bytes (b.toNat : Int) = [b] := by
    intro b
    simpa [UInt8.ofBitVec_toBitVec] using hbyte b.toBitVec
  have h1 : wmem = wmem.take i ++ [wmem[i]] ++ wmem.drop (i + 1) := by
    simp [List.take_append_drop]
  have hlen1 : (wmem.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlen2 : (wmem.take i ++ [wmem[i]]).length + (wmem.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_drop]; omega
  have hlen12 : (wmem.take i).length + [wmem[i]].length ≤ 2 ^ 64 := by
    simp [hlen1]; omega
  have hb1 : (Eq ((Int.toBytes (Ty.bits 8).bytes (wmem[i].toNat : Int)).At
      (memBase + BitVec.ofNat 64 i)) ⋆
      (Eq ((wmem.take i).At memBase) ⋆
        Eq ((wmem.drop (i + 1)).At (memBase + BitVec.ofNat 64 (i + 1))) ⋆ R)) m := by
    have hm1 : (Eq ((wmem.take i ++ [wmem[i]] ++ wmem.drop (i + 1)).At memBase) ⋆ R) m := by
      simpa [wasmMemBytes, bytes, ← h1] using hm
    rw [eq_append_At memBase (wmem.take i ++ [wmem[i]]) (wmem.drop (i + 1)) hlen2] at hm1
    rw [eq_append_At memBase (wmem.take i) [wmem[i]] hlen12] at hm1
    rw [hbyteU (wmem[i])]
    simp only [List.length_append, List.length_cons, List.length_nil, hlen1] at hm1
    exact sep_cast hm1 (by ac_rfl)
  obtain ⟨hstOk, hm'⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hb1
  refine ⟨hstOk, ?_⟩
  rw [hbyte v] at hm'
  have hset : wmem.set i (UInt8.ofBitVec v) =
      wmem.take i ++ [UInt8.ofBitVec v] ++ wmem.drop (i + 1) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    by_cases hji : j < i
    · rw [ite_eq_right (by omega),
        List.getElem?_append_left (by simp [hlen1]; omega),
        List.getElem?_append_left (by simp [hlen1]; omega), List.getElem?_take_of_lt hji]
    · by_cases hjeq : j = i
      · subst hjeq
        rw [ite_eq_left rfl, ite_eq_left hi,
          List.getElem?_append_left (by simp [hlen1]),
          List.getElem?_append_right (by simp [hlen1])]
        simp [hlen1]
      · rw [ite_eq_right (by omega),
          List.getElem?_append_right (by simp [hlen1]; omega), List.getElem?_drop]
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
        congr 1; omega
  have hlen12' : (wmem.take i).length + [UInt8.ofBitVec v].length ≤ 2 ^ 64 := by
    simp [hlen1]; omega
  have hlen2' :
      (wmem.take i ++ [UInt8.ofBitVec v]).length + (wmem.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_drop]; omega
  have hm2 : (Eq ((wmem.take i ++ [UInt8.ofBitVec v] ++ wmem.drop (i + 1)).At memBase) ⋆ R)
      (storeMem m (Ty.bits 8) (memBase + BitVec.ofNat 64 i) v) := by
    rw [eq_append_At memBase (wmem.take i ++ [UInt8.ofBitVec v]) (wmem.drop (i + 1)) hlen2']
    rw [eq_append_At memBase (wmem.take i) [UInt8.ofBitVec v] hlen12']
    simp only [List.length_append, List.length_cons, List.length_nil, hlen1]
    exact sep_cast hm' (by ac_rfl)
  simpa [wasmMemBytes, bytes, ← hset] using hm2

private theorem base_recs_unit_sound {c F0 F_cur ext s}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLev : s.core.cur_level = 0)
    {v0 : Nat} (hv0 : v0 < s.core.cur_vars)
    {rhs : BitVec 8} (hrhs : rhs.toNat ≤ 1)
    (hslt : (s.core.vals[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8).slt 0#8 = false)
    (hne : s.core.vals[2 * v0 + (rhs.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8) :
    XorVarsSound (Kissat.Ref.cnfOfClauses F_cur) [v0] (rhs == 1#8) := by
  have hWi := hInv.sparseW.2.1
  rcases (by omega : rhs.toNat = 0 ∨ rhs.toNat = 1) with hr0 | hr1
  · have hl : 2 * v0 + 1 < 2 * s.core.cur_vars := by omega
    have hval1 : s.core.vals[2 * v0 + 1]?.getD 0#8 = 1#8 := by
      rcases hWi.vals_domain _ hl with h0 | h1 | h255
      · simp [hr0] at hne; exact absurd h0 hne
      · exact h1
      · simp [hr0] at hslt; rw [h255] at hslt; simp at hslt
    obtain ⟨idx, hidx, htrl⟩ := (hWi.vals_true_iff _ hl).1 hval1
    have hlvl0 : (s.core.lvl[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.lvl_le idx hidx; omega
    have hent := hWi.level0_sound idx hidx hlvl0
    rw [htrl] at hent
    have hrb : (rhs == 1#8) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; subst h; simp at hr0
    rw [hrb]
    intro α hα
    have hc := (Std.Sat.CNF.entails_clause_def.1 hent) α hα
    rw [← Kissat.Ref.clauseEvalVal_iff] at hc
    simp [Kissat.Ref.clauseEvalVal, Kissat.Ref.evalLitVal, Kissat.Ref.litVar,
      Kissat.Ref.litSign] at hc ⊢
    simpa [show (2 * v0 + 1) / 2 = v0 by omega] using hc
  · have hl : 2 * v0 < 2 * s.core.cur_vars := by omega
    have hval1 : s.core.vals[2 * v0]?.getD 0#8 = 1#8 := by
      rcases hWi.vals_domain _ hl with h0 | h1 | h255
      · simp [hr1] at hne; exact absurd h0 hne
      · exact h1
      · simp [hr1] at hslt; rw [h255] at hslt; simp at hslt
    obtain ⟨idx, hidx, htrl⟩ := (hWi.vals_true_iff _ hl).1 hval1
    have hlvl0 : (s.core.lvl[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
      have := hWi.lvl_le idx hidx; omega
    have hent := hWi.level0_sound idx hidx hlvl0
    rw [htrl] at hent
    have hrb : rhs = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hr1)
    rw [hrb]; simp only [beq_self_eq_true]
    intro α hα
    have hc := (Std.Sat.CNF.entails_clause_def.1 hent) α hα
    rw [← Kissat.Ref.clauseEvalVal_iff] at hc
    simp [Kissat.Ref.clauseEvalVal, Kissat.Ref.evalLitVal, Kissat.Ref.litVar,
      Kissat.Ref.litSign] at hc ⊢
    exact hc

private theorem rdU8_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) :
    rdU8 w1 off = rdU8 w2 off := by
  simp [rdU8, h off hoff]

private theorem rdU32At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off := by
  simp [rdU32At, rdU8, h off (by omega), h (off + 1) (by omega),
    h (off + 2) (by omega), h (off + 3) (by omega)]

private theorem base_rec_addr_toNat {baseOff : BitVec 64} {b nBase rowOkOff memCap : Nat}
    (offK : BitVec 64)
    (hbn : b < nBase) (hn64 : nBase < 2 ^ 64)
    (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff)
    (hbnd2 : rowOkOff + nBase ≤ memCap) (hcap : memCap < 2 ^ 32) (hk : offK.toNat ≤ 32) :
    ((baseOff + BitVec.ofNat 64 b * 32) + offK).toNat =
      baseOff.toNat + 32 * b + offK.toNat ∧
      baseOff.toNat + 32 * b + offK.toNat ≤ rowOkOff := by
  have hb64 : (BitVec.ofNat 64 b).toNat = b := by
    simp [BitVec.toNat_ofNat]
  have h32 : (32 : BitVec 64).toNat = 32 := rfl
  have hmul : (BitVec.ofNat 64 b * 32).toNat = 32 * b := by
    rw [BitVec.toNat_mul, hb64, h32, Nat.mod_eq_of_lt (by omega)]; omega
  have hrec : (baseOff + BitVec.ofNat 64 b * 32).toNat = baseOff.toNat + 32 * b := by
    rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hrec, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem base_rec_base_toNat {baseOff : BitVec 64} {b nBase rowOkOff memCap : Nat}
    (hbn : b < nBase) (hn64 : nBase < 2 ^ 64)
    (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff)
    (hbnd2 : rowOkOff + nBase ≤ memCap) (hcap : memCap < 2 ^ 32) :
    (baseOff + BitVec.ofNat 64 b * 32).toNat = baseOff.toNat + 32 * b ∧
      baseOff.toNat + 32 * b + 1 ≤ rowOkOff := by
  have h := base_rec_addr_toNat 0 hbn hn64 hbnd1 hbnd2 hcap (by decide)
  exact ⟨by simpa using h.1, by omega⟩

private theorem base_rec_wf_congr {w1 w2 : List UInt8} {baseOff bound curVars b : Nat}
    {vals : List (BitVec 8)}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hbound : baseOff + 32 * b + 32 ≤ bound)
    (hwf : BaseRecWf w2 baseOff curVars vals b) :
    BaseRecWf w1 baseOff curVars vals b ∧
      baseRecKind w1 baseOff b = baseRecKind w2 baseOff b ∧
      baseRecK w1 baseOff b = baseRecK w2 baseOff b ∧
      baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b ∧
      baseRecVars w1 baseOff b = baseRecVars w2 baseOff b := by
  have hknd : baseRecKind w1 baseOff b = baseRecKind w2 baseOff b := by
    simp [baseRecKind, rdU8_eq_of_lt h (by omega : baseOff + 32 * b < bound)]
  have hk : baseRecK w1 baseOff b = baseRecK w2 baseOff b := by
    simp [baseRecK, rdU8_eq_of_lt h (by omega : baseOff + 32 * b + 1 < bound)]
  have hrhs : baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b := by
    simp [baseRecRhs, rdU8_eq_of_lt h (by omega : baseOff + 32 * b + 2 < bound)]
  have hk5 : baseRecK w2 baseOff b ≤ 5 := by
    rcases hwf with ⟨_, hw⟩
    split at hw
    · omega
    · rcases hw.1 with ⟨_, h2⟩ | ⟨_, _, h5⟩ <;> omega
  have hvars : baseRecVars w1 baseOff b = baseRecVars w2 baseOff b := by
    simp only [baseRecVars, show (rdU8 w1 (baseOff + 32 * b + 1)).toNat = baseRecK w1 baseOff b
      from rfl, hk]
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hkt : baseRecK w2 baseOff b ≤ 5 := hk5
    rw [rdU32At_eq_of_lt h (by omega)]
  have hwf1 : BaseRecWf w1 baseOff curVars vals b := by
    unfold BaseRecWf at hwf ⊢
    dsimp only at hwf ⊢
    rw [hknd, hk, hrhs, hvars]
    by_cases hk1 : baseRecKind w2 baseOff b = 1
    · rw [ite_eq_left hk1] at hwf ⊢
      simpa [rdU32At_eq_of_lt h (by omega : baseOff + 32 * b + 12 + 4 ≤ bound)] using hwf
    · rw [ite_eq_right hk1] at hwf ⊢
      exact hwf
  exact ⟨hwf1, hknd, hk, hrhs, hvars⟩

private theorem base_recs_set_checked {wmem : List UInt8} {baseOff rowOkOff nBase b : Nat}
    {F_cur : List (List Nat)} {curVars : Nat} {vals : List (BitVec 8)} {v : BitVec 8}
    (hbn : b < nBase) (hbnd1 : baseOff + 32 * nBase ≤ rowOkOff)
    (hlen : rowOkOff + b < wmem.length)
    (hchk : BaseRecsChecked wmem baseOff rowOkOff b F_cur curVars vals)
    (hwf : BaseRecWf wmem baseOff curVars vals b)
    (hunit : baseRecKind wmem baseOff b = 1 →
      v = 1#8 ∧ XorVarsSound (Kissat.Ref.cnfOfClauses F_cur) (baseRecVars wmem baseOff b)
        (baseRecRhs wmem baseOff b == 1#8))
    (hother : baseRecKind wmem baseOff b ≠ 1 → v = 0#8) :
    BaseRecsChecked (wmem.set (rowOkOff + b) (UInt8.ofBitVec v))
      baseOff rowOkOff (b + 1) F_cur curVars vals := by
  let w' := wmem.set (rowOkOff + b) (UInt8.ofBitVec v)
  have hlt : ∀ i < rowOkOff, w'[i]? = wmem[i]? := by
    intro i hi; simp [w', List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]
  intro j hj
  have hjb : baseOff + 32 * j + 32 ≤ rowOkOff := by omega
  by_cases hjeq : j < b
  · obtain ⟨hwf0, hok1, hok2⟩ := hchk j hjeq
    obtain ⟨hwf1, hknd, _, hrhs, hvars⟩ := base_rec_wf_congr hlt hjb hwf0
    have hrd : rdU8 w' (rowOkOff + j) = rdU8 wmem (rowOkOff + j) := by
      simp [rdU8, w', List.getElem?_set_ne (by omega : rowOkOff + b ≠ rowOkOff + j)]
    refine ⟨hwf1, fun h1 => ?_, fun hne => ?_⟩
    · rw [hknd] at h1; rw [hrd, hvars, hrhs]; exact hok1 h1
    · rw [hknd] at hne; rw [hrd]; exact hok2 hne
  · have hjb' : j = b := by omega
    subst hjb'
    obtain ⟨hwf1, hknd, _, hrhs, hvars⟩ := base_rec_wf_congr hlt hjb hwf
    have hrd : (rdU8 w' (rowOkOff + j)).toNat = v.toNat := by
      simp [rdU8, w', hlen]
    refine ⟨hwf1, fun h1 => ?_, fun hne => ?_⟩
    · rw [hknd] at h1
      obtain ⟨hv, hxs⟩ := hunit h1
      dsimp only [w'] at hvars hrhs
      rw [hv] at hvars hrhs
      rw [hrd, hv, hvars, hrhs]
      exact ⟨rfl, hxs⟩
    · rw [hknd] at hne
      have hv := hother hne
      rw [hrd, hv]; rfl

private theorem pairwise_range_snoc {f : Nat → Nat} {k : Nat}
    (hp : List.Pairwise (· < ·) (List.map f (List.range k)))
    (hlt : ∀ t < k, f t < f k) :
    List.Pairwise (· < ·) (List.map f (List.range (k + 1))) := by
  rw [List.range_succ, List.map_append, List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx hy
  rcases hx with ⟨t, ht, rfl⟩
  rcases hy with ⟨_, rfl, rfl⟩
  exact hlt t ht

private theorem bitvec_shl1_to64 (v : BitVec 32) (hv : v.toNat < 2 ^ 31) :
    BitVec.setWidth 64 (v <<< 1) = BitVec.ofNat 64 (2 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem bitvec_shl1_or_xor1 (v0 : BitVec 32) (rhs : UInt8)
    (hv0 : v0.toNat < 2 ^ 31) (hrhs : rhs.toNat ≤ 1) :
    BitVec.setWidth 64 ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1)) =
      BitVec.ofNat 64 (2 * v0.toNat + (rhs.toNat ^^^ 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hbit : ((v0 <<< 1) ||| (BitVec.ofNat 32 rhs.toNat ^^^ 1)).toNat =
      2 * v0.toNat + (rhs.toNat ^^^ 1) := by
    rcases (by omega : rhs.toNat = 0 ∨ rhs.toNat = 1) with hr0 | hr1
    · simp only [hr0, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_xor,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega : v0.toNat * 2 < 2 ^ 32)]
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        simp [show (v0.toNat * 2) / 2 = v0.toNat by omega,
          show (2 * v0.toNat + 1) / 2 = v0.toNat by omega]
    · simp [hr1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [BitVec.toNat_setWidth, hbit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * v0.toNat + (rhs.toNat ^^^ 1) < 2 ^ 64)]

private theorem vg_check_base_recs_vars_wp {Γ : Env} (hSat : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {memBase baseOff : BitVec 64} {nBase b rowOkOff memCap : Nat}
    {wmem wmem0 : List UInt8} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [Ty.bool]} {X : XPost} {J_outer : Cont [i64]} {J_done : Cont []}
    {kVal : BitVec 32}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hbn : b < nBase) (hn64 : nBase < 2 ^ 64)
    (hwlen : wmem0.length = memCap) (hwlen' : wmem.length = wmem0.length) (hwcap : memCap < 2 ^ 32)
    (hbnd1 : baseOff.toNat + 32 * nBase ≤ rowOkOff)
    (hbnd2 : rowOkOff + nBase ≤ memCap)
    (hpre : ∀ i < rowOkOff, wmem[i]? = wmem0[i]?)
    (hpostR : ∀ i, rowOkOff + nBase ≤ i → i < memCap → wmem[i]? = wmem0[i]?)
    (hchk : BaseRecsChecked wmem baseOff.toNat rowOkOff b F_cur s.core.cur_vars s.core.vals)
    (hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat ≤ 1)
    (hkVal : kVal.toNat = baseRecK wmem baseOff.toNat b)
    (hknd23 : (baseRecKind wmem baseOff.toNat b = 2 ∧ baseRecK wmem baseOff.toNat b = 2) ∨
      (baseRecKind wmem baseOff.toNat b = 3 ∧
        2 ≤ baseRecK wmem baseOff.toNat b ∧ baseRecK wmem baseOff.toNat b ≤ 5))
    (hm1 : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) ml)
    (hFail : Q (false, ()) ml)
    (hJ_done : ∀ (xs : Tup Val []) (m' : Mem 64),
      wp Γ Q X
        ((Blocks.cons
          (fun _ => Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (BitVec.ofNat 64 b), Arg.imm 1, ()) }
            fun p => Expr.jump J_outer (Arg.var p.fst, ()))
          Blocks.nil).get Member.here xs) m' →
        J_done xs m')
    (hrec : ∀ (st' : Nat × List UInt8) (m'' : Mem 64),
      nBase - st'.1 < nBase - b →
      st'.1 ≤ nBase ∧ st'.2.length = wmem0.length ∧
      (∀ i < rowOkOff, st'.2[i]? = wmem0[i]?) ∧
      (∀ i, rowOkOff + nBase ≤ i → i < memCap → st'.2[i]? = wmem0[i]?) ∧
      BaseRecsChecked st'.2 baseOff.toNat rowOkOff st'.1 F_cur s.core.cur_vars s.core.vals ∧
      (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase st'.2 ⋆ R)) m'' →
      J_outer (BitVec.ofNat 64 st'.1, ()) m'') :
    wp Γ Q X
      (Expr.group
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i32, i32]) =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool,
                  args := (Arg.var p.snd.fst, Arg.var kVal, ()) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (baseOff + BitVec.ofNat 64 b * 32), Arg.imm 12, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.snd.fst, ()) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_3.fst, Arg.imm 4, ()) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_2.fst, Arg.var p_4.fst, ()) }
                          fun p_5 =>
                          Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
                            (Arg.var memBase, Arg.var p_5.fst, ()) fun p_6 =>
                            Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var p_6.fst, ()) }
                              fun p_7 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                                  args := (Arg.var p_7.fst,
                                    Arg.var (BitVec.ofNat 64 s.core.cur_vars), ()) }
                                fun p_8 =>
                                Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm false, ()))
                                  (Expr.group
                                    (fun _Js_1 =>
                                      Blocks.cons
                                        (fun (_ : Tup Val []) =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var p_6.fst, ()) }
                                            fun p_10 =>
                                            Expr.let_
                                              { sig := [i32], code := OpCode.sext 32 64,
                                                args := (Arg.imm 1, ()) }
                                              fun p_11 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.shl i64,
                                                  args := (Arg.var p_10.fst,
                                                    Arg.var p_11.fst, ()) }
                                                fun p_12 =>
                                                Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var c.pVals,
                                                      Arg.var p_12.fst, ()) }
                                                  fun p_13 =>
                                                  Expr.load i8 (Arg.var p_13.fst)
                                                    fun (ld : Val i8) =>
                                                    Expr.let_
                                                      { sig := [i32], code := OpCode.trunc 32 8,
                                                        args := (Arg.imm 0, ()) }
                                                      fun p_14 =>
                                                      Expr.let_
                                                        { sig := [i8], code := OpCode.sext 8 32,
                                                          args := (Arg.var ld, ()) }
                                                        fun p_15 =>
                                                        Expr.let_
                                                          { sig := [i8], code := OpCode.sext 8 32,
                                                            args := (Arg.var p_14.fst, ()) }
                                                          fun p_16 =>
                                                          Expr.let_
                                                            { sig := [i32, i32],
                                                              code := OpCode.cmp CmpOp.ne i32
                                                                Ty.bool,
                                                              args := (Arg.var p_15.fst,
                                                                Arg.var p_16.fst, ()) }
                                                            fun p_17 =>
                                                            Expr.jnz (Arg.var p_17.fst)
                                                              (Expr.ret (Arg.imm false, ()))
                                                              (Expr.let_
                                                                { sig := [i32, i32],
                                                                  code := OpCode.add i32,
                                                                  args := (Arg.var p.snd.fst,
                                                                    Arg.imm 1, ()) }
                                                                fun p_18 =>
                                                                Expr.jump Js.fst
                                                                  (Arg.var p_6.fst,
                                                                    Arg.var p_18.fst, ())))
                                        Blocks.nil)
                                    fun Js_1 =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool,
                                        args := (Arg.var p.snd.fst, Arg.imm 0, ()) }
                                      fun p_9 =>
                                      Expr.jnz (Arg.var p_9.fst)
                                        (Expr.let_
                                          { sig := [i32, i32],
                                            code := OpCode.cmp CmpOp.ule i32 Ty.bool,
                                            args := (Arg.var p_6.fst, Arg.var p.fst, ()) }
                                          fun p_10 =>
                                          Expr.jnz (Arg.var p_10.fst)
                                            (Expr.ret (Arg.imm false, ()))
                                            (Expr.jump Js_1.fst ()))
                                        (Expr.jump Js_1.fst ())))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (memBase + BitVec.ofNat 64 rowOkOff),
                        Arg.var (BitVec.ofNat 64 b), ()) }
                    fun p_2 =>
                    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                      fun p_3 =>
                      Expr.store (Arg.var p_3.fst) (Arg.var p_2.fst)
                        (Expr.jump (J_done, ()).fst ())))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))
      ml := by
  have hb64 : (BitVec.ofNat 64 b).toNat = b := by
    simp [BitVec.toNat_ofNat]
  have hmHdr : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) ml := by
    unfold FullM6HdrMem; exact sep_cast hm1 (by ac_rfl)
  let kNat := baseRecK wmem baseOff.toNat b
  have hk5 : kNat ≤ 5 := by rcases hknd23 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hw64 : wmem.length < 2 ^ 64 := by omega
  have h0 := base_rec_base_toNat hbn hn64 hbnd1 hbnd2 hwcap
  have h12 := base_rec_addr_toNat 12 hbn hn64 hbnd1 hbnd2 hwcap (by decide)
  have h12n : (12 : BitVec 64).toNat = 12 := rfl
  have h12' : ((baseOff + BitVec.ofNat 64 b * 32) + 12).toNat =
      baseOff.toNat + 32 * b + 12 := by simpa [h12n] using h12.1
  let fVar : Nat → Nat := fun t => (rdU32At wmem (baseOff.toNat + 32 * b + 12 + 4 * t)).toNat
  have hcv_le := hInv.sparseW.1.core_ok.cur_vars_le
  have hvals_len := hInv.sparseW.1.core_ok.vals_len
  have hmv : c.max_vars < 2 * 2 ^ 28 := c.hmaxv
  refine wp_while_state (α := BitVec 32 × Nat)
    (fun st => (st.1, BitVec.ofNat 32 st.2, ()))
    (fun st => kNat - st.2)
    (fun st mlv =>
      mlv = ml ∧ st.2 ≤ kNat ∧
      (0 < st.2 → st.1 = rdU32At wmem (baseOff.toNat + 32 * b + 12 + 4 * (st.2 - 1))) ∧
      List.Pairwise (· < ·) (List.map fVar (List.range st.2)) ∧
      ∀ t < st.2, fVar t < s.core.cur_vars ∧
        s.core.vals[2 * fVar t]?.getD 0#8 = 0#8)
    ?_ ?_
  · intro J5 hJ5
    c0_hfast
    exact hJ5 (0#32, 0) ml ⟨rfl, Nat.zero_le _, fun h => by omega, by simp, fun _ ht => by omega⟩
  · intro J5 ⟨prev, j⟩ mlv hInvV hrecV
    dsimp only at hInvV hrecV
    rcases hInvV with ⟨heqv, hjle, hprev_eq, hpw, hv_ok⟩
    subst heqv
    dsimp only [Blocks.get, Member.here, Prod.fst, Prod.snd]
    have hj32 : (BitVec.ofNat 32 j).toNat = j := by
      simp [BitVec.toNat_ofNat]
    c0_hfast
    · have hjn : j < kNat := by
        have : (BitVec.ofNat 32 j).toNat < kVal.toNat := hc
        omega
      clear hc
      have hjoff : ((baseOff + BitVec.ofNat 64 b * 32 + 12) +
          BitVec.setWidth 64 (BitVec.ofNat 32 j) * 4).toNat = baseOff.toNat + 32 * b + 12 + 4 * j ∧
          baseOff.toNat + 32 * b + 12 + 4 * j + 4 ≤ rowOkOff := by
        have h4 : (4 : BitVec 64).toNat = 4 := rfl
        have hj64 : (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = j := by
          rw [BitVec.toNat_setWidth, hj32, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        have hmul : (BitVec.setWidth 64 (BitVec.ofNat 32 j) * 4).toNat = 4 * j := by
          rw [BitVec.toNat_mul, hj64, h4, Nat.mod_eq_of_lt (by omega : j * 4 < 2 ^ 64)]; omega
        rw [BitVec.toNat_add, h12', hmul, Nat.mod_eq_of_lt (by omega)]
        omega
      try dsimp only [Prod.fst]
      refine vg_rd32_step (has_vg_rd32 hSat) hInv hmHdr (by rw [hjoff.1]; omega) hw64 ?_
      c0_hfast
      · exact hFail
      · exact hFail
      · rename_i h_not_ge h_prev
        have h32n : (32 : BitVec 64).toNat = 32 := rfl
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        have heq : (baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
            (12 : BitVec 64).toNat + j % 2 ^ 32 * (4 : BitVec 64).toNat) % 2 ^ 64 =
            baseOff.toNat + 32 * b + 12 + 4 * j := by
          rw [h32n, h12n, h4n, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
          omega
        let vj := rdU32At wmem (baseOff.toNat + 32 * b + 12 + 4 * j)
        have hvj_lt : fVar j < s.core.cur_vars := by
          have : (rdU32At wmem ((baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
              (12 : BitVec 64).toNat + j % 2 ^ 32 * (4 : BitVec 64).toNat) % 2 ^ 64)).toNat <
              s.core.cur_vars % 2 ^ 64 :=
            Nat.lt_of_not_le h_not_ge
          rw [heq] at this
          exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
        have hvj_lt' : vj.toNat < s.core.cur_vars := hvj_lt
        have hjt : 0 < j := by
          have : 0 < j % 2 ^ 32 := h_prev
          omega
        have hpv_lt : prev.toNat < fVar j := by
          have hle : ¬ vj.toNat ≤ prev.toNat := by dsimp only [vj]; rw [← heq]; exact hc
          dsimp only [fVar, vj] at *; omega
        have hlt_all : ∀ t < j, fVar t < fVar j := by
          intro t ht
          have hpeq := hprev_eq hjt
          rw [hpeq] at hpv_lt
          by_cases htl : t = j - 1
          · subst htl; exact hpv_lt
          · have htl2 : t < j - 1 := by omega
            have hpwg := List.pairwise_iff_getElem.1 hpw
            have hmem := hpwg t (j - 1) (by simp; omega) (by simp; omega) htl2
            simp only [List.getElem_map, List.getElem_range] at hmem
            exact Nat.lt_trans hmem hpv_lt
        have hlidx : 2 * fVar j < s.core.vals.length := by
          rw [hvals_len]; change 2 * vj.toNat < 2 * c.max_vars; omega
        have hshl : BitVec.setWidth 64 vj <<< (1 : Nat) = BitVec.ofNat 64 (2 * vj.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.mul_comm]
        have hshl' : BitVec.setWidth 64
            (rdU32At wmem (baseOff.toNat + b * 32 + 12 + j * 4)) <<< 1 =
            BitVec.ofNat 64 (2 * fVar j) := by
          rw [Nat.mul_comm b 32, Nat.mul_comm j 4]; exact hshl
        try dsimp only [Prod.fst]
        rw [wp_load]
        refine ⟨s.core.vals[2 * fVar j], ?_, ?_⟩
        · have hl := Kissat.Proof.Spec.FullArenaTactics.load_full_vals
            (i := 2 * fVar j) hlidx hm1
          dsimp only [Arg.val]
          simpa [hshl'] using hl
        · c0_hfast
          · exact hFail
          · have hvj_val0 : s.core.vals[2 * fVar j]?.getD 0#8 = 0#8 := by
              have hse : BitVec.signExtend 32 s.core.vals[2 * fVar j] = 0#32 := hc
              have h8 : s.core.vals[2 * fVar j] = 0#8 := by
                have hWi := hInv.sparseW.2.1
                have hdom := hWi.vals_domain (2 * fVar j)
                  (by change 2 * vj.toNat < 2 * s.core.cur_vars; omega)
                rw [List.getElem?_eq_getElem hlidx, Option.getD_some] at hdom
                rcases hdom with h0v | h1v | h255v
                · exact h0v
                · rw [h1v] at hse; cases hse
                · rw [h255v] at hse; cases hse
              rw [List.getElem?_eq_getElem hlidx, Option.getD_some, h8]
            have hjinc : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat, hj32,
                Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)]
            rw [hjoff.1, hjinc]
            apply hrecV (vj, j + 1) mlv (by omega)
            refine ⟨rfl, by omega, fun _ => by simp [vj],
              pairwise_range_snoc hpw hlt_all, fun t ht => ?_⟩
            by_cases htj : t = j
            · subst htj; exact ⟨hvj_lt, hvj_val0⟩
            · exact hv_ok t (by omega)
      · rename_i h_not_ge
        have h32n : (32 : BitVec 64).toNat = 32 := rfl
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        have heq : (baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
            (12 : BitVec 64).toNat + j % 2 ^ 32 * (4 : BitVec 64).toNat) % 2 ^ 64 =
            baseOff.toNat + 32 * b + 12 + 4 * j := by
          rw [h32n, h12n, h4n, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
          omega
        have hvj_lt : fVar j < s.core.cur_vars := by
          have : (rdU32At wmem ((baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
              (12 : BitVec 64).toNat + j % 2 ^ 32 * (4 : BitVec 64).toNat) % 2 ^ 64)).toNat <
              s.core.cur_vars % 2 ^ 64 :=
            Nat.lt_of_not_le h_not_ge
          rw [heq] at this
          exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
        have hj0 : j = 0 := by
          have : ¬ 0 < j % 2 ^ 32 := hc
          omega
        subst hj0
        let vj := rdU32At wmem (baseOff.toNat + 32 * b + 12 + 4 * 0)
        have hvj_lt' : vj.toNat < s.core.cur_vars := hvj_lt
        have hlidx : 2 * fVar 0 < s.core.vals.length := by
          rw [hvals_len]; change 2 * vj.toNat < 2 * c.max_vars; omega
        have hshl : BitVec.setWidth 64 vj <<< (1 : Nat) = BitVec.ofNat 64 (2 * vj.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.mul_comm]
        have hshl' : BitVec.setWidth 64 (rdU32At wmem (baseOff.toNat + b * 32 + 12)) <<< 1 =
            BitVec.ofNat 64 (2 * fVar 0) := by
          rw [Nat.mul_comm b 32]; exact hshl
        try dsimp only [Prod.fst]
        rw [wp_load]
        refine ⟨s.core.vals[2 * fVar 0], ?_, ?_⟩
        · have hl := Kissat.Proof.Spec.FullArenaTactics.load_full_vals
            (i := 2 * fVar 0) hlidx hm1
          dsimp only [Arg.val]
          simpa [hshl'] using hl
        · c0_hfast
          · exact hFail
          · have hvj_val0 : s.core.vals[2 * fVar 0]?.getD 0#8 = 0#8 := by
              have hse : BitVec.signExtend 32 s.core.vals[2 * fVar 0] = 0#32 := hc
              have h8 : s.core.vals[2 * fVar 0] = 0#8 := by
                have hWi := hInv.sparseW.2.1
                have hdom := hWi.vals_domain (2 * fVar 0)
                  (by change 2 * vj.toNat < 2 * s.core.cur_vars; omega)
                rw [List.getElem?_eq_getElem hlidx, Option.getD_some] at hdom
                rcases hdom with h0v | h1v | h255v
                · exact h0v
                · rw [h1v] at hse; cases hse
                · rw [h255v] at hse; cases hse
              rw [List.getElem?_eq_getElem hlidx, Option.getD_some, h8]
            rw [hjoff.1, show BitVec.ofNat 32 0 + 1 = BitVec.ofNat 32 1 from rfl]
            apply hrecV (vj, 1) mlv (by omega)
            refine ⟨rfl, by omega, fun _ => by simp [vj], by simp [fVar], fun t ht => ?_⟩
            have ht0 : t = 0 := by omega
            subst ht0
            exact ⟨hvj_lt, hvj_val0⟩
    · have hjeq : j = kNat := by
        have : ¬ j < kVal.toNat := by simpa [hj32] using hc
        omega
      subst hjeq
      have haddr : (memBase + BitVec.ofNat 64 rowOkOff) + BitVec.ofNat 64 b =
          memBase + BitVec.ofNat 64 (rowOkOff + b) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      try dsimp only [Prod.fst]
      rw [wp_store]
      have hmW : (wasmMemBytes memBase wmem ⋆
          (FullMem c s ⋆ m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) mlv := sep_cast hm1 (by ac_rfl)
      have hst := store_wasmBytes_u8 memBase wmem (rowOkOff + b) 0#8
        (FullMem c s ⋆ m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R) mlv (by omega) (by omega) hmW
      rw [haddr]
      dsimp only [Arg.val]
      rw [show (BitVec.ofNat 8 0 : BitVec 8) = 0#8 from rfl]
      refine ⟨hst.1, ?_⟩
      c0_hfast
      have hinc : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, hb64,
          Nat.mod_eq_of_lt (by omega : b + 1 < 2 ^ 64)]
      rw [hinc]
      apply hrec (b + 1, wmem.set (rowOkOff + b) (UInt8.ofBitVec 0#8)) _ (by omega)
      have hkndne1 : baseRecKind wmem baseOff.toNat b ≠ 1 := by
        rcases hknd23 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hwf : BaseRecWf wmem baseOff.toNat s.core.cur_vars s.core.vals b := by
        unfold BaseRecWf; dsimp only
        rw [ite_eq_right hkndne1]
        refine ⟨?_, ?_, hpw, fun v hv => ?_⟩
        · simpa [baseRecRhs] using hrhsLe
        · rcases hknd23 with ⟨h2, hk2⟩ | ⟨h3, hk2, hk5⟩
          · exact Or.inl ⟨h2, hk2⟩
          · exact Or.inr ⟨h3, hk2, hk5⟩
        · simp only [baseRecVars, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨t, ht, hvt⟩
          subst hvt
          exact hv_ok t ht
      have hchk' := base_recs_set_checked hbn hbnd1 (by omega : rowOkOff + b < wmem.length)
        hchk hwf (fun hk1 => absurd hk1 hkndne1) (fun _ => rfl)
      refine ⟨by omega, by simp [List.length_set, hwlen'],
        fun i hi => by rw [List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]; exact hpre i hi,
        fun i hi1 hi2 => by
          rw [List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]; exact hpostR i hi1 hi2,
        hchk', sep_cast hst.2 (by ac_rfl)⟩

public theorem vg_check_base_recs_wp (Γ : Env) (hSat : Γ.Sat xorGaussSpecs) :
    ∀ a m Q X, vgCheckBaseRecsSpec a m Q X →
      Func.wp Γ Part1.vg_check_base_recs.body a m Q X := by
  intro a m Q X hPre
  unfold vgCheckBaseRecsSpec at hPre
  rcases a with ⟨h, memBase, baseOff, nBase, rowCap, ⟨⟩⟩
  rcases hPre with ⟨c, F0, F_cur, ext, s, wmem0, memCap, rowOkOff, R,
    hh, hInv, hLev, hwlen, hwcap, hrc, hbnd1, hbnd2, hm, hPost⟩
  subst hh hrc
  have hmem0 : (FullMem c s ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem0 ⋆ R)) m := by
    unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  dsimp only [Func.wp, Part1.vg_check_base_recs, Part1.vg_check_base_recs_body]
  c0_hfast
  try dsimp only [Prod.fst]
  rw [wp_load]
  refine ⟨_, Kissat.Proof.Spec.FullArenaTactics.load_full_cur_vars hmem0, ?_⟩
  c0_hfast
  try dsimp only [Prod.fst]
  rw [wp_load]
  refine ⟨_, Kissat.Proof.Spec.FullArenaTactics.load_full_values_ptr hmem0, ?_⟩
  refine wp_while_state1 (α := Nat × List UInt8)
    (fun st => BitVec.ofNat 64 st.1)
    (fun st => nBase.toNat - st.1)
    (fun st ml =>
      st.1 ≤ nBase.toNat ∧
      st.2.length = wmem0.length ∧
      (∀ i < rowOkOff, st.2[i]? = wmem0[i]?) ∧
      (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → st.2[i]? = wmem0[i]?) ∧
      BaseRecsChecked st.2 baseOff.toNat rowOkOff st.1 F_cur s.core.cur_vars s.core.vals ∧
      (FullMem c s ⋆
        (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase st.2 ⋆ R)) ml)
    ?_ ?_
  · intro J hJ
    c0_hfast
    exact hJ (0, wmem0) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun b hb => by omega, hmem0⟩
  · intro J_outer ⟨b, wmem⟩ ml hInvLoop hrec
    dsimp only at hInvLoop hrec
    rcases hInvLoop with ⟨hb_le, hwlen', hpre, hpostR, hchk, hm1⟩
    dsimp only [Blocks.get, Member.here, Prod.fst, Prod.snd]
    have hb64 : (BitVec.ofNat 64 b).toNat = b := by
      have hlt := nBase.isLt
      simp [BitVec.toNat_ofNat]
    have hmHdr : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) ml := by
      unfold FullM6HdrMem; exact sep_cast hm1 (by ac_rfl)
    c0_hfast
    · have hbn : b < nBase.toNat := by simpa [hb64] using hc
      clear hc
      have hw64 : wmem.length < 2 ^ 64 := by omega
      have h0 := base_rec_base_toNat hbn nBase.isLt hbnd1 hbnd2 hwcap
      have h1 := base_rec_addr_toNat 1 hbn nBase.isLt hbnd1 hbnd2 hwcap (by decide)
      have h2 := base_rec_addr_toNat 2 hbn nBase.isLt hbnd1 hbnd2 hwcap (by decide)
      have h0' : (baseOff + BitVec.ofNat 64 b * 32).toNat = baseOff.toNat + 32 * b := h0.1
      have h1' : ((baseOff + BitVec.ofNat 64 b * 32) + 1).toNat =
          baseOff.toNat + 32 * b + 1 := by simpa using h1.1
      have h2' : ((baseOff + BitVec.ofNat 64 b * 32) + 2).toNat =
          baseOff.toNat + 32 * b + 2 := by simpa using h2.1
      try dsimp only [Prod.fst]
      refine vg_rd8_step (has_vg_rd8 hSat) hInv hmHdr (by rw [h0']; omega) hw64 ?_
      c0_hfast; try dsimp only [Prod.fst]
      refine vg_rd8_step (has_vg_rd8 hSat) hInv hmHdr (by rw [h1']; omega) hw64 ?_
      c0_hfast; try dsimp only [Prod.fst]
      refine vg_rd8_step (has_vg_rd8 hSat) hInv hmHdr (by rw [h2']; omega) hw64 ?_
      c0_hfast
      · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr
      · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr
      · have h12 := base_rec_addr_toNat 12 hbn nBase.isLt hbnd1 hbnd2 hwcap (by decide)
        have h12n : (12 : BitVec 64).toNat = 12 := rfl
        have h12' : ((baseOff + BitVec.ofNat 64 b * 32) + 12).toNat =
            baseOff.toNat + 32 * b + 12 := by simpa [h12n] using h12.1
        try dsimp only [Prod.fst]
        refine vg_rd32_step (has_vg_rd32 hSat) hInv hmHdr (by rw [h12']; omega) hw64 ?_
        c0_hfast
        · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr
        · try dsimp only [Prod.fst]
          rename_i h_rhs h_knd h_k
          have hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat ≤ 1 := by
            have h1m : ¬ 1 < (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat % 2 ^ 32 := by
              simpa [hb64, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega : baseOff.toNat + 32 * b + 2 < 2 ^ 64)] using h_rhs
            have h2m : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat < 2 ^ 32 :=
              Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
            rw [Nat.mod_eq_of_lt h2m] at h1m
            omega
          have hknd1 : baseRecKind wmem baseOff.toNat b = 1 := by
            have h1m : BitVec.ofNat 32 (rdU8 wmem (baseOff.toNat + 32 * b)).toNat = 1 := by
              simpa [hb64, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega : baseOff.toNat + 32 * b < 2 ^ 64)] using h_knd
            simpa [baseRecKind] using congrArg BitVec.toNat h1m
          have hk1 : baseRecK wmem baseOff.toNat b = 1 := by
            have h1m : BitVec.ofNat 32 (rdU8 wmem (baseOff.toNat + 32 * b + 1)).toNat = 1 := by
              simpa [hb64, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega : baseOff.toNat + 32 * b + 1 < 2 ^ 64)] using h_k
            simpa [baseRecK] using congrArg BitVec.toNat h1m
          have hv0 : (rdU32At wmem (baseOff.toNat + 32 * b + 12)).toNat < s.core.cur_vars := by
            rw [← h12']
            have hltv : (rdU32At wmem (baseOff + BitVec.ofNat 64 b * 32 + 12).toNat).toNat <
                s.core.cur_vars % 2 ^ 64 := by
              simpa using Nat.lt_of_not_le hc
            exact Nat.lt_of_lt_of_le hltv (Nat.mod_le _ _)
          let v0 := rdU32At wmem (baseOff.toNat + 32 * b + 12)
          let rhs8 := rdU8 wmem (baseOff.toNat + 32 * b + 2)
          have hcv_le := hInv.sparseW.1.core_ok.cur_vars_le
          have hvals_len := hInv.sparseW.1.core_ok.vals_len
          have hmv := c.hmaxv
          have hv0_31 : v0.toNat < 2 ^ 31 := by
            have : Kissat.Ref.dimacsBound = 2 ^ 28 := rfl
            dsimp only [v0]
            omega
          have hidx_eq :
              BitVec.setWidth 64
                ((rdU32At wmem (baseOff + BitVec.ofNat 64 b * 32 + 12).toNat <<< 1) |||
                  (BitVec.ofNat 32 (rdU8 wmem
                    (baseOff + BitVec.ofNat 64 b * 32 + 2).toNat).toNat ^^^ 1)) =
              BitVec.ofNat 64 (2 * v0.toNat + (rhs8.toNat ^^^ 1)) := by
            have h12b : (baseOff + BitVec.ofNat 64 b * 32 + 12).toNat =
                baseOff.toNat + 32 * b + 12 := h12'
            have h2b : (baseOff + BitVec.ofNat 64 b * 32 + 2).toNat =
                baseOff.toNat + 32 * b + 2 := h2'
            rw [h12b, h2b]
            exact bitvec_shl1_or_xor1 v0 rhs8 hv0_31 hrhsLe
          have hlidx : 2 * v0.toNat + (rhs8.toNat ^^^ 1) < s.core.vals.length := by
            dsimp only [v0, rhs8]
            rcases (by omega : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat = 0 ∨
                (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat = 1) with hr | hr
            · simp [hr]; omega
            · simp [hr]; omega
          rw [wp_load]
          refine ⟨s.core.vals[2 * v0.toNat + (rhs8.toNat ^^^ 1)], ?_, ?_⟩
          · have hl := Kissat.Proof.Spec.FullArenaTactics.load_full_vals
              (i := 2 * v0.toNat + (rhs8.toNat ^^^ 1)) hlidx hm1
            rw [hidx_eq]
            exact hl
          · c0_hfast
            · exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr
            · have hsle : (BitVec.signExtend 32
                  s.core.vals[2 * v0.toNat + (rhs8.toNat ^^^ 1)]).sle 0#32 = false := by
                simpa using hc
              have hval_eq : s.core.vals[2 * v0.toNat + (rhs8.toNat ^^^ 1)] = 1#8 := by
                have hWi := hInv.sparseW.2.1
                have hdom := hWi.vals_domain (2 * v0.toNat + (rhs8.toNat ^^^ 1)) (by
                  dsimp only [v0, rhs8]
                  rcases (by omega : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat = 0 ∨
                      (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat = 1) with hr | hr
                  · simp [hr]; omega
                  · simp [hr]; omega)
                rw [List.getElem?_eq_getElem hlidx, Option.getD_some] at hdom
                rcases hdom with h0v | h1v | h255v
                · rw [h0v] at hsle; simp at hsle
                · exact h1v
                · rw [h255v] at hsle; simp at hsle
              have hslt : (s.core.vals[2 * v0.toNat + (rhs8.toNat ^^^ 1)]?.getD 0#8).slt 0#8 =
                  false := by
                rw [List.getElem?_eq_getElem hlidx, Option.getD_some, hval_eq]; decide
              have hne : s.core.vals[2 * v0.toNat + (rhs8.toNat ^^^ 1)]?.getD 0#8 ≠ 0#8 := by
                rw [List.getElem?_eq_getElem hlidx, Option.getD_some, hval_eq]; decide
              have hxs := base_recs_unit_sound hInv hLev hv0 hrhsLe hslt hne
              have haddr : (memBase + BitVec.ofNat 64 rowOkOff) + BitVec.ofNat 64 b =
                  memBase + BitVec.ofNat 64 (rowOkOff + b) := by
                rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_add, BitVec.toNat_ofNat]
              try dsimp only [Prod.fst]
              rw [wp_store]
              have hmW : (wasmMemBytes memBase wmem ⋆
                  (FullMem c s ⋆ m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) ml :=
                sep_cast hm1 (by ac_rfl)
              have hst := store_wasmBytes_u8 memBase wmem (rowOkOff + b) 1#8
                (FullMem c s ⋆ m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R) ml
                (by omega) (by omega) hmW
              rw [haddr]
              dsimp only [Arg.val]
              rw [show (BitVec.ofNat 8 1 : BitVec 8) = 1#8 from rfl]
              refine ⟨hst.1, ?_⟩
              c0_hfast
              have hinc : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
                apply BitVec.eq_of_toNat_eq
                have hlt := nBase.isLt
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, hb64]
              rw [hinc]
              apply hrec (b + 1, wmem.set (rowOkOff + b) (UInt8.ofBitVec 1#8)) _ (by omega)
              have hrhsEq : baseRecRhs wmem baseOff.toNat b = rhs8.toBitVec :=
                BitVec.eq_of_toNat_eq (by simp [baseRecRhs, rhs8, UInt8.toNat_toBitVec])
              have hwf : BaseRecWf wmem baseOff.toNat s.core.cur_vars s.core.vals b := by
                unfold BaseRecWf; dsimp only
                rw [ite_eq_left hknd1, hrhsEq]
                refine ⟨by simpa [rhs8, UInt8.toNat_toBitVec] using hrhsLe, hk1, hv0,
                  by simpa [rhs8, UInt8.toNat_toBitVec] using hslt,
                  by simpa [rhs8, UInt8.toNat_toBitVec] using hne⟩
              have hvars1 : baseRecVars wmem baseOff.toNat b = [v0.toNat] := by
                simp [baseRecVars,
                  show (rdU8 wmem (baseOff.toNat + 32 * b + 1)).toNat = 1 from hk1, v0]
              have hchk' := base_recs_set_checked hbn hbnd1
                (by omega : rowOkOff + b < wmem.length)
                hchk hwf (fun _ => ⟨rfl, by rw [hvars1, hrhsEq]; exact hxs⟩)
                (fun hne => absurd hknd1 hne)
              refine ⟨by omega, by simp [List.length_set, hwlen'],
                fun i hi => by
                  rw [List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]; exact hpre i hi,
                fun i hi1 hi2 => by
                  rw [List.getElem?_set_ne (by omega : rowOkOff + b ≠ i)]; exact hpostR i hi1 hi2,
                hchk', sep_cast hst.2 (by ac_rfl)⟩
      all_goals
        (try exact hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr)
        (try contradiction)
        (try (
          exfalso
          have h2 : BitVec.ofNat 32 (rdU8 wmem ((baseOff.toNat +
              b % 2 ^ 64 * (32 : BitVec 64).toNat) % 2 ^ 64)).toNat = 2 := by assumption
          have h3 : BitVec.ofNat 32 (rdU8 wmem ((baseOff.toNat +
              b % 2 ^ 64 * (32 : BitVec 64).toNat) % 2 ^ 64)).toNat = 3 := by assumption
          cases h2.symm.trans h3))
      all_goals
        have h32n : (32 : BitVec 64).toNat = 32 := rfl
        have h1n : (1 : BitVec 64).toNat = 1 := rfl
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
        have h2_32 : (2 : BitVec 32).toNat = 2 := rfl
        have h5_32 : (5 : BitVec 32).toNat = 5 := rfl
        have ha0 : (baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat) % 2 ^ 64 =
            baseOff.toNat + 32 * b := by
          have := nBase.isLt
          rw [h32n, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          omega
        have ha1 : (baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
            (1 : BitVec 64).toNat) % 2 ^ 64 = baseOff.toNat + 32 * b + 1 := by
          have := nBase.isLt
          rw [h32n, h1n, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          omega
        have ha2 : (baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
            (2 : BitVec 64).toNat) % 2 ^ 64 = baseOff.toNat + 32 * b + 2 := by
          have := nBase.isLt
          rw [h32n, h2n, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          omega
        have h_bv : ∀ (x : UInt8) (n : Nat), n < 256 →
            BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 n → x.toNat = n := by
          intro x n hn hb
          have := congrArg BitVec.toNat hb
          simpa [Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide : 2 ^ 8 < 2 ^ 32)),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] using this
        have hrhsLe : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat ≤ 1 := by
          have h1m : ¬ (1 : BitVec 32).toNat < (rdU8 wmem ((baseOff.toNat +
              b % 2 ^ 64 * (32 : BitVec 64).toNat + (2 : BitVec 64).toNat) % 2 ^ 64)).toNat %
              2 ^ 32 := by assumption
          rw [ha2, h1_32] at h1m
          have h2m : (rdU8 wmem (baseOff.toNat + 32 * b + 2)).toNat < 2 ^ 32 :=
            Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
          rw [Nat.mod_eq_of_lt h2m] at h1m
          omega
        have hknd23 : (baseRecKind wmem baseOff.toNat b = 2 ∧ baseRecK wmem baseOff.toNat b = 2) ∨
            (baseRecKind wmem baseOff.toNat b = 3 ∧
              2 ≤ baseRecK wmem baseOff.toNat b ∧ baseRecK wmem baseOff.toNat b ≤ 5) := by
          first
          | (refine Or.inl ⟨?_, ?_⟩
             · apply h_bv _ 2 (by decide); rw [← ha0]; assumption
             · apply h_bv _ 2 (by decide); rw [← ha1]; assumption)
          | (refine Or.inr ⟨?_, ?_, ?_⟩
             · apply h_bv _ 3 (by decide); rw [← ha0]; assumption
             · have hge : ¬ (rdU8 wmem ((baseOff.toNat + b % 2 ^ 64 * (32 : BitVec 64).toNat +
                   (1 : BitVec 64).toNat) % 2 ^ 64)).toNat % 2 ^ 32 <
                   (2 : BitVec 32).toNat := by assumption
               rw [ha1, h2_32] at hge
               have h2m : (rdU8 wmem (baseOff.toNat + 32 * b + 1)).toNat < 2 ^ 32 :=
                 Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
               rw [Nat.mod_eq_of_lt h2m] at hge
               change 2 ≤ (rdU8 wmem _).toNat; omega
             · have hle : ¬ (5 : BitVec 32).toNat < (rdU8 wmem ((baseOff.toNat +
                   b % 2 ^ 64 * (32 : BitVec 64).toNat + (1 : BitVec 64).toNat) % 2 ^ 64)).toNat %
                   2 ^ 32 := by assumption
               rw [ha1, h5_32] at hle
               have h2m : (rdU8 wmem (baseOff.toNat + 32 * b + 1)).toNat < 2 ^ 32 :=
                 Nat.lt_trans (rdU8 wmem _).toBitVec.isLt (by decide)
               rw [Nat.mod_eq_of_lt h2m] at hle
               change (rdU8 wmem _).toNat ≤ 5; omega)
        have hkVal : (BitVec.ofNat 32
            (rdU8 wmem (baseOff + BitVec.ofNat 64 b * 32 + 1).toNat).toNat).toNat =
            baseRecK wmem baseOff.toNat b := by
          rw [h1']
          simp [baseRecK, BitVec.toNat_ofNat]
        exact vg_check_base_recs_vars_wp hSat hInv hbn nBase.isLt hwlen hwlen' hwcap hbnd1 hbnd2
          hpre hpostR hchk hrhsLe hkVal hknd23 hm1
          (hPost false wmem ml hwlen' hpre hpostR (fun h => by cases h) hmHdr)
          (by assumption) hrec
    · have hbeq : b = nBase.toNat := by
        have : ¬ b < nBase.toNat := by simpa [hb64] using hc
        omega
      subst hbeq
      c0_hfast
      exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hchk) hmHdr

private theorem nat_lor_mul_pow2 (a b : Nat) :
    ∀ n : Nat, a < 2 ^ n → a ||| (b * 2 ^ n) = a + b * 2 ^ n
  | 0, ha => by
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | n + 1, ha => by
    apply Nat.eq_of_testBit_eq
    intro k
    have hpow : b * 2 ^ (n + 1) = (b * 2 ^ n) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    cases k with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, hpow]
      simp [Nat.mul_mod_left, Nat.add_mod]
    | succ k =>
      have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have ih := nat_lor_mul_pow2 (a / 2) b n ha'
      have hm1 : b * 2 ^ (n + 1) / 2 = b * 2 ^ n := by rw [hpow]; omega
      have hae : (a + b * 2 ^ (n + 1)) / 2 = a / 2 + b * 2 ^ n := by rw [hpow]; omega
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hm1, hae,
        ← Nat.testBit_or, ih]

private theorem u32_or_eq_add (x0 x1 x2 x3 : UInt8) :
    (BitVec.ofNat 32 x0.toNat ||| BitVec.ofNat 32 x1.toNat <<< 8 |||
      BitVec.ofNat 32 x2.toNat <<< 16 ||| BitVec.ofNat 32 x3.toNat <<< 24) =
    BitVec.ofNat 32
      (x0.toNat + 256 * x1.toNat + 65536 * x2.toNat + 16777216 * x3.toNat) := by
  have hx0 : x0.toNat < 256 := x0.toBitVec.isLt
  have hx1 : x1.toNat < 256 := x1.toBitVec.isLt
  have hx2 : x2.toNat < 256 := x2.toBitVec.isLt
  have hx3 : x3.toNat < 256 := x3.toBitVec.isLt
  have hp8 : (2 ^ 8 : Nat) = 256 := rfl
  have hp16 : (2 ^ 16 : Nat) = 65536 := rfl
  have hp24 : (2 ^ 24 : Nat) = 16777216 := rfl
  have hp32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [hp8, hp16, hp24, hp32]
  rw [Nat.mod_eq_of_lt (by omega : x0.toNat < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x1.toNat < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x2.toNat < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x3.toNat < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x1.toNat * 256 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x2.toNat * 65536 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : x3.toNat * 16777216 < 4294967296)]
  rw [← hp8, nat_lor_mul_pow2 _ x1.toNat 8 (by omega)]
  rw [← hp16, nat_lor_mul_pow2 _ x2.toNat 16 (by omega)]
  rw [← hp24, nat_lor_mul_pow2 _ x3.toNat 24 (by omega)]
  have hsum : x0.toNat + x1.toNat * 2 ^ 8 + x2.toNat * 2 ^ 16 + x3.toNat * 2 ^ 24 =
      x0.toNat + 256 * x1.toNat + 65536 * x2.toNat + 16777216 * x3.toNat := by omega
  rw [hsum, Nat.mod_eq_of_lt (by omega)]

public theorem load_wasmBytes_u32 {c F0 F_cur ext s wmem R} {memBase : BitVec 64} {off : Nat}
    {m : Mem 64} (_hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hoff : off + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i32 (memBase + BitVec.ofNat 64 off) = some (rdU32At wmem off) := by
  have hm' : (bytes memBase wmem ⋆ (FullM6HdrMem c ext s ⋆ R)) m := by
    unfold wasmMemBytes at hm; exact sep_cast hm (by ac_rfl)
  rw [loadVal_bytes_u32 hoff (by omega) hm']
  have hr0 : rdU8 wmem off = wmem[off] := by
    simp [rdU8, List.getElem?_eq_getElem (by omega : off < wmem.length)]
  have hr1 : rdU8 wmem (off + 1) = wmem[off + 1] := by
    simp [rdU8, List.getElem?_eq_getElem (by omega : off + 1 < wmem.length)]
  have hr2 : rdU8 wmem (off + 2) = wmem[off + 2] := by
    simp [rdU8, List.getElem?_eq_getElem (by omega : off + 2 < wmem.length)]
  have hr3 : rdU8 wmem (off + 3) = wmem[off + 3] := by
    simp [rdU8, List.getElem?_eq_getElem (by omega : off + 3 < wmem.length)]
  rw [rdU32At, hr0, hr1, hr2, hr3, u32_or_eq_add]

@[expose] public def wrU32Bytes (wmem : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  List.take off wmem ++
    [UInt8.ofBitVec (BitVec.setWidth 8 v),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] ++
    List.drop (off + 4) wmem

public theorem wrU32Bytes_length {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bytes wmem off v).length = wmem.length := by
  simp [wrU32Bytes, List.length_take, List.length_drop]
  omega

public theorem wrU32Bytes_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 4 ≤ i) :
    (wrU32Bytes wmem off v)[i]? = wmem[i]? := by
  unfold wrU32Bytes
  have htlen : (List.take off wmem).length = off := List.length_take_of_le (by omega)
  rcases hi with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by simp [htlen]; omega)]
    rw [List.getElem?_take_of_lt hlt]
  · have hlen1 : (List.take off wmem ++
        [UInt8.ofBitVec (BitVec.setWidth 8 v),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]).length = off + 4 := by
      simp [htlen]
    rw [List.getElem?_append_right (by rw [hlen1]; exact hge), hlen1, List.getElem?_drop]
    congr 1; omega

private theorem wrU32Bytes_getElem?_in {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bytes wmem off v)[off]? = some (UInt8.ofBitVec (BitVec.setWidth 8 v)) ∧
    (wrU32Bytes wmem off v)[off + 1]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8))) ∧
    (wrU32Bytes wmem off v)[off + 2]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16))) ∧
    (wrU32Bytes wmem off v)[off + 3]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))) := by
  have htlen : (List.take off wmem).length = off := List.length_take_of_le (by omega)
  have hlen1 : (List.take off wmem ++
      [UInt8.ofBitVec (BitVec.setWidth 8 v),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]).length = off + 4 := by
    simp [htlen]
  unfold wrU32Bytes
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by simp [htlen]), htlen, Nat.sub_self]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 1 - off = 1 by omega]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 2 - off = 2 by omega]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 3 - off = 3 by omega]; rfl

public theorem rdU32At_wrU32Bytes_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    rdU32At (wrU32Bytes wmem off v) off = v := by
  obtain ⟨h0, h1, h2, h3⟩ := wrU32Bytes_getElem?_in (v := v) hoff
  have hv : v.toNat < 4294967296 := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [rdU32At, rdU8, h0, h1, h2, h3, Option.getD_some, UInt8.toNat_ofBitVec,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hp8 : (2 ^ 8 : Nat) = 256 := rfl
  have hp16 : (2 ^ 16 : Nat) = 65536 := rfl
  have hp24 : (2 ^ 24 : Nat) = 16777216 := rfl
  have hp32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  rw [hp8, hp16, hp24, hp32]
  omega

public theorem rdU32At_wrU32Bytes_of_disjoint {wmem : List UInt8} {off j : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) (hdisj : j + 4 ≤ off ∨ off + 4 ≤ j) :
    rdU32At (wrU32Bytes wmem off v) j = rdU32At wmem j := by
  have heq : ∀ k < 4, (wrU32Bytes wmem off v)[j + k]? = wmem[j + k]? := fun k hk =>
    wrU32Bytes_getElem?_ne hoff (by omega)
  have h0 : (wrU32Bytes wmem off v)[j]? = wmem[j]? := by simpa using heq 0 (by omega)
  simp [rdU32At, rdU8, h0, heq 1 (by omega), heq 2 (by omega), heq 3 (by omega)]

public theorem store_wasmBytes_u32 {c F0 F_cur ext s wmem R} {memBase : BitVec 64} {off : Nat}
    (v : BitVec 32) {m : Mem 64} (_hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hoff : off + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    storeOk m i32 (memBase + BitVec.ofNat 64 off) ∧
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase (wrU32Bytes wmem off v) ⋆ R)
        (storeMem m i32 (memBase + BitVec.ofNat 64 off) v) := by
  have hm' : (bytes memBase wmem ⋆ (FullM6HdrMem c ext s ⋆ R)) m := by
    unfold wasmMemBytes at hm; exact sep_cast hm (by ac_rfl)
  obtain ⟨hok, hmem'⟩ := store_bytes_u32 v hoff (by omega) hm'
  refine ⟨hok, ?_⟩
  unfold wasmMemBytes wrU32Bytes
  exact sep_cast hmem' (by ac_rfl)

public theorem got_mask_sound_set {wmem : List UInt8} {baseOff gmOff nBase b0 mask : Nat}
    {F_cur : List (List Nat)}
    (hb0 : b0 < nBase) (hBaseBnd : baseOff + 32 * nBase ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hKnd : baseRecKind wmem baseOff b0 = 2 ∨ baseRecKind wmem baseOff b0 = 3)
    (hMaskLt : mask < 2 ^ baseRecK wmem baseOff b0)
    (hPop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hEnt : (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
      (Kissat.Ref.cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask))) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  let w' := wrU32Bytes wmem (gmOff + 4 * b0)
    (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask))
  have hb0_4 : 4 * b0 + 4 ≤ 4 * nBase := by omega
  have hoff : gmOff + 4 * b0 + 4 ≤ wmem.length := by omega
  have hpre : ∀ i < gmOff, w'[i]? = wmem[i]? := fun i hi =>
    wrU32Bytes_getElem?_ne hoff (Or.inl (by omega))
  have hbaseRecEq : ∀ b < nBase, baseRecKind w' baseOff b = baseRecKind wmem baseOff b ∧
      baseRecK w' baseOff b = baseRecK wmem baseOff b ∧
      baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := by
    intro b hb
    have h32 := Nat.mul_le_mul_left 32 (by omega : b + 1 ≤ nBase)
    have hrecBnd : baseOff + 32 * b + 3 ≤ gmOff := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [baseRecKind]
      rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b) (by omega)]
    · simp only [baseRecK]
      rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b + 1) (by omega)]
    · simp only [baseRecRhs]
      rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b + 2) (by omega)]
  have hvarsEq : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecVars w' baseOff b = baseRecVars wmem baseOff b := by
    intro b hb hkb
    have hk5 := hkLe5 b hb hkb
    have h32 := Nat.mul_le_mul_left 32 (by omega : b + 1 ≤ nBase)
    have hkeq := (hbaseRecEq b hb).2.1
    dsimp only [baseRecVars]
    have hkeq' : (rdU8 w' (baseOff + 32 * b + 1)).toNat =
        (rdU8 wmem (baseOff + 32 * b + 1)).toNat := hkeq
    rw [hkeq']
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have htl : t < baseRecK wmem baseOff b := ht
    exact congrArg BitVec.toNat (rdU32At_eq_of_lt hpre (by omega))
  dsimp only [GotMaskSound]
  intro b hb hkb' midx hmidx hbit
  obtain ⟨hkndE, hkE, hrhsE⟩ := hbaseRecEq b hb
  have hkb : baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 := by
    change baseRecKind w' baseOff b = 2 ∨ baseRecKind w' baseOff b = 3 at hkb'
    rwa [hkndE] at hkb'
  have hvars := hvarsEq b hb hkb
  have hkE' : baseRecK w' baseOff b = baseRecK wmem baseOff b := hkE
  have hrhsE' : baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := hrhsE
  rw [hkE'] at hmidx
  rw [hrhsE']
  rw [hvars]
  by_cases hbe : b = b0
  · subst hbe
    rw [rdU32At_wrU32Bytes_self hoff] at hbit
    have hk5 : baseRecK wmem baseOff b ≤ 5 := hkLe5 b hb hkb
    have hpow : 2 ^ baseRecK wmem baseOff b ≤ 32 := Nat.pow_le_pow_right (by decide) hk5
    have hmask32 : mask < 32 := Nat.lt_of_lt_of_le hMaskLt hpow
    have hmidx32 : midx < 32 := Nat.lt_of_lt_of_le hmidx hpow
    have hshl : (1#32 <<< BitVec.ofNat 32 mask).getLsbD midx = decide (midx = mask) := by
      have hp2m : 2 ^ mask % 4294967296 = 2 ^ mask :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hmask32)
          (by decide : 2 ^ 32 ≤ 4294967296))
      simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hp2m, Nat.testBit_two_pow]
      by_cases hme : midx = mask
      · simp [hme]
      · simp [hme, Ne.symm hme]
    rw [BitVec.getLsbD_or, hshl] at hbit
    cases hme : decide (midx = mask)
    · rw [hme, Bool.or_false] at hbit
      exact hSound b hb hkb midx hmidx hbit
    · have hmeq : midx = mask := of_decide_eq_true hme
      subst hmeq
      exact ⟨hPop, hEnt⟩
  · rw [rdU32At_wrU32Bytes_of_disjoint hoff (by omega)] at hbit
    exact hSound b hb hkb midx hmidx hbit

public theorem xorMaskClause_k2 {v0 v1 mask : Nat} (hmask : mask < 4) :
    xorMaskClause [v0, v1] mask =
      [2 * v0 + mask % 2, 2 * v1 + (mask / 2) % 2] := by
  have hr : List.range ([v0, v1] : List Nat).length = [0, 1] := rfl
  simp only [xorMaskClause, hr, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Kissat.Ref.mkLit]
  rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl <;>
    simp

public theorem vg_rd32_call {Γ : Env} (hFn : Γ.Has "vg_rd32" vgRd32Spec)
    {c F0 F_cur ext s wmem R} {memBase off : BitVec 64} {m : Mem 64} {ts : List Ty}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    {k : Tup Val [i32] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hk : wp Γ Q X (k (rdU32At wmem off.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m :=
  vg_rd32_step hFn hInv hm hoff hw64 hk

public theorem rdU8_eq_of_lt_pub {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) : rdU8 w1 off = rdU8 w2 off :=
  rdU8_eq_of_lt h hoff

public theorem rdU32At_eq_of_lt_pub {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off :=
  rdU32At_eq_of_lt h hoff

public theorem bitvec_shl1_or_bit (v b : BitVec 32) (hv : v.toNat < 2 ^ 31)
    (hb01 : b = 0#32 ∨ b = 1#32) :
    ((v <<< 1) ||| b).toNat = 2 * v.toNat + b.toNat := by
  rcases hb01 with rfl | rfl
  · simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 32),
      Nat.or_comm, nat_lor_mul_pow2 1 v.toNat 1 (by decide)]; omega

end

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
