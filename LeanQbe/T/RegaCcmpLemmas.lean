module

public import LeanQbe.T.RegaLemmas3a
public import LeanQbe.T.RegaW62Lemmas
import LeanQbe.T.RegaProofKit

/-!
# Soundness for Wave 6.2-B `trySelectNeg` (`CSNEG`) & `ccmpPickStep` (`CCMP`/`CCMN`)

* `trySelectNeg_ok`: verifies dynamic `select (.bits w) c x (-x)` / `select (.bits w) c (-x) x`
  lowering via `GprTarget.selectNeg_spec`, `DefOk (.negVar w x)`, and `zeroUpper32SelectNeg`.
* `ccmpPickStep_ok`: verifies one `CCMP`/`CCMN` (`isOr := true`) step at `[32, 64]` (via
  `tryArg_ok`) or `< 32` unsigned/eq (via `widenZextArg32_ok` + `cmpOp_evalBits_zeroExtend_both`).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}

private theorem asNegOf_ok {G : VCtx} {nv w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hA : Agree T G nv st s σ)
    {a₁ : Arg Val (.bits w)} {a : Arg VNat (.bits w)} {x : Nat} {isNeg : Bool}
    (hrel : ArgRel G (.bits w) a₁ a)
    (h : asNegOf? st.defs w a = some (x, isNeg)) :
    ∃ vx : BitVec w, ⟨.bits w, vx, x⟩ ∈ G ∧ a₁.val = (if isNeg then -vx else vx) := by
  cases hrel with
  | imm _ => rega_absurd h
  | var hm =>
    rename_i v
    dsimp only [asNegOf?] at h
    cases hd : st.defs.find? v <;> rw [hd] at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨_, hm, rfl⟩
    rename_i df
    cases df with
    | negVar w' ax =>
      dsimp only at h
      cases heq : Nat.beq w' w <;>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨_, hm, rfl⟩
      · obtain rfl := Nat.beq_eq.mp heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact (hA.defs v _ hd).2 _ hm
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨_, hm, rfl⟩

private theorem asIncOrInv_ok {G : VCtx} {nv w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} (hA : Agree T G nv st s σ)
    (hw : [8, 16, 32, 64].contains w = true)
    {a₁ : Arg Val (.bits w)} {a : Arg VNat (.bits w)} {isInv : Bool} {y : Nat}
    (hrel : ArgRel G (.bits w) a₁ a)
    (h : asIncOrInv? st.defs w a = some (isInv, y)) :
    ∃ vy : BitVec w, ⟨.bits w, vy, y⟩ ∈ G ∧
      a₁.val = (if isInv then ~~~vy else vy + 1#w) := by
  have hw4 : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by simpa using hw
  cases hrel with
  | imm _ => rega_absurd h
  | var hm =>
    rename_i v
    dsimp only [asIncOrInv?] at h
    cases hd : st.defs.find? v <;> rw [hd] at h
    · rega_absurd h
    rename_i df
    cases df with
    | addImm64 x disp =>
      dsimp only at h; rega_peelIf hc at h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact (hA.defs v _ hd).2.1 _ hm
    | binVarImm w' op x c64 =>
      cases op <;> dsimp only at h <;> try (cases h; done)
      · rega_peelIf hc at h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
        obtain ⟨hwEq, hc1⟩ := hc; subst w'
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨vy, hmy, heq⟩ := (hA.defs v _ hd).2 _ hm
        exact ⟨vy, hmy, by simpa [RmwOp.eval, hc1] using heq⟩
      · rega_peelIf hc at h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
        obtain ⟨hwEq, hcm1⟩ := hc; subst w'
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨vy, hmy, heq⟩ := (hA.defs v _ hd).2 _ hm
        have hsub1 : vy - (~~~0#w) = vy + 1#w := by
          rcases hw4 with rfl | rfl | rfl | rfl <;> bv_omega
        dsimp only [RmwOp.eval] at heq
        rw [hcm1, hsub1] at heq
        exact ⟨vy, hmy, heq⟩
      · rega_peelIf hc at h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
        obtain ⟨hwEq, hcm1⟩ := hc; subst w'
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨vy, hmy, heq⟩ := (hA.defs v _ hd).2 _ hm
        have hxor1 : vy ^^^ (~~~0#w) = ~~~vy := by
          have hall : ∀ (m : Nat), (~~~0#m) = BitVec.allOnes m := fun m => by
            rcases m with _ | m <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi]
          rw [hall w]
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        dsimp only [RmwOp.eval] at heq
        rw [hcm1, hxor1] at heq
        exact ⟨vy, hmy, heq⟩
    | _ => rega_absurd h

private theorem trySelectExt_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {res}
    (h : trySelectExt I st code args dsts = some res) : opTag code = 13 := by
  delta trySelectExt at h
  cases hse : I.gpr.selectExt? <;> rw [hse] at h
  · rega_absurd h
  revert h; cases code <;> intro h <;>
    first | rfl | rega_absurd h

private theorem trySelectExt_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : trySelectExt T.toIsa st code args dsts = some (c, clob, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases code using OpCode.cases_select with
  | other _ hne => rw [trySelectExt_tag h] at hne; cases hne
  | select t =>
    delta trySelectExt at h
    cases hse : T.gpr.selectExt? with
    | none => rw [hse] at h; rega_absurd h
    | some selExtFn =>
      rw [hse] at h
      cases t with
      | bits w =>
        rcases args with ⟨ca, aa, ba, ⟨⟩⟩
        rcases args₁ with ⟨ca₁, aa₁, ba₁, ⟨⟩⟩
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with
        | vec _ => rega_absurd h
        | gpr rd =>
          dsimp only at h
          rega_peelIf hwOk at h
          rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, -⟩⟩⟩
          have hrdNS : rd ∉ T.frame.scratch :=
            hdg rd (by simp [tupDstGprs, tupFlatMap, PDst.gprs])
          have runGo : ∀ (opFirst : Bool) (base₁ op₁ : Arg Val (.bits w))
              (baseA opA : Arg VNat (.bits w)),
              ArgRel G (.bits w) base₁ baseA → ArgRel G (.bits w) op₁ opA →
              (if ca₁.val then aa₁.val else ba₁.val) =
                (if ca₁.val then (if opFirst then op₁.val else base₁.val)
                 else (if opFirst then base₁.val else op₁.val)) →
              (match baseA, asIncOrInv? st.defs w opA with
               | .var xa, some (isInv, yb) =>
                 (findGprFor T.toIsa true st.regs (.var xa)).bind fun ra =>
                   (findGprFor T.toIsa true st.regs (.var yb)).bind fun rb =>
                     tryArg T.toIsa st [] .bool ca fun pc =>
                       (selExtFn isInv w pc ra rb opFirst rd).map fun (dirs, cl) =>
                         (dirs, cl, Nat.beq w 32 && T.toIsa.gpr.zeroUpper32SelectExt)
               | _, _ => none) = some (c, clob, z32) →
              T.mach.Run host k s post := by
            intro opFirst base₁ op₁ baseA opA hbase hop heqVal hgo
            cases baseA with
            | imm _ =>
              cases asIncOrInv? st.defs w opA <;> rega_absurd hgo
            | var xa =>
              cases hio : asIncOrInv? st.defs w opA with
              | none => rw [hio] at hgo; rega_absurd hgo
              | some p =>
                rcases p with ⟨isInv, yb⟩
                rw [hio] at hgo; dsimp only at hgo
                cases hbase with | var hmxa =>
                obtain ⟨vy, hmyb, hopEq⟩ := asIncOrInv_ok hA hwOk hop hio
                obtain ⟨ra, hra, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨rb, hrb, hgo⟩ := Option.bind_eq_some_iff.mp hgo
                obtain ⟨pc, hsel, hregc, _, hpc⟩ := tryArg_ok hA hc hgo
                obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hsel
                simp only [Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl⟩
                obtain ⟨hraNS, hraG⟩ := findGprFor_ok hA hra
                obtain ⟨hrbNS, hrbG⟩ := findGprFor_ok hA hrb
                simp only [OpCode.wp_select, vals] at hwp
                rw [heqVal, hopEq] at hwp; dsimp only [Arg.val] at hwp
                refine T.gprSpec.selectExt_spec hse hfn hregc hraNS hrbNS hrdNS hpc
                  (hraG _ _ hmxa) (hrbG _ _ hmyb) hinf fun s' ⟨hrd, hz32, hm⟩ hfr => ?_
                by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32SelectExt) = true
                · obtain ⟨hw32, hzu⟩ := Bool.and_eq_true_iff.mp hz
                  obtain rfl := Nat.beq_eq.mp hw32
                  exact fin32 hz rfl rfl s' _ hwp (hz32 rfl hzu) hm hfr
                · exact fin (Bool.eq_false_iff.mpr hz) s' ⟨(_, ()), hwp, .cons hrd .nil⟩ hm
                    (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using hfr)
          rcases orElse_eq_some h with h1 | h2
          · exact runGo false aa₁ ba₁ aa ba ha hb (by cases ca₁.val <;> rfl) h1
          · exact runGo true ba₁ aa₁ ba aa hb ha (by cases ca₁.val <;> rfl) h2
      | _ => rega_absurd h

private theorem trySelectNeg_tag {I : Isa} {st : SymState I} {sig ts : List Ty}
    {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {res}
    (h : trySelectNeg I st code args dsts = some res) : opTag code = 13 := by
  delta trySelectNeg at h
  rcases orElse_eq_some h with h | hext
  · cases hsn : I.gpr.selectNeg? <;> rw [hsn] at h
    · rega_absurd h
    revert h; cases code <;> intro h <;>
      first | rfl | rega_absurd h
  · exact trySelectExt_tag hext

public theorem trySelectNeg_ok {G : VCtx} {nv k : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hA : Agree T G nv st s σ) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch)
    (hwp : code.wp (vals args₁) P) (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : trySelectNeg T.toIsa st code args dsts = some (c, clob, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  cases code using OpCode.cases_select with
  | other _ hne => rw [trySelectNeg_tag h] at hne; cases hne
  | select t =>
    delta trySelectNeg at h
    rcases orElse_eq_some h with h | hext
    case inr => exact trySelectExt_ok hA hargs hdg hwp hinf hext fin fin32
    cases hsn : T.gpr.selectNeg? with
    | none => rw [hsn] at h; rega_absurd h
    | some selNegFn =>
      rw [hsn] at h
      cases t with
      | bits w =>
        rcases args with ⟨ca, aa, ba, ⟨⟩⟩
        rcases args₁ with ⟨ca₁, aa₁, ba₁, ⟨⟩⟩
        rcases dsts with ⟨d0, ⟨⟩⟩
        cases d0 with
        | vec _ => rega_absurd h
        | gpr rd =>
          dsimp only at h
          rega_peelIf _ at h
          rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, -⟩⟩⟩
          obtain ⟨⟨x, negFirst⟩, hpair, h⟩ := Option.bind_eq_some_iff.mp h
          have hpairOk : ∃ vx : BitVec w, ⟨.bits w, vx, x⟩ ∈ G ∧
              aa₁.val = (if negFirst then -vx else vx) ∧
              ba₁.val = (if negFirst then vx else -vx) := by
            cases haN : asNegOf? st.defs w aa <;> rw [haN] at hpair
            · rega_absurd hpair
            cases hbN : asNegOf? st.defs w ba <;> rw [hbN] at hpair
            · rename_i pa; rcases pa with ⟨_, _ | _⟩ <;> rega_absurd hpair
            rename_i pa pb
            rcases pa with ⟨xa, na⟩; rcases pb with ⟨xb, nb⟩
            cases na <;> cases nb <;> dsimp only at hpair
            · rega_absurd hpair
            · rega_peelIf heq at hpair
              obtain rfl := Nat.beq_eq.mp heq
              cases hpair
              obtain ⟨va, hma, hva⟩ := asNegOf_ok hA ha haN
              obtain ⟨vb, hmb, hvb⟩ := asNegOf_ok hA hb hbN
              obtain rfl := hA.ctx_uniq hma hmb
              exact ⟨va, hma, by simpa using hva, by simpa using hvb⟩
            · rega_peelIf heq at hpair
              obtain rfl := Nat.beq_eq.mp heq
              cases hpair
              obtain ⟨va, hma, hva⟩ := asNegOf_ok hA ha haN
              obtain ⟨vb, hmb, hvb⟩ := asNegOf_ok hA hb hbN
              obtain rfl := hA.ctx_uniq hma hmb
              exact ⟨va, hma, by simpa using hva, by simpa using hvb⟩
            · rega_absurd hpair
          obtain ⟨vx, hmx, haEq, hbEq⟩ := hpairOk
          obtain ⟨rx, hrx, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨pc, hsel, hregc, _, hpc⟩ := tryArg_ok hA hc h
          obtain ⟨⟨c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hsel
          simp only [Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          obtain ⟨hrxNS, hrxG⟩ := findGprFor_ok hA hrx
          have hrdNS : rd ∉ T.frame.scratch :=
            hdg rd (by simp [tupDstGprs, tupFlatMap, PDst.gprs])
          simp only [OpCode.wp_select, vals] at hwp
          rw [haEq, hbEq] at hwp
          refine T.gprSpec.selectNeg_spec hsn hfn hregc hrxNS hrdNS hpc (hrxG _ _ hmx) hinf
            fun s' ⟨hrd, hz32, hm⟩ hfr => ?_
          by_cases hz : (Nat.beq w 32 && T.toIsa.gpr.zeroUpper32SelectNeg) = true
          · obtain ⟨hw32, hzu⟩ := Bool.and_eq_true_iff.mp hz
            obtain rfl := Nat.beq_eq.mp hw32
            exact fin32 hz rfl rfl s' _ hwp (hz32 rfl hzu) hm hfr
          · exact fin (Bool.eq_false_iff.mpr hz) s' ⟨(_, ()), hwp, .cons hrd .nil⟩ hm
              (by simpa [tupDstGprs, tupFlatMap, PDst.gprs] using hfr)
      | _ => rega_absurd h

public theorem ccmpPickStep_ok {G : VCtx} {nv k w : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {σ : List (BitVec 64)} {prevCond dstCond : T.Cond} {co : CmpOp}
    {a₁ b₁ : Arg Val (.bits w)} {a b : Arg VNat (.bits w)}
    {c : List T.Directive} {clob : FlagMask} {isNonCb : Bool}
    (hA : Agree T G nv st s σ)
    (ha : ArgRel G (.bits w) a₁ a) (hb : ArgRel G (.bits w) b₁ b)
    (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : ccmpPickStep T.toIsa st prevCond co a b = some (dstCond, c, clob, isNonCb))
    (kont : ∀ s',
      T.mach.evalCond s' dstCond = (T.mach.evalCond s prevCond || co.evalBits a₁.val b₁.val) →
      T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  delta ccmpPickStep at h
  obtain ⟨ccmpFn, hccmp, h⟩ := Option.bind_eq_some_iff.mp h
  cases hw32 : (Nat.beq w 32 || Nat.beq w 64) <;> rw [hw32] at h <;> dsimp only at h
  case true =>
    obtain ⟨pa, hb', hra, _, hpa⟩ := tryArg_ok hA ha h
    obtain ⟨pb, hm', hrb, _, hpb⟩ := tryArg_ok hA hb hb'
    obtain ⟨⟨d0, c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp hm'
    simp only [Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl, rfl, rfl⟩
    have hreg : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch :=
      fun r hr => (List.mem_append.mp hr).elim (hra r) (hrb r)
    exact T.gprSpec.ccmp_spec hccmp hfn hreg hpa hpb hinf fun s' ⟨hev, hm⟩ hfr =>
      kont s' (by simpa using hev) hm hfr
  case false =>
    rega_peelIf hlt at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hlt
    obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pb, hpb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨d0, c0, cl0⟩, hfn, hex⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl, rfl, rfl⟩
    have ⟨hra, hpaH⟩ := widenZextArg32_ok hlt.1 hA ha hpa
    have ⟨hrb, hpbH⟩ := widenZextArg32_ok hlt.1 hA hb hpb
    have hreg : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ T.frame.scratch :=
      fun r hr => (List.mem_append.mp hr).elim (hra r) (hrb r)
    have hevEq := cmpOp_evalBits_zeroExtend_both hlt.1 hlt.2 a₁.val b₁.val
    exact T.gprSpec.ccmp_spec hccmp hfn hreg hpaH hpbH hinf fun s' ⟨hev, hm⟩ hfr =>
      kont s' (by rw [← hevEq]; simpa using hev) hm hfr

public theorem Agree_ccmpKill {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s s' : T.mach.MData}
    {σ : List (BitVec 64)} {cl : FlagMask} (hA : Agree T G nv st s σ)
    (hfr : T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] cl) :
    Agree T G nv (ccmpKillState T.toIsa st cl) s' σ :=
  (hA.kill hfr).withFlags none trivial trivial

public theorem Agree_ccmpKill_frameNone {G : VCtx} {nv : Nat} {st st' : SymState T.toIsa}
    {s s' : T.mach.MData} {σ : List (BitVec 64)} {cl : FlagMask}
    (hst : st' = ccmpKillState T.toIsa st cl) (hA : Agree T G nv st' s σ)
    (hfr : T.mach.Frame T.gpr.condReads s s' T.frame.scratch [] FlagMask.none) :
    Agree T G nv st' s' σ := by
  subst hst
  have hidem : ccmpKillState T.toIsa (ccmpKillState T.toIsa st cl) FlagMask.none =
      ccmpKillState T.toIsa st cl := by
    dsimp only [ccmpKillState, killRegs, killZeroExt, killFlags]
    congr 1 <;> rw [List.filter_filter] <;> congr 1 <;> funext x
    · cases x.2 <;> simp [keepRegLoc, FlagMask.disjoint_none]
    · simp
  exact hidem ▸ Agree_ccmpKill hA hfr

public theorem Agree_push_bool {G : VCtx} {nv : Nat} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} (hA : Agree T G nv st s σ) (v : Bool) :
    Agree T (⟨.bool, v, nv⟩ :: G) (nv + 1) st s σ :=
  hA.bindNonVec (t := .bool) v id

end Lemmas

private theorem ccmpAsCmp?_tag {sig : List Ty} {code : OpCode sig [.bool]}
    {args : Tup (Arg VNat) sig} {res}
    (hc : ccmpAsCmp? code args = some res) : opTag code = 12 := by
  revert hc; cases code <;> intro hc <;>
    first | rfl | rega_absurd hc

public theorem opRel_ccmpAsCmp {G : VCtx} {op₁ : Op Val [.bool]} {op₂ : Op VNat [.bool]}
    (hop : OpRel G op₁ op₂) {w : Nat} {co : CmpOp} {a₂ b₂ : Arg VNat (.bits w)}
    (hc : ccmpAsCmp? op₂.code op₂.args = some ⟨w, co, a₂, b₂⟩) :
    ∃ a₁ b₁ : Arg Val (.bits w),
      ArgRel G (.bits w) a₁ a₂ ∧ ArgRel G (.bits w) b₁ b₂ ∧
      ∀ (P : Tup Val [.bool] → Prop), op₁.wp P → P (co.evalBits a₁.val b₁.val, ()) := by
  cases hop with
  | mk code hargs =>
    cases code using OpCode.cases_cmp_bool with
    | other _ hne => rw [ccmpAsCmp?_tag hc] at hne; cases hne
    | cmp co' t hm =>
      cases t with
      | bits w' =>
        rcases hargs with _ | ⟨ha, _ | ⟨hb, -⟩⟩
        dsimp only [ccmpAsCmp?] at hc
        simp only [Option.some.injEq, Sigma.mk.injEq] at hc
        obtain ⟨rfl, hrest⟩ := hc
        simp only [heq_eq_eq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl, rfl⟩ := hrest
        refine ⟨_, _, ha, hb, fun P hwp => ?_⟩
        simp only [Op.wp, OpCode.wp_cmp, liftCmp, vals] at hwp
        simpa using hwp
      | _ => rega_absurd hc

public theorem jumpTargets_loc_mem {I : Isa} :
    ∀ {ts : List Ty} {args : Tup (Arg VNat) ts} {ploc : List I.Loc}
      {argTgts : List (SymArg × I.Loc)},
    jumpTargets I args ploc = some argTgts → ∀ p ∈ argTgts, p.2 ∈ ploc
  | [], (), [], _, h => by
    dsimp only [jumpTargets] at h; cases h; intro _ hp; cases hp
  | [], (), _ :: _, _, h => nomatch h
  | _ :: _, _, [], _, h => nomatch h
  | t :: _, (a, args), loc :: locs, argTgts, h => by
    dsimp only [jumpTargets] at h
    cases hsa : toSymArg I t a <;> rw [hsa] at h
    · rega_absurd h
    cases hrest : jumpTargets I args locs <;> rw [hrest] at h
    · rega_absurd h
    cases h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (jumpTargets_loc_mem hrest p htl)

end Rega
end LeanQbe.T
