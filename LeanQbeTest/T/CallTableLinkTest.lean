/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainInline
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.MainLink
import LeanQbe.T.MainLinkScc
import LeanQbe.T.MainCertCore
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.MainSplice
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainCertSccElab

/-!
# End-to-End `callTable` Driver, Linking, & Certificate Tests (`IC-4a`)

Self-contained end-to-end verification of `IC-4a` (`<= std3`, zero `Amd64`/`Arm64` imports):
1. Executable mock `Target` (`mockTarget`) with `callIdxReg? := some 10`, `tableStride := 2`,
   `.text` jump-trampoline `emitTable`, `PostPairOkTables`, `Rega.LabelClean`, `EmitTableClean`,
   both `TargetLayout.ofClean` and `labelsNodup`-backed `TargetLayout`, `TargetInit`, and
   `mockTablesOk_of_infix` proving `mockTarget.TablesOk`.
2. Zero-diff sanity on `compileModule`, `compile_sound`, and `LinkedCert`.
3. `Fn.computeHintsTables`, `compileModuleTables`, `compileTables_sound`, `CompiledTables`,
   concrete `TargetInit.run_tables_ret1_i64` execution, and Pitfall-5 empty-table non-zero-leaf
   frame allocation.
4. First-order `MainFlat` parity (`compileFlatFnTables_eq_compileFnTables` and
   `compileModuleFlatTables_eq`, including `.pair i64 i64` signature legalization).
5. Inliner integration (`compileModuleOptInlineTables` & `compileTables_sound_optInline`).
6. Mutually recursive indirect `.callTable` dispatch via `compileModuleRecTables` and
   `compileModuleRecTables_sound` + `run_rec_tables_ret1_i64`.
7. Multi-chunk `LinkedCertTables` & `linked_seg_cert_tables!` (single `.text` trampoline emission
   across chunks, `ofClean` & `ofLabelsNodup` & `ofNil`, `fnSpec_noExit_of_legalSigAll`,
   `eventually_ret1_i64`, and `MainCertBinaryHost`).
8. Mixed `.legacy` + `.acyc` + `.recBudgetSCC` `LinkedCertSccTables` &
   `compile_linked_budget_scc_tables!` (both `(flat := false)` and `(flat := true)` code parity,
   zero-recompilation `ofLinkedCert` + `weakenTablesOfNodup` + `appendOfNodup` legacy linking, and
   closed `eventually_ret1_i64_of_le` concrete execution) + `#assert_std3` audits.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CallTableLinkTest

open LeanQbe.T LeanQbe.T.Notation LeanQbe.T.LinkRec LeanQbe.T.LinkScc
open Std Std.ExtHashMap Kraken.Bedrock2.Test

meta section
open Lean Elab Command

private meta def addSplicedHintsTables (nm : Name) (isaExpr : Lean.Expr) (isa : Isa)
    [ToExpr isa.Reg] [ToExpr isa.VReg] [ToExpr isa.Cond]
    (lt : LegalTarget) (fns : List Fn) : CommandElabM Unit := do
  let declNm := (← getCurrNamespace) ++ nm
  let hints : List isa.Hints := fns.map (Fn.computeHintsTables isa lt)
  let hExpr := Lean.toExpr hints
  let hTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``LeanQbe.T.Isa.Hints) isaExpr)
  let decl := Declaration.defnDecl {
    name := declNm, levelParams := [], type := hTy, value := hExpr,
    hints := .abbrev, safety := .safe }
  liftCoreM do
    addDecl decl
    compileDecl decl
end

/-! ## 1. Self-Contained Executable Mock `Target` with `.text` Jump Trampolines -/

private inductive MockAlu where
  | add | sub | cmpEq
  deriving DecidableEq

private inductive MockSrc where
  | reg (r : Nat) | imm (c : BitVec 64)
  deriving DecidableEq

private inductive MockDir where
  | label (l : Sym)
  | nop
  | clearF
  | mov (d s : Nat)
  | movi (d : Nat) (c : BitVec 64)
  | setcc (d : Nat) (c : Bool)
  | jmp (l : Sym)
  | jcc (c : Bool) (l : Sym)
  | jnz8 (r : Nat) (l : Sym)
  | alu (op : MockAlu) (w : Nat) (d : Nat) (a b : MockSrc)
  | zext (w : Nat) (r : Nat)
  | spAdd (c : BitVec 64)
  | slotSt (i : Nat) (r : Nat)
  | slotLd (r : Nat) (i : Nat)
  | call (l : Sym)
  | callTable (tbl : Sym) (r : Nat)
  | ret
  deriving DecidableEq

meta section
deriving instance Lean.ToExpr for MockAlu
deriving instance Lean.ToExpr for MockSrc
deriving instance Lean.ToExpr for MockDir
end

private structure MockState where
  gpr : Nat → BitVec 64
  zf : Bool
  mem : Mem 64

structure MockHost where
  prog : List MockDir
  len_lt : prog.length < 2 ^ 64

def MockState.setGpr (s : MockState) (d : Nat) (v : BitVec 64) : MockState :=
  { s with gpr := fun r => if r = d then v else s.gpr r }

def MockState.evalCond (s : MockState) (c : Bool) : Bool :=
  if c then s.zf else !s.zf

def MockState.evalSrc (s : MockState) : MockSrc → BitVec 64
  | .reg r => s.gpr r | .imm c => c

def mockLabelAddr (h : MockHost) (l : Sym) : Nat :=
  (h.prog.findIdx? (· == MockDir.label l)).getD h.prog.length

def mockAluEval (op : MockAlu) (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  let a := x.setWidth w; let b := y.setWidth w
  match op with
  | .add => (a + b).setWidth 64
  | .sub => (a - b).setWidth 64
  | .cmpEq => BitVec.ofNat 64 (a == b).toNat

def mockExecI (h : MockHost) (s : MockState) (pc : Nat) :
    MockDir → Option (MockState × Nat)
  | .label _ | .nop => some (s, pc + 1)
  | .clearF => some ({ s with zf := false }, pc + 1)
  | .mov d r => some (s.setGpr d (s.gpr r), pc + 1)
  | .movi d c => some (s.setGpr d c, pc + 1)
  | .setcc d c => some (s.setGpr d (BitVec.ofNat 64 (s.evalCond c).toNat), pc + 1)
  | .jmp l => some (s, mockLabelAddr h l)
  | .jcc c l => some (s, if s.evalCond c then mockLabelAddr h l else pc + 1)
  | .jnz8 r l => some (s, if (s.gpr r).setWidth 8 != 0 then mockLabelAddr h l else pc + 1)
  | .alu op w d a b =>
      some (s.setGpr d (mockAluEval op w (s.evalSrc a) (s.evalSrc b)), pc + 1)
  | .zext w r => some (s.setGpr r (((s.gpr r).setWidth w).setWidth 64), pc + 1)
  | .spAdd c => some (s.setGpr 4 (s.gpr 4 + c), pc + 1)
  | .slotSt i r =>
      let addr := s.gpr 4 + BitVec.ofNat 64 (8 * i)
      some ({ s with mem := storeMem s.mem i64 addr (s.gpr r) }, pc + 1)
  | .slotLd r i =>
      let addr := s.gpr 4 + BitVec.ofNat 64 (8 * i)
      (loadVal s.mem i64 addr).map fun v => (s.setGpr r v, pc + 1)
  | .call l =>
      let sp' := s.gpr 4 - 8
      some ({ s.setGpr 4 sp' with mem := storeMem s.mem i64 sp' (BitVec.ofNat 64 (pc + 1)) },
        mockLabelAddr h l)
  | .callTable tbl r =>
      let sp' := s.gpr 4 - 8
      let off := BitVec.ofNat 64 (2 * (s.gpr r).toNat)
      let dst := (BitVec.ofNat 64 (mockLabelAddr h tbl) + off).toNat
      some ({ s.setGpr 4 sp' with mem := storeMem s.mem i64 sp' (BitVec.ofNat 64 (pc + 1)) }, dst)
  | .ret =>
      (loadVal s.mem i64 (s.gpr 4)).map fun ra => (s.setGpr 4 (s.gpr 4 + 8), ra.toNat)

def mockExec (h : MockHost) (st : MockState × Nat) : Option (MockState × Nat) :=
  match h.prog[st.2]? with
  | some ins => mockExecI h st.1 st.2 ins
  | none => none

@[reducible] def mockMach : Machine Nat Empty Bool MockDir where
  MData := MockState
  Addr := Nat
  State := MockState × Nat
  Host := MockHost
  getGpr s r := s.gpr r
  getVec _ v := v.elim
  evalCond s c := s.evalCond c
  mem s := s.mem
  mkState s a := (s, a)
  pc st := st.2
  data st := st.1
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog h := h.prog
  addrOf _ k := k
  labelAddr := mockLabelAddr
  addrBits a := BitVec.ofNat 64 a
  ofBits bv := bv.toNat
  addrValid a := a < 2 ^ 64
  addrBits_ofBits bv := by simp
  ofBits_addrBits ha := Nat.mod_eq_of_lt ha
  addrValid_ofBits bv := bv.isLt
  addrValid_labelAddr h l := by
    dsimp only [mockLabelAddr]
    cases hf : h.prog.findIdx? (· == MockDir.label l) with
    | none => simpa using h.len_lt
    | some idx => exact Nat.lt_trans (List.findIdx?_eq_some_iff_getElem.mp hf).1 h.len_lt
  step h st P := ∃ st', mockExec h st = some st' ∧ P st'

def mockSrcOf {w : Nat} : PArg Nat Empty Bool (.bits w) → Option MockSrc
  | .gpr r => some (.reg r)
  | .imm c => some (.imm (c.setWidth 64))

def mockAluIns (op : MockAlu) (w d : Nat)
    (pa pb : PArg Nat Empty Bool (.bits w)) : Option (List MockDir × FlagMask) :=
  if w == 32 || w == 64 then
    match mockSrcOf pa, mockSrcOf pb with
    | some a, some b => some ([.alu op w d a b], FlagMask.none)
    | _, _ => none
  else none

def mockOp : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Nat Empty Bool) sig →
    Tup (PDst Nat Empty Bool) rs → VariantHint → Option (List MockDir × FlagMask)
  | _, _, .add (.bits w), (pa, pb, ()), (.gpr d, ()), _ => mockAluIns .add w d pa pb
  | _, _, .sub (.bits w), (pa, pb, ()), (.gpr d, ()), _ => mockAluIns .sub w d pa pb
  | _, _, .cmp .eq (.bits w) .bool rfl, (pa, pb, ()), (.gpr d, ()), _ =>
      mockAluIns .cmpEq w d pa pb
  | _, _, _, _, _, _ => none

@[reducible] def mockGpr : GprIsa Nat Empty Bool MockDir where
  condReads _ := 0x01#8
  negCond := not
  zeroFlags := [true]
  clearFlags := [.clearF]
  mov d s := [.mov d s]
  movi d c := [.movi d c]
  setcc d c := [.setcc d c]
  jmp l := [.jmp l]
  jcc c l := [.jcc c l]
  jnzGpr r l := ([.jnz8 r l], FlagMask.none)
  op := mockOp
  load _ _ _ := none
  store _ _ _ := none
  supportsScalarOp := defaultSupportsScalarOp [8, 16, 32, 64] false false false

def mockEmitTableBody (targets : List Sym) : List MockDir :=
  match targets with
  | [] => []
  | f0 :: rest => .jmp f0 :: rest.flatMap (fun f => [.nop, .jmp f])

def mockEmitTable (tbl : CallTable) : List MockDir :=
  .label tbl.name :: mockEmitTableBody tbl.targets

def mockCanonAbi : Ty → Nat → List MockDir × FlagMask
  | .bool, r => ([.zext 8 r], FlagMask.none)
  | .bits n, r => if n == 64 then ([], FlagMask.none) else ([.zext n r], FlagMask.none)
  | _, _ => ([], FlagMask.none)

@[reducible] def mockFrame : FrameIsa Nat MockDir where
  label := .label
  sp := 4
  scratch := [11]
  allocatable := [0, 1, 2, 6, 7, 8, 9, 10]
  calleeSaved := [3, 5, 12]
  raRegs := []
  argRegs := [7, 6, 2, 1]
  retRegs := [0, 2]
  raBytes := 8
  frameSize ns := 8 * ns
  prologue ns := ([.spAdd (-BitVec.ofNat 64 (8 * ns))], FlagMask.none)
  epilogue ns := ([.spAdd (BitVec.ofNat 64 (8 * ns))], FlagMask.none)
  slotSt i r := [.slotSt i r]
  slotLd r i := [.slotLd r i]
  canonAbi := mockCanonAbi
  call l := [.call l]
  exitJmp l := [.jmp l]
  ret := [.ret]
  leafZeroFrame := true
  callIdxReg? := some 10
  tableStride := 2
  callTable tbl r := [.callTable tbl r]
  emitTable := mockEmitTable

@[reducible] def mockIsa : Isa where
  Reg := Nat
  VReg := Empty
  Cond := Bool
  Directive := MockDir
  gpr := mockGpr
  vec := VecIsa.empty Nat Bool MockDir
  frame := mockFrame

private theorem mockRun_instr {h : MockHost} {k k' : Nat} {ins : MockDir} {s s' : MockState}
    {post : mockMach.State → Prop} (hi : h.prog[k]? = some ins)
    (he : mockExecI h s k ins = some (s', k')) (hk : mockMach.Run h k' s' post) :
    mockMach.Run h k s post :=
  step_cps _ _ _ ⟨(s', k'), by simp [mockExec, hi, he], hk⟩

private theorem mockFallsTo_one {h : MockHost} {k : Nat} {ins : MockDir} {g : List Nat}
    {f : FlagMask} {s s' : MockState} {Q : MockState → Prop} {post : mockMach.State → Prop}
    (he : mockExecI h s k ins = some (s', k + 1)) (hq : Q s')
    (hfr : mockMach.Frame mockGpr.condReads s s' g [] f) :
    mockMach.FallsTo mockGpr.condReads h k [ins] g [] f s Q post := fun hc hk =>
  mockRun_instr (List.isInfixAt_singleton.mp hc) he (hk s' hq hfr)

private theorem mockFrame_setGpr (s : MockState) (d : Nat) (v : BitVec 64) (g : List Nat)
    (hd : d ∈ g) (f : FlagMask) : mockMach.Frame mockGpr.condReads s (s.setGpr d v) g [] f :=
  ⟨fun r hr => by
      show (if r = d then v else s.gpr r) = s.gpr r
      simp [show r ≠ d from fun e => hr (e ▸ hd)],
    fun v => v.elim, fun _ _ => rfl⟩

private theorem mockCell64_region8 {a v : BitVec 64} {f : Mem 64} (h : cell64 a v f) :
    region a 8 f :=
  ⟨Int.toBytes 8 v.toInt, Int.toBytes_length _ _, h.symm⟩

private theorem mockStore_region8 {a : BitVec 64} (v : BitVec 64) {G : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ G) m) : (cell64 a v ⋆ G) (storeMem m i64 a v) := by
  obtain ⟨_, hv0⟩ := region_sep_cell64 h
  exact (store_cell64 v hv0).2

private theorem mockSrcOf_eval {w : Nat} (hw : w ≤ 64) {pa : PArg Nat Empty Bool (.bits w)}
    {ms : MockSrc} {v : BitVec w} {s : MockState}
    (hms : mockSrcOf pa = some ms) (hv : mockMach.PArgHolds s (.bits w) pa v) :
    (s.evalSrc ms).setWidth w = v := by
  cases pa with
  | gpr r => simp only [mockSrcOf, Option.some.injEq] at hms; subst hms; exact hv.2
  | imm c =>
    simp only [mockSrcOf, Option.some.injEq] at hms; subst hms
    have he : c = v := hv; subst he
    exact (BitVec.setWidth_setWidth_of_le c hw).trans (BitVec.setWidth_eq c)
  | vec v => exact v.elim

private theorem mockAluIns_unpack {op : MockAlu} {w d : Nat}
    {pa pb : PArg Nat Empty Bool (.bits w)} {c : List MockDir} {clob : FlagMask}
    (h : mockAluIns op w d pa pb = some (c, clob)) :
    w ≤ 64 ∧ ∃ a b, mockSrcOf pa = some a ∧ mockSrcOf pb = some b ∧
      c = [.alu op w d a b] ∧ clob = FlagMask.none := by
  dsimp only [mockAluIns] at h
  split at h <;> try cases h
  rename_i hw
  have hwle : w ≤ 64 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with rfl | rfl <;> decide
  cases ha : mockSrcOf pa <;> cases hb : mockSrcOf pb <;> simp [ha, hb] at h
  exact ⟨hwle, _, _, rfl, rfl, h.1.symm, h.2.symm⟩

private theorem mockAlu_spec_aux {h : MockHost} {k w rd : Nat}
    {op : MockAlu} {evalFn : BitVec w → BitVec w → BitVec w}
    (heval : ∀ {x y : BitVec 64}, w ≤ 64 →
      (mockAluEval op w x y).setWidth w = evalFn (x.setWidth w) (y.setWidth w))
    {pa pb : PArg Nat Empty Bool (.bits w)} {va vb : BitVec w}
    {c : List MockDir} {clob : FlagMask} {P : Tup Val [.bits w] → Prop}
    {s : MockState} {post : mockMach.State → Prop}
    (hop : mockAluIns op w rd pa pb = some (c, clob))
    (hva : mockMach.PArgHolds s (.bits w) pa va)
    (hvb : mockMach.PArgHolds s (.bits w) pb vb)
    (hwp : P (evalFn va vb, ())) :
    mockMach.FallsTo mockGpr.condReads h k c
      (@tupDstGprs Nat Empty Bool [.bits w] (.gpr rd, ()) ++ [11]) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (mockMach.PDstHolds s') (.gpr rd, ()) rvs) ∧
        s'.mem = s.mem)
      post := by
  obtain ⟨hwle, sa, sb, hsa, hsb, rfl, rfl⟩ := mockAluIns_unpack hop
  have ea := mockSrcOf_eval hwle hsa hva; have eb := mockSrcOf_eval hwle hsb hvb
  refine mockFallsTo_one rfl ⟨⟨(evalFn va vb, ()), hwp, .cons ⟨hwle, ?_⟩ .nil⟩, rfl⟩
    (mockFrame_setGpr _ _ _ _ (by simp [tupDstGprs]) _)
  change ((s.setGpr rd _).gpr rd).setWidth w = evalFn va vb
  simp only [MockState.setGpr, ↓reduceIte]
  rw [heval hwle, ea, eb]

private theorem mockOp_spec_aux {h : MockHost} {k : Nat} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Nat Empty Bool) sig}
    {dsts : Tup (PDst Nat Empty Bool) rs} {vh : VariantHint}
    {c : List MockDir} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MockState} {post : mockMach.State → Prop}
    (hop : mockOp code pas dsts vh = some (c, clob))
    (hrel : TRel (mockMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    mockMach.FallsTo mockGpr.condReads h k c (tupDstGprs dsts ++ [11]) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (mockMach.PDstHolds s') dsts rvs) ∧ s'.mem = s.mem)
      post := by
  cases code with
  | add t =>
    cases t with
    | bits w =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with
      | vec v => exact v.elim
      | gpr rd =>
        rcases vs with ⟨va, vb, ⟨⟩⟩
        cases hrel with | cons hva hr2 => cases hr2 with | cons hvb _ =>
        dsimp only [OpCode.wp, lift2] at hwp
        exact mockAlu_spec_aux (op := .add) (evalFn := (· + ·))
          (fun hw => by simp [mockAluEval, BitVec.setWidth_setWidth_of_le _ hw])
          hop hva hvb hwp
    | _ => cases hop
  | sub t =>
    cases t with
    | bits w =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with
      | vec v => exact v.elim
      | gpr rd =>
        rcases vs with ⟨va, vb, ⟨⟩⟩
        cases hrel with | cons hva hr2 => cases hr2 with | cons hvb _ =>
        dsimp only [OpCode.wp, lift2] at hwp
        exact mockAlu_spec_aux (op := .sub) (evalFn := (· - ·))
          (fun hw => by simp [mockAluEval, BitVec.setWidth_setWidth_of_le _ hw])
          hop hva hvb hwp
    | _ => cases hop
  | cmp co t u _ =>
    cases co with
    | eq =>
      cases t with
      | bits w =>
        cases u with
        | bool =>
          rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
          cases pd with
          | vec v => exact v.elim
          | flag _ => dsimp only [mockOp] at hop; cases hop
          | gpr rd =>
            obtain ⟨hwle, sa, sb, hsa, hsb, rfl, rfl⟩ := mockAluIns_unpack hop
            rcases vs with ⟨va, vb, ⟨⟩⟩
            cases hrel with | cons hva hr2 => cases hr2 with | cons hvb _ =>
            have ea := mockSrcOf_eval hwle hsa hva; have eb := mockSrcOf_eval hwle hsb hvb
            refine mockFallsTo_one rfl ⟨⟨(va == vb, ()), hwp, .cons ?_ .nil⟩, rfl⟩
              (mockFrame_setGpr _ _ _ _ (by simp [tupDstGprs]) _)
            change ((s.setGpr rd _).gpr rd).setWidth 8 = BitVec.ofNat 8 (va == vb).toNat
            simp only [MockState.setGpr, ↓reduceIte, mockAluEval, ea, eb]
            cases (va == vb) <;> rfl
        | _ => cases hop
      | _ => cases hop
    | _ => cases hop
  | _ => cases hop

theorem mockGprSpec : GprTarget mockMach mockGpr mockFrame.scratch where
  negCond_reads _ := rfl
  negCond_eval s c := by cases c <;> simp [MockState.evalCond]
  clearFlags_spec := mockFallsTo_one rfl
    ⟨fun c hc => by simp at hc; subst hc; rfl, rfl⟩
    ⟨fun _ _ => rfl, fun v => v.elim, fun c h => by cases c <;> exact absurd h (by decide)⟩
  mov_spec := mockFallsTo_one rfl ⟨by simp [MockState.setGpr], rfl⟩
    (mockFrame_setGpr _ _ _ _ (by simp) _)
  movi_spec := mockFallsTo_one rfl ⟨by simp [MockState.setGpr], rfl⟩
    (mockFrame_setGpr _ _ _ _ (by simp) _)
  setcc_spec {_ _ rd c s _} _ := mockFallsTo_one rfl
    ⟨by
      change ((s.setGpr rd (BitVec.ofNat 64 (s.evalCond c).toNat)).gpr rd).setWidth 8 =
        BitVec.ofNat 8 (s.evalCond c).toNat
      simp only [MockState.setGpr, ↓reduceIte]
      cases s.evalCond c <;> rfl, rfl⟩
    (mockFrame_setGpr _ _ _ _ (by simp) _)
  jmp_spec hc hj hk := by
    have hi : _ = some _ := List.isInfixAt_singleton.mp hc
    dsimp only [mockMach] at hi hj
    exact mockRun_instr hi (by simp only [mockExecI, hj])
      (hk _ (Machine.Frame.refl _ _ _ _ _) rfl)
  jcc_spec {h k j c l s post} hc hj hk := by
    have hi : _ = some _ := List.isInfixAt_singleton.mp hc
    have hstep := hk s (Machine.Frame.refl _ _ _ _ _) rfl
    dsimp only [mockMach] at hi hj hstep
    cases hb : s.evalCond c
    · exact mockRun_instr hi
        (by simp only [mockExecI, hb, Bool.false_eq_true, ↓reduceIte]; rfl) (hstep.2 hb)
    · exact mockRun_instr hi (by simp only [mockExecI, hb, ↓reduceIte, hj]) (hstep.1 hb)
  jnzGpr_spec {h k j r l b s post} hc hj _ hb hk := by
    have hi : _ = some _ := List.isInfixAt_singleton.mp hc
    have hstep := hk s (Machine.Frame.refl _ _ _ _ _) rfl
    dsimp only [mockMach] at hi hj hstep
    change (s.gpr r).setWidth 8 = BitVec.ofNat 8 b.toNat at hb
    cases b
    · exact mockRun_instr hi (by simp [mockExecI, hb]) (hstep.2 rfl)
    · exact mockRun_instr hi (by simp only [mockExecI, hb, hj]; rfl) (hstep.1 rfl)
  op_spec hop _ _ hrel hwp := mockOp_spec_aux hop hrel hwp
  load_spec hop := by simp at hop
  store_spec hop := by simp at hop

def mockFramePreds : FramePreds mockMach where
  RetAddr a (ra : Nat) m := ra < 2 ^ 64 ∧ cell64 a (BitVec.ofNat 64 ra) m
  raReg _ _ := True
  spEntry _ := True
  spOk _ := True
  Saved sp (ra : Nat) _ m := ra < 2 ^ 64 ∧ cell64 sp (BitVec.ofNat 64 ra) m

theorem mockFrameSpec_spec : FrameSpec mockMach mockFrame mockGpr.condReads mockFramePreds where
  sp_disj := by decide
  scratch_disj := by decide
  cs_disj := by decide
  ra_disj := by decide
  argRegs_nodup := by decide
  retRegs_nodup := by decide
  retAddr_region _ _ _ h := mockCell64_region8 h.2
  raReg_of_raRegs _ _ _ _ _ := trivial
  slots_le_frameSize _ := Nat.le_refl _
  spOk_frame _ _ _ := trivial
  spEntry_call _ _ _ := trivial
  labelAddr_eq {h k l} hk hlt := by
    change h.prog[k]? = some (MockDir.label l) at hk
    change ∀ j < k, h.prog[j]? ≠ some (MockDir.label l) at hlt
    show (h.prog.findIdx? (· == MockDir.label l)).getD h.prog.length = k
    have hk' : k < h.prog.length := by
      rcases Nat.lt_or_ge k h.prog.length with hh | hh
      · exact hh
      · rw [List.getElem?_eq_none hh] at hk; cases hk
    rw [(List.findIdx?_eq_some_iff_getElem (xs := h.prog)).mpr ⟨hk', ?_, ?_⟩]
    · rfl
    · rw [List.getElem?_eq_getElem hk'] at hk; simp [Option.some.inj hk]
    · intro j hj
      have hne := hlt j hj
      rw [List.getElem?_eq_getElem (Nat.lt_trans hj hk')] at hne
      simpa using hne
  label_spec hi hk := mockRun_instr hi rfl hk
  prologue_spec _ _ _ hm :=
    mockFallsTo_one rfl
      ⟨by show _ + -BitVec.ofNat 64 _ = _ - BitVec.ofNat 64 _; rw [BitVec.sub_eq_add_neg], hm⟩
      (mockFrame_setGpr _ _ _ _ (by simp) _)
  epilogue_spec _ _ hm :=
    mockFallsTo_one rfl
      ⟨rfl, trivial, by
        show ((_ ⋆ region _ (8 * _ - 8 * _)) ⋆ _) _
        rw [Nat.sub_self, region_zero, sep_emp]; exact hm⟩
      (mockFrame_setGpr _ _ _ _ (by simp) _)
  slotSt_spec _ _ hm :=
    mockFallsTo_one rfl (mockStore_region8 _ hm)
      ⟨fun _ _ => rfl, fun v => v.elim, fun _ _ => rfl⟩
  slotLd_spec {_ _ i rd v s _ _} _ _ hm := by
    have hl : loadVal s.mem i64 (s.gpr 4 + BitVec.ofNat 64 (8 * i)) = some v := loadVal_cell64 hm
    exact mockFallsTo_one (s' := s.setGpr rd v) (by simp [mockExecI, hl])
      ⟨by simp [MockState.setGpr], rfl⟩
      (mockFrame_setGpr _ _ _ _ (by simp) _)
  canonAbi_spec {h k t r v s post} ht _ hg := by
    rcases ht with rfl | ⟨n, hn, rfl⟩
    · refine mockFallsTo_one rfl ⟨?_, rfl⟩ (mockFrame_setGpr _ _ _ _ (by simp) _)
      change ((s.setGpr r _).gpr r) = BitVec.ofNat 64 v.toNat
      simp only [MockState.setGpr, ↓reduceIte]
      change (s.gpr r).setWidth 8 = BitVec.ofNat 8 v.toNat at hg
      rw [hg]; cases v <;> rfl
    · have hn' : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by simpa using hn
      have hgv : (s.gpr r).setWidth n = v := hg.2
      rcases hn' with rfl | rfl | rfl | rfl <;>
        first
        | exact mockFallsTo_one rfl ⟨⟨by decide, by simp [MockState.setGpr, hgv]⟩, rfl⟩
            (mockFrame_setGpr _ _ _ _ (by simp) _)
        | refine Machine.FallsTo.nil ⟨⟨by decide, ?_⟩, rfl⟩
      show s.gpr r = v.setWidth 64
      rw [← hgv, BitVec.setWidth_eq, BitVec.setWidth_eq]
  call_spec {h k sym s G post} hc hm hk := by
    have hi := List.isInfixAt_singleton.mp hc
    have hk' : k < h.prog.length := by
      rcases Nat.lt_or_ge k h.prog.length with hh | hh
      · exact hh
      · rw [List.getElem?_eq_none hh] at hi; cases hi
    have hlt : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk' h.len_lt
    refine mockRun_instr hi rfl ?_
    refine hk _ rfl (mockFrame_setGpr _ _ _ _ (by simp) _) trivial ?_
    show ((fun m => k + 1 < 2 ^ 64 ∧ cell64 (s.gpr 4 - 8) (BitVec.ofNat 64 (k + 1)) m) ⋆ G) _
    rw [sep_pure_l]; exact ⟨hlt, mockStore_region8 _ hm⟩
  exitJmp_spec hc hk :=
    mockRun_instr (List.isInfixAt_singleton.mp hc) rfl
      (hk _ (Machine.Frame.refl _ _ _ _ _) rfl)
  ret_spec {h k s ra R post} hc _ hm hk := by
    have hi : h.prog[k]? = some .ret := List.isInfixAt_singleton.mp hc
    obtain ⟨hlt, hm⟩ := sep_pure_l.mp hm
    have hl : loadVal s.mem i64 (s.gpr 4) = some (BitVec.ofNat 64 ra) := loadVal_cell64 hm
    have hra : (BitVec.ofNat 64 ra).toNat = ra :=
      (BitVec.toNat_ofNat (w := 64) (x := ra)).trans (Nat.mod_eq_of_lt hlt)
    exact mockRun_instr (s' := s.setGpr 4 (s.gpr 4 + 8)) hi (by simp [mockExecI, hl, hra])
      (hk _ (mockFrame_setGpr s 4 (s.gpr 4 + 8) [4, 11] (by simp) FlagMask.none).1
        (fun v => v.elim) (by simp [MockState.setGpr]) rfl)
  callIdxReg_disj h := by simp at h; subst h; decide
  callTable_spec {h k tblName r idx s G post} hreg hc hidx hm hk := by
    dsimp only [mockFrame, mockMach] at hreg hc hidx hm hk
    simp only [Option.some.injEq] at hreg; subst hreg
    have hi : h.prog[k]? = some (.callTable tblName 10) := List.isInfixAt_singleton.mp hc
    have hk' : k < h.prog.length := by
      rcases Nat.lt_or_ge k h.prog.length with hh | hh
      · exact hh
      · rw [List.getElem?_eq_none hh] at hi; cases hi
    have hlt : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk' h.len_lt
    have hidxNat : (s.gpr 10).toNat = idx.toNat := by
      have heq : s.gpr 10 = idx.setWidth 64 := hidx.2
      rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
    let sp' := s.gpr 4 - 8
    let s' : MockState :=
      { s.setGpr 4 sp' with mem := storeMem s.mem i64 sp' (BitVec.ofNat 64 (k + 1)) }
    have hfr : mockMach.Frame mockGpr.condReads s s' ([4] ++ [11]) [] FlagMask.all :=
      ⟨(mockFrame_setGpr s 4 sp' [4, 11] (by simp) FlagMask.all).1,
        fun v => v.elim, fun c h => by cases c <;> exact absurd h (by decide)⟩
    refine mockRun_instr (s' := s') hi
      (k' := (BitVec.ofNat 64 (mockLabelAddr h tblName) + BitVec.ofNat 64 (2 * idx.toNat)).toNat)
      (by simp only [mockExecI, hidxNat]; rfl) ?_
    refine hk s' (by simp [s', MockState.setGpr, sp']) hfr trivial ?_
    show ((fun m => k + 1 < 2 ^ 64 ∧ cell64 sp' (BitVec.ofNat 64 (k + 1)) m) ⋆ G) s'.mem
    rw [sep_pure_l]; exact ⟨hlt, mockStore_region8 _ hm⟩

def mockFrameTarget : FrameTarget mockMach mockFrame mockGpr.condReads where
  toFramePreds := mockFramePreds
  spec := mockFrameSpec_spec

@[reducible] def mockTarget : Target where
  toIsa := mockIsa
  mach := mockMach
  gprSpec := mockGprSpec
  frameSpec := mockFrameTarget
  vecSpec := VecTarget.empty _ _ _ _ _
  gprSpecExt := {}

instance : PostPairOk mockTarget := PostPairOkTables.toPostPairOk

/-! ### `LabelClean`, `EmitTableClean`, `TargetLayout`s, `TablesOk`, and `TargetInit` -/

private theorem noLab_single {d : MockDir} (h : ∀ l, d ≠ .label l) :
    Rega.NoLab mockIsa [d] := fun l hm => by
  simp only [List.mem_singleton] at hm; exact h l hm.symm

private theorem noLab_mockOp {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Nat Empty Bool) sig} {dsts : Tup (PDst Nat Empty Bool) rs}
    {vh : VariantHint} {c : List MockDir} {cl : FlagMask}
    (hop : mockOp code pas dsts vh = some (c, cl)) : Rega.NoLab mockIsa c := by
  cases code with
  | add t =>
    cases t with
    | bits _ =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with | vec v => exact v.elim | gpr _ =>
      obtain ⟨_, _, _, _, _, rfl, _⟩ := mockAluIns_unpack hop
      exact noLab_single fun _ h => by cases h
    | _ => cases hop
  | sub t =>
    cases t with
    | bits _ =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with | vec v => exact v.elim | gpr _ =>
      obtain ⟨_, _, _, _, _, rfl, _⟩ := mockAluIns_unpack hop
      exact noLab_single fun _ h => by cases h
    | _ => cases hop
  | cmp co t u _ =>
    cases co with
    | eq =>
      cases t with
      | bits _ =>
        cases u with
        | bool =>
          rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
          cases pd with
          | vec v => exact v.elim
          | flag _ => dsimp only [mockOp] at hop; cases hop
          | gpr _ =>
            obtain ⟨_, _, _, _, _, rfl, _⟩ := mockAluIns_unpack hop
            exact noLab_single fun _ h => by cases h
        | _ => cases hop
      | _ => cases hop
    | _ => cases hop
  | _ => cases hop

theorem mockLabelClean : Rega.LabelClean mockTarget.toIsa where
  label_inj _ _ h := by cases h; rfl
  mov _ _ := noLab_single fun _ h => by cases h
  movi _ _ := noLab_single fun _ h => by cases h
  setcc _ _ := noLab_single fun _ h => by cases h
  jmp _ := noLab_single fun _ h => by cases h
  jcc _ _ := noLab_single fun _ h => by cases h
  jnzGpr _ _ := noLab_single fun _ h => by cases h
  op _ _ _ _ _ _ hop := noLab_mockOp hop
  load _ _ _ _ _ h := by simp at h
  store _ _ _ _ _ h := by simp at h
  clearFlags := noLab_single fun _ h => by cases h
  vmov _ v _ := v.elim
  vmovi _ v _ _ _ := v.elim
  vslotSt _ _ v := v.elim
  vslotLd _ v _ := v.elim
  vop _ _ _ _ _ _ h := by simp [VecIsa.empty] at h
  vload _ v _ _ _ _ := v.elim
  vstore _ v _ _ _ _ := v.elim
  prologue _ := noLab_single fun _ h => by cases h
  epilogue _ := noLab_single fun _ h => by cases h
  slotSt _ _ := noLab_single fun _ h => by cases h
  slotLd _ _ := noLab_single fun _ h => by cases h
  canonAbi t _ := by
    cases t <;> simp only [mockCanonAbi]
    · exact noLab_single fun _ h => by cases h
    · split
      · intro _ h; cases h
      · exact noLab_single fun _ h => by cases h
    · intro _ h; cases h
    · intro _ h; cases h
  call _ := noLab_single fun _ h => by cases h
  callTable _ _ _ := noLab_single fun _ h => by cases h
  exitJmp _ := noLab_single fun _ h => by cases h
  ret := noLab_single fun _ h => by cases h

private theorem flatMap_nop_jmp_noLab :
    ∀ (fs : List Sym), Rega.NoLab mockIsa (fs.flatMap (fun f => [MockDir.nop, MockDir.jmp f]))
  | [] => fun _ h => by rw [List.flatMap_nil] at h; cases h
  | f :: fs => fun l h => by
    rw [List.flatMap_cons] at h
    rcases List.mem_append.mp h with h1 | h2
    · simp at h1
    · exact flatMap_nop_jmp_noLab fs l h2

theorem mockEmitTableClean : EmitTableClean mockTarget.toIsa := fun tbl => by
  refine ⟨mockEmitTableBody tbl.targets, rfl, ?_⟩
  cases hts : tbl.targets with
  | nil => intro _ h; simp [mockEmitTableBody] at h
  | cons f0 rest =>
    intro l h
    simp only [mockEmitTableBody, List.mem_cons] at h
    rcases h with h0 | hr
    · cases h0
    · exact flatMap_nop_jmp_noLab rest l hr

def mockProgSmall (prog : List MockDir) : Bool :=
  decide (prog.length < 2 ^ 32)

private theorem mockProgSmall_lt {prog : List MockDir} (h : mockProgSmall prog = true) :
    prog.length < 2 ^ 64 :=
  Nat.lt_trans (of_decide_eq_true h) (by decide)

def mockLabelsOf (prog : List MockDir) : List Sym :=
  prog.filterMap fun | .label l => some l | _ => none

def mockLabelsNodup (prog : List MockDir) : Bool :=
  stringsNodup (mockLabelsOf prog)

private theorem filterMap_labels_nodup :
    ∀ (prog : List MockDir),
      (mockLabelsOf prog).Nodup →
      ∀ (i j : Nat) (l : Sym),
        prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j
  | [], _, i, _, _, hi, _ => by simp at hi
  | d :: ds, hnd, i, j, l, hi, hj => by
    have mem_of : ∀ {k : Nat} {s : Sym}, ds[k]? = some (.label s) → s ∈ mockLabelsOf ds := by
      intro k s hk
      have hmem : MockDir.label s ∈ ds := List.mem_of_getElem? hk
      exact List.mem_filterMap.mpr ⟨MockDir.label s, hmem, rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      dsimp only [mockLabelsOf, List.filterMap_cons] at hnd
      have hnd' := List.nodup_cons.mp hnd
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        exact (hnd'.1 (mem_of hj)).elim
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        dsimp only [mockLabelsOf, List.filterMap_cons] at hnd
        exact ((List.nodup_cons.mp hnd).1 (mem_of hi)).elim
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have hnd_ds : (mockLabelsOf ds).Nodup := by
          dsimp only [mockLabelsOf, List.filterMap_cons] at hnd
          cases d <;> simp only at hnd
          · exact (List.nodup_cons.mp hnd).2
          all_goals exact hnd
        exact congrArg Nat.succ (filterMap_labels_nodup ds hnd_ds i' j' l hi hj)

def mockCleanLayout : TargetLayout mockTarget :=
  TargetLayout.ofClean mockProgSmall (fun prog h => ⟨prog, mockProgSmall_lt h⟩) (fun _ _ => rfl)

def mockNodupLayout : TargetLayout mockTarget where
  progSmall := mockProgSmall
  layoutOf prog h := ⟨prog, mockProgSmall_lt h⟩
  prog_layoutOf _ _ := rfl
  labelsNodup := mockLabelsNodup
  labelsUnique_layoutOf _ hnd := filterMap_labels_nodup _ (stringsNodup_nodup hnd)

/-! ### Proof of `mockTarget.TablesOk` for Any Emitted Trampoline Block -/

private theorem flatMap_nop_jmp_at :
    ∀ (rest : List Sym) (j : Nat) (f : Sym),
      rest[j]? = some f →
      (rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g]))[2 * j]? = some .nop ∧
      (rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g]))[2 * j + 1]? = some (.jmp f)
  | [], _, _, hj => by simp at hj
  | g :: gs, 0, f, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    rw [List.flatMap_cons]; exact ⟨rfl, rfl⟩
  | g :: gs, j + 1, f, hj => by
    simp only [List.getElem?_cons_succ] at hj
    obtain ⟨h1, h2⟩ := flatMap_nop_jmp_at gs j f hj
    have e1 : 2 * (j + 1) = (2 * j) + 2 := by omega
    have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [List.flatMap_cons, e2, e1]
    exact ⟨h1, h2⟩

private theorem emitTables_mem_infix {tbl : CallTable} :
    ∀ {tables : List CallTable}, tbl ∈ tables →
      ∃ off, (mockEmitTable tbl).IsInfixAt (emitTables mockTarget.toIsa tables) off
  | [], h => nomatch h
  | t₀ :: ts, h => by
    dsimp only [emitTables, mockTarget, mockIsa, mockFrame]
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | hts
    · exact ⟨0, emitTables mockTarget.toIsa ts, rfl⟩
    · obtain ⟨off, tail, hinf⟩ := emitTables_mem_infix hts
      refine ⟨(mockEmitTable t₀).length + off, tail, ?_⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
      exact hinf

private theorem isInfixAt_trans_any {α : Type} {a b c : List α} {k₁ k₂ : Nat}
    (h1 : a.IsInfixAt b k₁) (h2 : b.IsInfixAt c k₂) (hne : a ≠ []) :
    a.IsInfixAt c (k₂ + k₁) := by
  rcases h1 with ⟨t1, e1⟩; rcases h2 with ⟨t2, e2⟩
  refine ⟨t1 ++ t2, ?_⟩
  have hd : c.drop (k₂ + k₁) = (c.drop k₂).drop k₁ := by rw [List.drop_drop, Nat.add_comm]
  rw [hd, ← e2, List.drop_append]
  by_cases hle : k₁ ≤ b.length
  · rw [Nat.sub_eq_zero_of_le hle, List.drop_zero, ← e1, List.append_assoc]
  · exfalso
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_le hle)] at e1
    cases a with
    | nil => exact hne rfl
    | cons _ _ => simp at e1

theorem mockTablesOk_of_infix {h : MockHost} {tables : List CallTable} {k_t : Nat}
    (hinf : (emitTables mockTarget.toIsa tables).IsInfixAt h.prog k_t)
    (hu : mockTarget.LabelsUnique h) :
    mockTarget.TablesOk h tables := by
  intro tbl htbl i f hget
  obtain ⟨off, htbl_inf⟩ := emitTables_mem_infix htbl
  have hfull := isInfixAt_trans_any htbl_inf hinf (by simp [mockEmitTable])
  dsimp only [mockEmitTable] at hfull
  cases hts : tbl.targets with
  | nil => rw [hts] at hget; simp at hget
  | cons f0 rest =>
    rw [hts] at hfull hget
    dsimp only [mockEmitTableBody] at hfull
    have hlbl : h.prog[k_t + off]? = some (.label tbl.name) := hfull.cons.1
    have haddr : mockLabelAddr h tbl.name = k_t + off :=
      mockFrameSpec_spec.labelAddr_eq hlbl fun j hj hjl =>
        Nat.ne_of_lt hj (hu j (k_t + off) _ hjl hlbl)
    have hk_lt : k_t + off + (1 + 2 * i) < h.prog.length := by
      rcases hfull with ⟨tail, hdrop⟩
      have hlen : (MockDir.label tbl.name :: MockDir.jmp f0 ::
          rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g])).length ≤
            h.prog.length - (k_t + off) := by
        have hl := congrArg List.length hdrop
        rw [List.length_append, List.length_drop] at hl; omega
      have hfl :
          (rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g])).length = 2 * rest.length := by
        clear hdrop hlen hget hlbl haddr hts
        induction rest with
        | nil => rfl
        | cons _ gs ih =>
          rw [List.flatMap_cons, List.length_append, ih]
          dsimp only [List.length]; omega
      have hi_le : i ≤ rest.length := by
        cases i with
        | zero => exact Nat.zero_le _
        | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          exact Nat.succ_le_of_lt (by
            rcases Nat.lt_or_ge j rest.length with hh | hh
            · exact hh
            · rw [List.getElem?_eq_none hh] at hget; cases hget)
      simp only [List.length_cons, hfl] at hlen; omega
    have hslot : (BitVec.ofNat 64 (mockLabelAddr h tbl.name) + BitVec.ofNat 64 (2 * i)).toNat =
        k_t + off + 2 * i := by
      rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hbound : k_t + off + 2 * i < 2 ^ 64 := Nat.lt_trans (by omega) h.len_lt
      have h1 : (k_t + off) % 2 ^ 64 = k_t + off :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) hbound)
      have h2 : (2 * i) % 2 ^ 64 = 2 * i :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) hbound)
      rw [h1, h2, Nat.mod_eq_of_lt hbound]
    intro slotAddr s
    dsimp only [slotAddr, mockTarget, mockMach, mockIsa, mockFrame]
    rw [hslot]
    have ⟨hstep1, hstep2⟩ :
        (∃ ins1, h.prog[k_t + off + 2 * i]? = some ins1 ∧
          mockExecI h s (k_t + off + 2 * i) ins1 = some (s, k_t + off + 2 * i + 1)) ∧
        h.prog[k_t + off + 2 * i + 1]? = some (.jmp f) := by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [Nat.mul_zero, Nat.add_zero]
        exact ⟨⟨.label tbl.name, hlbl, rfl⟩, hfull.cons.2.cons.1⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget
        obtain ⟨hnop, hjmp⟩ := flatMap_nop_jmp_at rest j f hget
        have htail := hfull.cons.2.cons.2
        have hget_at : ∀ {m : Nat} {d : MockDir},
            (rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g]))[m]? = some d →
            h.prog[k_t + off + 1 + 1 + m]? = some d := by
          intro m d hm
          rcases htail with ⟨t2, hd2⟩
          have hq := congrArg (fun l => l[m]?) hd2
          have hmlt : m < (rest.flatMap (fun g => [MockDir.nop, MockDir.jmp g])).length := by
            rcases Nat.lt_or_ge m _ with hh | hh
            · exact hh
            · rw [List.getElem?_eq_none hh] at hm; cases hm
          rw [List.getElem?_append_left hmlt, List.getElem?_drop] at hq
          exact hq.symm.trans hm
        have p1 : k_t + off + 2 * (j + 1) = k_t + off + 1 + 1 + 2 * j := by omega
        have p2 : k_t + off + 2 * (j + 1) + 1 = k_t + off + 1 + 1 + (2 * j + 1) := by omega
        rw [p2, p1]
        exact ⟨⟨.nop, hget_at hnop, rfl⟩, hget_at hjmp⟩
    obtain ⟨ins1, hi1, he1⟩ := hstep1
    refine step_cps _ _ _ ⟨(s, k_t + off + 2 * i + 1), by simp [mockExec, hi1, he1], ?_⟩
    refine step_cps _ _ _ ⟨(s, mockLabelAddr h f), by simp [mockExec, hstep2, mockExecI], ?_⟩
    exact .done _ ⟨rfl, Machine.Frame.refl _ _ _ _ _, rfl⟩

/-! ### `mockInit : TargetInit mockTarget` -/

private def mockValToGpr : (t : Ty) → Val t → BitVec 64
  | .bool, b => BitVec.ofNat 64 b.toNat
  | .bits _, v => v.setWidth 64
  | _, _ => 0

private def mockInitMem (n : Nat) (bs : List UInt8) : Mem 64 :=
  ((stackZeros n ++ Int.toBytes 8 (BitVec.ofNat 64 0x1234).toInt) ++ bs).At
    (0x0ff8#64 - BitVec.ofNat 64 n)

private def mockSetAbiRegs (sp0 : BitVec 64) :
    {ts : List Ty} → Tup (AbiReg Nat Empty) ts → Tup Val ts → (Nat → BitVec 64)
  | [], (), () => fun r => if r = 4 then sp0 else 0
  | t :: _, (.gpr rd, locs), (v, vs) =>
      let g := mockSetAbiRegs sp0 locs vs
      fun r => if r = rd then mockValToGpr t v else g r
  | _ :: _, (.vec v, _), _ => v.elim

private theorem mockAssignSig_cons :
    ∀ {t : Ty} {ts : List Ty} {gs : List Nat} {locs : Tup (AbiReg Nat Empty) (t :: ts)},
      mockIsa.assignSig (t :: ts) gs [] = some locs →
      ∃ r gs' locs', gs = r :: gs' ∧ locs = (.gpr r, locs') ∧
        mockIsa.assignSig ts gs' [] = some locs' ∧
        (t = .bool ∨ ∃ n ≤ 64, t = .bits n) := by
  intro t ts gs locs h
  cases t with
  | bool =>
    cases gs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons r gs' =>
      dsimp only [Isa.assignSig] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨locs', h', rfl⟩ := h
      exact ⟨r, gs', locs', rfl, rfl, h', Or.inl rfl⟩
  | bits n =>
    cases gs with
    | nil => dsimp only [Isa.assignSig] at h; cases h
    | cons r gs' =>
      dsimp only [Isa.assignSig] at h
      split at h <;> try cases h
      rename_i hbw
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨locs', h', rfl⟩ := h
      have hle : n ≤ 64 := by
        simp only [List.contains_eq_mem, List.mem_cons,
          List.not_mem_nil, or_false, decide_eq_true_eq] at hbw
        rcases hbw with rfl | rfl | rfl | rfl <;> decide
      exact ⟨r, gs', locs', rfl, rfl, h', Or.inr ⟨n, hle, rfl⟩⟩
  | float _ => dsimp only [Isa.assignSig] at h; cases h
  | pair _ _ => dsimp only [Isa.assignSig] at h; cases h

private theorem mockSetAbiRegs_sp {sp0 : BitVec 64} :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Nat Empty) ts} {args : Tup Val ts} {gs : List Nat},
      4 ∉ gs → mockIsa.assignSig ts gs [] = some locs → mockSetAbiRegs sp0 locs args 4 = sp0
  | [], (), (), _, _, _ => rfl
  | _ :: _, _, (_, vs), _, hsp, h => by
    obtain ⟨r, gs', locs', rfl, rfl, h', _⟩ := mockAssignSig_cons h
    have hne : (4 : Nat) ≠ r := fun e => hsp (e ▸ List.mem_cons_self)
    simp [mockSetAbiRegs, hne, mockSetAbiRegs_sp (fun hm => hsp (List.mem_cons_of_mem _ hm)) h']

private theorem mockAbi_frame {g g' : Nat → BitVec 64} :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Nat Empty) ts} {args : Tup Val ts} {gs : List Nat},
      (∀ r ∈ gs, g' r = g r) → mockIsa.assignSig ts gs [] = some locs →
      TRel (fun t loc val => match loc with | .gpr r => AbiGprHolds (g r) t val | .vec v => v.elim)
        locs args →
      TRel (fun t loc val => match loc with | .gpr r => AbiGprHolds (g' r) t val | .vec v => v.elim)
        locs args
  | [], (), (), _, _, _, _ => .nil
  | _ :: _, _, (_, _), _, hg, h, hrel => by
    obtain ⟨r, gs', locs', rfl, rfl, h', _⟩ := mockAssignSig_cons h
    cases hrel with
    | cons h1 h2 =>
      exact .cons (by simpa [hg r List.mem_cons_self] using h1)
        (mockAbi_frame (fun x hm => hg x (List.mem_cons_of_mem _ hm)) h' h2)

private theorem mockSetAbiRegs_holds (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Nat Empty) ts} {args : Tup Val ts} {gs : List Nat},
      gs.Nodup → mockIsa.assignSig ts gs [] = some locs →
      TRel (fun t loc val => match loc with
        | .gpr r => AbiGprHolds (mockSetAbiRegs sp0 locs args r) t val
        | .vec v => v.elim) locs args
  | [], (), (), _, _, _ => .nil
  | t :: ts, _, (v, vs), _, hgs, h => by
    obtain ⟨r, gs', locs', rfl, rfl, h', hty⟩ := mockAssignSig_cons h
    obtain ⟨hnmem, hgs'⟩ := List.nodup_cons.mp hgs
    have hhead :
        AbiGprHolds (mockSetAbiRegs (ts := t :: ts) sp0 (AbiReg.gpr r, locs') (v, vs) r) t v := by
      rcases hty with rfl | ⟨n, hn, rfl⟩
      · simp [mockSetAbiRegs, mockValToGpr, AbiGprHolds]
      · simp [mockSetAbiRegs, mockValToGpr, AbiGprHolds, hn]
    exact .cons hhead (mockAbi_frame
      (fun x hx => by simp [mockSetAbiRegs, show x ≠ r from fun e => hnmem (e ▸ hx)])
      h' (mockSetAbiRegs_holds sp0 hgs' h'))

private theorem mockTrel_imp {P Q : ∀ t, AbiReg Nat Empty t → Val t → Prop}
    (h : ∀ t a v, P t a v → Q t a v) :
    ∀ {ts : List Ty} {xs : Tup (AbiReg Nat Empty) ts} {ys : Tup Val ts},
      TRel P xs ys → TRel Q xs ys
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons hx hxs => .cons (h _ _ _ hx) (mockTrel_imp h hxs)

private def mockInitState (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as) :
    MockState :=
  let g := match mockIsa.assignArgs as with
    | some locs => mockSetAbiRegs 0x0ff8#64 locs args
    | none => fun r => if r = 4 then 0x0ff8#64 else 0
  ⟨g, false, mockInitMem n bs⟩

private theorem mockInitMem_entry (n : Nat) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 8192) :
    (Eq (bs.At 0x1000#64) ⋆ mockTarget.Entry 0x0ff8#64 (0x1234 : Nat) n ⋆ emp)
      (mockInitMem n bs) := by
  let ra : List UInt8 := Int.toBytes 8 (BitVec.ofNat 64 0x1234).toInt
  have hra : ra.length = 8 := Int.toBytes_length 8 _
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 0x0ff8#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros n).length + (ra ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]
    exact Nat.le_trans (Nat.add_le_add hn (Nat.add_le_add_left hbs 8)) (by decide)
  have hlen2 : ra.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]
    exact Nat.le_trans (Nat.add_le_add_left hbs 8) (by decide)
  have h1 : Eq ((stackZeros n ++ (ra ++ bs)).At (0x0ff8#64 - BitVec.ofNat 64 n)) =
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
        Eq ((ra ++ bs).At 0x0ff8#64)) := by
    have e := eq_append_At (0x0ff8#64 - BitVec.ofNat 64 n) (stackZeros n) (ra ++ bs) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((ra ++ bs).At 0x0ff8#64) =
      (Eq (ra.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := eq_append_At 0x0ff8#64 ra bs hlen2
    rwa [hra, h1000] at e
  have hmem : (Eq (bs.At 0x1000#64) ⋆
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (ra.At 0x0ff8#64)) ⋆
      emp) (mockInitMem n bs) := by
    refine sep_cast (show Eq (mockInitMem n bs) (mockInitMem n bs) from rfl) ?_
    change Eq ((stackZeros n ++ ra ++ bs).At (0x0ff8#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  have hsub : ∀ m,
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (ra.At 0x0ff8#64)) m →
      mockTarget.Entry 0x0ff8#64 (0x1234 : Nat) n m :=
    sep_mono2 (fun _ hf1 => ⟨stackZeros n, hzs, hf1.symm⟩) (fun _ hf2 => ⟨by decide, hf2⟩)
  exact sep_mono_mid hsub hmem

private def mockInit : TargetInit mockTarget where
  sp0 := 0x0ff8#64
  ra0 := (0x1234 : Nat)
  ret0 := 0
  arg0 := 7
  initState := mockInitState
  get_sp n bs {as} args := by
    dsimp only [mockInitState]
    cases h : mockIsa.assignArgs as with
    | none => rfl
    | some locs => exact mockSetAbiRegs_sp (by decide) h
  argsIn n bs {as} args his := by
    obtain ⟨locs, hlocs⟩ := Option.isSome_iff_exists.mp his
    refine ⟨locs, hlocs, ?_⟩
    simp only [mockInitState, hlocs]
    exact mockTrel_imp
      (fun _ loc _ h => by cases loc with | gpr _ => exact h | vec v => exact v.elim)
      (mockSetAbiRegs_holds 0x0ff8#64 (args := args) (by decide) hlocs)
  raReg _ _ {_} _ := trivial
  spEntry := trivial
  mem_entry n bs {_} _ hn hbs := mockInitMem_entry n bs hn hbs
  retsIn_singleton v s hr := by
    rcases hr with ⟨locs, hlocs, hrel⟩
    dsimp only [Isa.assignRets, Isa.assignSig] at hlocs
    cases hlocs
    cases hrel with | cons h1 _ =>
    exact h1.2.trans (BitVec.setWidth_eq v)
  argsIn_singleton v s ha := by
    rcases ha with ⟨locs, hlocs, hrel⟩
    dsimp only [Isa.assignArgs, Isa.assignSig] at hlocs
    cases hlocs
    cases hrel with | cons h1 _ =>
    exact h1.2.trans (BitVec.setWidth_eq v)

/-! ## 2. Test Fixtures: Shared Jump Tables, Acyclic Functions, & 0-Diff Sanity -/

abbrev ltScalar : LegalTarget := LegalTarget.aarch64

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩
def emptyTbl : CallTable := ⟨"empty_tbl", []⟩
def parityTbl : CallTable := ⟨"parity_tbl", ["even_tbl", "odd_tbl"]⟩
def budgetParityTbl : CallTable := ⟨"bparity_tbl", ["even_b", "odd_b"]⟩

def fnInc : Fn := tqbe $fn_inc(%x:l) -> l {
  %r =l add %x, 1
  ret %r
}

def fnDec : Fn := tqbe $fn_dec(%x:l) -> l {
  %r =l sub %x, 1
  ret %r
}

def fnDispatch : Fn := tqbe $dispatch_arith(%tag:w, %x:l) -> l {
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  %s =l add %r, 10
  ret %s
}

def fnEmptyTblCaller : Fn :=
  ⟨"empty_tbl_caller", [i32, i64], [i64], fun _ _ (tag, x, ()) =>
    .callTable emptyTbl (as := [i64]) (bs := [i64]) (.var tag) (.var x, ())
      fun (r, ()) => .ret (.var r, ())⟩

theorem fnInc_wf : fnInc.Wf := by dsimp only [fnInc]; t_wf_reify
theorem fnDec_wf : fnDec.Wf := by dsimp only [fnDec]; t_wf_reify
theorem fnDispatch_wf : fnDispatch.Wf := by dsimp only [fnDispatch]; t_wf_reify
theorem fnEmptyTblCaller_wf : fnEmptyTblCaller.Wf := by dsimp only [fnEmptyTblCaller]; t_wf_reify

def zeroTableMod : Module := { fns := [fnInc, fnDec] }

splice_module_hints zeroTableHints mockTarget.toIsa ltScalar zeroTableMod.fns

theorem zeroTable_checkCompile :
    checkCompile mockTarget mockCleanLayout ltScalar [] [] 0 zeroTableMod.fns zeroTableHints =
      true := by t_kernel_rfl

def zeroTableCompiled : Compiled mockTarget ltScalar [] [] 0 zeroTableMod.fns zeroTableHints :=
  compileChecked mockTarget mockCleanLayout ltScalar mockLabelClean [] [] 0
    zeroTableMod.fns zeroTableHints 2048 zeroTable_checkCompile

linked_seg_cert! zeroTableCert mockTarget mockCleanLayout ltScalar mockLabelClean zeroTableMod
  (hints := live) (chunkSize := 1)

theorem zeroTableCert_numChunks : zeroTableCert.numChunks = 2 := rfl

/-! ## 3. `Fn.computeHintsTables`, `compileModuleTables`, `compileTables_sound`, & Pitfall 5 -/

def arithMod : Module := { fns := [fnInc, fnDec, fnDispatch] }

theorem arithMod_acyc : arithMod.checkAcyclic = true := by t_kernel_rfl

theorem arithMod_wf : ∀ f ∈ arithMod.fns, f.Wf := by
  intro f hf
  simp only [arithMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fnInc_wf
  · exact fnDec_wf
  · exact fnDispatch_wf

run_cmd do
  addSplicedHintsTables `arithHints
    (Lean.mkApp (Lean.mkConst ``Target.toIsa) (Lean.mkConst ``mockTarget))
    mockTarget.toIsa ltScalar arithMod.fns

theorem arith_checkCompileTables :
    checkCompileTables mockTarget mockCleanLayout ltScalar [] [] 0 [arithTbl]
      arithMod.fns arithHints 256 = true := by t_kernel_rfl

def arithCompiled :
    CompiledTables mockTarget ltScalar [] [] 0 [arithTbl] arithMod.fns arithHints 256 :=
  compileCheckedTables mockTarget mockCleanLayout ltScalar mockLabelClean mockEmitTableClean
    [] [] 0 [arithTbl] arithMod.fns arithHints 256 arith_checkCompileTables

@[reducible] def mockArmStyleIsa : Isa :=
  { mockTarget.toIsa with frame := { mockFrame with frameSize := fun ns => 16 + 8 * ns } }

def pitfall5Mod : Module := { fns := [fnInc, fnEmptyTblCaller] }
run_cmd do
  addSplicedHintsTables `pitfall5Hints (Lean.mkConst ``mockArmStyleIsa)
    mockArmStyleIsa ltScalar pitfall5Mod.fns

theorem pitfall5_bounds_check :
    (extractBounds (compileModuleTables mockArmStyleIsa ltScalar 0 [] [] 0
      [emptyTbl] pitfall5Mod.fns pitfall5Hints) ==
      [("fn_inc", 0), ("empty_tbl_caller", 16)]) = true :=
  by t_kernel_rfl

private def arithEnv : Env := fun nm as bs xs m Q _ =>
  match as, bs with
  | [.bits 64], [.bits 64] =>
      let (x, ()) := xs
      if nm = "fn_inc" then Q (x + 1#64, ()) m
      else if nm = "fn_dec" then Q (x - 1#64, ()) m
      else False
  | [.bits 32, .bits 64], [.bits 64] =>
      if nm = "dispatch_arith" then
        let (tag, x, ()) := xs
        (tag = 0#32 ∧ Q (x + 11#64, ()) m) ∨ (tag = 1#32 ∧ Q (x + 9#64, ()) m)
      else False
  | _, _ => False

private theorem mockTablesOk_of_split {h : MockHost} {code fnCode : List MockDir}
    {tables : List CallTable} (hinf : code.IsInfixAt h.prog 0)
    (hsplit : code = fnCode ++ emitTables mockTarget.toIsa tables)
    (hu : mockTarget.LabelsUnique h) : mockTarget.TablesOk h tables := by
  rw [hsplit] at hinf
  exact mockTablesOk_of_infix (List.IsInfixAt.append hinf).2 hu

private theorem arithCompiled_tablesOk :
    mockTarget.TablesOk arithCompiled.host [arithTbl] := by
  have hcm := arithCompiled.compileModuleTables_eq
  dsimp only [compileModuleTables] at hcm
  split at hcm <;> try cases hcm
  simp only [Except.ok.injEq, Prod.mk.injEq] at hcm
  exact mockTablesOk_of_split arithCompiled.code_infix_host hcm.1.symm
    arithCompiled.labelsUnique

/-! ## 4. First-Order `MainFlat` Parity (`compileFlatFnTables` & `compileModuleFlatTables_eq`) -/

def flatInc : TFlatFn :=
  ⟨"fn_inc", [i64], [i64], .let_ ⟨.add i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ()))⟩

def flatDec : TFlatFn :=
  ⟨"fn_dec", [i64], [i64], .let_ ⟨.sub i64, (.var 0, .imm 1#64, ())⟩ (.ret (.var 0, ()))⟩

def flatDispatch : TFlatFn :=
  ⟨"dispatch_arith", [i32, i64], [i64],
    .callTable arithTbl (as := [i64]) [i64] (.var 1) (.var 0, ())
      (.let_ ⟨.add i64, (.var 0, .imm 10#64, ())⟩ (.ret (.var 0, ())))⟩

def pairTbl : CallTable := ⟨"pair_tbl", ["pair_id"]⟩

def flatPairId : TFlatFn :=
  ⟨"pair_id", [.pair i64 i64], [.pair i64 i64], .ret (.var 0, ())⟩

def flatPairDispatch : TFlatFn :=
  ⟨"pair_dispatch", [i32, .pair i64 i64], [.pair i64 i64],
    .callTable pairTbl (as := [.pair i64 i64]) [.pair i64 i64] (.var 1) (.var 0, ())
      (.ret (.var 0, ()))⟩

run_cmd do
  addSplicedHintsTables `flatDispatchHints
    (Lean.mkApp (Lean.mkConst ``Target.toIsa) (Lean.mkConst ``mockTarget))
    mockTarget.toIsa ltScalar [flatDispatch.toFn]

def flatDispatchHint : mockTarget.toIsa.Hints :=
  match flatDispatchHints with
  | h :: _ => h
  | [] => {}

theorem flatDispatch_compileFlatFnTables_eq :
    compileFlatFnTables mockTarget.toIsa ltScalar flatDispatchHint flatDispatch =
      compileFnTables mockTarget.toIsa ltScalar flatDispatchHint flatDispatch.toFn :=
  compileFlatFnTables_eq_compileFnTables mockTarget.toIsa ltScalar flatDispatchHint flatDispatch rfl

theorem flatModule_compileModuleFlatTables_ok :
    (compileModuleFlatTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0 [arithTbl]
      [flatInc, flatDec, flatDispatch] arithHints).isOk = true := by t_kernel_rfl

run_cmd do
  addSplicedHintsTables `flatPairHints
    (Lean.mkApp (Lean.mkConst ``Target.toIsa) (Lean.mkConst ``mockTarget))
    mockTarget.toIsa ltScalar ([flatPairId, flatPairDispatch].map TFlatFn.toFn)

theorem flatPair_compileModuleFlatTables_ok :
    (compileModuleFlatTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0 [pairTbl]
      [flatPairId, flatPairDispatch] flatPairHints).isOk = true := by t_kernel_rfl

theorem flatPair_to_phoas_compileModuleTables :
    ∃ code bounds,
      compileModuleTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0 [pairTbl]
        ([flatPairId, flatPairDispatch].map TFlatFn.toFn) flatPairHints = .ok (code, bounds) := by
  cases h : compileModuleFlatTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0
      [pairTbl] [flatPairId, flatPairDispatch] flatPairHints with
  | error _ =>
    have hok := flatPair_compileModuleFlatTables_ok
    rw [h] at hok; cases hok
  | ok cb =>
    exact ⟨cb.1, cb.2, compileModuleFlatTables_eq mockTarget.toIsa ltScalar mockTarget.frame.raBytes
      [] [] 0 [pairTbl] [flatPairId, flatPairDispatch] flatPairHints cb.1 cb.2 h⟩

/-! ## 5. Inliner Integration (`compileModuleOptInlineTables` & `compileTables_sound_optInline`) -/

def fnStepHelper : Fn := tqbe $step_helper(%x:l) -> l {
  %y =l add %x, 5
  ret %y
}

def fnInlinedCaller : Fn := tqbe $inlined_caller(%tag:w, %x:l) -> l {
  %a =l call $step_helper(%x)
  %b =l call_table ⟨arithTbl⟩[%tag](%a)
  ret %b
}

def inlineTableMod : Module := { fns := [fnInc, fnDec, fnStepHelper, fnInlinedCaller] }

run_cmd do
  addSplicedHintsTables `inlineTableHints
    (Lean.mkApp (Lean.mkConst ``Target.toIsa) (Lean.mkConst ``mockTarget))
    mockTarget.toIsa ltScalar (inlineTableMod.optInline 20).fns

theorem inlineTableMod_acyc : inlineTableMod.checkAcyclic = true := by t_kernel_rfl

theorem inlineTableMod_wf : ∀ f ∈ inlineTableMod.fns, f.Wf := by
  intro f hf
  simp only [inlineTableMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact fnInc_wf
  · exact fnDec_wf
  · dsimp only [fnStepHelper]; t_wf_reify
  · dsimp only [fnInlinedCaller]; t_wf_reify

theorem inlineTableMod_compiles :
    (compileModuleOptInlineTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0
      [arithTbl] inlineTableMod inlineTableHints 20).isOk = true := by t_kernel_rfl

theorem inlineTableMod_optInline_supp :
    ∀ f ∈ (inlineTableMod.optInline 20).fns, f.body.supportsSourceTables ltScalar = true :=
  Module.optInlinePolicy_supportsSourceTables ltScalar (InlinePolicy.const 20) inlineTableMod_wf
    fun f hf => by
      simp only [inlineTableMod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> t_kernel_rfl

theorem inlineTableMod_sound_demo (host : mockTarget.mach.Host) (Γ : Env)
    (code : List MockDir) (bounds : List (Sym × Nat))
    (hcm : compileModuleOptInlineTables mockTarget.toIsa ltScalar mockTarget.frame.raBytes [] [] 0
      [arithTbl] inlineTableMod inlineTableHints 20 = .ok (code, bounds))
    (hc : code.IsInfixAt (mockTarget.mach.prog host) 0)
    (hu : mockTarget.LabelsUnique host)
    (hwp : ∀ f ∈ inlineTableMod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (htables : mockTarget.TablesOk host [arithTbl]) :
    ∀ p ∈ bounds, ∃ f ∈ inlineTableMod.fns, p.1 = f.name ∧
      InlOutSpec mockTarget host ltScalar inlineTableMod Γ p.1 f p.2 0 :=
  compileTables_sound_optInline mockTarget host ltScalar inlineTableMod Γ [] [] 0 20 [arithTbl]
    inlineTableHints code bounds 0 hcm hc hu htables inlineTableMod_acyc inlineTableMod_wf
    (compileModuleTables_supportsSourceTables hcm)
    hwp (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ h => nomatch h)

/-! ## 6. Recursive `LinkRec` (`compileModuleRecTables` & `compileModuleRecTables_sound`) -/

def fnEvenTbl : Fn := tqbe $even_tbl(%n:l) -> l {
  %z =b ceql %n, 0
  jnz %z, {
    ret 1
  }, {
    %n1 =l sub %n, 1
    %r =l call_table ⟨parityTbl⟩[1:w](%n1)
    ret %r
  }
}

def fnOddTbl : Fn := tqbe $odd_tbl(%n:l) -> l {
  %z =b ceql %n, 0
  jnz %z, {
    ret 0
  }, {
    %n1 =l sub %n, 1
    %r =l call_table ⟨parityTbl⟩[0:w](%n1)
    ret %r
  }
}

def parityRecMod : Module := { fns := [fnEvenTbl, fnOddTbl] }

theorem parityRecMod_cyc : checkCyclic parityRecMod = true := by t_kernel_rfl
theorem fnEvenTbl_wf : fnEvenTbl.Wf := by dsimp only [fnEvenTbl]; t_wf_reify
theorem fnOddTbl_wf : fnOddTbl.Wf := by dsimp only [fnOddTbl]; t_wf_reify

theorem parityRecMod_wf : ∀ f ∈ parityRecMod.fns, f.Wf := by
  intro f hf
  simp only [parityRecMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl; exact fnEvenTbl_wf; exact fnOddTbl_wf

theorem parityRecMod_supp :
    ∀ f ∈ parityRecMod.fns, (f.earlyOpt).body.supportsSourceTables ltScalar = true := by
  intro f hf
  simp only [parityRecMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> t_kernel_rfl

run_cmd do
  addSplicedHintsTables `parityRecHints
    (Lean.mkApp (Lean.mkConst ``Target.toIsa) (Lean.mkConst ``mockTarget))
    mockTarget.toIsa ltScalar parityRecMod.fns

theorem parityRec_check :
    checkCompileRecTables mockTarget mockCleanLayout ltScalar [] [] 0 8 [parityTbl]
      parityRecMod.fns parityRecHints 256 = true := by t_kernel_rfl

def parityRecCompiled :
    CompiledRecTables mockTarget ltScalar [] [] 0 8 [parityTbl] parityRecMod.fns parityRecHints
      256 :=
  compileRecCheckedTables mockTarget mockCleanLayout ltScalar mockLabelClean mockEmitTableClean
    [] [] 0 8 [parityTbl] parityRecMod.fns parityRecHints 256 parityRec_check

private theorem parityRecCompiled_tablesOk :
    mockTarget.TablesOk parityRecCompiled.host [parityTbl] := by
  have hcm := parityRecCompiled.compileModuleRecTables_eq
  dsimp only [LinkRec.compileModuleRecTables] at hcm
  split at hcm <;> try simp at hcm
  split at hcm <;> try simp at hcm
  split at hcm <;> try cases hcm
  simp only [Except.ok.injEq, Prod.mk.injEq] at hcm
  exact mockTablesOk_of_split parityRecCompiled.code_infix_host hcm.1.symm
    parityRecCompiled.labelsUnique

private def paritySpec (isEven : Bool) (fuel : Nat) : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    n.toNat ≤ fuel ∧ Q ((if n.toNat % 2 == (if isEven then 0 else 1) then 1#64 else 0#64), ()) m

private def parityEnv (fuel : Nat) : Env := fun nm as bs xs m Q X =>
  match as, bs with
  | [.bits 64], [.bits 64] =>
      if nm = "even_tbl" then paritySpec true fuel xs m Q X
      else if nm = "odd_tbl" then paritySpec false fuel xs m Q X
      else False
  | _, _ => False

theorem parityRec_step_sound :
    ∀ k ≤ 8, ∀ f ∈ parityRecMod.fns, ∀ xs m Q X,
      parityEnv k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (parityRecMod.fns.map Fn.sig) [] parityEnv
        (fun _ _ _ _ _ _ _ => False) k) f.body xs m Q X := by
  intro k _ f hf xs m Q X hpre
  simp only [parityRecMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  cases k with
  | zero =>
    rcases hf with rfl | rfl <;> rcases xs with ⟨n, ⟨⟩⟩ <;> obtain ⟨hle, hQ⟩ := hpre
    · have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle)
      subst hn0; dsimp only [fnEvenTbl] at Q hQ ⊢; dsimp only [Func.wp]; wp_unfold
      exact ⟨fun _ => hQ, fun hne => absurd rfl hne⟩
    · have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle)
      subst hn0; dsimp only [fnOddTbl] at Q hQ ⊢; dsimp only [Func.wp]; wp_unfold
      exact ⟨fun _ => hQ, fun hne => absurd rfl hne⟩
  | succ fuel =>
    rcases hf with rfl | rfl <;> rcases xs with ⟨n, ⟨⟩⟩ <;> obtain ⟨hle, hQ⟩ := hpre
    · dsimp only [fnEvenTbl] at Q hQ ⊢; dsimp only [Func.wp]; wp_unfold
      refine ⟨fun h0 => by subst h0; exact hQ, fun h0 => ?_⟩
      have hne0 : n.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      have hsub : (n - 1#64).toNat = n.toNat - 1 := by
        have := n.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      refine wp_callTable_of_spec _ _ _ (f := "odd_tbl") rfl ?_
      dsimp only [Env.stepRec, parityRecMod]
      refine Or.inl ⟨by simp [Fn.sig, fnOddTbl], fuel, Nat.lt_succ_self _, ?_⟩
      dsimp only [parityEnv, paritySpec, vals, Arg.val]
      refine ⟨by show (n - 1#64).toNat ≤ fuel; omega, ?_⟩
      wp_unfold
      have hmod : ((n - 1).toNat % 2 = 1) ↔ (n.toNat % 2 = 0) := by
        change (n - 1#64).toNat % 2 = 1 ↔ _; rw [hsub]; omega
      simp only [↓reduceIte, beq_iff_eq] at hQ
      simpa only [hmod] using hQ
    · dsimp only [fnOddTbl] at Q hQ ⊢; dsimp only [Func.wp]; wp_unfold
      refine ⟨fun h0 => by subst h0; exact hQ, fun h0 => ?_⟩
      have hne0 : n.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      have hsub : (n - 1#64).toNat = n.toNat - 1 := by
        have := n.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      refine wp_callTable_of_spec _ _ _ (f := "even_tbl") rfl ?_
      dsimp only [Env.stepRec, parityRecMod]
      refine Or.inl ⟨by simp [Fn.sig, fnEvenTbl], fuel, Nat.lt_succ_self _, ?_⟩
      dsimp only [parityEnv, paritySpec, vals, Arg.val]
      refine ⟨by show (n - 1#64).toNat ≤ fuel; omega, ?_⟩
      wp_unfold
      have hmod : ((n - 1).toNat % 2 = 0) ↔ (n.toNat % 2 = 1) := by
        change (n - 1#64).toNat % 2 = 0 ↔ _; rw [hsub]; omega
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hQ
      simpa only [hmod] using hQ

theorem parityRec_fnSpec_4 :
    mockTarget.FnSpec parityRecCompiled.host "even_tbl" (paritySpec true 4)
      (parityRecCompiled.boundAt 4) 0 :=
  (link_rec_tables_compiled_src_noExit parityRecCompiled parityRecMod rfl parityEnv
    (fun _ _ _ _ _ _ _ => False) parityRecMod_cyc parityRecMod_wf parityRecMod_supp
    parityRec_step_sound parityRecCompiled_tablesOk (k := 4) (by decide)
    (f := fnEvenTbl) (by simp [parityRecMod]) rfl rfl (fun _ _ _ _ _ h => h)).2

theorem parityRec_exec_even_4 :
    Eventually (mockTarget.mach.step parityRecCompiled.host)
      (fun st => mockTarget.mach.pc st = mockInit.ra0 ∧
        mockTarget.mach.getGpr (mockTarget.mach.data st) mockInit.ret0 = 1#64)
      (mockTarget.mach.mkState
        (mockInit.initState (as := [i64]) (parityRecCompiled.boundAt 4) [] (4#64, ()))
        (mockTarget.mach.labelAddr parityRecCompiled.host "even_tbl")) :=
  run_rec_tables_ret1_i64 mockInit parityRecCompiled (k := 4) (by decide) parityRec_fnSpec_4
    [] (4#64, ()) 1#64 (by decide) rfl (Q := fun r _ => r = (1#64, ()))
    ⟨by decide, rfl⟩ (fun _ _ h => h)

/-! ## 7. Multi-Chunk `LinkedCertTables`, `linked_seg_cert_tables!`, & `MainCertBinaryHost` -/

-- Auto-collected `tables` + automatic kernel `mockNodupLayout.labelsNodup` across 3 chunks:
linked_seg_cert_tables! arithSegCert mockTarget mockNodupLayout ltScalar mockLabelClean arithMod
  (hints := live) (chunkSize := 1) (maxBound := 256)

-- Structural `mockCleanLayout` (`TargetLayout.ofClean`) + `(tableClean := mockEmitTableClean)`:
linked_seg_cert_tables! arithCleanCert mockTarget mockCleanLayout ltScalar mockLabelClean arithMod
  (hints := arithHints) (tables := [arithTbl]) (tableClean := mockEmitTableClean)
  (chunkSize := 1) (maxBound := 256)

-- 0-table `ofNil` path on `mockCleanLayout` (zero `EmitTableClean`, zero `labelsNodup`):
linked_seg_cert_tables! zeroNilTablesCert mockTarget mockCleanLayout ltScalar mockLabelClean
  zeroTableMod (hints := live) (chunkSize := 1)

theorem arithSegCert_numChunks : arithSegCert.numChunks = 3 := rfl
theorem arithSegCert_tables_eq : arithSegCert.tables = [arithTbl] := rfl

theorem arithSegCert_single_trampoline_emission :
    arithSegCert.code = arithSegCert.fnCode ++ emitTables mockTarget.toIsa [arithTbl] ∧
    (arithSegCert.code.filter (· == MockDir.label "arith_tbl")).length = 1 :=
  ⟨rfl, rfl⟩

private theorem arithSegCert_tablesOk :
    mockTarget.TablesOk arithSegCert.host arithSegCert.tables :=
  mockTablesOk_of_split arithSegCert.code_infix_host rfl arithSegCert.labelsUnique

theorem arithMod_wp_clean :
    ∀ f ∈ arithMod.fns, ∀ xs m Q X,
      arithEnv f.name f.as f.rs xs m Q X → Func.wp arithEnv f.body xs m Q X := by
  intro f hf xs m Q X hpre
  simp only [arithMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · rcases xs with ⟨x, ⟨⟩⟩
    dsimp only [fnInc] at Q hpre ⊢; dsimp only [Func.wp]; wp_unfold; exact hpre
  · rcases xs with ⟨x, ⟨⟩⟩
    dsimp only [fnDec] at Q hpre ⊢; dsimp only [Func.wp]; wp_unfold; exact hpre
  · rcases xs with ⟨tag, x, ⟨⟩⟩
    dsimp only [fnDispatch] at Q hpre ⊢; dsimp only [Func.wp, denoteFunc, denote]
    rcases hpre with ⟨rfl, hQ⟩ | ⟨rfl, hQ⟩
    · refine wp_callTable_of_spec _ _ _ (f := "fn_inc") rfl ?_
      dsimp only [arithEnv]; wp_unfold
      have heq : x + 1#64 + 10 = x + 11#64 := by bv_omega
      rwa [heq]
    · refine wp_callTable_of_spec _ _ _ (f := "fn_dec") rfl ?_
      dsimp only [arithEnv]; wp_unfold
      have heq : x - 1#64 + 10 = x + 9#64 := by bv_omega
      rwa [heq]

theorem arithSegCert_exec_tag0 :
    Eventually (mockTarget.mach.step arithSegCert.host)
      (fun st => mockTarget.mach.pc st = mockInit.ra0 ∧
        mockTarget.mach.getGpr (mockTarget.mach.data st) mockInit.ret0 = 52#64)
      (mockTarget.mach.mkState
        (mockInit.initState (as := [i32, i64])
          (arithSegCert.bound "dispatch_arith") [] (0#32, 41#64, ()))
        (mockTarget.mach.labelAddr arithSegCert.host "dispatch_arith")) :=
  arithSegCert.eventually_ret1_i64 mockInit arithEnv arithMod_acyc arithMod_wf arithMod_wp_clean
    arithSegCert_tablesOk (f := fnDispatch) (by simp [arithMod]) rfl rfl rfl
    (fun _ _ _ _ _ h => h) [] (0#32, 41#64, ()) 52#64 (by decide) rfl
    (Q := fun r _ => r = (52#64, ())) (Or.inl ⟨rfl, rfl⟩) (fun _ _ h => h)

theorem arithSegCert_exec_tag1 :
    Eventually (mockTarget.mach.step arithSegCert.host)
      (fun st => mockTarget.mach.pc st = mockInit.ra0 ∧
        mockTarget.mach.getGpr (mockTarget.mach.data st) mockInit.ret0 = 50#64)
      (mockTarget.mach.mkState
        (mockInit.initState (as := [i32, i64])
          (arithSegCert.bound "dispatch_arith") [] (1#32, 41#64, ()))
        (mockTarget.mach.labelAddr arithSegCert.host "dispatch_arith")) :=
  arithSegCert.eventually_ret1_i64 mockInit arithEnv arithMod_acyc arithMod_wf arithMod_wp_clean
    arithSegCert_tablesOk (f := fnDispatch) (by simp [arithMod]) rfl rfl rfl
    (fun _ _ _ _ _ h => h) [] (1#32, 41#64, ()) 50#64 (by decide) rfl
    (Q := fun r _ => r = (50#64, ())) (Or.inr ⟨rfl, rfl⟩) (fun _ _ h => h)

noncomputable def mockBinaryHost : MockHost :=
  ⟨arithSegCert.code, Nat.lt_trans (of_decide_eq_true (by t_kernel_rfl :
    decide (arithSegCert.code.length < 2 ^ 32) = true)) (by decide)⟩

theorem mockBinaryHost_fnSpec :
    mockTarget.Defined mockBinaryHost "dispatch_arith" ∧
      mockTarget.FnSpec mockBinaryHost "dispatch_arith"
        (arithEnv "dispatch_arith" [i32, i64] [i64]) (arithSegCert.bound "dispatch_arith") 0 := by
  have hu := arithSegCert.labelsUnique_of_prog mockBinaryHost rfl
  have hinf := arithSegCert.code_infix_of_prog mockBinaryHost rfl
  have hsplit : arithSegCert.code =
      arithSegCert.fnCode ++ emitTables mockTarget.toIsa arithSegCert.tables := rfl
  have hinf_t : (emitTables mockTarget.toIsa arithSegCert.tables).IsInfixAt
      mockBinaryHost.prog arithSegCert.fnCode.length := by
    have h0 : arithSegCert.code.IsInfixAt mockBinaryHost.prog 0 := hinf
    rw [hsplit] at h0
    simpa using (List.IsInfixAt.append h0).2
  exact arithSegCert.fnSpec_noExit_of_legalSigAll mockBinaryHost arithEnv 0 hinf hu
    arithMod_acyc arithMod_wf (legalSigAll_of_check (by t_kernel_rfl)) arithMod_wp_clean
    (mockTablesOk_of_infix hinf_t hu) (f := fnDispatch) (by simp [arithMod])
    (fun _ _ _ _ _ h => h)

/-! ## 8. Mixed `.legacy` + `.acyc` + `.recBudgetSCC` `LinkedCertSccTables` -/

def fnEvenB : Fn := tqbe $even_b(%n:l) -> l {
  %z =b ceql %n, 0
  jnz %z, {
    ret 1
  }, {
    %n1 =l sub %n, 1
    %r =l call_table ⟨budgetParityTbl⟩[1:w](%n1)
    ret %r
  }
}

def fnOddB : Fn := tqbe $odd_b(%n:l) -> l {
  %z =b ceql %n, 0
  jnz %z, {
    ret 0
  }, {
    %n1 =l sub %n, 1
    %r =l call_table ⟨budgetParityTbl⟩[0:w](%n1)
    ret %r
  }
}

def fnTopParity : Fn := tqbe $top_parity(%tag:w, %n:l) -> l {
  %p =l call_table ⟨budgetParityTbl⟩[%tag](%n)
  %r =l call $fn_inc(%p)
  ret %r
}

def mixedBudgetMod : BudgetModule :=
  { fns := [⟨fnInc, 8, 8⟩, ⟨fnEvenB, 16, 16⟩, ⟨fnOddB, 16, 16⟩, ⟨fnTopParity, 64, 64⟩] }

theorem mixedBudgetMod_wf : ∀ f ∈ mixedBudgetMod.toModule.fns, f.Wf := by
  intro f hf
  simp only [mixedBudgetMod, BudgetModule.toModule, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact fnInc_wf
  · dsimp only [fnEvenB]; t_wf_reify
  · dsimp only [fnOddB]; t_wf_reify
  · dsimp only [fnTopParity]; t_wf_reify

-- PHOAS mixed `.acyc` + `.recBudgetSCC` + `.acyc` compilation (`chunkSize := 1`):
compile_linked_budget_scc_tables! mixedSccCert mockTarget mockNodupLayout ltScalar mockLabelClean
  mixedBudgetMod 1 (maxBound := 128) (exportBounds := [("even_b", 48), ("odd_b", 48)])

-- First-order `(flat := true)` compilation over materialized `TFlatFn` `BudgetModule`:
def flatIncB : TFlatFn := flatInc

def flatEvenB : TFlatFn :=
  ⟨"even_b", [i64], [i64],
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var 0, .imm 0#64, ())⟩
      (.jnz (.var 0) (.ret (.imm 1#64, ()))
        (.let_ ⟨.sub i64, (.var 1, .imm 1#64, ())⟩
          (.callTable budgetParityTbl (as := [i64]) [i64] (.imm 1#32) (.var 0, ())
            (.ret (.var 0, ())))))⟩

def flatOddB : TFlatFn :=
  ⟨"odd_b", [i64], [i64],
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var 0, .imm 0#64, ())⟩
      (.jnz (.var 0) (.ret (.imm 0#64, ()))
        (.let_ ⟨.sub i64, (.var 1, .imm 1#64, ())⟩
          (.callTable budgetParityTbl (as := [i64]) [i64] (.imm 0#32) (.var 0, ())
            (.ret (.var 0, ())))))⟩

def flatTopParity : TFlatFn :=
  ⟨"top_parity", [i32, i64], [i64],
    .callTable budgetParityTbl (as := [i64]) [i64] (.var 1) (.var 0, ())
      (.call "fn_inc" (as := [i64]) [i64] (.var 0, ()) (.ret (.var 0, ())))⟩

def mixedFlatBudgetMod : BudgetModule :=
  { fns := [ ⟨flatIncB.toFn, 8, 8⟩
           , ⟨flatEvenB.toFn, 16, 16⟩
           , ⟨flatOddB.toFn, 16, 16⟩
           , ⟨flatTopParity.toFn, 64, 64⟩ ] }

compile_linked_budget_scc_tables! mixedSccFlatCert mockTarget mockNodupLayout ltScalar
  mockLabelClean mixedFlatBudgetMod 1 (maxBound := 128)
  (exportBounds := [("even_b", 48), ("odd_b", 48)]) (flat := true)

theorem mixedScc_phoas_flat_code_eq :
    mixedSccCert.numChunks = 3 ∧
    mixedSccCert.tables = [budgetParityTbl] ∧
    mixedSccFlatCert.code = mixedSccCert.code ∧
    (mixedSccCert.code.filter (· == MockDir.label "bparity_tbl")).length = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Zero-recompilation `.legacy` bridge: lift 0-table `LinkedCert`, weaken to `[budgetParityTbl]`,
-- and `appendOfNodup` with table-using `tailSccCert`:
def tailOnlyBudgetMod : BudgetModule :=
  { fns := [⟨fnEvenB, 16, 16⟩, ⟨fnOddB, 16, 16⟩, ⟨fnTopParity, 64, 64⟩]
    externs := [⟨"fn_inc", [i64], [i64]⟩] }

compile_linked_budget_scc_tables! tailSccCert mockTarget mockNodupLayout ltScalar mockLabelClean
  tailOnlyBudgetMod 1 (ext := [(("fn_inc", [i64], [i64]), 0)])
  (maxBound := 128) (exportBounds := [("even_b", 48), ("odd_b", 48)])

noncomputable def legacyLiftedZero :
    LinkedCertSccTables mockTarget mockNodupLayout ltScalar mockLabelClean zeroTableMod [] :=
  let certNodup : LinkedCert mockTarget mockNodupLayout ltScalar mockLabelClean zeroTableMod :=
    ⟨zeroTableCert.chunks, by t_kernel_rfl, zeroTableCert.fns_eq, zeroTableCert.supportsAll,
      zeroTableCert.maxBound_le⟩
  LinkedCertSccTables.ofLinkedCert certNodup rfl (by t_kernel_rfl)

noncomputable def legacyPlusTablesLinked :
    LinkedCertSccTables mockTarget mockNodupLayout ltScalar mockLabelClean
      ⟨zeroTableMod.fns ++ tailOnlyBudgetMod.toModule.fns, [], [], []⟩ [budgetParityTbl]
      [] [] 0 (Nat.max 2048 128) [] :=
  let wk := legacyLiftedZero.weakenTablesOfNodup (tables' := [budgetParityTbl])
    (fun _ h => nomatch h) (by t_kernel_rfl) (by t_kernel_rfl)
  wk.appendOfNodup tailSccCert rfl (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)

private theorem mixedSccCert_tablesOk :
    mockTarget.TablesOk mixedSccCert.host mixedSccCert.tables :=
  mockTablesOk_of_split mixedSccCert.code_infix_host rfl mixedSccCert.labelsUnique

theorem mixedSccCert_binaryHost_check :
    mockTarget.LabelsUnique ⟨mixedSccCert.code,
      Nat.lt_trans (of_decide_eq_true (by t_kernel_rfl :
        decide (mixedSccCert.code.length < 2 ^ 32) = true)) (by decide)⟩ :=
  mixedSccCert.labelsUnique_of_prog _ rfl

private noncomputable abbrev mc0 := mixedSccCert.chunks[0]'(by decide)
private noncomputable abbrev mc1 := mixedSccCert.chunks[1]'(by decide)
private noncomputable abbrev mc2 := mixedSccCert.chunks[2]'(by decide)

private theorem mixed_chunks_eq : mixedSccCert.chunks = [mc0, mc1, mc2] := rfl

private inductive ParityIdx | odd0 | even1 deriving DecidableEq
private def parityRank : ParityIdx → Nat | .odd0 => 0 | .even1 => 1
private def parityBudgetReq : ParityIdx → Nat | .odd0 => 16 | .even1 => 32

private def parityStepEnv : ParityIdx → Env
  | .odd0 => fun nm as bs xs m Q _ => nm = "odd_b" ∧ ∃ (ha : as = [i64]) (hb : bs = [i64]),
      (ha ▸ xs).1 = 0#64 ∧ Q (hb ▸ (0#64, ())) m
  | .even1 => fun nm as bs xs m Q _ => nm = "even_b" ∧ ∃ (ha : as = [i64]) (hb : bs = [i64]),
      (ha ▸ xs).1 = 1#64 ∧ Q (hb ▸ (0#64, ())) m

theorem mixedSccCert_exec_even_1 :
    Eventually (mockTarget.mach.step mixedSccCert.host)
      (fun st => mockTarget.mach.pc st = mockInit.ra0 ∧
        mockTarget.mach.getGpr (mockTarget.mach.data st) mockInit.ret0 = 0#64)
      (mockTarget.mach.mkState
        (mockInit.initState (as := [i64]) (mixedSccCert.bound "even_b") [] (1#64, ()))
        (mockTarget.mach.labelAddr mixedSccCert.host "even_b")) := by
  let spec : Spec [i64] [i64] := fun (n, ()) m Q _ =>
    n = 1#64 ∧ Q (0#64, ()) m
  refine mixedSccCert.eventually_ret1_i64_of_le mockInit mixedBudgetMod_wf mixedSccCert_tablesOk
    (f := fnEvenB) (by simp [mixedBudgetMod, BudgetModule.toModule]) rfl rfl rfl spec
    (fun _ _ _ _ _ h => h) ?_ [] (1#64, ()) 0#64 (by decide) rfl
    (Q := fun r _ => r = (0#64, ())) ⟨rfl, rfl⟩ (fun _ _ h => h)
  rintro ⟨n, ⟨⟩⟩ m Q X ⟨rfl, hQ⟩
  dsimp only [LinkedCertSccTables.sem]
  rw [mixed_chunks_eq]
  let Γ₀ := mc0.sem [] (fun _ _ _ _ _ _ _ => False)
  change semChunksTables (mc0.fns.map Fn.sig ++ []) Γ₀ [mc1, mc2]
    fnEvenB.name fnEvenB.as fnEvenB.rs (1#64, ()) m Q X
  refine LinkedCertSccTables.semChunksTables_of_head (c := mc1) (cs := [mc2]) (f := fnEvenB)
    (by decide) (1#64, ()) m Q X ?_
  have hcr : ∃ ext bfs hints maxB expB cbr,
      mc1 = ChunkTables.recBudgetSCC ext bfs hints maxB expB cbr ∧
      bfs = [⟨fnEvenB, 16, 16⟩, ⟨fnOddB, 16, 16⟩] ∧
      maxB = 128 ∧ expB = [("even_b", 48), ("odd_b", 48)] :=
    ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  rcases hcr with ⟨ext, bfs, hints, maxB, expB, cbr, hceq, hbfs, hmaxB, hexpB⟩; rw [hceq]
  have hsb : 32 ≤ budgetBound expB maxB fnEvenB.name := by rw [hexpB, hmaxB]; decide
  have hsigs : mc0.fns.map Fn.sig ++ [] = [fnInc.sig] := rfl
  rw [hsigs]
  refine LinkedCertSccTables.recBudgetChunkTables_sem_of_budgetSemScc cbr
    (bfn := ⟨fnEvenB, 16, 16⟩) (by rw [hbfs]; exact List.mem_cons_self) hsb ?_
  rw [hbfs]
  let BM : BudgetModule :=
    ⟨[⟨fnEvenB, 16, 16⟩, ⟨fnOddB, 16, 16⟩], externsOfSigs [fnInc.sig], [], []⟩
  exact BudgetEnv.lfp_wf_mkSccOp (lt := InvImage Nat.lt parityRank)
    (InvImage.wf parityRank Nat.lt_wfRel.wf) parityBudgetReq BM
    (BudgetEnv.const Γ₀) (evalFn := fun Γcall _ bfn => Func.wp Γcall bfn.toFn.body)
    (fun bfn _ _ _ _ hC _ xs m' _ _ hwp => wp_env_mono hC (bfn.toFn.body Val Cont xs) m' hwp)
    parityStepEnv
    (fun idx sb hsb' bfn hbfn Γcall _ hcall _ _ _ xs m' Q' X' hspec => by
      dsimp only [BM] at hbfn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbfn
      cases idx <;> dsimp only [parityStepEnv] at hspec <;>
        rcases hspec with ⟨hnm, ha, hb, harg, hq⟩ <;>
        rcases hbfn with rfl | rfl
      all_goals first | exact absurd hnm (by decide) | skip
      · refine ⟨hsb', hsb', ?_⟩
        dsimp only [fnOddB] at xs m' Q' X' harg hq ⊢; dsimp only [Func.wp]; wp_unfold
        exact ⟨fun _ => hq, fun hne => absurd harg hne⟩
      · dsimp only [parityBudgetReq] at hsb'
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
        dsimp only [fnEvenB] at xs m' Q' X' harg hq ⊢; dsimp only [Func.wp]; wp_unfold
        refine ⟨fun h0 => absurd h0 (by rw [harg]; decide), fun _ => ?_⟩
        rw [harg]
        refine wp_callTable_of_spec _ _ _ (f := "odd_b") rfl ?_
        exact hcall .odd0 (by dsimp [InvImage, parityRank]; omega)
          (by dsimp only [parityBudgetReq]; omega) "odd_b" [i64] [i64] (0#64, ()) m'
          (fun r m'' => wp Γcall Q' X' (.ret (.var r.1, ())) m'') X'
          ⟨by simp [BM, BudgetModule.fnSigs, fnOddB, Fn.sig], rfl, rfl, rfl, rfl,
            by wp_unfold; exact hq⟩)
    .even1 32 (Nat.le_refl _) "even_b" [i64] [i64] (1#64, ()) m Q X
    ⟨by simp [BM, BudgetModule.fnSigs, fnEvenB, Fn.sig], rfl, rfl, rfl, rfl, hQ⟩

/-! ## 9. `<= std3` Axiom Audit Across All `IC-4a` Theorems & Certificates -/

#assert_std3 LeanQbe.T.compileTables_sound
#assert_std3 LeanQbe.T.compileModuleFlatTables_eq
#assert_std3 LeanQbe.T.compileTables_sound_optInline
#assert_std3 LeanQbe.T.LinkRec.compileModuleRecTables_sound
#assert_std3 LeanQbe.T.linkCompiledListTables_fnSpec
#assert_std3 LeanQbe.T.link_scc_budget_tables_lfp
#assert_std3 LeanQbe.T.linkChunksTables_fnSpec
#assert_std3 LeanQbe.T.LinkedCertTables.fnSpec_noExit_of_legalSigAll
#assert_std3 LeanQbe.T.LinkedCertTables.eventually_ret1_i64
#assert_std3 LeanQbe.T.LinkedCertSccTables.fnSpec
#assert_std3 LeanQbe.T.LinkedCertSccTables.eventually_ret1_i64_of_le
#assert_std3 LeanQbeTest.T.CallTableLinkTest.pitfall5_bounds_check
#assert_std3 LeanQbeTest.T.CallTableLinkTest.flatDispatch_compileFlatFnTables_eq
#assert_std3 LeanQbeTest.T.CallTableLinkTest.flatPair_to_phoas_compileModuleTables
#assert_std3 LeanQbeTest.T.CallTableLinkTest.inlineTableMod_sound_demo
#assert_std3 LeanQbeTest.T.CallTableLinkTest.parityRec_exec_even_4
#assert_std3 LeanQbeTest.T.CallTableLinkTest.arithSegCert_single_trampoline_emission
#assert_std3 LeanQbeTest.T.CallTableLinkTest.arithSegCert_exec_tag0
#assert_std3 LeanQbeTest.T.CallTableLinkTest.arithSegCert_exec_tag1
#assert_std3 LeanQbeTest.T.CallTableLinkTest.mockBinaryHost_fnSpec
#assert_std3 LeanQbeTest.T.CallTableLinkTest.mixedScc_phoas_flat_code_eq
#assert_std3 LeanQbeTest.T.CallTableLinkTest.legacyPlusTablesLinked
#assert_std3 LeanQbeTest.T.CallTableLinkTest.mixedSccCert_exec_even_1

end LeanQbeTest.T.CallTableLinkTest

end
