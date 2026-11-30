module

public import Kraken.AArch64.WP.Host
public import LeanQbe.T.Arm64.Asm.Lower
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Internal Pass 1 & Pass 2 Bridge Lemmas (`LayoutBridgePasses`)

Self-contained inductive invariants connecting `Lower.lean`'s `runPass1`, `buildGlobalSet`, and
`lowerDirsAux` to `Kraken.Layout.apply` and `Kraken.Executable.sizeBefore` under any uniform
4-byte instruction layout. Re-exported cleanly through `LeanQbe.T.Arm64.Asm.LayoutBridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open LeanQbe.T.Arm64
open LeanQbe.T.Asm

/-! ## 1. `List` & Uniform `Layout.sizeBefore` Helpers -/

private theorem mapIdx_take_le {α β : Type _} (f : Nat → α → β) :
    ∀ (xs : List α) (k : Nat), (xs.mapIdx f).take k = (xs.take k).mapIdx f
  | [], _ => by simp
  | x :: xs, 0 => by simp
  | x :: xs, k + 1 => by
    simp [List.mapIdx_cons, mapIdx_take_le (fun i => f (i + 1)) xs k]

private theorem mapIdx_append_eq {α β : Type _} (f : Nat → α → β) :
    ∀ (xs ys : List α),
      (xs ++ ys).mapIdx f = xs.mapIdx f ++ ys.mapIdx (fun i y => f (xs.length + i) y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapIdx_cons, List.length_cons]
    congr 1
    rw [mapIdx_append_eq (fun i => f (i + 1)) xs ys]
    congr 1
    congr 1
    funext i y
    rw [Nat.add_right_comm]

private theorem map_mapIdx_eq {α β γ : Type _} (f : Nat → α → β) (g : β → γ) :
    ∀ (xs : List α), (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x))
  | [] => rfl
  | x :: xs => by simp [List.mapIdx_cons, map_mapIdx_eq (fun i => f (i + 1)) g xs]

private theorem layoutApply_sizeBefore_zero (layout : _root_.Layout) (prog : _root_.Program) :
    (layout.apply prog).sizeBefore 0 = 0 := by
  simp [Kraken.Executable.sizeBefore]

private theorem layoutApply_sizeBefore_append_left (layout : _root_.Layout)
    (p₁ p₂ : _root_.Program) {k : Nat} (hk : k ≤ p₁.length) :
    (layout.apply (p₁ ++ p₂)).sizeBefore k = (layout.apply p₁).sizeBefore k := by
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_take_le, mapIdx_take_le, List.take_append_of_le_length hk]

private theorem layoutApply_sizeBefore_append_right (layout : _root_.Layout)
    (p₁ p₂ : _root_.Program) (k : Nat) :
    (layout.apply (p₁ ++ p₂)).sizeBefore (p₁.length + k) =
      (layout.apply p₁).sizeBefore p₁.length +
        (((p₂.take k).mapIdx fun idx d => layout.size d (p₁.length + idx))).sum := by
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_append_eq]
  have hlen :
      (p₁.mapIdx fun idx d =>
        ({ directive := d, size := layout.size d idx } : Kraken.Sized _root_.Directive)).length =
        p₁.length := by simp
  rw [List.take_append, hlen]
  have hsub : p₁.length + k - p₁.length = k := Nat.add_sub_cancel_left _ _
  rw [List.take_of_length_le (by simp), hsub, List.map_append, List.sum_append]
  congr 1
  · rw [List.take_of_length_le (by simp)]
  · rw [mapIdx_take_le, map_mapIdx_eq]

private theorem layoutApply_size_shift (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (d : _root_.Directive) (idx : Nat) :
    layout.size d idx = layout.size d 0 := by
  cases d with
  | instr ins => rw [h4 ins idx, h4 ins 0]
  | label _ => rfl
  | byteArray _ => rfl
  | word _ _ => rfl

private theorem layoutApply_sizeBefore_append_uniform (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (p₁ p₂ : _root_.Program) (k : Nat) :
    (layout.apply (p₁ ++ p₂)).sizeBefore (p₁.length + k) =
      (layout.apply p₁).sizeBefore p₁.length + (layout.apply p₂).sizeBefore k := by
  rw [layoutApply_sizeBefore_append_right]
  congr 1
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_take_le, map_mapIdx_eq]
  congr 1
  congr 1
  funext idx d
  exact (layoutApply_size_shift layout h4 d (p₁.length + idx)).trans
    (layoutApply_size_shift layout h4 d idx).symm

private theorem layoutApply_sizeBefore_cons_uniform (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (d : _root_.Directive) (p : _root_.Program) (k : Nat) :
    (layout.apply (d :: p)).sizeBefore (k + 1) =
      layout.size d 0 + (layout.apply p).sizeBefore k := by
  simpa [Kraken.Executable.sizeBefore, Kraken.Layout.apply, Nat.add_comm] using
    layoutApply_sizeBefore_append_uniform layout h4 [d] p k

private theorem layoutApply_sizeBefore_replicate_nop (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (n k : Nat) (hk : k ≤ n) :
    (layout.apply (List.replicate n (.instr ⟨.W64, .NOP⟩))).sizeBefore k = 4 * k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact layoutApply_sizeBefore_zero layout _
  | succ m ih =>
    cases k with
    | zero => exact layoutApply_sizeBefore_zero layout _
    | succ k' =>
      rw [List.replicate_succ, layoutApply_sizeBefore_cons_uniform layout h4]
      rw [h4 _ 0, ih k' (by omega)]
      omega

private theorem definedLabels_append (p₁ p₂ : _root_.Program) :
    _root_.Program.definedLabels (p₁ ++ p₂) =
      _root_.Program.definedLabels p₁ ++ _root_.Program.definedLabels p₂ := by
  simp [_root_.Program.definedLabels, List.filterMap_append]

private theorem definedLabels_replicate_nop (n : Nat) :
    _root_.Program.definedLabels (List.replicate n (.instr ⟨.W64, .NOP⟩)) = [] := by
  induction n with
  | zero => rfl
  | succ m _ => simp [_root_.Program.definedLabels, List.replicate_succ]

/-! ## 2. Aligned Directive Expansion & Semantic Instruction Refinement -/

/-- Insert `.p2align 4` `NOP` directives matching `Lower.lean`'s `lowerDirsAux` / `runPass1`. -/
@[expose] public def alignDirsAux (isLoopHdr : String → Bool) (curPc : Nat) :
    List _root_.Directive → List _root_.Directive
  | [] => []
  | d :: rest =>
    match d with
    | .label l =>
      let rem := curPc % 16
      if isLoopHdr l && rem != 0 then
        let nNops := (16 - rem) / 4
        List.replicate nNops (.instr ⟨.W64, .NOP⟩) ++
          .label l :: alignDirsAux isLoopHdr (curPc + 4 * nNops) rest
      else
        .label l :: alignDirsAux isLoopHdr curPc rest
    | .instr ins =>
      .instr ins :: alignDirsAux isLoopHdr (curPc + 4) rest
    | d => d :: alignDirsAux isLoopHdr curPc rest

/-- Expand `dirs` with `.p2align 4` `NOP` directives matching `lowerDirectives _ dirs loopAlign`. -/
@[expose] public def alignDirs (loopAlign : Bool) (dirs : List _root_.Directive) :
    List _root_.Directive :=
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Arm64.detectLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
  alignDirsAux (fun l => loopAlign && loopHdrs.contains l) 0 dirs

public theorem alignDirsAux_false (curPc : Nat) (dirs : List _root_.Directive) :
    alignDirsAux (fun _ => false) curPc dirs = dirs := by
  induction dirs generalizing curPc with
  | nil => rfl
  | cons d rest ih =>
    cases d <;> simp [alignDirsAux, ih]

public theorem alignDirs_false (dirs : List _root_.Directive) :
    alignDirs false dirs = dirs := by
  simp [alignDirs, alignDirsAux_false]

/-- Semantic relation between a Kraken `Instr` and its lowered `LoweredInsn` slot in `lm`. -/
@[expose] public def InsnRefinesLm (lm : LoweredModule) (ins : _root_.Instr)
    (li : LoweredInsn) : Prop :=
  if li.isAlignNop then
    ins = ⟨.W64, .NOP⟩ ∧ li.resolved = .nop ∧ li.reloc? = none ∧ li.poolSlot? = none
  else
    ∃ resolvePool : _root_.ConstExpr → Except String Int,
      (∀ slot, li.poolSlot? = some slot →
        ∃ expr v, isPoolLoad ins = some expr ∧ evalConstInt expr = .ok v ∧
          ∃ (hsl : slot < lm.poolEntries.length),
            lm.poolEntries[slot] = UInt64.ofBitVec (BitVec.ofInt 64 v) ∧
            ∀ e, resolvePool e = .ok ((lm.poolStart + slot * 8 : Int) - (li.offset : Int))) ∧
      (li.poolSlot? = none →
        isPoolLoad ins = none ∧ ∀ e, resolvePool e = .error "unexpected pool expr") ∧
      ((∃ r, li.reloc? = some r ∧ r.offset = li.offset ∧ r.addend = 0 ∧
        (lm.globals.contains r.sym || !(lm.labels.any fun lb => lb.name == r.sym)) = true ∧
        ((r.kind = .aarch64Jump26 ∧ li.resolved = .b 0#26 ∧
            ins = ⟨.W64, .B (.label r.sym)⟩) ∨
         (r.kind = .aarch64Call26 ∧ li.resolved = .bl 0#26 ∧
            ins = ⟨.W64, .BL (.label r.sym)⟩))) ∨
       (li.reloc? = none ∧
        let resolveLbl := fun sym : String =>
          match lm.labels.find? (fun lb => lb.name == sym) with
          | some lb => Except.ok ((lb.offset : Int) - (li.offset : Int))
          | none => Except.error s!"undefined local branch target '{sym}'"
        resolveInstr resolveLbl resolvePool ins = .ok li.resolved))

/-! ## 3. Pass 1 (`runPass1` & `buildGlobalSet`) Invariants -/

private structure Pass1Inv (st : Pass1State) : Prop where
  pc_mod4 : st.pc % 4 = 0
  nodup : (st.labelsRev.map Prod.fst).Nodup
  contains_eq : ∀ l, st.labelsMap.contains l = st.labelsRev.any (fun p => p.1 == l)
  get_eq : ∀ l, st.labelsMap.get? l = (st.labelsRev.find? (fun p => p.1 == l)).map Prod.snd

private theorem pass1Inv_init : Pass1Inv ({} : Pass1State) where
  pc_mod4 := by decide
  nodup := List.nodup_nil
  contains_eq l := by simp
  get_eq l := by simp

private def pass1Step (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (d : _root_.Directive) (st : Pass1State) : Except String Pass1State :=
  match d with
  | .label l =>
    if l.isEmpty then
      .error "Lower: empty label name"
    else if st.labelsMap.contains l then
      .error s!"duplicate label '{l}'"
    else
      let pc' :=
        if loopAlign && loopHdrs.contains l then
          let rem := st.pc % 16
          if rem != 0 then st.pc + (16 - rem) else st.pc
        else
          st.pc
      .ok {
        st with
        pc := pc'
        labelsMap := st.labelsMap.insert l pc'
        labelsRev := (l, pc') :: st.labelsRev
      }
  | .instr ins =>
    match isPoolLoad ins with
    | some expr => do
      let v ← evalConstInt expr
      let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      let st1 :=
        if !st.poolMap.contains u then
          { st with
            poolMap := st.poolMap.insert u st.poolVals.size
            poolVals := st.poolVals.push u }
        else st
      .ok { st1 with pc := st1.pc + 4 }
    | none => .ok { st with pc := st.pc + 4 }
  | .byteArray _ =>
    .error "Lower: .byteArray directive is not supported in AArch64 code stream"
  | .word _ _ =>
    .error "Lower: .word directive is not supported in AArch64 code stream"

private def runPass1List (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (st : Pass1State) : List _root_.Directive → Except String Pass1State
  | [] => .ok st
  | d :: rest => do
    let st' ← pass1Step loopAlign loopHdrs d st
    runPass1List loopAlign loopHdrs st' rest

private theorem forIn_runPass1_eq (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (dirs : List _root_.Directive) (st : Pass1State) :
    (do
      let mut st : Pass1State := st
      for d in dirs do
        match d with
        | .label l =>
          if l.isEmpty then
            throw "Lower: empty label name"
          if st.labelsMap.contains l then
            throw s!"duplicate label '{l}'"
          let pc' :=
            if loopAlign && loopHdrs.contains l then
              let rem := st.pc % 16
              if rem != 0 then st.pc + (16 - rem) else st.pc
            else
              st.pc
          st := {
            st with
            pc := pc'
            labelsMap := st.labelsMap.insert l pc'
            labelsRev := (l, pc') :: st.labelsRev
          }
        | .instr ins =>
          if let some expr := isPoolLoad ins then
            let v ← evalConstInt expr
            let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
            if !st.poolMap.contains u then
              let idx := st.poolVals.size
              st := {
                st with
                poolMap := st.poolMap.insert u idx
                poolVals := st.poolVals.push u
              }
          st := { st with pc := st.pc + 4 }
        | .byteArray _ =>
          throw "Lower: .byteArray directive is not supported in AArch64 code stream"
        | .word _ _ =>
          throw "Lower: .word directive is not supported in AArch64 code stream"
      pure st) = runPass1List loopAlign loopHdrs st dirs := by
  induction dirs generalizing st with
  | nil =>
    simp [runPass1List, pure, Except.pure, bind, Except.bind]
  | cons d rest ih =>
    dsimp only
    rw [List.forIn_cons]
    cases d with
    | instr ins =>
      dsimp only [bind, Except.bind, runPass1List, pass1Step, pure, Except.pure]
      cases hpl : isPoolLoad ins with
      | none =>
        exact ih { st with pc := st.pc + 4 }
      | some expr =>
        cases hev : evalConstInt expr with
        | error e => simp [hev]
        | ok v =>
          simp only [hev]
          by_cases hc : (!st.poolMap.contains (UInt64.ofBitVec (BitVec.ofInt 64 v))) = true
          · simp only [hc, ↓reduceIte]
            exact ih _
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact ih _
    | label l =>
      dsimp only [bind, Except.bind, runPass1List, pass1Step, pure, Except.pure]
      by_cases hem : l.isEmpty = true
      · simp [hem, throw, throwThe, MonadExceptOf.throw]
      · simp only [hem, Bool.false_eq_true, ↓reduceIte]
        by_cases hdup : st.labelsMap.contains l = true
        · simp [hdup, throw, throwThe, MonadExceptOf.throw]
        · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
          exact ih _
    | byteArray _ =>
      simp [runPass1List, pass1Step, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    | word _ _ =>
      simp [runPass1List, pass1Step, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem runPass1_eq_runPass1List (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (dirs : List _root_.Directive) :
    runPass1 loopAlign loopHdrs dirs = runPass1List loopAlign loopHdrs {} dirs := by
  unfold runPass1
  exact forIn_runPass1_eq loopAlign loopHdrs dirs {}

private theorem alignLabel_pc_props (isLH : String → Bool) (pc : Nat) (l : String)
    (hpc4 : pc % 4 = 0) :
    let rem := pc % 16
    let pc' := if isLH l then (if rem != 0 then pc + (16 - rem) else pc) else pc
    pc' % 4 = 0 ∧
    ((isLH l && rem != 0) = true → pc' = pc + 4 * ((16 - rem) / 4)) ∧
    ((isLH l && rem != 0) = false → pc' = pc) := by
  dsimp only
  cases h1 : isLH l <;> cases h2 : (pc % 16 != 0) <;> simp <;> omega

private abbrev alignNopDir : _root_.Directive :=
  Kraken.Directive.instr { operation_size := .W64, operation := .NOP }

private theorem runPass1List_spec (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4) :
    ∀ (dirs : List _root_.Directive) (st st' : Pass1State),
      Pass1Inv st →
      runPass1List loopAlign loopHdrs st dirs = .ok st' →
      Pass1Inv st' ∧
      (∃ newLbls : List (String × Nat),
        st'.labelsRev = newLbls.reverse ++ st.labelsRev ∧
        _root_.Program.definedLabels
          (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs) =
          newLbls.map Prod.fst ∧
        (newLbls.map Prod.fst).Nodup ∧
        (∀ l ∈ newLbls.map Prod.fst, l ∉ st.labelsRev.map Prod.fst) ∧
        st.pc + (layout.apply
          (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs)).sizeBefore
          (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs).length = st'.pc ∧
        (∀ (k : Nat) (l : Kraken.Label),
          (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs)[k]? =
            some (.label l) →
          (l, st.pc + (layout.apply
            (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs)).sizeBefore k) ∈
            newLbls) ∧
        (∀ (p : String × Nat), p ∈ newLbls →
          ∃ k : Nat,
            (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs)[k]? =
              some (.label p.1) ∧
            st.pc + (layout.apply
              (alignDirsAux (fun l => loopAlign && loopHdrs.contains l) st.pc dirs)).sizeBefore k =
              p.2))
  | [], st, st', hinv, h => by
    simp only [runPass1List, Except.ok.injEq] at h
    subst h
    refine ⟨hinv, [], ?_⟩
    simp [alignDirsAux, layoutApply_sizeBefore_zero, _root_.Program.definedLabels]
  | d :: rest, st, st', hinv, h => by
    dsimp only [runPass1List, bind, Except.bind] at h
    cases d with
    | instr ins =>
      dsimp only [pass1Step] at h
      cases hsn : pass1Step loopAlign loopHdrs (.instr ins) st with
      | error e =>
        dsimp only [pass1Step] at hsn
        rw [hsn] at h; cases h
      | ok st1 =>
        dsimp only [pass1Step] at hsn
        rw [hsn] at h; dsimp only [Except.bind] at h
        have hst1Meta :
            st1.pc = st.pc + 4 ∧ st1.labelsMap = st.labelsMap ∧
              st1.labelsRev = st.labelsRev := by
          cases hpl : isPoolLoad ins with
          | none => simp [hpl] at hsn; subst hsn; exact ⟨rfl, rfl, rfl⟩
          | some expr =>
            simp only [hpl, bind, Except.bind] at hsn
            cases hev : evalConstInt expr with
            | error _ => simp [hev] at hsn
            | ok v =>
              simp only [hev] at hsn
              split at hsn <;> (simp at hsn; subst hsn; exact ⟨rfl, rfl, rfl⟩)
        have hinv1 : Pass1Inv st1 :=
          { pc_mod4 := by rw [hst1Meta.1]; have := hinv.pc_mod4; omega
            nodup := by rw [hst1Meta.2.2]; exact hinv.nodup
            contains_eq := fun x => by rw [hst1Meta.2.1, hst1Meta.2.2]; exact hinv.contains_eq x
            get_eq := fun x => by rw [hst1Meta.2.1, hst1Meta.2.2]; exact hinv.get_eq x }
        obtain ⟨hinv', restLbls, hrev, hdef, hnd, hdisj, hsz, hk2l, hl2k⟩ :=
          runPass1List_spec loopAlign loopHdrs layout h4 rest st1 st' hinv1 h
        rw [hst1Meta.2.2] at hrev hdisj
        rw [hst1Meta.1] at hdef hsz hk2l hl2k
        refine ⟨hinv', restLbls, hrev, ?_, hnd, hdisj, ?_, ?_, ?_⟩
        · simpa [alignDirsAux, _root_.Program.definedLabels] using hdef
        · simp only [alignDirsAux, List.length_cons]
          rw [layoutApply_sizeBefore_cons_uniform layout h4, h4 ins 0]
          omega
        · intro k l' hk
          simp only [alignDirsAux] at hk ⊢
          cases k with
          | zero => simp at hk
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            rw [layoutApply_sizeBefore_cons_uniform layout h4, h4 ins 0]
            have hm := hk2l k' l' hk
            rw [← Nat.add_assoc]
            exact hm
        · intro p hp
          obtain ⟨k', hk', hoff'⟩ := hl2k p hp
          refine ⟨k' + 1, hk', ?_⟩
          simp only [alignDirsAux]
          rw [layoutApply_sizeBefore_cons_uniform layout h4, h4 ins 0]
          omega
    | label l =>
      dsimp only [pass1Step] at h
      by_cases hem : l.isEmpty = true
      · simp [hem] at h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hdup : st.labelsMap.contains l = true
        · simp [hdup] at h
        · have hnotMem : l ∉ st.labelsRev.map Prod.fst := by
            intro hm
            obtain ⟨⟨nm, off⟩, hmem, hnm⟩ := List.mem_map.mp hm
            dsimp only at hnm; subst hnm
            have hcon : st.labelsMap.contains nm = true := by
              rw [hinv.contains_eq]
              exact List.any_eq_true.mpr ⟨(nm, off), hmem, beq_self_eq_true _⟩
            exact hdup hcon
          simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
          let isLH := fun s => loopAlign && loopHdrs.contains s
          let rem := st.pc % 16
          let pc' := if isLH l then (if rem != 0 then st.pc + (16 - rem) else st.pc) else st.pc
          let st1 : Pass1State :=
            { st with
              pc := pc'
              labelsMap := st.labelsMap.insert l pc'
              labelsRev := (l, pc') :: st.labelsRev }
          obtain ⟨hpc'Mod4, hAlignT, hAlignF⟩ := alignLabel_pc_props isLH st.pc l hinv.pc_mod4
          have hinv1 : Pass1Inv st1 :=
            { pc_mod4 := hpc'Mod4
              nodup := by
                simp only [st1, List.map_cons, List.nodup_cons]
                exact ⟨hnotMem, hinv.nodup⟩
              contains_eq := fun x => by
                dsimp only [st1]
                rw [Std.HashMap.contains_insert, List.any_cons, hinv.contains_eq]
              get_eq := fun x => by
                dsimp only [st1]
                change (st.labelsMap.insert l pc')[x]? = _
                rw [Std.HashMap.getElem?_insert]
                by_cases hxl : (l == x) = true
                · have hx : l = x := beq_iff_eq.mp hxl
                  subst hx; simp
                · have hxl' : (x == l) = false := by
                    cases h : (x == l) with
                    | false => rfl
                    | true =>
                      have heq := beq_iff_eq.mp h
                      exact absurd (beq_iff_eq.mpr heq.symm) hxl
                  simp only [hxl, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
                  exact hinv.get_eq x }
          obtain ⟨hinv', restLbls, hrev, hdef, hnd, hdisj, hsz, hk2l, hl2k⟩ :=
            runPass1List_spec loopAlign loopHdrs layout h4 rest st1 st' hinv1 h
          have hst1Pc : st1.pc = pc' := rfl
          have hst1Rev : st1.labelsRev = (l, pc') :: st.labelsRev := rfl
          rw [hst1Rev] at hrev hdisj
          rw [hst1Pc] at hdef hsz hk2l hl2k
          by_cases hcond : (isLH l && (st.pc % 16 != 0)) = true
          · have hpcEq : pc' = st.pc + 4 * ((16 - rem) / 4) := hAlignT hcond
            let nNops := (16 - rem) / 4
            have hpEq : alignDirsAux (fun s => loopAlign && loopHdrs.contains s)
                  st.pc (.label l :: rest) =
                List.replicate nNops alignNopDir ++
                  .label l ::
                    alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc' rest := by
              dsimp only [alignDirsAux]
              have h1 : isLH l = true := (Bool.and_eq_true _ _ ▸ hcond).1
              have h2 : (st.pc % 16 != 0) = true := (Bool.and_eq_true _ _ ▸ hcond).2
              simp only [isLH] at h1
              simp only [h1, h2, Bool.true_and, ↓reduceIte, alignNopDir]
              rw [show st.pc + 4 * ((16 - st.pc % 16) / 4) = pc' from hpcEq.symm]
            have hrepLen : (List.replicate nNops alignNopDir).length = nNops :=
              List.length_replicate
            refine ⟨hinv', (l, pc') :: restLbls, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hrev]; simp
            · rw [hpEq, definedLabels_append, definedLabels_replicate_nop, List.nil_append]
              simpa [_root_.Program.definedLabels] using hdef
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => hdisj l hm List.mem_cons_self, hnd⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hnotMem
              · exact fun hm => hdisj x hx' (List.mem_cons_of_mem _ hm)
            · rw [hpEq, List.length_append, layoutApply_sizeBefore_append_uniform layout h4,
                hrepLen,
                layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
                List.length_cons, layoutApply_sizeBefore_cons_uniform layout h4,
                show layout.size (.label l) 0 = 0 from rfl, ← hsz, hpcEq]
              dsimp only [nNops]; omega
            · intro k l' hk
              rw [hpEq] at hk ⊢
              rcases Nat.lt_or_ge k nNops with hkn | hkn
              · rw [List.getElem?_append_left (by rw [hrepLen]; exact hkn),
                  List.getElem?_replicate] at hk
                simp [hkn] at hk
              · rw [List.getElem?_append_right (by rw [hrepLen]; exact hkn), hrepLen] at hk
                have happ := layoutApply_sizeBefore_append_uniform layout h4
                  (List.replicate nNops alignNopDir)
                  (.label l :: alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc' rest)
                  (k - nNops)
                simp only [hrepLen,
                  layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
                  show nNops + (k - nNops) = k by omega] at happ
                rw [happ]
                cases hksub : k - nNops with
                | zero =>
                  rw [hksub] at hk; simp at hk; subst hk
                  rw [layoutApply_sizeBefore_zero]
                  rw [show st.pc + (4 * nNops + 0) = pc' by
                    rw [hpcEq]; dsimp only [nNops]; omega]
                  exact List.mem_cons_self
                | succ k' =>
                  rw [hksub] at hk; simp at hk
                  rw [layoutApply_sizeBefore_cons_uniform layout h4,
                    show layout.size (.label l) 0 = 0 from rfl]
                  have hm := hk2l k' l' hk
                  rw [show st.pc + (4 * nNops + (0 + (layout.apply
                      (alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc'
                        rest)).sizeBefore k')) =
                    pc' + (layout.apply
                      (alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc'
                        rest)).sizeBefore k' by rw [hpcEq]; dsimp only [nNops]; omega]
                  exact List.mem_cons_of_mem _ hm
            · intro p hp
              rw [hpEq]
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨nNops, ?_, ?_⟩
                · rw [List.getElem?_append_right (by rw [hrepLen]; exact Nat.le_refl _),
                    hrepLen, Nat.sub_self]; rfl
                · have h0 := layoutApply_sizeBefore_append_uniform layout h4
                    (List.replicate nNops alignNopDir)
                    (.label l :: alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc' rest)
                    0
                  simp only [hrepLen, Nat.add_zero,
                    layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
                    layoutApply_sizeBefore_zero] at h0
                  rw [h0, hpcEq]
              · obtain ⟨k', hk', hoff'⟩ := hl2k p hp'
                refine ⟨nNops + (k' + 1), ?_, ?_⟩
                · rw [List.getElem?_append_right (by rw [hrepLen]; omega), hrepLen,
                    Nat.add_sub_cancel_left]; exact hk'
                · have h1 := layoutApply_sizeBefore_append_uniform layout h4
                    (List.replicate nNops alignNopDir)
                    (.label l :: alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc' rest)
                    (k' + 1)
                  simp only [hrepLen,
                    layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
                    layoutApply_sizeBefore_cons_uniform layout h4,
                    show layout.size (.label l) 0 = 0 from rfl] at h1
                  rw [h1, ← hoff', hpcEq]; dsimp only [nNops]; omega
          · have hcondF : (isLH l && (st.pc % 16 != 0)) = false :=
              Bool.eq_false_iff.mpr hcond
            have hpcEq : pc' = st.pc := hAlignF hcondF
            have hpEq : alignDirsAux (fun s => loopAlign && loopHdrs.contains s)
                  st.pc (.label l :: rest) =
                .label l ::
                  alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc' rest := by
              have h1 : (isLH l && (st.pc % 16 != 0)) = false := hcondF
              dsimp only [alignDirsAux, isLH] at h1 ⊢
              rw [h1]
              exact congrArg (.label l :: ·)
                (congrFun (congrArg (alignDirsAux (fun s => loopAlign && loopHdrs.contains s))
                  hpcEq.symm) rest)
            refine ⟨hinv', (l, pc') :: restLbls, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hrev]; simp
            · rw [hpEq]
              simpa [_root_.Program.definedLabels] using hdef
            · simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => hdisj l hm List.mem_cons_self, hnd⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hnotMem
              · exact fun hm => hdisj x hx' (List.mem_cons_of_mem _ hm)
            · rw [hpEq, List.length_cons, layoutApply_sizeBefore_cons_uniform layout h4,
                show layout.size (.label l) 0 = 0 from rfl, ← hsz, hpcEq]
              omega
            · intro k l' hk
              rw [hpEq] at hk ⊢
              cases k with
              | zero =>
                simp at hk; subst hk
                rw [layoutApply_sizeBefore_zero]
                rw [show st.pc + 0 = pc' by omega]
                exact List.mem_cons_self
              | succ k' =>
                simp at hk
                rw [layoutApply_sizeBefore_cons_uniform layout h4,
                  show layout.size (.label l) 0 = 0 from rfl]
                have hm := hk2l k' l' hk
                rw [show st.pc + (0 + (layout.apply
                    (alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc'
                      rest)).sizeBefore k') =
                  pc' + (layout.apply
                    (alignDirsAux (fun s => loopAlign && loopHdrs.contains s) pc'
                      rest)).sizeBefore k' by rw [hpcEq]; omega]
                exact List.mem_cons_of_mem _ hm
            · intro p hp
              rw [hpEq]
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨0, rfl, ?_⟩
                rw [layoutApply_sizeBefore_zero]; rw [hpcEq]; omega
              · obtain ⟨k', hk', hoff'⟩ := hl2k p hp'
                refine ⟨k' + 1, hk', ?_⟩
                rw [layoutApply_sizeBefore_cons_uniform layout h4,
                  show layout.size (.label l) 0 = 0 from rfl]
                rw [← hoff', hpcEq]; omega
    | byteArray _ => simp [pass1Step] at h
    | word _ _ => simp [pass1Step] at h

private structure Pass1PoolInv (st : Pass1State) : Prop where
  map_to_vals : ∀ u slot, st.poolMap.get? u = some slot →
    ∃ h : slot < st.poolVals.size, st.poolVals[slot] = u

private theorem pass1PoolInv_init : Pass1PoolInv ({} : Pass1State) where
  map_to_vals u slot h := by simp at h

private theorem runPass1List_poolInv (loopAlign : Bool) (loopHdrs : Std.HashSet String) :
    ∀ (dirs : List _root_.Directive) (st st' : Pass1State),
      Pass1PoolInv st →
      runPass1List loopAlign loopHdrs st dirs = .ok st' →
      Pass1PoolInv st'
  | [], st, st', hinv, h => by
    simp only [runPass1List, Except.ok.injEq] at h; subst h; exact hinv
  | d :: rest, st, st', hinv, h => by
    dsimp only [runPass1List, bind, Except.bind] at h
    cases hsn : pass1Step loopAlign loopHdrs d st with
    | error _ => rw [hsn] at h; cases h
    | ok st1 =>
      rw [hsn] at h; dsimp only [Except.bind] at h
      have hinv1 : Pass1PoolInv st1 := by
        cases d with
        | label l =>
          dsimp only [pass1Step] at hsn
          split at hsn
          · cases hsn
          · split at hsn
            · cases hsn
            · simp only [Except.ok.injEq] at hsn; subst hsn
              exact ⟨fun u slot hg => hinv.map_to_vals u slot hg⟩
        | instr ins =>
          dsimp only [pass1Step] at hsn
          cases hpl : isPoolLoad ins with
          | none =>
            simp only [hpl, Except.ok.injEq] at hsn; subst hsn
            exact ⟨fun u slot hg => hinv.map_to_vals u slot hg⟩
          | some expr =>
            simp only [hpl, bind, Except.bind] at hsn
            cases hev : evalConstInt expr with
            | error _ => simp [hev] at hsn
            | ok v =>
              simp only [hev] at hsn
              split at hsn
              · simp only [Except.ok.injEq] at hsn; subst hsn
                refine ⟨fun u slot hg => ?_⟩
                change (st.poolMap.insert (UInt64.ofBitVec (BitVec.ofInt 64 v))
                  st.poolVals.size)[u]? = some slot at hg
                rw [Std.HashMap.getElem?_insert] at hg
                by_cases hu : (UInt64.ofBitVec (BitVec.ofInt 64 v) == u) = true
                · have hueq : UInt64.ofBitVec (BitVec.ofInt 64 v) = u := beq_iff_eq.mp hu
                  subst hueq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                  subst hg
                  exact ⟨by simp, by simp⟩
                · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hg
                  obtain ⟨hsl, hval⟩ := hinv.map_to_vals u slot hg
                  exact ⟨by simp; omega, by simp [Array.getElem_push_lt, hsl, hval]⟩
              · simp only [Except.ok.injEq] at hsn; subst hsn
                exact ⟨fun u slot hg => hinv.map_to_vals u slot hg⟩
        | byteArray _ => simp [pass1Step] at hsn
        | word _ _ => simp [pass1Step] at hsn
      exact runPass1List_poolInv loopAlign loopHdrs rest st1 st' hinv1 h

private theorem buildGlobalSet_forIn (globals : List String)
    (labelsMap : Std.HashMap String Nat) :
    ∀ (gset gset' : Std.HashSet String),
      (forIn globals gset fun g gset => do
        if g.isEmpty then throw "Lower: empty global symbol name"
        if gset.contains g then throw s!"Lower: duplicate global symbol '{g}'"
        if !labelsMap.contains g then throw s!"global symbol '{g}' not defined in directives"
        pure (ForInStep.yield (gset.insert g)) :
          Except String (Std.HashSet String)) = Except.ok gset' →
      ∀ s, gset'.contains s = (gset.contains s || globals.contains s) := by
  induction globals with
  | nil =>
    intro gset gset' h s
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons g gs ih =>
    intro gset gset' h s
    rw [List.forIn_cons] at h
    dsimp only [bind, Except.bind] at h
    by_cases hem : g.isEmpty = true
    · simp [hem, throw, throwThe, MonadExceptOf.throw] at h
    · by_cases hdup : gset.contains g = true
      · simp [hem, hdup, throw, throwThe, MonadExceptOf.throw] at h
      · by_cases hdef : (!labelsMap.contains g) = true
        · simp [hem, hdup, hdef, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [hem, hdup, hdef, Bool.false_eq_true, ↓reduceIte,
            pure, Except.pure] at h
          have ih' := ih (gset.insert g) gset' h s
          rw [ih', Std.HashSet.contains_insert, List.contains_cons]
          by_cases hgs : (g == s) = true
          · have hgs' := beq_iff_eq.mp hgs
            subst hgs'; simp
          · have hsg : (s == g) = false := by
              cases hs : (s == g) with
              | false => rfl
              | true => exact absurd (beq_iff_eq.mpr (beq_iff_eq.mp hs).symm) hgs
            simp [hgs, hsg]

private theorem forIn_buildGlobalSet_eq (globals : List String)
    (labelsMap : Std.HashMap String Nat) (gset : Std.HashSet String) :
    (do
      let mut gset := gset
      for g in globals do
        if g.isEmpty then
          throw "Lower: empty global symbol name"
        if gset.contains g then
          throw s!"Lower: duplicate global symbol '{g}'"
        if !labelsMap.contains g then
          throw s!"global symbol '{g}' not defined in directives"
        gset := gset.insert g
      pure gset) =
    (forIn globals gset fun g gset => do
      if g.isEmpty then throw "Lower: empty global symbol name"
      if gset.contains g then throw s!"Lower: duplicate global symbol '{g}'"
      if !labelsMap.contains g then throw s!"global symbol '{g}' not defined in directives"
      pure (ForInStep.yield (gset.insert g)) :
        Except String (Std.HashSet String)) := by
  induction globals generalizing gset with
  | nil => simp [pure, Except.pure, bind, Except.bind]
  | cons g gs ih =>
    dsimp only
    rw [List.forIn_cons]
    dsimp only [bind, Except.bind]
    by_cases hem : g.isEmpty = true
    · simp [hem, throw, throwThe, MonadExceptOf.throw]
    · by_cases hdup : gset.contains g = true
      · simp [hem, hdup, throw, throwThe, MonadExceptOf.throw]
      · by_cases hdef : (!labelsMap.contains g) = true
        · simp [hem, hdup, hdef, throw, throwThe, MonadExceptOf.throw]
        · simp only [hem, hdup, hdef, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
          exact ih (gset.insert g)

private theorem buildGlobalSet_contains (globals : List String)
    (labelsMap : Std.HashMap String Nat) (gset : Std.HashSet String)
    (h : buildGlobalSet globals labelsMap = .ok gset) :
    ∀ s, gset.contains s = globals.contains s := by
  unfold buildGlobalSet at h
  rw [forIn_buildGlobalSet_eq] at h
  intro s
  have hres := buildGlobalSet_forIn globals labelsMap {} gset h s
  simpa using hres

private theorem find?_rev_eq_of_nodup {α : Type _} (k : String) :
    ∀ (xs : List (String × α)),
      (xs.map Prod.fst).Nodup →
      xs.find? (fun p => p.1 == k) = xs.reverse.find? (fun p => p.1 == k)
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons, List.reverse_cons, List.find?_append]
    by_cases hxk : (x.1 == k) = true
    · have hnot : k ∉ xs.map Prod.fst := fun hm =>
        hnd.1 ((beq_iff_eq.mp hxk).symm ▸ hm)
      have hnone : xs.reverse.find? (fun p => p.1 == k) = none := by
        apply List.find?_eq_none.mpr
        intro p hp hpk
        apply hnot
        exact List.mem_map.mpr ⟨p, List.mem_reverse.mp hp, beq_iff_eq.mp hpk⟩
      simp [hxk, hnone]
    · simp only [hxk]
      rw [find?_rev_eq_of_nodup k xs hnd.2]
      cases xs.reverse.find? (fun p => p.1 == k) <;> simp [hxk]

/-! ## 4. Pass 2 (`lowerDirsAux`) & Whole-`lowerDirectives` Specification -/

private def DirInsnMatch
    (isGlobalOrExt : String → Bool)
    (resolveLabelAt : Nat → String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart : Nat)
    (ins : _root_.Instr)
    (li : LoweredInsn) : Prop :=
  if li.isAlignNop then
    ins = ⟨.W64, .NOP⟩ ∧ li.resolved = .nop ∧ li.reloc? = none ∧ li.poolSlot? = none
  else
    lowerOneInsn isGlobalOrExt (resolveLabelAt li.offset) lookupPool poolVals poolStart
      li.offset ins = .ok li

private theorem mkAlignNops_len (curPc count : Nat) :
    (mkAlignNops curPc count).length = count := by
  induction count generalizing curPc with
  | zero => rfl
  | succ k ih => simp [mkAlignNops, ih]

private theorem mkAlignNops_getElem (curPc count j : Nat) (hj : j < count) :
    (mkAlignNops curPc count)[j]'(by rw [mkAlignNops_len]; exact hj) =
      { offset := curPc + 4 * j, resolved := .nop, isAlignNop := true } := by
  induction count generalizing curPc j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [mkAlignNops]
    | succ j' =>
      simp only [mkAlignNops, List.getElem_cons_succ]
      rw [ih (curPc + 4) j' (by omega)]
      congr 1; omega

private theorem lowerOneInsn_poolBranch_props
    (resolveLabel : String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart curPc : Nat)
    (ins : _root_.Instr) (li : LoweredInsn)
    (h : (match isPoolLoad ins with
      | some expr => do
        let v ← evalConstInt expr
        let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
        match lookupPool u with
        | none => Except.error "internal error: missing literal pool entry"
        | some slot =>
          if hslot : slot < poolVals.size then
            if poolVals[slot] == u then
              let targetPc := poolStart + slot * 8
              let delta : Int := (targetPc : Int) - (curPc : Int)
              let resPool : _root_.ConstExpr → Except String Int := fun _ => .ok delta
              let ri ← resolveInstr resolveLabel resPool ins
              Except.ok ({ offset := curPc, resolved := ri, poolSlot? := some slot } : LoweredInsn)
            else
              .error "internal error: literal pool value mismatch"
          else
            .error "internal error: literal pool slot out of bounds"
      | none => do
        let ri ← resolveInstr resolveLabel (fun _ => .error "unexpected pool expr") ins
        Except.ok ({ offset := curPc, resolved := ri } : LoweredInsn)) = .ok li) :
    li.offset = curPc ∧ li.isAlignNop = false := by
  cases hpl : isPoolLoad ins with
  | none =>
    simp only [hpl, bind, Except.bind] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | some expr =>
    simp only [hpl, bind, Except.bind] at h
    cases hev : evalConstInt expr with
    | error _ => simp [hev] at h
    | ok v =>
      simp only [hev] at h
      cases hlu : lookupPool (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
      | none => simp [hlu] at h
      | some slot =>
        simp only [hlu] at h
        split at h
        · split at h
          · split at h
            · cases h
            · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
          · cases h
        · cases h

private theorem lowerOneInsn_props
    (isGlobalOrExt : String → Bool)
    (resolveLabel : String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart curPc : Nat)
    (ins : _root_.Instr) (li : LoweredInsn)
    (h : lowerOneInsn isGlobalOrExt resolveLabel lookupPool poolVals poolStart curPc ins =
      .ok li) :
    li.offset = curPc ∧ li.isAlignNop = false := by
  unfold lowerOneInsn at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
      · dsimp only [bind, Except.bind] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
      · dsimp only [bind, Except.bind] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · exact lowerOneInsn_poolBranch_props resolveLabel lookupPool poolVals poolStart curPc ins li h

private theorem lowerDirsAux_spec
    (isLH : String → Bool)
    (isGlobalOrExt : String → Bool)
    (resolveLabelAt : Nat → String → Except String Int)
    (lookupPool : UInt64 → Option Nat)
    (poolVals : Array UInt64)
    (poolStart codeEnd : Nat)
    (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4) :
    ∀ (dirs : List _root_.Directive) (curPc : Nat) (acc out : List LoweredInsn),
      curPc % 4 = 0 →
      lowerDirsAux isLH isGlobalOrExt resolveLabelAt lookupPool poolVals
        poolStart codeEnd curPc acc dirs = .ok out →
      ∃ emitted : List LoweredInsn,
        out = acc.reverse ++ emitted ∧
        (∀ i (hi : i < emitted.length), emitted[i].offset = curPc + 4 * i) ∧
        (∀ k ins, (alignDirsAux isLH curPc dirs)[k]? = some (.instr ins) →
          ∃ i, ∃ (_hi : i < emitted.length),
            (layout.apply (alignDirsAux isLH curPc dirs)).sizeBefore k = 4 * i ∧
            DirInsnMatch isGlobalOrExt resolveLabelAt lookupPool poolVals poolStart
              ins emitted[i]) ∧
        (∀ i (_hi : i < emitted.length),
          ∃ k ins, (alignDirsAux isLH curPc dirs)[k]? = some (.instr ins) ∧
            (layout.apply (alignDirsAux isLH curPc dirs)).sizeBefore k = 4 * i ∧
            DirInsnMatch isGlobalOrExt resolveLabelAt lookupPool poolVals poolStart
              ins emitted[i]) ∧
        (emitted.all (!·.isAlignNop) = true → alignDirsAux isLH curPc dirs = dirs)
  | [], curPc, acc, out, _, h => by
    dsimp only [lowerDirsAux] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨[], by simp, fun i hi => by simp at hi, fun k ins hk => by simp [alignDirsAux] at hk,
        fun i hi => by simp at hi, fun _ => rfl⟩
    · cases h
  | d :: rest, curPc, acc, out, hmod4, h => by
    dsimp only [lowerDirsAux] at h
    cases d with
    | instr ins =>
      dsimp only [bind, Except.bind] at h
      cases hlo : lowerOneInsn isGlobalOrExt (resolveLabelAt curPc) lookupPool poolVals
          poolStart curPc ins with
      | error e => rw [hlo] at h; cases h
      | ok li =>
        rw [hlo] at h; dsimp only at h
        obtain ⟨hliOff, hliNop⟩ :=
          lowerOneInsn_props isGlobalOrExt (resolveLabelAt curPc) lookupPool poolVals
            poolStart curPc ins li hlo
        obtain ⟨emRest, hout, hoff, hk2i, hi2k, hna⟩ :=
          lowerDirsAux_spec isLH isGlobalOrExt resolveLabelAt lookupPool poolVals
            poolStart codeEnd layout h4 rest (curPc + 4) (li :: acc) out (by omega) h
        refine ⟨li :: emRest, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hout]; simp
        · intro i hi
          cases i with
          | zero => simp [hliOff]
          | succ i' =>
            simp only [List.getElem_cons_succ]
            rw [hoff i' (by simp at hi; omega)]; omega
        · intro k ins' hk
          dsimp only [alignDirsAux] at hk ⊢
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq,
              Kraken.Directive.instr.injEq] at hk
            subst hk
            refine ⟨0, by simp, layoutApply_sizeBefore_zero layout _, ?_⟩
            dsimp only [DirInsnMatch]
            simp only [List.getElem_cons_zero, hliNop, Bool.false_eq_true, ↓reduceIte, hliOff]
            exact hlo
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            obtain ⟨i', hi', hsb', hm'⟩ := hk2i k' ins' hk
            refine ⟨i' + 1, by simp; omega, ?_, hm'⟩
            rw [layoutApply_sizeBefore_cons_uniform layout h4, h4 ins 0, hsb']; omega
        · intro i hi
          cases i with
          | zero =>
            refine ⟨0, ins, rfl, layoutApply_sizeBefore_zero layout _, ?_⟩
            dsimp only [DirInsnMatch]
            simp only [List.getElem_cons_zero, hliNop, Bool.false_eq_true, ↓reduceIte, hliOff]
            exact hlo
          | succ i' =>
            obtain ⟨k', ins', hk', hsb', hm'⟩ := hi2k i' (by simp at hi; omega)
            refine ⟨k' + 1, ins', hk', ?_, hm'⟩
            dsimp only [alignDirsAux]
            rw [layoutApply_sizeBefore_cons_uniform layout h4, h4 ins 0, hsb']; omega
        · intro hall
          simp only [List.all_cons, Bool.and_eq_true] at hall
          dsimp only [alignDirsAux]
          rw [hna hall.2]
    | label l =>
      dsimp only at h
      by_cases hcond : (isLH l && (curPc % 16 != 0)) = true
      · have hcond' := Bool.and_eq_true _ _ ▸ hcond
        let rem := curPc % 16
        let nNops := (16 - rem) / 4
        let nops := mkAlignNops curPc nNops
        have hremPos : rem > 0 := by
          have : (curPc % 16 != 0) = true := hcond'.2
          simp only [bne_iff_ne, ne_eq] at this
          omega
        have hnNopsPos : 0 < nNops := by dsimp only [nNops, rem]; omega
        have hnNops4 : 4 * nNops = 16 - rem := by dsimp only [nNops, rem]; omega
        have hpcMod : (curPc + 4 * nNops) % 4 = 0 := by omega
        simp only [hcond, ↓reduceIte] at h
        obtain ⟨emRest, hout, hoff, hk2i, hi2k, hna⟩ :=
          lowerDirsAux_spec isLH isGlobalOrExt resolveLabelAt lookupPool poolVals
            poolStart codeEnd layout h4 rest (curPc + 4 * nNops) (nops.reverse ++ acc) out hpcMod h
        have hpEq : alignDirsAux isLH curPc (.label l :: rest) =
            List.replicate nNops alignNopDir ++
              .label l :: alignDirsAux isLH (curPc + 4 * nNops) rest := by
          dsimp only [alignDirsAux, nNops, rem]
          simp only [hcond'.1, hcond'.2, Bool.true_and, ↓reduceIte, alignNopDir]
        have hrepLen : (List.replicate nNops alignNopDir).length = nNops := List.length_replicate
        have hnopsLen : nops.length = nNops := mkAlignNops_len curPc nNops
        refine ⟨nops ++ emRest, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hout, List.reverse_append, List.reverse_reverse, List.append_assoc]
        · intro i hi
          rcases Nat.lt_or_ge i nNops with hin | hin
          · have hidx : (nops ++ emRest)[i] = nops[i]'(by rw [hnopsLen]; exact hin) :=
              List.getElem_append_left (by rw [hnopsLen]; exact hin)
            rw [hidx, mkAlignNops_getElem curPc nNops i hin]
          · have hidx : (nops ++ emRest)[i] =
                emRest[i - nops.length]'(by simp [hnopsLen] at hi ⊢; omega) :=
              List.getElem_append_right (by rw [hnopsLen]; exact hin)
            rw [hidx]; simp only [hnopsLen]
            rw [hoff (i - nNops) (by simp [hnopsLen] at hi; omega)]
            omega
        · intro k ins hk
          rw [hpEq] at hk ⊢
          rcases Nat.lt_or_ge k nNops with hkn | hkn
          · rw [List.getElem?_append_left (by rw [hrepLen]; exact hkn),
              List.getElem?_replicate] at hk
            simp only [hkn, ↓reduceIte, Option.some.injEq, Kraken.Directive.instr.injEq] at hk
            subst hk
            refine ⟨k, by simp [hnopsLen]; omega, ?_, ?_⟩
            · rw [layoutApply_sizeBefore_append_left layout _ _ (by rw [hrepLen]; omega)]
              exact layoutApply_sizeBefore_replicate_nop layout h4 nNops k (by omega)
            · have hidx : (nops ++ emRest)[k]'(by simp [hnopsLen]; omega) =
                  nops[k]'(by rw [hnopsLen]; exact hkn) :=
                List.getElem_append_left (by rw [hnopsLen]; exact hkn)
              rw [hidx, mkAlignNops_getElem curPc nNops k hkn]
              dsimp only [DirInsnMatch]; simp
          · rw [List.getElem?_append_right (by rw [hrepLen]; exact hkn), hrepLen] at hk
            have happ := layoutApply_sizeBefore_append_uniform layout h4
              (List.replicate nNops alignNopDir)
              (.label l :: alignDirsAux isLH (curPc + 4 * nNops) rest) (k - nNops)
            simp only [hrepLen,
              layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
              show nNops + (k - nNops) = k by omega] at happ
            rw [happ]
            cases hksub : k - nNops with
            | zero => rw [hksub] at hk; simp at hk
            | succ k' =>
              rw [hksub] at hk; simp only [List.getElem?_cons_succ] at hk
              obtain ⟨i', hi', hsb', hm'⟩ := hk2i k' ins hk
              refine ⟨nNops + i', by simp [hnopsLen]; omega, ?_, ?_⟩
              · rw [layoutApply_sizeBefore_cons_uniform layout h4,
                  show layout.size (.label l) 0 = 0 from rfl, hsb']; omega
              · have hidx : (nops ++ emRest)[nNops + i']'(by simp [hnopsLen]; omega) =
                    emRest[i']'hi' := by
                  rw [List.getElem_append_right (by rw [hnopsLen]; omega)]
                  simp [hnopsLen]
                rw [hidx]; exact hm'
        · intro i hi
          rw [hpEq]
          rcases Nat.lt_or_ge i nNops with hin | hin
          · refine ⟨i, ⟨.W64, .NOP⟩, ?_, ?_, ?_⟩
            · rw [List.getElem?_append_left (by rw [hrepLen]; exact hin),
                List.getElem?_replicate]
              simp [hin, alignNopDir]
            · rw [layoutApply_sizeBefore_append_left layout _ _ (by rw [hrepLen]; omega)]
              exact layoutApply_sizeBefore_replicate_nop layout h4 nNops i (by omega)
            · have hidx : (nops ++ emRest)[i] = nops[i]'(by rw [hnopsLen]; exact hin) :=
                List.getElem_append_left (by rw [hnopsLen]; exact hin)
              rw [hidx, mkAlignNops_getElem curPc nNops i hin]
              dsimp only [DirInsnMatch]; simp
          · obtain ⟨k', ins, hk', hsb', hm'⟩ :=
              hi2k (i - nNops) (by simp [hnopsLen] at hi; omega)
            refine ⟨nNops + (k' + 1), ins, ?_, ?_, ?_⟩
            · rw [List.getElem?_append_right (by rw [hrepLen]; omega), hrepLen,
                Nat.add_sub_cancel_left]
              exact hk'
            · have happ := layoutApply_sizeBefore_append_uniform layout h4
                (List.replicate nNops alignNopDir)
                (.label l :: alignDirsAux isLH (curPc + 4 * nNops) rest) (k' + 1)
              simp only [hrepLen,
                layoutApply_sizeBefore_replicate_nop layout h4 nNops nNops (Nat.le_refl _),
                layoutApply_sizeBefore_cons_uniform layout h4,
                show layout.size (.label l) 0 = 0 from rfl] at happ
              rw [happ, hsb']; omega
            · have hidx : (nops ++ emRest)[i] =
                  emRest[i - nops.length]'(by simp [hnopsLen] at hi ⊢; omega) :=
                List.getElem_append_right (by rw [hnopsLen]; exact hin)
              rw [hidx]; simp only [hnopsLen]; exact hm'
        · intro hall
          simp only [List.all_append, Bool.and_eq_true] at hall
          have hn0 : (nops[0]'(by rw [hnopsLen]; exact hnNopsPos)) ∈ nops := List.getElem_mem _
          have hfalse := List.all_eq_true.mp hall.1 _ hn0
          rw [mkAlignNops_getElem curPc nNops 0 hnNopsPos] at hfalse
          simp at hfalse
      · have hcondF : (isLH l && (curPc % 16 != 0)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨emRest, hout, hoff, hk2i, hi2k, hna⟩ :=
          lowerDirsAux_spec isLH isGlobalOrExt resolveLabelAt lookupPool poolVals
            poolStart codeEnd layout h4 rest curPc acc out hmod4 h
        have hpEq : alignDirsAux isLH curPc (.label l :: rest) =
            .label l :: alignDirsAux isLH curPc rest := by
          dsimp only [alignDirsAux]
          simp [hcondF]
        refine ⟨emRest, hout, hoff, ?_, ?_, ?_⟩
        · intro k ins hk
          rw [hpEq] at hk ⊢
          cases k with
          | zero => simp at hk
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            obtain ⟨i, hi, hsb, hm⟩ := hk2i k' ins hk
            refine ⟨i, hi, ?_, hm⟩
            rw [layoutApply_sizeBefore_cons_uniform layout h4,
              show layout.size (.label l) 0 = 0 from rfl, hsb]; omega
        · intro i hi
          rw [hpEq]
          obtain ⟨k', ins, hk', hsb', hm'⟩ := hi2k i hi
          refine ⟨k' + 1, ins, hk', ?_, hm'⟩
          rw [layoutApply_sizeBefore_cons_uniform layout h4,
            show layout.size (.label l) 0 = 0 from rfl, hsb']; omega
        · intro hall
          rw [hpEq, hna hall]
    | byteArray _ => simp at h
    | word _ _ => simp at h

private theorem dirInsnMatch_to_insnRefinesLm
    (lm : LoweredModule) (st : Pass1State) (globalSet : Std.HashSet String)
    (poolStart : Nat) (ins : _root_.Instr) (li : LoweredInsn)
    (hglob : ∀ sym, globalSet.contains sym = lm.globals.contains sym)
    (hcont : ∀ sym, st.labelsMap.contains sym = lm.labels.any (fun lb => lb.name == sym))
    (hget : ∀ sym, st.labelsMap.get? sym =
      (lm.labels.find? (fun lb => lb.name == sym)).map (·.offset))
    (_hpool : Pass1PoolInv st)
    (hpe : lm.poolEntries = st.poolVals.toList)
    (hps : lm.poolStart = poolStart)
    (hm : DirInsnMatch
      (fun sym => globalSet.contains sym || !st.labelsMap.contains sym)
      (fun insPc sym => match st.labelsMap.get? sym with
        | some targetPc => .ok ((targetPc : Int) - (insPc : Int))
        | none => .error s!"undefined local branch target '{sym}'")
      (st.poolMap.get? ·) st.poolVals poolStart ins li) :
    InsnRefinesLm lm ins li := by
  dsimp only [DirInsnMatch] at hm
  unfold InsnRefinesLm
  rcases li with ⟨off, res, isNop, rel?, ps?⟩
  cases isNop
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    have hresLbl : (fun sym => match st.labelsMap.get? sym with
        | some targetPc => Except.ok ((targetPc : Int) - (off : Int))
        | none => Except.error s!"undefined local branch target '{sym}'") =
        (fun sym => match lm.labels.find? (fun lb => lb.name == sym) with
        | some lb => Except.ok ((lb.offset : Int) - (off : Int))
        | none => Except.error s!"undefined local branch target '{sym}'") := by
      funext sym
      rw [hget sym]
      cases lm.labels.find? (fun lb => lb.name == sym) <;> rfl
    unfold lowerOneInsn at hm
    dsimp only at hm
    split at hm
    · next sym =>
      split at hm
      · cases hm
      · split at hm
        · next hge =>
          simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
          rcases hm with ⟨_, rfl, _, rfl, rfl⟩
          refine ⟨fun _ => .error "unexpected pool expr", (fun _ h => by cases h),
            fun _ => ⟨rfl, fun _ => rfl⟩, Or.inl ?_⟩
          refine ⟨_, rfl, rfl, rfl, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
          simpa [hglob sym, hcont sym] using hge
        · dsimp only [bind, Except.bind] at hm
          split at hm
          · cases hm
          · next ri hri =>
            simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
            rcases hm with ⟨_, rfl, _, rfl, rfl⟩
            refine ⟨fun _ => .error "unexpected pool expr", (fun _ h => by cases h),
              fun _ => ⟨rfl, fun _ => rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [← hresLbl]; exact hri
    · next sym =>
      split at hm
      · cases hm
      · split at hm
        · next hge =>
          simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
          rcases hm with ⟨_, rfl, _, rfl, rfl⟩
          refine ⟨fun _ => .error "unexpected pool expr", (fun _ h => by cases h),
            fun _ => ⟨rfl, fun _ => rfl⟩, Or.inl ?_⟩
          refine ⟨_, rfl, rfl, rfl, ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
          simpa [hglob sym, hcont sym] using hge
        · dsimp only [bind, Except.bind] at hm
          split at hm
          · cases hm
          · next ri hri =>
            simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
            rcases hm with ⟨_, rfl, _, rfl, rfl⟩
            refine ⟨fun _ => .error "unexpected pool expr", (fun _ h => by cases h),
              fun _ => ⟨rfl, fun _ => rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [← hresLbl]; exact hri
    · cases hpl : isPoolLoad ins with
      | none =>
        simp only [hpl, bind, Except.bind] at hm
        split at hm
        · cases hm
        · next ri hri =>
          simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
          rcases hm with ⟨_, rfl, _, rfl, rfl⟩
          refine ⟨fun _ => .error "unexpected pool expr", (fun _ h => by cases h),
            fun _ => ⟨rfl, fun _ => rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [← hresLbl]; exact hri
      | some expr =>
        simp only [hpl, bind, Except.bind] at hm
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at hm
        | ok v =>
          simp only [hev] at hm
          split at hm
          · cases hm
          · next slot _ =>
            split at hm
            · next hsl =>
              split at hm
              · next hveq =>
                split at hm
                · cases hm
                · next ri hri =>
                  simp only [Except.ok.injEq, LoweredInsn.mk.injEq] at hm
                  rcases hm with ⟨_, rfl, _, rfl, rfl⟩
                  have hsl' : slot < lm.poolEntries.length := by rw [hpe]; simpa using hsl
                  have hval : lm.poolEntries[slot] = UInt64.ofBitVec (BitVec.ofInt 64 v) := by
                    have heq := beq_iff_eq.mp hveq
                    simp only [hpe, Array.getElem_toList] at heq ⊢
                    exact heq
                  refine ⟨fun _ => .ok ((lm.poolStart + slot * 8 : Int) - (off : Int)),
                    fun s hs => ?_, (fun h => by cases h), Or.inr ⟨rfl, ?_⟩⟩
                  · simp only [Option.some.injEq] at hs; subst hs
                    exact ⟨expr, v, rfl, hev, hsl', hval, fun _ => rfl⟩
                  · rw [← hresLbl, hps]; exact hri
              · cases hm
            · cases hm
  · simp at hm ⊢; exact hm

private theorem find?_map_labelOffset (sym : String) (gset : Std.HashSet String) :
    ∀ xs : List (String × Nat),
      ((xs.map fun p =>
        ({ name := p.1, offset := p.2, isGlobal := gset.contains p.1,
           isLocalBlock := !gset.contains p.1 &&
             PrintAlignCommon.isLocalLabel p.1 } : LoweredLabel)).find?
        (fun lb => lb.name == sym)).map (·.offset) =
      (xs.find? (fun p => p.1 == sym)).map Prod.snd
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.find?_cons]
    cases (p.1 == sym)
    · exact find?_map_labelOffset sym gset ps
    · rfl

/-- Combined Pass 1 & Pass 2 bridge specification for `lowerDirectives`. -/
public theorem lowerDirectives_passes_spec
    (globals : List String) (dirs : List _root_.Directive) (loopAlign : Bool)
    (lm : LoweredModule) (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm) :
    let prog := alignDirs loopAlign dirs
    _root_.Program.definedLabels prog = lm.labels.map (·.name) ∧
    (lm.labels.map (·.name)).Nodup ∧
    (layout.apply prog).sizeBefore prog.length = lm.codeEnd ∧
    (∀ (k : Nat) (l : Kraken.Label), prog[k]? = some (.label l) →
      ∃ lb ∈ lm.labels, lb.name = l ∧ (layout.apply prog).sizeBefore k = lb.offset) ∧
    (∀ lb ∈ lm.labels, ∃ k : Nat,
      prog[k]? = some (.label lb.name) ∧ (layout.apply prog).sizeBefore k = lb.offset) ∧
    (∀ (i : Nat) (hi : i < lm.insns.length), lm.insns[i].offset = 4 * i) ∧
    (∀ (k : Nat) (ins : _root_.Instr), prog[k]? = some (.instr ins) →
      ∃ i : Nat, ∃ (_hi : i < lm.insns.length),
        (layout.apply prog).sizeBefore k = 4 * i ∧ InsnRefinesLm lm ins lm.insns[i]) ∧
    (∀ (i : Nat) (_hi : i < lm.insns.length),
      ∃ (k : Nat) (ins : _root_.Instr),
        prog[k]? = some (.instr ins) ∧
        (layout.apply prog).sizeBefore k = 4 * i ∧
        InsnRefinesLm lm ins lm.insns[i]) ∧
    (lm.insns.all (!·.isAlignNop) = true → prog = dirs) := by
  unfold lowerDirectives at hlow
  dsimp only [bind, Except.bind] at hlow
  let loopHdrs : Std.HashSet String :=
    if loopAlign then (detectLoopHeaders dirs).foldl (fun s l => s.insert l) {} else {}
  cases hp1 : runPass1 loopAlign loopHdrs dirs with
  | error _ => rw [hp1] at hlow; cases hlow
  | ok st =>
    rw [hp1] at hlow; dsimp only at hlow
    have hp1List : runPass1List loopAlign loopHdrs {} dirs = .ok st := by
      rw [← runPass1_eq_runPass1List]; exact hp1
    obtain ⟨hinv, newLbls, hrev, hdef, hnd, _, hsz, hk2l, hl2k⟩ :=
      runPass1List_spec loopAlign loopHdrs layout h4 dirs {} st pass1Inv_init hp1List
    have hpool := runPass1List_poolInv loopAlign loopHdrs dirs {} st pass1PoolInv_init hp1List
    simp only [List.append_nil] at hrev
    cases hgs : buildGlobalSet globals st.labelsMap with
    | error _ => rw [hgs] at hlow; cases hlow
    | ok gset =>
      rw [hgs] at hlow; dsimp only at hlow
      have hglob := buildGlobalSet_contains globals st.labelsMap gset hgs
      let poolStart := if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) then st.pc + 4 else st.pc
      split at hlow
      · cases hlow
      · next out hl2 =>
        split at hlow
        · cases hlow
        · simp only [pure, Except.pure, Except.ok.injEq] at hlow
          subst hlow
          obtain ⟨em, hout, hoff, hk2i, hi2k, hna⟩ :=
            lowerDirsAux_spec _ _ _ (st.poolMap.get? ·)
              st.poolVals poolStart st.pc layout h4 dirs 0 [] out (by decide) hl2
          simp only [List.reverse_nil, List.nil_append] at hout
          subst hout
          have hrevRev : st.labelsRev.reverse = newLbls := by rw [hrev, List.reverse_reverse]
          have hmapNames :
              ((st.labelsRev.reverse.map fun p => (
                { name := p.1, offset := p.2, isGlobal := gset.contains p.1,
                  isLocalBlock := !gset.contains p.1 &&
                    PrintAlignCommon.isLocalLabel p.1 } : LoweredLabel)).map (·.name)) =
                newLbls.map Prod.fst := by
            rw [hrevRev]; simp [List.map_map]
          have hcont : ∀ sym, st.labelsMap.contains sym =
              (st.labelsRev.reverse.map fun p =>
                ({ name := p.1, offset := p.2, isGlobal := gset.contains p.1,
                   isLocalBlock := !gset.contains p.1 &&
                     PrintAlignCommon.isLocalLabel p.1 } : LoweredLabel)).any
                  (fun lb => lb.name == sym) := by
            intro sym
            rw [hinv.contains_eq, hrevRev, hrev, List.any_reverse, List.any_map]
            rfl
          have hget : ∀ sym, st.labelsMap.get? sym =
              ((st.labelsRev.reverse.map fun p =>
                ({ name := p.1, offset := p.2, isGlobal := gset.contains p.1,
                   isLocalBlock := !gset.contains p.1 &&
                     PrintAlignCommon.isLocalLabel p.1 } : LoweredLabel)).find?
                  (fun lb => lb.name == sym)).map (·.offset) := by
            intro sym
            rw [hinv.get_eq, hrevRev, hrev, ← find?_rev_eq_of_nodup sym newLbls hnd,
              find?_map_labelOffset]
          refine ⟨?_, ?_, ?_, ?_, ?_, by simpa using hoff, ?_, ?_, ?_⟩
          · dsimp only [alignDirs]; rw [hmapNames]; exact hdef
          · rw [hmapNames]; exact hnd
          · simpa [alignDirs] using hsz
          · intro k l hk
            have hmem := hk2l k l (by simpa [alignDirs] using hk)
            rw [Nat.zero_add] at hmem
            have hmemRev : (l, (layout.apply (alignDirs loopAlign dirs)).sizeBefore k) ∈
                st.labelsRev.reverse := by rw [hrevRev]; exact hmem
            refine ⟨_, List.mem_map.mpr ⟨_, hmemRev, rfl⟩, rfl, rfl⟩
          · intro lb hlb
            obtain ⟨⟨nm, off⟩, hmem, hlbEq⟩ := List.mem_map.mp hlb
            rw [hrevRev] at hmem
            obtain ⟨k, hk, hoff'⟩ := hl2k (nm, off) hmem
            rw [← hlbEq]
            refine ⟨k, by simpa [alignDirs] using hk, by simpa [alignDirs] using hoff'⟩
          · intro k ins hk
            obtain ⟨i, hi, hsb, hm⟩ := hk2i k ins (by simpa [alignDirs] using hk)
            refine ⟨i, hi, hsb, ?_⟩
            exact dirInsnMatch_to_insnRefinesLm _ st gset poolStart ins _ hglob hcont hget
              hpool rfl rfl hm
          · intro i hi
            obtain ⟨k, ins, hk, hsb, hm⟩ := hi2k i hi
            refine ⟨k, ins, hk, hsb, ?_⟩
            exact dirInsnMatch_to_insnRefinesLm _ st gset poolStart ins _ hglob hcont hget
              hpool rfl rfl hm
          · intro hall
            simpa [alignDirs] using hna hall

end LeanQbe.T.Arm64.Asm
