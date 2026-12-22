module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Kraken.X64.Stack

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser
open Kraken.X64.Stack

namespace Examples.X64.Composition

def inc : Program := ⸨prog|
  addq $1, %rax⸩

def retProg : Program := ⸨prog|
  ret⸩

def addTwo : Program := ⸨prog|
add_two_alias:
add_two:
  addq $1, %rax
  addq $1, %rax
  ret⸩

def prog : Program := ⸨prog|
other:
  ret
add_two_alias:
add_two:
  addq $1, %rax
  addq $1, %rax
  ret
after:
  ret⸩

theorem inc_spec [WellFormedLayout inc] :
    FragmentSpec inc (fun _ => True)
      (fun t s => s.regs.rax = t.regs.rax + 1 ∧ s.regs.rsp = t.regs.rsp ∧ s.dmem = t.dmem) := by
  intro t _
  kprologue inc with t
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨rfl, by grind⟩

theorem addTwo_frag [WellFormedLayout (inc ++ inc)] :
    FragmentSpec (inc ++ inc) (fun _ => True)
      (fun t s => s.regs.rax = t.regs.rax + 2 ∧ s.regs.rsp = t.regs.rsp ∧ s.dmem = t.dmem) :=
  FragmentSpec.append inc_spec inc_spec

theorem ret_spec [WellFormedLayout retProg] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec retProg none ra
      (fun t => t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
      (fun t s => s.regs.rax = t.regs.rax) := by
  intro t hmem
  kprologue retProg with t
  sym => kstep; tactic =>
  exact Eventually.done _
    ⟨by rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec], rfl⟩

theorem addTwo_spec [WellFormedLayout addTwo] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec addTwo (some "add_two") ra
      (fun t => t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
      (fun t s => s.regs.rax = t.regs.rax + 2) :=
  Kraken.CallSpec.with_entry
    (CallSpec.of_slice (CallSpec.cons_label (CallSpec.cons_label
      (CallSpec.append addTwo_frag (ret_spec R ra)))))

theorem prog_addTwo_spec [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog (some "add_two") ra
      (fun t => t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
      (fun t s => s.regs.rax = t.regs.rax + 2) :=
  CallSpec.of_slice (addTwo_spec R ra)

example [WellFormedLayout (.label "foo" :: retProg ++ inc)] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (.label "foo" :: retProg ++ inc) none ra
      (fun t => t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
      (fun t s => s.regs.rax = t.regs.rax) :=
  CallSpec.of_slice (CallSpec.cons_label (ret_spec R ra))

example (e : Label) [WellFormedLayout prog]
    (he : e ∈ Kraken.Program.labels addTwo)
    (hp : e ∈ Kraken.Program.labels prog)
    (h : ∀ [WellFormedLayout addTwo],
      CallSpec addTwo (some e) 0 (fun _ => True) (fun _ _ => True)) :
    CallSpec prog (some e) 0 (fun _ => True) (fun _ _ => True) :=
  CallSpec.of_slice h 2

example (entry : Option Label) (p : Program) [WellFormedLayout p] (hp : p.LabelClosed)
    (hsub : match (generalizing := false) entry with
      | none => True | some e => e ∈ Kraken.Program.labels p)
    (h : ∀ [WellFormedLayout p], CallSpec p entry 0 (fun _ => True) (fun _ _ => True) hsub) :
    CallSpec p entry 0 (fun _ => True) (fun _ _ => True) hsub :=
  CallSpec.of_slice h (hdrop := by cases entry <;> simp)

example (lbl : Label) (body : Program) :
    let p : Program := .label lbl :: body
    ∀ [WellFormedLayout p], CallSpec p none 0 (fun _ => True) (fun _ _ => True) →
      CallSpec p (some lbl) 0 (fun _ => True) (fun _ _ => True) := by
  intro p _ h
  exact Kraken.CallSpec.with_entry h

def addOneReg (r : Reg .W64) : Program := ⸨prog|
add_one:
  addq $1, %❰r❱⸩

example (r : Reg .W64) [WellFormedLayout (retProg ++ addOneReg r)]
    (h : ∀ [WellFormedLayout (addOneReg r)],
      CallSpec (addOneReg r) (some "add_one") 0 (fun _ => True) (fun _ _ => True)) :
    CallSpec (retProg ++ addOneReg r) (some "add_one") 0 (fun _ => True) (fun _ _ => True) :=
  CallSpec.of_slice h

end Examples.X64.Composition
