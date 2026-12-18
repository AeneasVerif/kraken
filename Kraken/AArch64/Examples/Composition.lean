module

import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

namespace Examples.AArch64.Composition

def inc : Program := ⸨prog|
  add x0, x0, #1⸩

def retProg : Program := ⸨prog|
  ret⸩

def addTwo : Program := ⸨prog|
add_two_alias:
add_two:
  add x0, x0, #1
  add x0, x0, #1
  ret⸩

def prog : Program := ⸨prog|
other:
  ret
add_two_alias:
add_two:
  add x0, x0, #1
  add x0, x0, #1
  ret
after:
  ret⸩

theorem inc_spec [WellFormedLayout inc] :
    FragmentSpec inc (fun _ => True)
      (fun t s => s.regs.X0 = t.regs.X0 + 1 ∧ s.regs.X30 = t.regs.X30) := by
  intro t _
  kprologue inc with t
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨rfl, by grind⟩

theorem addTwo_frag [WellFormedLayout (inc ++ inc)] :
    FragmentSpec (inc ++ inc) (fun _ => True)
      (fun t s => s.regs.X0 = t.regs.X0 + 2 ∧ s.regs.X30 = t.regs.X30) :=
  FragmentSpec.append_closed inc_spec inc_spec

theorem ret_spec [WellFormedLayout retProg] (ra : Int64) :
    CallSpec retProg ra
      (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => s.regs.X0 = t.regs.X0) := by
  intro t hlr
  kprologue retProg with t
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨by simp_all +zetaDelta [BitVec.extractLsb'_eq_self], rfl⟩

theorem addTwo_spec [WellFormedLayout addTwo] (ra : Int64) :
    CallSpec addTwo ra
      (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => s.regs.X0 = t.regs.X0 + 2)
      (entry := some "add_two") :=
  Kraken.CallSpec.with_entry
    (CallSpec.of_slice_closed (CallSpec.cons_label_closed (CallSpec.cons_label_closed
      (CallSpec.append_closed addTwo_frag (ret_spec ra)))))

theorem prog_addTwo_spec [WellFormedLayout prog] (ra : Int64) :
    CallSpec prog ra
      (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => s.regs.X0 = t.regs.X0 + 2)
      (entry := some "add_two") :=
  CallSpec.of_slice_closed (addTwo_spec ra)

example [WellFormedLayout (.label "foo" :: retProg ++ inc)] (ra : Int64) :
    CallSpec (.label "foo" :: retProg ++ inc) ra
      (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => s.regs.X0 = t.regs.X0) :=
  CallSpec.of_slice_closed (CallSpec.cons_label_closed (ret_spec ra))

example (e : Label) [WellFormedLayout prog]
    (he : e ∈ Kraken.Program.labels addTwo)
    (hp : e ∈ Kraken.Program.labels prog)
    (h : ∀ [WellFormedLayout addTwo],
      CallSpec addTwo 0 (fun _ => True) (fun _ _ => True) (some e)) :
    CallSpec prog 0 (fun _ => True) (fun _ _ => True) (some e) :=
  CallSpec.of_slice_closed h 2

example (entry : Option Label) (p : Program) [WellFormedLayout p] (hp : p.LabelClosed)
    (hsub : match (generalizing := false) entry with
      | none => True | some e => e ∈ Kraken.Program.labels p)
    (h : ∀ [WellFormedLayout p], CallSpec p 0 (fun _ => True) (fun _ _ => True) entry hsub) :
    CallSpec p 0 (fun _ => True) (fun _ _ => True) entry hsub :=
  CallSpec.of_slice_closed h (hdrop := by cases entry <;> simp)

example (lbl : Label) (body : Program) :
    let p : Program := .label lbl :: body
    ∀ [WellFormedLayout p], CallSpec p 0 (fun _ => True) (fun _ _ => True) →
      CallSpec p 0 (fun _ => True) (fun _ _ => True) (some lbl) := by
  intro p _ h
  exact Kraken.CallSpec.with_entry h

def addOneReg (r : RegOrSp .W64) : Program := ⸨prog|
add_one:
  add ❰r❱, ❰r❱, #1⸩

example (r : RegOrSp .W64) [WellFormedLayout (retProg ++ addOneReg r)]
    (h : ∀ [WellFormedLayout (addOneReg r)],
      CallSpec (addOneReg r) 0 (fun _ => True) (fun _ _ => True) (some "add_one")) :
    CallSpec (retProg ++ addOneReg r) 0 (fun _ => True) (fun _ _ => True) (some "add_one") :=
  CallSpec.of_slice_closed h

end Examples.AArch64.Composition
