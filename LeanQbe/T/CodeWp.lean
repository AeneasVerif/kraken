module

public import Kraken.OmniSemantics
public import LeanQbe.T.Slice
public import LeanQbe.T.CodeHost

/-!
# Arch-Parametric Weakest Preconditions & Host Step Combinators (`CodeWp`)

Replaces the duplicated `Kraken/{X64,AArch64}/WP/Basic.lean` modules with a single
architecture-independent `CodeSem` + `CodeWp` layer built over `CodeHost` and `List.IsInfixAt`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Kraken (Label Directive Sized Program Executable Layout ZeroSizePrefix)

universe u

@[expose] public section

/-- Arch-parametric omnisemantic step interface for `CodeHost` and `CodeWp`. -/
structure CodeSem (Instr Const Data State : Type) (Effects : Type u) where
  mkState : Data → Int64 → State
  getPc : State → Int64
  getData : State → Data
  pc_mk : ∀ s a, getPc (mkState s a) = a
  data_mk : ∀ s a, getData (mkState s a) = s
  mk_eta : ∀ st, mkState (getData st) (getPc st) = st
  done : State → Effects
  all : @_root_.Post State → Effects → Prop
  all_done : ∀ post st, all post (done st) ↔ post st
  dirInterp : Executable Instr Const → Directive Instr Const → Data → Std.Rco Int64 →
    (Data → Effects) → (Int64 → Data → Effects) → Effects
  step1 : Executable Instr Const → State → @_root_.Post State → Prop
  inert_of_size_zero : ∀ {p : Program Instr Const} [l : Layout p] {k : Nat}
    {d : Directive Instr Const}, p[k]? = some d → l.size k = 0 →
    ∀ s (r : Std.Rco Int64), r.lower = r.upper →
      ∀ next jmp, dirInterp p.toExecutable d s r next jmp = next s
  step1_of_zeroSizePrefix : ∀ {p : Program Instr Const} [Layout p] {pc : Int64}
    {d : Directive Instr Const} {sz : Nat},
    ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [{ directive := d, size := sz }] →
    ∀ s post,
      step1 p.toExecutable (mkState s pc) post ↔
        all post (dirInterp p.toExecutable d s ⟨pc, pc + .ofNat sz⟩
          (fun s' => done (mkState s' (pc + .ofNat sz)))
          (fun a s' => done (mkState s' a)))
  dirInterp_label : ∀ e l s r next jmp, dirInterp e (.label l) s r next jmp = next s
  hostExe : CodeHost Instr Const → Executable Instr Const
  hostExe_eq : ∀ h : CodeHost Instr Const, hostExe h = h.exe

/-- Weakest precondition of a `Program` fragment embedded in an ambient `CodeHost`. -/
def CodeWp {Instr Const Data State : Type} {Effects : Type u}
    (sem : CodeSem Instr Const Data State Effects) [h : CodeHost Instr Const]
    (p : Program Instr Const) (Q : Data → Prop) (E : Int64 → Data → Prop) (s : Data) : Prop :=
  ∀ k, p.IsInfixAt h.prog k →
    Eventually (sem.step1 (sem.hostExe h))
      (fun st =>
        (sem.getPc st = (sem.hostExe h).addrOf (k + p.length) ∧ Q (sem.getData st)) ∨
          E (sem.getPc st) (sem.getData st))
      (sem.mkState s ((sem.hostExe h).addrOf k))

end

public section

variable {Instr Const Data State : Type} {Effects : Type u}
  {sem : CodeSem Instr Const Data State Effects}

theorem CodeWp.mono [CodeHost Instr Const] {p : Program Instr Const}
    {Q₁ Q₂ : Data → Prop} {E₁ E₂ : Int64 → Data → Prop}
    (hQ : ∀ s, Q₁ s → Q₂ s) (hE : ∀ a s, E₁ a s → E₂ a s)
    {s : Data} (h : CodeWp sem p Q₁ E₁ s) : CodeWp sem p Q₂ E₂ s :=
  fun k hk => eventually_trans _ _ _ _ (h k hk) fun _ hb => Eventually.done _ <|
    hb.imp (fun ⟨ha, hq⟩ => ⟨ha, hQ _ hq⟩) (hE _ _)

theorem CodeWp.cons [hHost : CodeHost Instr Const] {d : Directive Instr Const}
    {p : Program Instr Const} {Q : Data → Prop} {E : Int64 → Data → Prop} {s : Data}
    (h : CodeWp sem [d] (fun s' => CodeWp sem p Q E s') E s) :
    CodeWp sem (d :: p) Q E s := by
  intro k hk
  obtain ⟨hd, hp⟩ := List.IsInfixAt.append (a := [d]) hk
  refine eventually_trans _ _ _ _ (h k hd) ?_
  intro st hst
  rcases hst with ⟨ha, hrun⟩ | hE
  · dsimp only [List.length_singleton] at ha
    have hst' : st = sem.mkState (sem.getData st) ((sem.hostExe hHost).addrOf (k + 1)) := by
      rw [← ha, sem.mk_eta]
    rw [hst']
    refine eventually_trans _ _ _ _ (hrun (k + 1) hp) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_cons]; congr 1; omega, hq⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

theorem CodeWp.append [hHost : CodeHost Instr Const] {p q : Program Instr Const}
    {Q : Data → Prop} {E : Int64 → Data → Prop} {s : Data}
    (h : CodeWp sem p (fun s' => CodeWp sem q Q E s') E s) :
    CodeWp sem (p ++ q) Q E s := by
  intro k hk
  obtain ⟨hp, hq⟩ := List.IsInfixAt.append hk
  refine eventually_trans _ _ _ _ (h k hp) ?_
  intro st hst
  rcases hst with ⟨ha, hrun⟩ | hE
  · have hst' : st = sem.mkState (sem.getData st) ((sem.hostExe hHost).addrOf (k + p.length)) := by
      rw [← ha, sem.mk_eta]
    rw [hst']
    refine eventually_trans _ _ _ _ (hrun (k + p.length) hq) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq'⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_append, Nat.add_assoc], hq'⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

theorem CodeWp.nil [CodeHost Instr Const] {Q : Data → Prop} {E : Int64 → Data → Prop}
    {s : Data} (h : Q s) : CodeWp sem [] Q E s :=
  fun _ _ => Eventually.done _ (Or.inl ⟨sem.pc_mk _ _, by rw [sem.data_mk]; exact h⟩)

theorem CodeWp.step1_of_wp_at [hHost : CodeHost Instr Const] {p : Program Instr Const}
    {Q : Data → Prop} {E : Int64 → Data → Prop} {s : Data} {post : @_root_.Post State} {k : Nat}
    (hk : p.IsInfixAt hHost.prog k) (hwp : CodeWp sem p Q E s)
    (hQ : ∀ s', Q s' → post (sem.mkState s' ((sem.hostExe hHost).addrOf (k + p.length))))
    (hE : ∀ a s', E a s' → post (sem.mkState s' a)) :
    Eventually (sem.step1 (sem.hostExe hHost)) post
      (sem.mkState s ((sem.hostExe hHost).addrOf k)) := by
  refine eventually_weaken _ _ _ _ ?_ (hwp k hk)
  intro st hst
  rcases hst with ⟨ha, hq⟩ | he
  · rw [← sem.mk_eta st, ha]
    exact hQ (sem.getData st) hq
  · rw [← sem.mk_eta st]
    exact hE (sem.getPc st) (sem.getData st) he

theorem CodeHost.eventually_of_interp [hHost : CodeHost Instr Const] {k : Nat}
    {d : Directive Instr Const} {p : Program Instr Const}
    (hdp : (d :: p).IsInfixAt hHost.prog k) {post : @_root_.Post State} {s : Data}
    (h : sem.all post (sem.dirInterp hHost.exe d s ⟨hHost.addrOf k, hHost.addrOf (k + 1)⟩
      (fun s' => sem.done (sem.mkState s' (hHost.addrOf (k + 1))))
      (fun a s' => sem.done (sem.mkState s' a)))) :
    Eventually (sem.step1 hHost.exe) post (sem.mkState s (hHost.addrOf k)) := by
  have hd : hHost.exe.program[k]? =
      some { directive := d, size := hHost.layout.size k : Sized (Directive Instr Const) } := by
    rw [hHost.exe_getElem?, hdp.cons.1]
    rfl
  rw [hHost.addrOf_succ hdp.cons.1] at h
  match hsize : hHost.layout.size k with
  | 0 =>
    apply Eventually.done
    rw [hsize] at h
    dsimp only [CodeHost.exe, CodeHost.addrOf] at h
    have h0 : hHost.prog.toExecutable.addrOf k + Int64.ofNat 0 =
        hHost.prog.toExecutable.addrOf k := by simp
    rw [h0] at h
    have hsize' : (inferInstance : Layout hHost.prog).size k = 0 := hsize
    rw [sem.inert_of_size_zero hdp.cons.1 hsize' _ _ rfl] at h
    exact (sem.all_done post _).mp h
  | _ + 1 =>
    refine Eventually.step _ post ?_ fun _ hb => Eventually.done _ hb
    obtain ⟨pre, hat, hpre⟩ := hHost.directivesAtAddress_addrOf hd (by simp [hsize])
    exact (sem.step1_of_zeroSizePrefix ⟨pre, hat, hpre⟩ s post).mpr (by simpa [hsize] using h)

theorem CodeHost.eventually_of_interp_cps [hHost : CodeHost Instr Const] {i : Nat}
    {d : Directive Instr Const} {post : @_root_.Post State} {s : Data}
    (hi : hHost.prog[i]? = some d)
    (h : sem.all (fun st => Eventually (sem.step1 hHost.exe) post st)
      (sem.dirInterp hHost.exe d s ⟨hHost.addrOf i, hHost.addrOf (i + 1)⟩
        (fun s' => sem.done (sem.mkState s' (hHost.addrOf (i + 1))))
        (fun a s' => sem.done (sem.mkState s' a)))) :
    Eventually (sem.step1 hHost.exe) post (sem.mkState s (hHost.addrOf i)) :=
  eventually_trans _ _ _ _
    (CodeHost.eventually_of_interp (p := []) (List.isInfixAt_singleton.mpr hi) h)
    (fun _ h => h)

theorem CodeHost.step1_iff_interp [hHost : CodeHost Instr Const] {k : Nat}
    {d : Directive Instr Const} (hd : hHost.prog[k]? = some d) (hz : 0 < hHost.layout.size k)
    {post : @_root_.Post State} {s : Data} :
    sem.step1 hHost.exe (sem.mkState s (hHost.addrOf k)) post ↔
      sem.all post (sem.dirInterp hHost.exe d s ⟨hHost.addrOf k, hHost.addrOf (k + 1)⟩
        (fun s' => sem.done (sem.mkState s' (hHost.addrOf (k + 1))))
        (fun a s' => sem.done (sem.mkState s' a))) := by
  have hd' : hHost.exe.program[k]? =
      some { directive := d, size := hHost.layout.size k : Sized (Directive Instr Const) } := by
    rw [hHost.exe_getElem?, hd]
    rfl
  obtain ⟨pre, hat, hpre⟩ := hHost.directivesAtAddress_addrOf hd' hz
  rw [hHost.addrOf_succ hd]
  exact sem.step1_of_zeroSizePrefix ⟨pre, hat, hpre⟩ s post

theorem CodeHost.eventually_label [hHost : CodeHost Instr Const] {i : Nat} {l : Label}
    {post : @_root_.Post State} {s : Data} (hi : hHost.prog[i]? = some (.label l))
    (h : Eventually (sem.step1 hHost.exe) post (sem.mkState s (hHost.addrOf (i + 1)))) :
    Eventually (sem.step1 hHost.exe) post (sem.mkState s (hHost.addrOf i)) := by
  refine CodeHost.eventually_of_interp_cps hi ?_
  rw [sem.dirInterp_label]
  exact (sem.all_done _ _).mpr h

theorem CodeWp.singleton [hHost : CodeHost Instr Const] {d : Directive Instr Const}
    {Q : Data → Prop} {E : Int64 → Data → Prop} {s : Data}
    (h : ∀ k, hHost.prog[k]? = some d →
      sem.all (fun st =>
        (sem.getPc st = (sem.hostExe hHost).addrOf (k + 1) ∧ Q (sem.getData st)) ∨
          E (sem.getPc st) (sem.getData st))
        (sem.dirInterp (sem.hostExe hHost) d s
          ⟨(sem.hostExe hHost).addrOf k, (sem.hostExe hHost).addrOf (k + 1)⟩
          (fun s' => sem.done (sem.mkState s' ((sem.hostExe hHost).addrOf (k + 1))))
          (fun a s' => sem.done (sem.mkState s' a)))) :
    CodeWp sem [d] Q E s := by
  intro k hk
  rw [sem.hostExe_eq hHost]
  have hk' := h k hk.cons.1
  rw [sem.hostExe_eq hHost] at hk'
  exact CodeHost.eventually_of_interp hk hk'

theorem CodeWp.label [hHost : CodeHost Instr Const] {l : Label}
    {Q : Data → Prop} {E : Int64 → Data → Prop} {s : Data} (h : Q s) :
    CodeWp sem [.label l] Q E s := by
  intro k hk
  rw [sem.hostExe_eq hHost]
  exact CodeHost.eventually_label hk.cons.1
    (Eventually.done _ (Or.inl ⟨sem.pc_mk _ _, by rw [sem.data_mk]; exact h⟩))

end

end LeanQbe.T
