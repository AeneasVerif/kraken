module

public import Kraken.OmniSemantics

@[expose] public section

namespace Kraken

/-- Generalized wait-safe environment answering off-`dmem` requests of type `Req`
with dependent replies `Reply`. -/
structure SharedEnv (Req : Type) (Reply : Req → Type) where
  State            : Type
  ok               : Req → State → Prop
  enabled          : Req → State → Prop
  step             : (r : Req) → State → Reply r → State → Prop
  interferes       : State → State → Prop
  interferes_refl  : ∀ g, interferes g g
  interferes_trans : ∀ g₁ g₂ g₃, interferes g₁ g₂ → interferes g₂ g₃ → interferes g₁ g₃
  step_nonempty    : ∀ r g, ok r g → enabled r g → ∃ v g', step r g v g'

def SharedEnv.ofTotal {Req : Type} {Reply : Req → Type}
    (State : Type) (ok : Req → State → Prop)
    (step : (r : Req) → State → Reply r → State → Prop)
    (step_nonempty : ∀ r g, ok r g → ∃ v g', step r g v g') :
    SharedEnv Req Reply where
  State := State
  ok := ok
  enabled _ _ := True
  step := step
  interferes := Eq
  interferes_refl _ := rfl
  interferes_trans _ _ _ := Eq.trans
  step_nonempty r g h _ := step_nonempty r g h

/-- Parameterized `addrW`-bit memory requests matching `Kraken.Effects Data addrW`. -/
inductive MemReq (addrW : Nat := 64) where
  | load  (addr : BitVec addrW) (bits : Nat)
  | store (addr : BitVec addrW) {bits : Nat} (v : BitVec bits)

abbrev MemReq.Reply {addrW : Nat} : MemReq addrW → Type
  | .load _ bits => BitVec bits
  | .store _ _   => Unit

section
variable {Data : Type} {addrW : Nat}

/-- Wait-safe environment handler for `Kraken.Effects Data addrW`. -/
def Effects.AllEnv (env : SharedEnv (MemReq addrW) MemReq.Reply)
    (g : env.State) (post : MachineState Data → env.State → Prop) :
    Effects Data addrW → Prop
  | .done a => post a g
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | .nonmem_rmw .. => False
  | .nonmem_load dmem addr bytes ret =>
    let bits := bytes * 8
    env.ok (.load addr bits) g ∧
    ∀ g₁, env.interferes g g₁ →
      env.ok (.load addr bits) g₁ ∧
      (env.enabled (.load addr bits) g₁ →
        ∀ v g₂, env.step (.load addr bits) g₁ v g₂ →
          (ret (v.toBytes bytes) dmem).AllEnv env g₂ post)
  | .nonmem_store dmem addr bs ret =>
    let bits := bs.length * 8
    let v : BitVec bits := BitVec.ofBytes bits bs
    env.ok (.store addr v) g ∧
    ∀ g₁, env.interferes g g₁ →
      env.ok (.store addr v) g₁ ∧
      (env.enabled (.store addr v) g₁ →
        ∀ u g₂, env.step (.store addr v) g₁ u g₂ → (ret dmem).AllEnv env g₂ post)
  | @Effects.undefined _ _ α _ ret => ∀ v : α, (ret v).AllEnv env g post
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).AllEnv env g post

section
variable {env : SharedEnv (MemReq addrW) MemReq.Reply}

theorem Effects.allEnv_of_all {I : env.State → Prop} {post : MachineState Data → Prop}
    (e : Effects Data addrW) :
    e.All post → ∀ g, I g → e.AllEnv env g (fun s g' => post s ∧ I g') := by
  induction e with
  | done _ => exact fun h _ hg => ⟨h, hg⟩
  | undefined _ ih => exact fun h g hg v => ih v (h v) g hg
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact fun h g hg => ih () h g hg
  | _ => exact False.elim

theorem Effects.AllEnv.mono {p₁ p₂ : MachineState Data → env.State → Prop}
    (hp : ∀ s g, p₁ s g → p₂ s g) (e : Effects Data addrW) :
    ∀ g, e.AllEnv env g p₁ → e.AllEnv env g p₂ := by
  induction e with
  | done a => exact fun g => hp a g
  | nonmem_load _ _ _ _ ih =>
    exact fun _ ⟨o, w⟩ =>
      ⟨o, fun g₁ i => ⟨(w g₁ i).1, fun h v g₂ s => ih (v.toBytes _) _ g₂ ((w g₁ i).2 h v g₂ s)⟩⟩
  | nonmem_store _ _ _ _ ih =>
    exact fun _ ⟨o, w⟩ =>
      ⟨o, fun g₁ i => ⟨(w g₁ i).1, fun h u g₂ s => ih _ g₂ ((w g₁ i).2 h u g₂ s)⟩⟩
  | undefined _ ih => exact fun g h v => ih v g (h v)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact fun g => ih () g
  | _ => exact fun _ h => h

theorem Effects.AllEnv.and {p₁ p₂ : MachineState Data → env.State → Prop} (e : Effects Data addrW) :
    ∀ g, e.AllEnv env g p₁ → e.AllEnv env g p₂ →
      e.AllEnv env g (fun s g' => p₁ s g' ∧ p₂ s g') := by
  induction e with
  | done _ => exact fun _ => And.intro
  | nonmem_load _ _ _ _ ih =>
    exact fun _ ⟨o, w₁⟩ ⟨_, w₂⟩ =>
      ⟨o, fun g₁ i =>
        ⟨(w₁ g₁ i).1, fun h v g₂ s =>
          ih (v.toBytes _) _ g₂ ((w₁ g₁ i).2 h v g₂ s) ((w₂ g₁ i).2 h v g₂ s)⟩⟩
  | nonmem_store _ _ _ _ ih =>
    exact fun _ ⟨o, w₁⟩ ⟨_, w₂⟩ =>
      ⟨o, fun g₁ i =>
        ⟨(w₁ g₁ i).1, fun h u g₂ s => ih _ g₂ ((w₁ g₁ i).2 h u g₂ s) ((w₂ g₁ i).2 h u g₂ s)⟩⟩
  | undefined _ ih => exact fun g h₁ h₂ v => ih v g (h₁ v) (h₂ v)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact fun g => ih () g
  | _ => exact fun _ h₁ _ => h₁

end
end

end Kraken

end
