module

public import LeanQbe.T.OptFlatLoop
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LicmRoLemmas

/-!
# LICM Equivalence Proofs for `OptFlatLoop` (`licmFlat_eq`)

Proves exact `=` correspondence (`std3` axioms only) between native `TFlat`
`OptFlatLoop.licmPureFlat` / `OptFlatLoop.licmFlat` and `Func.licmPure` / `Func.licm`,
factoring the shared `klSim_mutual` traversal of `licmSweepFlat` and `roSweepFlat` through
`LoopSweepSim` / `loopSweepSim_mutual`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace OptFlatLoop

open OptFlatPlanKit
open OptFlatSimKit

/-! ## 1. Shared `LoopSweepSpec` PHOAS Simulation Combinator -/

private theorem insertTupEnv_eq_envInsertTup :
    {ts : List Ty} → (n : Nat) → (env : VEnv K) → (xs : Tup K ts) →
    insertTupEnv n env xs = envInsertTup env n xs
  | [], _, _, () => rfl
  | _ :: _, n, env, (_, xs) => insertTupEnv_eq_envInsertTup (n + 1) (env.insert n ⟨_, _⟩) xs

private theorem tupGOut_eq_mapArgTup :
    {ts : List Ty} → (args : Tup (Arg (GVal K)) ts) → tupGOut args = mapArgTup Arg.gout args
  | [], () => rfl
  | _ :: _, (_, as) => congrArg (Prod.mk _) (tupGOut_eq_mapArgTup as)

private theorem mapArgTup_id :
    {ts : List Ty} → (args : Tup (Arg K) ts) → mapArgTup (W := K) id args = args
  | [], () => rfl
  | _ :: _, (_, as) => congrArg (Prod.mk _) (mapArgTup_id as)

private structure LoopSweepSim {W : Ty → Type} {Plan PlanB Extra : Type}
    (sp : LoopSweepSpec W Plan PlanB Extra) where
  bindOne : Nat → {t : Ty} → K t → W t
  bindTup : Nat → (ts : List Ty) → Tup K ts → Tup W ts
  outArgs : {ts : List Ty} → Tup (Arg W) ts → Tup (Arg K) ts
  bindOne_eq : ∀ next outD t, bindOne next (t := t) outD = sp.mkOne next outD t
  bindTup_eq : ∀ next outD ts, bindTup next ts (Tup.levels ts outD) = sp.mkTup next outD ts
  outArgs_eq : ∀ {ts} (args : Tup (Arg W) ts), outArgs args = mapArgTup sp.argOut args
  phoasE : {rs : List Ty} → Nat → VEnv K → Extra → Plan → Expr W KL rs → Expr K KL rs
  phoasB : {rs : List Ty} → {sig : List (List Ty)} → Nat → VEnv K → Extra → PlanB →
    Blocks W KL rs sig → Blocks K KL rs sig
  let_p : ∀ {rs ts} next env extra plan (op : Op W ts) (k : Tup W ts → Expr W KL rs),
    phoasE next env extra plan (.let_ op k) = match sp.onLet extra op with
      | some cached => phoasE next env extra (sp.plan1 plan) (k cached)
      | none => .let_ ⟨op.code, outArgs op.args⟩ fun xs =>
          phoasE (next + ts.length) (envInsertTup env next xs) extra (sp.plan1 plan)
            (k (bindTup next ts xs))
  roAddr_p : ∀ {rs} next env extra plan sym (k : W i64 → Expr W KL rs),
    phoasE next env extra plan (.roAddr sym k) =
      .roAddr sym fun p =>
        phoasE (next + 1) (env.insert next ⟨i64, p⟩) extra (sp.plan1 plan) (k (bindOne next p))
  fnAddr_p : ∀ {rs} next env extra plan sym (k : W i64 → Expr W KL rs),
    phoasE next env extra plan (.fnAddr sym k) =
      .fnAddr sym fun p =>
        phoasE (next + 1) (env.insert next ⟨i64, p⟩) extra (sp.plan1 plan) (k (bindOne next p))
  load_p : ∀ {rs} next env extra plan t (a : Arg W i64) (k : W t → Expr W KL rs),
    phoasE next env extra plan (.load t a k) = match sp.onLoad env plan t with
      | some w => phoasE next env extra (sp.planLoad plan) (k w)
      | none => .load t (sp.argOut a) fun v =>
          phoasE (next + 1) (env.insert next ⟨t, v⟩) extra (sp.planLoad plan) (k (bindOne next v))
  store_p : ∀ {rs t} next env extra plan (v : Arg W t) (a : Arg W i64) (k : Expr W KL rs),
    phoasE next env extra plan (.store v a k) =
      .store (sp.argOut v) (sp.argOut a) (phoasE next env extra (sp.plan1 plan) k)
  call_p : ∀ {rs as bs} {hint : InlineHint} next env extra plan f (args : Tup (Arg W) as)
      (k : Tup W bs → Expr W KL rs),
    phoasE next env extra plan (.call f (hint := hint) args k) =
      .call f (hint := hint) (outArgs args) fun xs =>
        phoasE (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan)
          (k (bindTup next bs xs))
  callTable_p : ∀ {rs as bs} next env extra plan ctbl (idx : Arg W i32) (args : Tup (Arg W) as)
      (k : Tup W bs → Expr W KL rs),
    phoasE next env extra plan (.callTable ctbl idx args k) =
      .callTable ctbl (sp.argOut idx) (outArgs args) fun xs =>
        phoasE (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan)
          (k (bindTup next bs xs))
  callInd_p : ∀ {rs as bs} next env extra plan (fn : Arg W i64) (args : Tup (Arg W) as)
      (k : Tup W bs → Expr W KL rs),
    phoasE next env extra plan (.callInd fn args k) =
      .callInd (sp.argOut fn) (outArgs args) fun xs =>
        phoasE (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan)
          (k (bindTup next bs xs))
  stackalloc_p : ∀ {rs ts} next env extra plan size align
      (body : W i64 → KL ts → Expr W KL rs) (k : Tup W ts → Expr W KL rs),
    phoasE next env extra plan (.stackalloc size align body k) =
      .stackalloc size align
        (fun p d => phoasE (next + 1) (env.insert next ⟨i64, p⟩) extra (sp.plan2 plan).1
          (body (bindOne next p) d))
        (fun xs => phoasE (next + ts.length) (envInsertTup env next xs) extra (sp.plan2 plan).2
          (k (bindTup next ts xs)))
  jnz_p : ∀ {rs} next env extra plan (c : Arg W .bool) (t e : Expr W KL rs),
    phoasE next env extra plan (.jnz c t e) =
      .jnz (sp.argOut c) (phoasE next env extra (sp.plan2 plan).1 t)
        (phoasE next env extra (sp.plan2 plan).2 e)
  jump_p : ∀ {rs ts} next env extra plan (l : KL ts) (args : Tup (Arg W) ts),
    phoasE (rs := rs) next env extra plan (.jump l args) = .jump l (outArgs args)
  ret_p : ∀ {rs} next env extra plan (vs' : Tup (Arg W) rs),
    phoasE next env extra plan (.ret vs') = .ret (outArgs vs')
  exit_p : ∀ {rs as} next env extra plan f (args : Tup (Arg W) as),
    phoasE (rs := rs) next env extra plan (.exit f args) = .exit f (outArgs args)
  hlt_p : ∀ {rs} next env extra plan, phoasE (rs := rs) next env extra plan .hlt = .hlt
  group_p : ∀ {rs sig} next env extra plan outD lD
      (bodies : Tup KL sig → Blocks W KL rs sig) (k : Tup KL sig → Expr W KL rs)
      (bodiesF : Nat → VEnv K → Extra → PlanB → Nat → TBlocks rs sig)
      (kF : Nat → VEnv K → Extra → Plan → Nat → TFlat rs),
      let r := sp.onGroup (rs := rs) next env extra plan outD
      (toTBlocks (phoasB r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.1 (bodies (Tup.levels sig lD)))
          r.2.2.2.2.1 (lD + sig.length) =
        bodiesF r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.1) →
      (toTFlat (phoasE r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.2 (k (Tup.levels sig lD)))
          r.2.2.2.2.1 (lD + sig.length) =
        kF r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.2 r.2.2.2.2.1) →
      toTFlat (phoasE next env extra plan (.group bodies k)) outD lD =
        r.1 (.group (bodiesF r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.1)
          (kF r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.2 r.2.2.2.2.1))
  nil_p : ∀ {rs} next env extra plan, phoasB (rs := rs) next env extra plan .nil = .nil
  cons_p :
    ∀ {rs ts sig} next env extra plan (b : Tup W ts → Expr W KL rs) (bs : Blocks W KL rs sig),
    phoasB next env extra plan (.cons b bs) =
      .cons (fun xs => phoasE (next + ts.length) (envInsertTup env next xs) extra
        (sp.planCons plan).1 (b (bindTup next ts xs)))
        (phoasB next env extra (sp.planCons plan).2 bs)

private abbrev LoopS (Plan Extra : Type) := Plan × Nat × VEnv K × Extra × Nat
private abbrev LoopSB (PlanB Extra : Type) := PlanB × Nat × VEnv K × Extra × Nat

private theorem loopSweepSim_mutual {W : Ty → Type} {Plan PlanB Extra : Type}
    {sp : LoopSweepSpec W Plan PlanB Extra} (sim : LoopSweepSim sp) :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD} {_outD_unused : Nat} {inE}
      (s : LoopS Plan Extra),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (sim.phoasE s.2.1 s.2.2.1 s.2.2.2.1 s.1 (denote W KL tf vs ls))
          s.2.2.2.2 ls.length =
        sp.run s.2.1 s.2.2.1 s.2.2.2.1 s.1 tf inD inE s.2.2.2.2) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD} {_outD_unused : Nat} {inE} (sb : LoopSB PlanB Extra),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (sim.phoasB sb.2.1 sb.2.2.1 sb.2.2.2.1 sb.1 (denoteB W KL tb vs ls))
          sb.2.2.2.2 ls.length =
        sp.runB sb.2.1 sb.2.2.1 sb.2.2.2.1 sb.1 tb inD inE sb.2.2.2.2) := by
  refine klSim_mutual ⟨
    @fun _ ts _ _ _ _ inD _ inE ⟨plan, next, env, extra, outD⟩ op k hΓ _ _ hm hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha]; dsimp only; rw [sim.let_p]
      cases sp.onLet extra ⟨op.code, resolveEnvArgs inD inE op.args⟩ with
      | some cached =>
        exact ih (outD' := 0) (sp.plan1 plan, next, env, extra, outD) (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm cached) hk
      | none =>
        rw [sim.outArgs_eq]; dsimp only [toTFlat]; rw [sim.bindTup_eq]
        exact congrArg (TFlat.let_ _) (ih (outD' := 0)
          (sp.plan1 plan, next + ts.length, envInsertTup env next (Tup.levels ts outD), extra,
            outD + ts.length) (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk),
    fun ⟨plan, next, env, extra, outD⟩ sym k hΓ _ _ hm hwf ih => by
      dsimp only [denote, LoopSweepSpec.run]; rw [sim.roAddr_p]
      dsimp only [toTFlat]; rw [sim.bindOne_eq]
      exact congrArg (TFlat.roAddr sym) (ih (outD' := 0)
        (sp.plan1 plan, next + 1, env.insert next ⟨i64, outD⟩, extra, outD + 1)
        (.cons hΓ) (hm.cons i64 _) (wf_roAddr hwf)),
    fun ⟨plan, next, env, extra, outD⟩ sym k hΓ _ _ hm hwf ih => by
      dsimp only [denote, LoopSweepSpec.run]; rw [sim.fnAddr_p]
      dsimp only [toTFlat]; rw [sim.bindOne_eq]
      exact congrArg (TFlat.fnAddr sym) (ih (outD' := 0)
        (sp.plan1 plan, next + 1, env.insert next ⟨i64, outD⟩, extra, outD + 1)
        (.cons hΓ) (hm.cons i64 _) (wf_fnAddr hwf)),
    fun ⟨plan, next, env, extra, outD⟩ t a k hΓ _ _ hm hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha]; dsimp only; rw [sim.load_p]
      cases sp.onLoad env plan t with
      | some w =>
        exact ih (outD' := 0) (sp.planLoad plan, next, env, extra, outD) (.cons hΓ) (hm.cons t w) hk
      | none =>
        dsimp only [toTFlat]; rw [sim.bindOne_eq]
        exact congrArg (TFlat.load t _) (ih (outD' := 0)
          (sp.planLoad plan, next + 1, env.insert next ⟨t, outD⟩, extra, outD + 1)
          (.cons hΓ) (hm.cons t _) hk),
    fun ⟨plan, next, env, extra, outD⟩ v a k hΓ _ _ hm hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv, denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
      dsimp only; rw [sim.store_p]; dsimp only [toTFlat]
      exact congrArg (TFlat.store _ _)
        (ih (outD' := 0) (sp.plan1 plan, next, env, extra, outD) hΓ hm hk),
    @fun _ _ _ _ _ _ _ _ _ hint ⟨plan, next, env, extra, outD⟩ f bs args k hΓ _ _ hm hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]; dsimp only
      rw [sim.call_p, sim.outArgs_eq]; dsimp only [toTFlat]; rw [sim.bindTup_eq]
      exact congrArg (TFlat.call f bs _ · hint) (ih (outD' := 0)
        (sp.plan1 plan, next + bs.length, envInsertTup env next (Tup.levels bs outD), extra,
          outD + bs.length) (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk),
    fun ⟨plan, next, env, extra, outD⟩ ctbl bs idx args k hΓ _ _ hm hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm idx hi,
        denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only; rw [sim.callTable_p, sim.outArgs_eq]; dsimp only [toTFlat]; rw [sim.bindTup_eq]
      exact congrArg (TFlat.callTable ctbl bs _ _) (ih (outD' := 0)
        (sp.plan1 plan, next + bs.length, envInsertTup env next (Tup.levels bs outD), extra,
          outD + bs.length) (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk),
    fun ⟨plan, next, env, extra, outD⟩ fn bs args k hΓ _ _ hm hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm fn hf,
        denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only; rw [sim.callInd_p, sim.outArgs_eq]; dsimp only [toTFlat]; rw [sim.bindTup_eq]
      exact congrArg (TFlat.callInd _ bs _) (ih (outD' := 0)
        (sp.plan1 plan, next + bs.length, envInsertTup env next (Tup.levels bs outD), extra,
          outD + bs.length) (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk),
    fun ⟨plan, next, env, extra, outD⟩ size align ts body k hΓ _ _ hm hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote, LoopSweepSpec.run]; rw [sim.stackalloc_p]; dsimp only [toTFlat]
      rw [sim.bindOne_eq, sim.bindTup_eq]
      exact congr (congrArg (TFlat.stackalloc size align ts) (ihb (outD' := 0)
        ((sp.plan2 plan).1, next + 1, env.insert next ⟨i64, outD⟩, extra, outD + 1)
        (.cons hΓ) (.cons .nil) (CtxLevels.nil.cons ts) (hm.cons i64 _) hb))
        (ihk (outD' := 0) ((sp.plan2 plan).2, next + ts.length,
          envInsertTup env next (Tup.levels ts outD), extra, outD + ts.length)
          (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk),
    fun ⟨plan, next, env, extra, outD⟩ c t e hΓ _ _ hm hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote, LoopSweepSpec.run]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm c hc]; dsimp only
      rw [sim.jnz_p]; dsimp only [toTFlat]
      exact congr (congrArg (TFlat.jnz _) (iht ((sp.plan2 plan).1, next, env, extra, outD) ht))
        (ihe ((sp.plan2 plan).2, next, env, extra, outD) he),
    fun ⟨_, _, _, _, _⟩ j args hΓ hΔ hll hm hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf; obtain ⟨_, hlk, hidx⟩ := lookupL_jump_eq hΔ hll hj
      dsimp only [denote, LoopSweepSpec.run]
      rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]; dsimp only
      rw [sim.jump_p, sim.outArgs_eq]; dsimp only [toTFlat]; rw [hidx],
    fun ⟨_, _, _, _, _⟩ vs' hΓ _ _ hm hwf => by
      dsimp only [denote, LoopSweepSpec.run]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm vs' hwf]
      dsimp only; rw [sim.ret_p, sim.outArgs_eq]; rfl,
    fun ⟨_, _, _, _, _⟩ _ args hΓ _ _ hm hwf => by
      dsimp only [denote, LoopSweepSpec.run]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args hwf]
      dsimp only; rw [sim.exit_p, sim.outArgs_eq]; rfl,
    fun ⟨_, _, _, _, _⟩ _ _ _ _ _ => by
      dsimp only [denote, LoopSweepSpec.run]; rw [sim.hlt_p]; rfl,
    @fun rs sig _ _ _ ls inD _ inE
        ⟨plan, next, env, extra, outD⟩ bodies k _ hΔ hll _ hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote, LoopSweepSpec.run]
      let r := sp.onGroup (rs := rs) next env extra plan outD
      refine sim.group_p next env extra plan outD ls.length _ _
        (fun n' e' x' bsP od' => sp.runB n' e' x' bsP bodies inD inE od')
        (fun n' e' x' kP od' => sp.run n' e' x' kP k inD inE od') ?_ ?_
      · have h := ihB (r.2.2.2.2.2.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1)
          (CtxTypes.push (Tup.levels sig ls.length) hΔ) hll.pushTup hb
        rwa [pushTup_length (Tup.levels sig ls.length) ls] at h
      · have h := ihK (r.2.2.2.2.2.2, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1)
          (CtxTypes.push (Tup.levels sig ls.length) hΔ) hll.pushTup hk
        rwa [pushTup_length (Tup.levels sig ls.length) ls] at h,
    fun ⟨_, _, _, _, _⟩ _ _ _ _ _ => by
      dsimp only [denoteB, LoopSweepSpec.runB]; rw [sim.nil_p]; rfl,
    @fun _ ts _ _ _ _ _ _ _ _ ⟨bsPlan, next, env, extra, outD⟩ b bs hΓ _ _ hm hwf ihb ihbs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [denoteB, LoopSweepSpec.runB]; rw [sim.cons_p]
      dsimp only [toTBlocks]; rw [sim.bindTup_eq]
      exact congr (congrArg TBlocks.cons (ihb (outD' := 0)
        ((sp.planCons bsPlan).1, next + ts.length, envInsertTup env next (Tup.levels ts outD),
          extra, outD + ts.length) (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hb))
        (ihbs ((sp.planCons bsPlan).2, next, env, extra, outD) hbs)⟩

/-! ## 2. Pure-Total LICM Equivalence (`licmPureFlat_eq`) -/

private theorem emitHoistsFlat_eq {rs : List Ty} :
    (hs : List HoistOp) → (next : Nat) → (env : VEnv K) → (tbl : GvnTbl K) → (outD lD : Nat) →
    (cont : Nat → VEnv K → GvnTbl K → Expr K KL rs) →
    (contFlat : Nat → VEnv K → GvnTbl K → Nat → TFlat rs) →
    (let r : HoistEmitRes rs := emitHoistsFlat hs next env tbl outD;
      toTFlat (cont r.next r.env r.tbl) r.outDepth lD = contFlat r.next r.env r.tbl r.outDepth) →
    toTFlat (emitHoists hs next env tbl cont) outD lD =
      let r : HoistEmitRes rs := emitHoistsFlat hs next env tbl outD
      r.wrap (contFlat r.next r.env r.tbl r.outDepth)
  | [], _, _, _, _, _, _, _, hcont => hcont
  | h :: rest, next, env, tbl, outD, lD, cont, contFlat, hcont => by
    dsimp only [emitHoists, emitHoistsFlat] at hcont ⊢
    cases hp : h.code.isLicmPure
    · simp only [hp] at hcont
      simpa [hp] using emitHoistsFlat_eq rest next env tbl outD lD cont contFlat hcont
    · simp only [hp, ite_true] at hcont ⊢
      cases hf : tbl.find h.sig h.ts h.code h.args with
      | some _ =>
        rw [hf] at hcont; exact emitHoistsFlat_eq rest next env tbl outD lD cont contFlat hcont
      | none =>
        rw [hf] at hcont
        cases hr : resolveArgs env h.args with
        | none =>
          rw [hr] at hcont; exact emitHoistsFlat_eq rest next env tbl outD lD cont contFlat hcont
        | some vArgs =>
          rw [hr] at hcont; dsimp only [toTFlat]
          exact congrArg (TFlat.let_ ⟨h.code, idxArgs outD vArgs⟩) (emitHoistsFlat_eq rest
            (next + h.ts.length) (envInsertTup env next (Tup.levels h.ts outD))
            (tbl.insert h.sig h.ts h.code h.args (freshGVals h.ts (Tup.levels h.ts outD) next))
            (outD + h.ts.length) lD cont contFlat hcont)

private theorem licmSweep_let_eq {ts rs : List Ty} (next : Nat) (env : VEnv K) (tbl : GvnTbl K)
    (plan : HoistPlan) (op : Op (GVal K) ts) (k : Tup (GVal K) ts → Expr (GVal K) KL rs) :
    licmSweep next env tbl plan (.let_ op k) =
      match tbl.find op.sig ts op.code (tupGKey op.args) with
      | some cached => licmSweep next env tbl plan.child1 (k cached)
      | none => .let_ ⟨op.code, tupGOut op.args⟩ fun xs =>
          licmSweep (next + ts.length) (envInsertTup env next xs) tbl plan.child1
            (k (freshGVals ts xs next)) := by
  delta licmSweep; dsimp only [Expr.brecOn, Expr.rec, licmSweep._f]
  cases plan <;> (cases tbl.find op.sig ts op.code (tupGKey op.args) <;> rfl)

private def licmSweepSim : LoopSweepSim licmSweepSpec :=
  ⟨fun next {_} x => (x, next), fun next ts xs => freshGVals ts xs next, tupGOut,
   fun _ _ _ => rfl, fun _ _ _ => rfl, tupGOut_eq_mapArgTup,
   fun next env tbl plan => licmSweep next env tbl plan,
   fun next env tbl plan => licmSweepB next env tbl plan,
   fun next env tbl plan op k => by
     rw [licmSweep_let_eq]; dsimp only [licmSweepSpec]
     cases tbl.find op.sig _ op.code (tupGKey op.args) <;> rfl,
   fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   fun next env tbl plan outD lD _ _ bodiesF kF hb hk => by
     dsimp only [licmSweep, licmSweepSpec]
     refine emitHoistsFlat_eq plan.groupParts.1 next env tbl outD lD _
       (fun n' e' t' od' => .group (bodiesF n' e' t' plan.groupParts.2.1 od')
         (kF n' e' t' plan.groupParts.2.2 od')) ?_
     dsimp only [toTFlat]; exact congr (congrArg TFlat.group hb) hk,
   fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- `licmPureFlat as tf = reifyFunc (Func.licmPure (denoteFunc tf))` under `wfCheck = true`. -/
theorem licmPureFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    licmPureFlat as tf = reifyFunc (Func.licmPure (denoteFunc (as := as) tf)) := by
  dsimp only [licmPureFlat, Func.licmPure]
  have hr : reifyFunc (denoteFunc (as := as) tf) = tf := reifyFunc_denoteFunc_eq tf hwf
  rw [hr]; split
  · have h := (loopSweepSim_mutual licmSweepSim).1 tf
      (Licm.buildHoistPlan as.length tf, as.length, insertTupEnv 0 .empty (Tup.levels as 0),
        .empty, as.length)
      (CtxTypes.push _ .nil) .nil CtxLevels.nil
      (trieCtxMatch_initEnv (fun {t} (x : K t) next => ((x, next) : GVal K t)) as)
      hwf (_outD_unused := 0)
    dsimp only [reifyFunc, denoteFunc, licmSweepFlat, licmSweepSim] at h ⊢
    rw [← insertTupEnv_eq_envInsertTup]; exact h.symm
  · exact hr.symm

/-- `licmPureFlat` preserves `wfCheck`. -/
theorem licmPureFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (licmPureFlat as tf).wfCheck (pushTypes as []) [] = true :=
  wfCheck_of_flat_eq Func.licmPure_wf tf hwf (licmPureFlat_eq tf hwf)

/-! ## 3. Read-Only Load LICM Equivalence (`roSweepSim`, `licmFlat_eq`) -/

private theorem emitRoHoistsFlat_eq {rs : List Ty} :
    (hs : List HoistLoad) → (next : Nat) → (env : VEnv K) → (outD lD : Nat) →
    (cont : Nat → VEnv K → Expr K KL rs) →
    (contFlat : Nat → VEnv K → Nat → TFlat rs) →
    (let r : RoEmitRes rs := emitRoHoistsFlat hs next env outD;
      toTFlat (cont r.next r.env) r.outDepth lD = contFlat r.next r.env r.outDepth) →
    toTFlat (emitRoHoists hs next env cont) outD lD =
      let r : RoEmitRes rs := emitRoHoistsFlat hs next env outD
      r.wrap (contFlat r.next r.env r.outDepth)
  | [], _, _, _, _, _, _, hcont => hcont
  | h :: rest, next, env, outD, lD, cont, contFlat, hcont => by
    dsimp only [emitRoHoists, emitRoHoistsFlat] at hcont ⊢
    cases hres : resolveArg env h.addr with
    | none =>
      rw [hres] at hcont; exact emitRoHoistsFlat_eq rest next env outD lD cont contFlat hcont
    | some va =>
      rw [hres] at hcont; dsimp only [toTFlat]
      exact congrArg (TFlat.load h.ty _)
        (emitRoHoistsFlat_eq rest (next + 1) (env.insert next ⟨h.ty, outD⟩) (outD + 1) lD
          cont contFlat hcont)

private theorem roSweep_load_eq {rs : List Ty} (next : Nat) (env : VEnv K) (plan : RoPlan)
    (t : Ty) (a : Arg K i64) (k : K t → Expr K KL rs) :
    roSweep next env plan (.load t a k) = match roSweepSpec.onLoad env plan t with
      | some w => roSweep next env (roSweepSpec.planLoad plan) (k w)
      | none => .load t (roSweepSpec.argOut a) fun v =>
          roSweep (next + 1) (env.insert next ⟨t, v⟩) (roSweepSpec.planLoad plan) (k v) := by
  delta roSweep; dsimp only [Expr.brecOn, Expr.rec, roSweep._f, roSweepSpec]
  cases plan with
  | fwdLoad lvl _ =>
    dsimp only [RoPlan.childLoad]
    cases env.find? lvl with
    | none => rfl
    | some p => rcases p with ⟨t', v⟩; dsimp only; split <;> rfl
  | leaf | node1 _ | node2 _ _ | groupNode _ _ _ => rfl

private def roSweepSim : LoopSweepSim roSweepSpec :=
  ⟨fun _ {_} x => x, fun _ _ xs => xs, id,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun args => (mapArgTup_id args).symm,
   fun next env _ plan => roSweep next env plan,
   fun next env _ plan => roSweepB next env plan,
   fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun next env _ plan t a k => by
     rw [roSweep_load_eq]; cases roSweepSpec.onLoad env plan t <;> rfl,
   fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   fun next env _ plan outD lD _ _ bodiesF kF hb hk => by
     dsimp only [roSweep, roSweepSpec]
     refine emitRoHoistsFlat_eq plan.groupParts.1 next env outD lD _
       (fun n' e' od' => .group (bodiesF n' e' () plan.groupParts.2.1 od')
         (kF n' e' () plan.groupParts.2.2 od')) ?_
     dsimp only [toTFlat]; exact congr (congrArg TFlat.group hb) hk,
   fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- `licmFlat as tf = reifyFunc (Func.licm (denoteFunc tf))` under `wfCheck = true`. -/
theorem licmFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    licmFlat as tf = reifyFunc (Func.licm (denoteFunc (as := as) tf)) := by
  dsimp only [licmFlat, Func.licm]
  have hwf1 : (licmPureFlat as tf).wfCheck (pushTypes as []) [] = true :=
    licmPureFlat_wfCheck tf hwf
  have hf1 :
      Func.licmPure (denoteFunc (as := as) tf) = denoteFunc (as := as) (licmPureFlat as tf) :=
    (denoteFunc_of_flat_eq Func.licmPure_wf tf hwf (licmPureFlat_eq tf hwf)).symm
  rw [hf1, reifyFunc_denoteFunc_eq (licmPureFlat as tf) hwf1]; split
  · let p1 := licmPureFlat as tf
    let rp := Licm.buildRoPlan as.length p1
    let initE := insertTupEnv 0 .empty (Tup.levels as 0)
    have hr := (loopSweepSim_mutual roSweepSim).1 p1 (rp, as.length, initE, (), as.length)
      (CtxTypes.push _ .nil) .nil CtxLevels.nil
      (trieCtxMatch_insertTupEnv .empty (Tup.levels as 0)) hwf1 (_outD_unused := 0)
    let tf2 := roSweepFlat as.length initE rp p1 as.length initE as.length
    have hro : reifyFunc (fun V L xs => roSweep as.length (envInsertTup .empty 0 xs) rp
        (denoteFunc (as := as) p1 V L xs)) = tf2 := by
      dsimp only [reifyFunc, denoteFunc, tf2, roSweepFlat, roSweepSim, initE] at hr ⊢
      rw [← insertTupEnv_eq_envInsertTup]; simpa using hr
    have hwfRo : Func.Wf (fun V L xs => roSweep as.length (envInsertTup .empty 0 xs) rp
        (denoteFunc (as := as) p1 V L xs)) := by
      have hwfF : (denoteFunc (as := as) p1).Wf := Func.wf_of_denote (as := as) p1 rfl
      have h := roSweepFunc_wf hwfF
      rwa [reifyFunc_denoteFunc_eq p1 hwf1] at h
    have hdf2 : (fun V L xs => roSweep as.length (envInsertTup .empty 0 xs) rp
        (denoteFunc (as := as) p1 V L xs)) = denoteFunc (as := as) tf2 := by
      rw [← hro]; exact (Func.renorm_eq_self hwfRo).symm
    change licmPureFlat as tf2 = _
    rw [hdf2]; exact licmPureFlat_eq tf2 (by rw [← hro]; exact PassFlatKit.reifyFunc_wfCheck hwfRo)
  · exact (reifyFunc_denoteFunc_eq (licmPureFlat as tf) hwf1).symm

flat_pass_corollaries licmFlat, Func.licm, Func.licm_wf,
  licmFlat_eq, denoteFunc_licmFlat, licmFlat_wfCheck,
  licmFlatFn, licmFlatFn_toFn, licmFlatFn_wfCheck

end OptFlatLoop
end LeanQbe.T
