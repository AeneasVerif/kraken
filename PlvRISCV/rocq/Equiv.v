(** * Rocq Equivalence Proof: Back-Translated [PlvRISCV] <-> Upstream MIT PLV [riscv-coq]

    Mechanically imports [PlvRISCV.RocqExport] from Lean 4 via [lean4export] +
    [rocq-lean-import] and proves in Rocq (zero [Admitted], zero custom axioms,
    [rocqchk]-verified) that every back-translated type and semantic function
    (for both RV32IM and RV64IM, including [ExecuteM64.v]'s exact 64-bit div/rem
    + [s32] semantics) is extensionally equivalent to [UpstreamSpec].

    Combined with [PlvRISCV/RocqExport.lean] (Lean 4 proof that [RocqExport] =
    [PlvRISCV.execute]) and [PlvRISCV/KrakenBridge.lean] + [PlvRISCV/BridgeExt.lean]
    (Lean 4 proof that [PlvRISCV] <-> [Kraken.RISCV]), this closes the full
    round-trip chain:
      Upstream mit-plv/riscv-coq <-> Back-Translated Lean 4 <-> PlvRISCV <-> Kraken.RISCV.
*)

From Stdlib Require Import ZArith PeanoNat Bool Lia.
From LeanImport Require Import Lean.
From PlvRISCVRocq Require Import UpstreamSpec.

Lean Import "plv_riscv.ndjson".

(** ** Boolean & Natural-Number Bridge: Imported Lean [Nat]/[Bool] <-> Rocq [nat]/[bool]/[Z] *)

Definition bool_of_lean (b : Bool) : bool :=
  match b with
  | Bool_true => true
  | Bool_false => false
  end.

Fixpoint nat_of_lean (n : Nat) : nat :=
  match n with
  | Nat_zero => 0%nat
  | Nat_succ m => S (nat_of_lean m)
  end.

Fixpoint lean_of_nat (n : nat) : Nat :=
  match n with
  | 0%nat => Nat_zero
  | S m => Nat_succ (lean_of_nat m)
  end.

Definition Z_of_lean (n : Nat) : Z := Z.of_nat (nat_of_lean n).

Lemma nat_lean_bijection :
  (forall n, nat_of_lean (lean_of_nat n) = n) /\
  (forall n, lean_of_nat (nat_of_lean n) = n).
Proof.
  split; intro n; induction n; [reflexivity | simpl; f_equal; assumption | reflexivity | simpl; f_equal; assumption].
Qed.

Lemma nat_of_lean_double : forall n : Nat,
  nat_of_lean (double n) = (2 * nat_of_lean n)%nat.
Proof. induction n; simpl; lia. Qed.

Global Opaque double.

Lemma Z_of_lean_zero : Z_of_lean Nat_zero = 0%Z.
Proof. reflexivity. Qed.

Lemma Z_of_lean_succ : forall n : Nat, Z_of_lean (Nat_succ n) = (1 + Z_of_lean n)%Z.
Proof. intro n. unfold Z_of_lean. cbn [nat_of_lean]. lia. Qed.

Lemma Z_of_lean_double : forall n : Nat, Z_of_lean (double n) = (2 * Z_of_lean n)%Z.
Proof. intro n. unfold Z_of_lean. rewrite nat_of_lean_double. lia. Qed.

Lemma Z_of_lean_nonneg : forall n : Nat, (0 <= Z_of_lean n)%Z.
Proof. intro n. unfold Z_of_lean. lia. Qed.

Lemma Nat_add_eq : forall a b : Nat,
  nat_of_lean (Nat_add a b) = (nat_of_lean a + nat_of_lean b)%nat.
Proof.
  intros a b. induction b as [|b IH]; [change (Nat_add a Nat_zero) with a; simpl; lia|].
  change (Nat_add a (Nat_succ b)) with (Nat_succ (Nat_add a b)). simpl. lia.
Qed.

Lemma Nat_pred_eq : forall a : Nat,
  nat_of_lean (Nat_pred a) = Nat.pred (nat_of_lean a).
Proof. destruct a; reflexivity. Qed.

Lemma Nat_sub_eq : forall a b : Nat,
  nat_of_lean (Nat_sub a b) = (nat_of_lean a - nat_of_lean b)%nat.
Proof.
  intros a b. induction b as [|b IH]; [change (Nat_sub a Nat_zero) with a; simpl; lia|].
  change (Nat_sub a (Nat_succ b)) with (Nat_pred (Nat_sub a b)).
  rewrite Nat_pred_eq, IH. simpl. lia.
Qed.

Lemma Nat_mul_eq : forall a b : Nat,
  nat_of_lean (Nat_mul a b) = (nat_of_lean a * nat_of_lean b)%nat.
Proof.
  intros a b. induction b as [|b IH]; [change (Nat_mul a Nat_zero) with Nat_zero; simpl; lia|].
  change (Nat_mul a (Nat_succ b)) with (Nat_add (Nat_mul a b) a).
  rewrite Nat_add_eq, IH. simpl. lia.
Qed.

Lemma Nat_ble_eq : forall a b : Nat,
  bool_of_lean (Nat_ble a b) = Nat.leb (nat_of_lean a) (nat_of_lean b).
Proof.
  induction a as [|a IH]; intros [|b]; try reflexivity.
  change (Nat_ble (Nat_succ a) (Nat_succ b)) with (Nat_ble a b). apply IH.
Qed.

Lemma Nat_beq_eq : forall a b : Nat,
  bool_of_lean (Nat_beq a b) = Nat.eqb (nat_of_lean a) (nat_of_lean b).
Proof.
  induction a as [|a IH]; intros [|b]; try reflexivity.
  change (Nat_beq (Nat_succ a) (Nat_succ b)) with (Nat_beq a b). apply IH.
Qed.

Lemma decide_Nat_le_eq : forall a b : Nat,
  bool_of_lean (Decidable_decide (LE_le_inst1 Nat instLENat a b) (Nat_decLe a b)) =
  Nat.leb (nat_of_lean a) (nat_of_lean b).
Proof. intros a b. exact (Nat_ble_eq a b). Qed.

Lemma decide_Nat_lt_eq : forall a b : Nat,
  bool_of_lean (Decidable_decide (LT_lt_inst1 Nat instLTNat a b) (Nat_decLt a b)) =
  Nat.ltb (nat_of_lean a) (nat_of_lean b).
Proof. intros a b. exact (Nat_ble_eq (Nat_succ a) b). Qed.

Lemma decide_Nat_eq_eq : forall a b : Nat,
  bool_of_lean (Decidable_decide (eq a b) (Nat_decEq a b)) =
  Nat.eqb (nat_of_lean a) (nat_of_lean b).
Proof.
  intros a b. change (Decidable_decide (eq a b) (Nat_decEq a b)) with (Nat_beq a b).
  exact (Nat_beq_eq a b).
Qed.

Lemma ite_Nat_le : forall (A : Type) (a b : Nat) (t f : A),
  ite A (LE_le_inst1 Nat instLENat a b) (Nat_decLe a b) t f =
  if Nat.leb (nat_of_lean a) (nat_of_lean b) then t else f.
Proof.
  intros A a b t f. unfold ite, dite, Nat_decLe.
  pose proof (Nat_ble_eq a b) as H.
  generalize (Nat_decLe__proof_1 a b).
  destruct (Nat_ble a b); intro hp; cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
Qed.

Lemma Nat_div_go_step : forall y hy fuel x hxf,
  Nat_div_go y hy (Nat_succ fuel) x hxf =
  dite Nat (LE_le_inst1 Nat instLENat y x) (Nat_decLe y x)
    (fun h => Nat_add (Nat_div_go y hy fuel (Nat_sub x y)
                (Nat_div_rec_fuel_lemma x y fuel hy h hxf)) 1%Nat)
    (fun _ => 0%Nat).
Proof. reflexivity. Qed.

Lemma Nat_div_go_eq : forall (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y)
  (hy_nat : (1 <= nat_of_lean y)%nat)
  (fuel x : Nat) (hxf : Nat_le (Nat_succ x) fuel)
  (hxf_nat : (nat_of_lean x < nat_of_lean fuel)%nat),
  nat_of_lean (Nat_div_go y hy fuel x hxf) = (nat_of_lean x / nat_of_lean y)%nat.
Proof.
  intros y hy hy_nat fuel. induction fuel as [|fuel IH]; intros x hxf hxf_nat.
  - simpl in hxf_nat. lia.
  - rewrite Nat_div_go_step.
    unfold dite, Nat_decLe, Decidable_decide. cbn [decide].
    pose proof (Nat_ble_eq y x) as Hle.
    generalize (Nat_decLe__proof_1 y x).
    destruct (Nat_ble y x) eqn:Eb; intro hp.
    + cbn [bool_of_lean] in Hle. symmetry in Hle. apply Nat.leb_gt in Hle.
      cbv beta iota delta [Bool_casesOn Bool_recl]. cbn [nat_of_lean].
      symmetry. apply Nat.div_small. exact Hle.
    + cbn [bool_of_lean] in Hle. symmetry in Hle. apply Nat.leb_le in Hle.
      cbv beta iota delta [Bool_casesOn Bool_recl].
      rewrite Nat_add_eq, IH, Nat_sub_eq.
      * simpl in *.
        rewrite Nat.add_comm, <- (Nat.div_add_l 1 (nat_of_lean y) (nat_of_lean x - nat_of_lean y)) by lia.
        f_equal; lia.
      * rewrite Nat_sub_eq. simpl in hxf_nat. lia.
Qed.

Lemma Nat_div_eq : forall a b : Nat,
  nat_of_lean (Nat_div a b) = (nat_of_lean a / nat_of_lean b)%nat.
Proof.
  intros a b. unfold Nat_div, dite, Nat_decLt, Nat_decLe. simpl.
  pose proof (Nat_ble_eq (Nat_succ Nat_zero) b) as Hlt.
  generalize (Nat_decLe__proof_1 (Nat_succ Nat_zero) b).
  destruct (Nat_ble (Nat_succ Nat_zero) b) eqn:Eb; intro hp.
  - cbn [bool_of_lean] in Hlt. symmetry in Hlt. apply Nat.leb_gt in Hlt.
    assert (Hb : nat_of_lean b = 0%nat) by (simpl in *; lia).
    rewrite Hb, Nat.div_0_r. reflexivity.
  - cbn [bool_of_lean] in Hlt. symmetry in Hlt. apply Nat.leb_le in Hlt.
    apply Nat_div_go_eq; [exact Hlt | simpl; lia].
Qed.

Lemma Nat_modCore_go_step : forall y hy fuel x hxf,
  Nat_modCore_go y hy (Nat_succ fuel) x hxf =
  dite Nat (LE_le_inst1 Nat instLENat y x) (Nat_decLe y x)
    (fun h => Nat_modCore_go y hy fuel (Nat_sub x y)
                (Nat_div_rec_fuel_lemma x y fuel hy h hxf))
    (fun _ => x).
Proof. reflexivity. Qed.

Lemma Nat_modCore_go_eq : forall (y : Nat) (hy : Nat_le (Nat_succ Nat_zero) y)
  (hy_nat : (1 <= nat_of_lean y)%nat)
  (fuel x : Nat) (hxf : Nat_le (Nat_succ x) fuel)
  (hxf_nat : (nat_of_lean x < nat_of_lean fuel)%nat),
  nat_of_lean (Nat_modCore_go y hy fuel x hxf) = (nat_of_lean x mod nat_of_lean y)%nat.
Proof.
  intros y hy hy_nat fuel. induction fuel as [|fuel IH]; intros x hxf hxf_nat.
  - simpl in hxf_nat. lia.
  - rewrite Nat_modCore_go_step.
    unfold dite, Nat_decLe, Decidable_decide. cbn [decide].
    pose proof (Nat_ble_eq y x) as Hle.
    generalize (Nat_decLe__proof_1 y x).
    destruct (Nat_ble y x) eqn:Eb; intro hp.
    + cbn [bool_of_lean] in Hle. symmetry in Hle. apply Nat.leb_gt in Hle.
      cbv beta iota delta [Bool_casesOn Bool_recl]. symmetry. apply Nat.mod_small. exact Hle.
    + cbn [bool_of_lean] in Hle. symmetry in Hle. apply Nat.leb_le in Hle.
      cbv beta iota delta [Bool_casesOn Bool_recl].
      rewrite IH, Nat_sub_eq.
      * rewrite <- (Nat.Div0.mod_add (nat_of_lean x - nat_of_lean y) 1 (nat_of_lean y)).
        f_equal; lia.
      * rewrite Nat_sub_eq. simpl in hxf_nat. lia.
Qed.

Lemma Nat_modCore_eq : forall a b : Nat,
  nat_of_lean (Nat_modCore a b) = (nat_of_lean a mod nat_of_lean b)%nat.
Proof.
  intros a b. unfold Nat_modCore, dite, Nat_decLt, Nat_decLe. simpl.
  pose proof (Nat_ble_eq (Nat_succ Nat_zero) b) as Hlt.
  generalize (Nat_decLe__proof_1 (Nat_succ Nat_zero) b).
  destruct (Nat_ble (Nat_succ Nat_zero) b) eqn:Eb; intro hp.
  - cbn [bool_of_lean] in Hlt. symmetry in Hlt. apply Nat.leb_gt in Hlt.
    assert (Hb : nat_of_lean b = 0%nat) by (simpl in *; lia).
    rewrite Hb, Nat.mod_0_r. reflexivity.
  - cbn [bool_of_lean] in Hlt. symmetry in Hlt. apply Nat.leb_le in Hlt.
    apply Nat_modCore_go_eq; [exact Hlt | simpl; lia].
Qed.

Lemma Nat_mod_eq : forall a b : Nat,
  nat_of_lean (Nat_mod a b) = (nat_of_lean a mod nat_of_lean b)%nat.
Proof.
  intros [|a] b.
  - change (Nat_mod Nat_zero b) with Nat_zero. simpl.
    destruct (nat_of_lean b); [reflexivity | symmetry; apply Nat.Div0.mod_0_l].
  - change (Nat_mod (Nat_succ a) b) with
      (ite Nat (LE_le_inst1 Nat instLENat b (Nat_succ a)) (Nat_decLe b (Nat_succ a))
        (Nat_modCore (Nat_succ a) b) (Nat_succ a)).
    rewrite ite_Nat_le.
    destruct (Nat.leb (nat_of_lean b) (nat_of_lean (Nat_succ a))) eqn:E.
    + apply Nat_modCore_eq.
    + apply Nat.leb_gt in E. symmetry. apply Nat.mod_small. exact E.
Qed.

Lemma Nat_shiftLeft_eq : forall n a : Nat,
  nat_of_lean (Nat_shiftLeft a n) = (nat_of_lean a * 2 ^ nat_of_lean n)%nat.
Proof.
  induction n as [|n IH]; intro a.
  - change (Nat_shiftLeft a Nat_zero) with a. simpl. lia.
  - change (Nat_shiftLeft a (Nat_succ n)) with
      (Nat_shiftLeft (Nat_mul (Nat_succ (Nat_succ Nat_zero)) a) n).
    rewrite IH, Nat_mul_eq. simpl. lia.
Qed.

Lemma Nat_shiftRight_eq : forall n a : Nat,
  nat_of_lean (Nat_shiftRight a n) = (nat_of_lean a / 2 ^ nat_of_lean n)%nat.
Proof.
  induction n as [|n IH]; intro a.
  - change (Nat_shiftRight a Nat_zero) with a. cbn [nat_of_lean Nat.pow].
    rewrite Nat.div_1_r. reflexivity.
  - change (Nat_shiftRight a (Nat_succ n)) with
      (Nat_div (Nat_shiftRight a n) (Nat_succ (Nat_succ Nat_zero))).
    rewrite Nat_div_eq, IH. cbn [nat_of_lean Nat.pow].
    rewrite Nat.Div0.div_div. f_equal. lia.
Qed.

Lemma Z_of_lean_add : forall a b : Nat,
  Z_of_lean (Nat_add a b) = (Z_of_lean a + Z_of_lean b)%Z.
Proof. intros a b. unfold Z_of_lean. rewrite Nat_add_eq, Nat2Z.inj_add. reflexivity. Qed.

Lemma Z_of_lean_sub : forall a b : Nat,
  (Z_of_lean b <= Z_of_lean a)%Z ->
  Z_of_lean (Nat_sub a b) = (Z_of_lean a - Z_of_lean b)%Z.
Proof. intros a b H. unfold Z_of_lean in *. rewrite Nat_sub_eq, Nat2Z.inj_sub by lia. reflexivity. Qed.

Lemma Z_of_lean_mul : forall a b : Nat,
  Z_of_lean (Nat_mul a b) = (Z_of_lean a * Z_of_lean b)%Z.
Proof. intros a b. unfold Z_of_lean. rewrite Nat_mul_eq, Nat2Z.inj_mul. reflexivity. Qed.

Lemma Z_of_lean_div : forall a b : Nat,
  Z_of_lean (Nat_div a b) = (Z_of_lean a / Z_of_lean b)%Z.
Proof. intros a b. unfold Z_of_lean. rewrite Nat_div_eq, Nat2Z.inj_div. reflexivity. Qed.

Lemma Z_of_lean_mod : forall a b : Nat,
  Z_of_lean (Nat_mod a b) = (Z_of_lean a mod Z_of_lean b)%Z.
Proof. intros a b. unfold Z_of_lean. rewrite Nat_mod_eq, Nat2Z.inj_mod. reflexivity. Qed.

Lemma Z_of_lean_shiftLeft : forall a n : Nat,
  Z_of_lean (Nat_shiftLeft a n) = (Z_of_lean a * 2 ^ Z_of_lean n)%Z.
Proof. intros a n. unfold Z_of_lean. rewrite Nat_shiftLeft_eq, Nat2Z.inj_mul, Nat2Z.inj_pow. reflexivity. Qed.

Lemma Z_of_lean_shiftRight : forall a n : Nat,
  Z_of_lean (Nat_shiftRight a n) = (Z_of_lean a / 2 ^ Z_of_lean n)%Z.
Proof. intros a n. unfold Z_of_lean. rewrite Nat_shiftRight_eq, Nat2Z.inj_div, Nat2Z.inj_pow. reflexivity. Qed.

Lemma Nat_ble_Z : forall a b : Nat,
  bool_of_lean (Nat_ble a b) = Z.leb (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. rewrite Nat_ble_eq. unfold Z_of_lean.
  destruct (Nat.leb (nat_of_lean a) (nat_of_lean b)) eqn:E;
    [apply Nat.leb_le in E; symmetry; apply Z.leb_le; lia
    | apply Nat.leb_gt in E; symmetry; apply Z.leb_gt; lia].
Qed.

Lemma Nat_beq_Z : forall a b : Nat,
  bool_of_lean (Nat_beq a b) = Z.eqb (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. rewrite Nat_beq_eq. unfold Z_of_lean.
  destruct (Nat.eqb (nat_of_lean a) (nat_of_lean b)) eqn:E;
    [apply Nat.eqb_eq in E; symmetry; apply Z.eqb_eq; lia
    | apply Nat.eqb_neq in E; symmetry; apply Z.eqb_neq; lia].
Qed.

Lemma ite_Nat_le_Z : forall (A : Type) (a b : Nat) (t f : A),
  ite A (LE_le_inst1 Nat instLENat a b) (Nat_decLe a b) t f =
  if Z.leb (Z_of_lean a) (Z_of_lean b) then t else f.
Proof. intros A a b t f. rewrite ite_Nat_le, <- Nat_ble_eq, Nat_ble_Z. reflexivity. Qed.

Lemma decide_Nat_le_Z : forall a b : Nat,
  bool_of_lean (Decidable_decide (LE_le_inst1 Nat instLENat a b) (Nat_decLe a b)) =
  Z.leb (Z_of_lean a) (Z_of_lean b).
Proof. intros a b. rewrite decide_Nat_le_eq, <- Nat_ble_eq, Nat_ble_Z. reflexivity. Qed.

Lemma decide_Nat_lt_Z : forall a b : Nat,
  bool_of_lean (Decidable_decide (LT_lt_inst1 Nat instLTNat a b) (Nat_decLt a b)) =
  Z.ltb (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. rewrite decide_Nat_lt_eq. unfold Z_of_lean.
  destruct (Nat.ltb (nat_of_lean a) (nat_of_lean b)) eqn:E;
    [apply Nat.ltb_lt in E; symmetry; apply Z.ltb_lt; lia
    | apply Nat.ltb_ge in E; symmetry; apply Z.ltb_ge; lia].
Qed.

Lemma decide_Nat_eq_Z : forall a b : Nat,
  bool_of_lean (Decidable_decide (eq a b) (Nat_decEq a b)) =
  Z.eqb (Z_of_lean a) (Z_of_lean b).
Proof. intros a b. rewrite decide_Nat_eq_eq, <- Nat_beq_eq, Nat_beq_Z. reflexivity. Qed.

Lemma decide_not_eq_nat : forall a b : Nat,
  bool_of_lean (Decidable_decide (Not (eq a b)) (instDecidableNot (eq a b) (Nat_decEq a b))) =
  negb (Z.eqb (Z_of_lean a) (Z_of_lean b)).
Proof.
  intros a b. pose proof (Nat_beq_Z a b) as Heq.
  unfold Decidable_decide, instDecidableNot, Nat_decEq. cbn [decide].
  generalize (Nat_decEq__proof_1 a b).
  destruct (Nat_beq a b); intro hp; cbn [bool_of_lean] in Heq; rewrite <- Heq; reflexivity.
Qed.

Lemma ite_bool_eq_true : forall (A : Type) (b : Bool) (t f : A),
  ite A (eq b Bool_true) (Bool_decEq b Bool_true) t f =
  match b with Bool_true => t | Bool_false => f end.
Proof. intros A [] t f; reflexivity. Qed.

Lemma beq_bool_eval : forall x y : Bool,
  BEq_beq_inst1 Bool (instBEqOfDecidableEq_inst1 Bool Bool_decEq) x y =
  match x, y with
  | Bool_true, Bool_true => Bool_true
  | Bool_false, Bool_false => Bool_true
  | _, _ => Bool_false
  end.
Proof. intros [] []; reflexivity. Qed.

Lemma beq_nat_eval : forall x y : Nat,
  BEq_beq_inst1 Nat (instBEqOfDecidableEq_inst1 Nat Nat_decEq) x y = Nat_beq x y.
Proof. reflexivity. Qed.

Ltac lean_ops :=
  cbv beta iota delta [HAdd_hAdd_inst7 instHAdd_inst1 instAddNat Add_add_inst1
                       HSub_hSub_inst7 instHSub_inst1 instSubNat Sub_sub_inst1
                       HMul_hMul_inst7 instHMul_inst1 instMulNat Mul_mul_inst1
                       HDiv_hDiv_inst7 instHDiv_inst1 Nat_instDiv Div_div_inst1
                       HMod_hMod_inst7 instHMod_inst1 Nat_instMod Mod_mod_inst1
                       OfNat_ofNat_inst1 instOfNatNat];
  cbn [hAdd0 add0 hSub0 sub0 hMul0 mul0 hDiv0 div0 hMod0 mod0 ofNat0];
  cbv beta.

Ltac lean_bool :=
  rewrite ?beq_bool_eval, ?beq_nat_eval, ?ite_bool_eq_true.

Ltac eval_one_lean_const c :=
  let rhs := fresh "rhs" in
  let H := fresh "Hc" in
  evar (rhs : Z);
  assert (H : Z_of_lean c = rhs) by
    (repeat (rewrite Z_of_lean_double || rewrite Z_of_lean_succ || rewrite Z_of_lean_zero);
     rewrite ?Z.add_0_r, ?Z.mul_1_l;
     cbv [Z.add Z.mul Pos.mul Pos.add Pos.add_carry Pos.succ];
     subst rhs; reflexivity);
  rewrite H; clear H; subst rhs.

Ltac eval_lean_const :=
  repeat match goal with
  | |- context [Z_of_lean (double ?x)] => eval_one_lean_const (double x)
  | |- context [Z_of_lean (Nat_succ ?x)] => eval_one_lean_const (Nat_succ x)
  | |- context [Z_of_lean Nat_zero] => rewrite Z_of_lean_zero
  end.

(** ** Width Parameter Lemmas ([maxW], [halfW], [bitsW]) *)

Local Open Scope Z_scope.

Lemma Z_of_lean_maxW : forall is64 : Bool,
  Z_of_lean (PlvRISCV_RocqExport_maxW is64) = width_mod (bool_of_lean is64).
Proof.
  intros []; unfold PlvRISCV_RocqExport_maxW, width_mod; lean_bool; lean_ops;
    rewrite ?Z_of_lean_mul; eval_lean_const; reflexivity.
Qed.

Lemma Z_of_lean_halfW : forall is64 : Bool,
  Z_of_lean (PlvRISCV_RocqExport_halfW is64) = width_half (bool_of_lean is64).
Proof.
  intros []; unfold PlvRISCV_RocqExport_halfW, width_half; lean_bool; lean_ops;
    rewrite ?Z_of_lean_mul; eval_lean_const; reflexivity.
Qed.

Lemma Z_of_lean_bitsW : forall is64 : Bool,
  Z_of_lean (PlvRISCV_RocqExport_bitsW is64) = width_bits (bool_of_lean is64).
Proof.
  intros []; unfold PlvRISCV_RocqExport_bitsW, width_bits; lean_bool; lean_ops;
    eval_lean_const; reflexivity.
Qed.

Local Strategy opaque [PlvRISCV_RocqExport_maxW PlvRISCV_RocqExport_halfW PlvRISCV_RocqExport_bitsW double].

Lemma width_facts : forall b : bool,
  width_mod b = 2 ^ width_bits b /\
  width_mod b = 2 * width_half b /\
  0 < width_half b /\
  0 < width_mod b /\
  0 < width_bits b.
Proof. intros []; unfold width_mod, width_half, width_bits; repeat split; lia. Qed.

(** ** Bitwise Bridge: [bitwiseAux] <-> [Z.land] / [Z.lor] / [Z.lxor] *)

Lemma bitwiseAux_step : forall f k a b,
  PlvRISCV_RocqExport_bitwiseAux f (Nat_succ k) a b =
  Nat_add
    (ite Nat (eq (f (Decidable_decide (eq (Nat_mod a 2%Nat) 1%Nat) (Nat_decEq (Nat_mod a 2%Nat) 1%Nat))
                    (Decidable_decide (eq (Nat_mod b 2%Nat) 1%Nat) (Nat_decEq (Nat_mod b 2%Nat) 1%Nat)))
                 Bool_true)
             (Bool_decEq _ Bool_true) 1%Nat 0%Nat)
    (Nat_mul 2%Nat (PlvRISCV_RocqExport_bitwiseAux f k (Nat_div a 2%Nat) (Nat_div b 2%Nat))).
Proof. reflexivity. Qed.

Lemma bitwiseAux_testbit : forall (f : Bool -> Bool -> Bool) (g : bool -> bool -> bool),
  (forall x y, bool_of_lean (f x y) = g (bool_of_lean x) (bool_of_lean y)) ->
  forall (k a b : Nat) (i : Z),
  0 <= i ->
  Z.testbit (Z_of_lean (PlvRISCV_RocqExport_bitwiseAux f k a b)) i =
  if i <? Z_of_lean k
  then g (Z.testbit (Z_of_lean a) i) (Z.testbit (Z_of_lean b) i)
  else false.
Proof.
  intros f g Hfg k. induction k as [|k IH]; intros a b i Hi.
  - change (PlvRISCV_RocqExport_bitwiseAux f Nat_zero a b) with Nat_zero.
    rewrite Z_of_lean_zero.
    replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    apply Z.testbit_0_l.
  - rewrite bitwiseAux_step, Z_of_lean_add, Z_of_lean_mul.
    set (bit := f (Decidable_decide (eq (Nat_mod a 2%Nat) 1%Nat) (Nat_decEq (Nat_mod a 2%Nat) 1%Nat))
                  (Decidable_decide (eq (Nat_mod b 2%Nat) 1%Nat) (Nat_decEq (Nat_mod b 2%Nat) 1%Nat))).
    assert (Hbit : bool_of_lean bit = g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)).
    { unfold bit. rewrite Hfg, decide_Nat_eq_Z, decide_Nat_eq_Z, Z_of_lean_mod, Z_of_lean_mod.
      eval_lean_const.
      f_equal;
      [ rewrite Z.bit0_odd; pose proof (Z_of_lean_nonneg a);
        destruct (Z_of_lean a mod 2 =? 1) eqn:Ea;
        [ apply Z.eqb_eq in Ea; symmetry; apply Z.odd_spec; exists (Z_of_lean a / 2);
          pose proof (Z.div_mod (Z_of_lean a) 2 ltac:(lia)); lia
        | apply Z.eqb_neq in Ea; destruct (Z.odd (Z_of_lean a)) eqn:Eo; [|reflexivity];
          apply Z.odd_spec in Eo; destruct Eo as [q Hq];
          assert (Hmod : Z_of_lean a mod 2 = 1) by (rewrite Hq, Z.add_comm, Z.mul_comm, Z.mod_add by lia; reflexivity);
          lia ]
      | rewrite Z.bit0_odd; pose proof (Z_of_lean_nonneg b);
        destruct (Z_of_lean b mod 2 =? 1) eqn:Eb;
        [ apply Z.eqb_eq in Eb; symmetry; apply Z.odd_spec; exists (Z_of_lean b / 2);
          pose proof (Z.div_mod (Z_of_lean b) 2 ltac:(lia)); lia
        | apply Z.eqb_neq in Eb; destruct (Z.odd (Z_of_lean b)) eqn:Eo; [|reflexivity];
          apply Z.odd_spec in Eo; destruct Eo as [q Hq];
          assert (Hmod : Z_of_lean b mod 2 = 1) by (rewrite Hq, Z.add_comm, Z.mul_comm, Z.mod_add by lia; reflexivity);
          lia ] ]. }
    rewrite ite_bool_eq_true.
    assert (Hc : Z_of_lean (match bit with Bool_false => 0%Nat | Bool_true => 1%Nat end) =
                 if bool_of_lean bit then 1 else 0).
    { destruct bit; reflexivity. }
    rewrite Hc, Hbit.
    change (Z_of_lean 2%Nat) with 2.
    set (rest := PlvRISCV_RocqExport_bitwiseAux f k (Nat_div a 2%Nat) (Nat_div b 2%Nat)).
    pose proof (Z_of_lean_nonneg rest) as Hrest.
    pose proof (Z_of_lean_nonneg k) as Hk.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Z_of_lean_succ.
      replace (0 <? 1 + Z_of_lean k) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z.bit0_odd.
      destruct (g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)).
      * apply Z.odd_spec. exists (Z_of_lean rest). lia.
      * destruct (Z.odd (0 + 2 * Z_of_lean rest)) eqn:Eo; [|reflexivity].
        apply Z.odd_spec in Eo. destruct Eo as [q Hq]. lia.
    + replace i with (Z.succ (i - 1)) by lia.
      assert (Hlhs : Z.testbit ((if g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)
                                 then 1 else 0) + 2 * Z_of_lean rest) (Z.succ (i - 1)) =
                     Z.testbit (Z_of_lean rest) (i - 1)).
      { destruct (g _ _);
        [ replace (1 + 2 * Z_of_lean rest) with (2 * Z_of_lean rest + 1) by lia;
          apply Z.testbit_odd_succ; lia
        | replace (0 + 2 * Z_of_lean rest) with (2 * Z_of_lean rest) by lia;
          apply Z.testbit_even_succ; lia ]. }
      rewrite Hlhs. unfold rest. rewrite IH by lia.
      rewrite Z_of_lean_div, Z_of_lean_div.
      change (Z_of_lean 2%Nat) with (2 ^ 1).
      rewrite <- !Z.shiftr_div_pow2 by lia.
      rewrite !Z.shiftr_spec by lia.
      replace (i - 1 + 1) with (Z.succ (i - 1)) by lia.
      rewrite Z_of_lean_succ.
      replace (Z.succ (i - 1) <? 1 + Z_of_lean k) with (i - 1 <? Z_of_lean k) by
        (destruct (i - 1 <? Z_of_lean k) eqn:E;
         [ apply Z.ltb_lt in E; symmetry; apply Z.ltb_lt; lia
         | apply Z.ltb_ge in E; symmetry; apply Z.ltb_ge; lia ]).
      reflexivity.
Qed.

(** ** Inductive Type Bijections (All 7 Exported Enumerations) *)

Definition tr_iset (s : PlvRISCV_InstructionSet) : UpstreamSpec.InstructionSet :=
  match s with
  | PlvRISCV_InstructionSet_RV32I => RV32I | PlvRISCV_InstructionSet_RV32IM => RV32IM
  | PlvRISCV_InstructionSet_RV32IA => RV32IA | PlvRISCV_InstructionSet_RV32IMA => RV32IMA
  | PlvRISCV_InstructionSet_RV32IF => RV32IF | PlvRISCV_InstructionSet_RV32IMF => RV32IMF
  | PlvRISCV_InstructionSet_RV32IAF => RV32IAF | PlvRISCV_InstructionSet_RV32IMAF => RV32IMAF
  | PlvRISCV_InstructionSet_RV64I => RV64I | PlvRISCV_InstructionSet_RV64IM => RV64IM
  | PlvRISCV_InstructionSet_RV64IA => RV64IA | PlvRISCV_InstructionSet_RV64IMA => RV64IMA
  | PlvRISCV_InstructionSet_RV64IF => RV64IF | PlvRISCV_InstructionSet_RV64IMF => RV64IMF
  | PlvRISCV_InstructionSet_RV64IAF => RV64IAF | PlvRISCV_InstructionSet_RV64IMAF => RV64IMAF
  end.

Definition tr_iset_inv (s : UpstreamSpec.InstructionSet) : PlvRISCV_InstructionSet :=
  match s with
  | RV32I => PlvRISCV_InstructionSet_RV32I | RV32IM => PlvRISCV_InstructionSet_RV32IM
  | RV32IA => PlvRISCV_InstructionSet_RV32IA | RV32IMA => PlvRISCV_InstructionSet_RV32IMA
  | RV32IF => PlvRISCV_InstructionSet_RV32IF | RV32IMF => PlvRISCV_InstructionSet_RV32IMF
  | RV32IAF => PlvRISCV_InstructionSet_RV32IAF | RV32IMAF => PlvRISCV_InstructionSet_RV32IMAF
  | RV64I => PlvRISCV_InstructionSet_RV64I | RV64IM => PlvRISCV_InstructionSet_RV64IM
  | RV64IA => PlvRISCV_InstructionSet_RV64IA | RV64IMA => PlvRISCV_InstructionSet_RV64IMA
  | RV64IF => PlvRISCV_InstructionSet_RV64IF | RV64IMF => PlvRISCV_InstructionSet_RV64IMF
  | RV64IAF => PlvRISCV_InstructionSet_RV64IAF | RV64IMAF => PlvRISCV_InstructionSet_RV64IMAF
  end.

Theorem iset_bijection :
  (forall s, tr_iset_inv (tr_iset s) = s) /\ (forall s, tr_iset (tr_iset_inv s) = s).
Proof. split; intros []; reflexivity. Qed.

Definition tr_priv (p : PlvRISCV_PrivMode) : UpstreamSpec.PrivMode :=
  match p with
  | PlvRISCV_PrivMode_User => User
  | PlvRISCV_PrivMode_Supervisor => Supervisor
  | PlvRISCV_PrivMode_Machine => Machine
  end.

Definition tr_priv_inv (p : UpstreamSpec.PrivMode) : PlvRISCV_PrivMode :=
  match p with
  | User => PlvRISCV_PrivMode_User
  | Supervisor => PlvRISCV_PrivMode_Supervisor
  | Machine => PlvRISCV_PrivMode_Machine
  end.

Theorem priv_bijection :
  (forall p, tr_priv_inv (tr_priv p) = p) /\ (forall p, tr_priv (tr_priv_inv p) = p).
Proof. split; intros []; reflexivity. Qed.

Definition tr_access (a : PlvRISCV_AccessType) : UpstreamSpec.AccessType :=
  match a with
  | PlvRISCV_AccessType_Instr => Instr
  | PlvRISCV_AccessType_Load => Load
  | PlvRISCV_AccessType_Store => Store
  end.

Definition tr_access_inv (a : UpstreamSpec.AccessType) : PlvRISCV_AccessType :=
  match a with
  | Instr => PlvRISCV_AccessType_Instr
  | Load => PlvRISCV_AccessType_Load
  | Store => PlvRISCV_AccessType_Store
  end.

Theorem access_bijection :
  (forall a, tr_access_inv (tr_access a) = a) /\ (forall a, tr_access (tr_access_inv a) = a).
Proof. split; intros []; reflexivity. Qed.

Definition tr_source (s : PlvRISCV_SourceType) : UpstreamSpec.SourceType :=
  match s with
  | PlvRISCV_SourceType_VirtualMemory => VirtualMemory
  | PlvRISCV_SourceType_Fetch => Fetch
  | PlvRISCV_SourceType_Execute => Execute
  end.

Definition tr_source_inv (s : UpstreamSpec.SourceType) : PlvRISCV_SourceType :=
  match s with
  | VirtualMemory => PlvRISCV_SourceType_VirtualMemory
  | Fetch => PlvRISCV_SourceType_Fetch
  | Execute => PlvRISCV_SourceType_Execute
  end.

Theorem source_bijection :
  (forall s, tr_source_inv (tr_source s) = s) /\ (forall s, tr_source (tr_source_inv s) = s).
Proof. split; intros []; reflexivity. Qed.

Definition tr_alu_op (op : PlvRISCV_RocqExport_PlvAluOp) : UpstreamSpec.plv_alu_op :=
  match op with
  | PlvRISCV_RocqExport_PlvAluOp_Lui => Lui | PlvRISCV_RocqExport_PlvAluOp_Auipc => Auipc
  | PlvRISCV_RocqExport_PlvAluOp_Addi => Addi | PlvRISCV_RocqExport_PlvAluOp_Slti => Slti
  | PlvRISCV_RocqExport_PlvAluOp_Sltiu => Sltiu | PlvRISCV_RocqExport_PlvAluOp_Xori => Xori
  | PlvRISCV_RocqExport_PlvAluOp_Ori => Ori | PlvRISCV_RocqExport_PlvAluOp_Andi => Andi
  | PlvRISCV_RocqExport_PlvAluOp_Slli => Slli | PlvRISCV_RocqExport_PlvAluOp_Srli => Srli
  | PlvRISCV_RocqExport_PlvAluOp_Srai => Srai | PlvRISCV_RocqExport_PlvAluOp_Add => UpstreamSpec.Add
  | PlvRISCV_RocqExport_PlvAluOp_Sub => UpstreamSpec.Sub | PlvRISCV_RocqExport_PlvAluOp_Sll => Sll
  | PlvRISCV_RocqExport_PlvAluOp_Slt => Slt | PlvRISCV_RocqExport_PlvAluOp_Sltu => Sltu
  | PlvRISCV_RocqExport_PlvAluOp_Xor => Xor | PlvRISCV_RocqExport_PlvAluOp_Srl => Srl
  | PlvRISCV_RocqExport_PlvAluOp_Sra => Sra | PlvRISCV_RocqExport_PlvAluOp_Or => UpstreamSpec.Or
  | PlvRISCV_RocqExport_PlvAluOp_And => UpstreamSpec.And | PlvRISCV_RocqExport_PlvAluOp_Addiw => Addiw
  | PlvRISCV_RocqExport_PlvAluOp_Slliw => Slliw | PlvRISCV_RocqExport_PlvAluOp_Srliw => Srliw
  | PlvRISCV_RocqExport_PlvAluOp_Sraiw => Sraiw | PlvRISCV_RocqExport_PlvAluOp_Addw => Addw
  | PlvRISCV_RocqExport_PlvAluOp_Subw => Subw | PlvRISCV_RocqExport_PlvAluOp_Sllw => Sllw
  | PlvRISCV_RocqExport_PlvAluOp_Srlw => Srlw | PlvRISCV_RocqExport_PlvAluOp_Sraw => Sraw
  | PlvRISCV_RocqExport_PlvAluOp_Mul => UpstreamSpec.Mul | PlvRISCV_RocqExport_PlvAluOp_Mulh => Mulh
  | PlvRISCV_RocqExport_PlvAluOp_Mulhsu => Mulhsu | PlvRISCV_RocqExport_PlvAluOp_Mulhu => Mulhu
  | PlvRISCV_RocqExport_PlvAluOp_Div => UpstreamSpec.Div | PlvRISCV_RocqExport_PlvAluOp_Divu => Divu
  | PlvRISCV_RocqExport_PlvAluOp_Rem => Rem | PlvRISCV_RocqExport_PlvAluOp_Remu => Remu
  | PlvRISCV_RocqExport_PlvAluOp_Mulw => Mulw | PlvRISCV_RocqExport_PlvAluOp_Divw => Divw
  | PlvRISCV_RocqExport_PlvAluOp_Divuw => Divuw | PlvRISCV_RocqExport_PlvAluOp_Remw => Remw
  | PlvRISCV_RocqExport_PlvAluOp_Remuw => Remuw
  end.

Definition tr_alu_op_inv (op : UpstreamSpec.plv_alu_op) : PlvRISCV_RocqExport_PlvAluOp :=
  match op with
  | Lui => PlvRISCV_RocqExport_PlvAluOp_Lui | Auipc => PlvRISCV_RocqExport_PlvAluOp_Auipc
  | Addi => PlvRISCV_RocqExport_PlvAluOp_Addi | Slti => PlvRISCV_RocqExport_PlvAluOp_Slti
  | Sltiu => PlvRISCV_RocqExport_PlvAluOp_Sltiu | Xori => PlvRISCV_RocqExport_PlvAluOp_Xori
  | Ori => PlvRISCV_RocqExport_PlvAluOp_Ori | Andi => PlvRISCV_RocqExport_PlvAluOp_Andi
  | Slli => PlvRISCV_RocqExport_PlvAluOp_Slli | Srli => PlvRISCV_RocqExport_PlvAluOp_Srli
  | Srai => PlvRISCV_RocqExport_PlvAluOp_Srai | UpstreamSpec.Add => PlvRISCV_RocqExport_PlvAluOp_Add
  | UpstreamSpec.Sub => PlvRISCV_RocqExport_PlvAluOp_Sub | Sll => PlvRISCV_RocqExport_PlvAluOp_Sll
  | Slt => PlvRISCV_RocqExport_PlvAluOp_Slt | Sltu => PlvRISCV_RocqExport_PlvAluOp_Sltu
  | Xor => PlvRISCV_RocqExport_PlvAluOp_Xor | Srl => PlvRISCV_RocqExport_PlvAluOp_Srl
  | Sra => PlvRISCV_RocqExport_PlvAluOp_Sra | UpstreamSpec.Or => PlvRISCV_RocqExport_PlvAluOp_Or
  | UpstreamSpec.And => PlvRISCV_RocqExport_PlvAluOp_And | Addiw => PlvRISCV_RocqExport_PlvAluOp_Addiw
  | Slliw => PlvRISCV_RocqExport_PlvAluOp_Slliw | Srliw => PlvRISCV_RocqExport_PlvAluOp_Srliw
  | Sraiw => PlvRISCV_RocqExport_PlvAluOp_Sraiw | Addw => PlvRISCV_RocqExport_PlvAluOp_Addw
  | Subw => PlvRISCV_RocqExport_PlvAluOp_Subw | Sllw => PlvRISCV_RocqExport_PlvAluOp_Sllw
  | Srlw => PlvRISCV_RocqExport_PlvAluOp_Srlw | Sraw => PlvRISCV_RocqExport_PlvAluOp_Sraw
  | UpstreamSpec.Mul => PlvRISCV_RocqExport_PlvAluOp_Mul | Mulh => PlvRISCV_RocqExport_PlvAluOp_Mulh
  | Mulhsu => PlvRISCV_RocqExport_PlvAluOp_Mulhsu | Mulhu => PlvRISCV_RocqExport_PlvAluOp_Mulhu
  | UpstreamSpec.Div => PlvRISCV_RocqExport_PlvAluOp_Div | Divu => PlvRISCV_RocqExport_PlvAluOp_Divu
  | Rem => PlvRISCV_RocqExport_PlvAluOp_Rem | Remu => PlvRISCV_RocqExport_PlvAluOp_Remu
  | Mulw => PlvRISCV_RocqExport_PlvAluOp_Mulw | Divw => PlvRISCV_RocqExport_PlvAluOp_Divw
  | Divuw => PlvRISCV_RocqExport_PlvAluOp_Divuw | Remw => PlvRISCV_RocqExport_PlvAluOp_Remw
  | Remuw => PlvRISCV_RocqExport_PlvAluOp_Remuw
  end.

Theorem alu_op_bijection :
  (forall op, tr_alu_op_inv (tr_alu_op op) = op) /\ (forall op, tr_alu_op (tr_alu_op_inv op) = op).
Proof. split; intros []; reflexivity. Qed.

Definition tr_branch_op (op : PlvRISCV_RocqExport_PlvBranchOp) : UpstreamSpec.plv_branch_op :=
  match op with
  | PlvRISCV_RocqExport_PlvBranchOp_Beq => Beq | PlvRISCV_RocqExport_PlvBranchOp_Bne => Bne
  | PlvRISCV_RocqExport_PlvBranchOp_Blt => Blt | PlvRISCV_RocqExport_PlvBranchOp_Bge => Bge
  | PlvRISCV_RocqExport_PlvBranchOp_Bltu => Bltu | PlvRISCV_RocqExport_PlvBranchOp_Bgeu => Bgeu
  end.

Definition tr_branch_op_inv (op : UpstreamSpec.plv_branch_op) : PlvRISCV_RocqExport_PlvBranchOp :=
  match op with
  | Beq => PlvRISCV_RocqExport_PlvBranchOp_Beq | Bne => PlvRISCV_RocqExport_PlvBranchOp_Bne
  | Blt => PlvRISCV_RocqExport_PlvBranchOp_Blt | Bge => PlvRISCV_RocqExport_PlvBranchOp_Bge
  | Bltu => PlvRISCV_RocqExport_PlvBranchOp_Bltu | Bgeu => PlvRISCV_RocqExport_PlvBranchOp_Bgeu
  end.

Theorem branch_op_bijection :
  (forall op, tr_branch_op_inv (tr_branch_op op) = op) /\
  (forall op, tr_branch_op (tr_branch_op_inv op) = op).
Proof. split; intros []; reflexivity. Qed.

Definition tr_load_op (op : PlvRISCV_RocqExport_PlvLoadOp) : UpstreamSpec.plv_load_op :=
  match op with
  | PlvRISCV_RocqExport_PlvLoadOp_Lb => Lb | PlvRISCV_RocqExport_PlvLoadOp_Lh => Lh
  | PlvRISCV_RocqExport_PlvLoadOp_Lw => Lw | PlvRISCV_RocqExport_PlvLoadOp_Lbu => Lbu
  | PlvRISCV_RocqExport_PlvLoadOp_Lhu => Lhu | PlvRISCV_RocqExport_PlvLoadOp_Lwu => Lwu
  | PlvRISCV_RocqExport_PlvLoadOp_Ld => Ld
  end.

Definition tr_load_op_inv (op : UpstreamSpec.plv_load_op) : PlvRISCV_RocqExport_PlvLoadOp :=
  match op with
  | Lb => PlvRISCV_RocqExport_PlvLoadOp_Lb | Lh => PlvRISCV_RocqExport_PlvLoadOp_Lh
  | Lw => PlvRISCV_RocqExport_PlvLoadOp_Lw | Lbu => PlvRISCV_RocqExport_PlvLoadOp_Lbu
  | Lhu => PlvRISCV_RocqExport_PlvLoadOp_Lhu | Lwu => PlvRISCV_RocqExport_PlvLoadOp_Lwu
  | Ld => PlvRISCV_RocqExport_PlvLoadOp_Ld
  end.

Theorem load_op_bijection :
  (forall op, tr_load_op_inv (tr_load_op op) = op) /\
  (forall op, tr_load_op (tr_load_op_inv op) = op).
Proof. split; intros []; reflexivity. Qed.

(** ** Per-Operation Equivalence Proofs (Parametric over RV32 & RV64) *)

Lemma equiv_modW : forall is64 a,
  Z_of_lean (PlvRISCV_RocqExport_modW is64 a) = regToZ_unsigned (bool_of_lean is64) (Z_of_lean a).
Proof.
  intros is64 a. unfold PlvRISCV_RocqExport_modW, regToZ_unsigned.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_maxW. reflexivity.
Qed.

Lemma isNegW_eq : forall is64 a,
  bool_of_lean (PlvRISCV_RocqExport_isNegW is64 a) = (regToZ_signed (bool_of_lean is64) (Z_of_lean a) <? 0).
Proof.
  intros is64 a. unfold PlvRISCV_RocqExport_isNegW. lean_ops.
  rewrite decide_Nat_le_Z, Z_of_lean_mod, Z_of_lean_halfW, Z_of_lean_maxW.
  unfold regToZ_signed, regToZ_unsigned.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  assert (Hmod : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
    by (apply Z.mod_pos_bound; lia).
  destruct (width_half (bool_of_lean is64) <=? Z_of_lean a mod width_mod (bool_of_lean is64)) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E];
    destruct (Z_of_lean a mod width_mod (bool_of_lean is64) <? width_half (bool_of_lean is64)) eqn:E2;
    [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2 | apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2];
    lia.
Qed.

Lemma absW_eq : forall is64 a,
  Z_of_lean (PlvRISCV_RocqExport_absW is64 a) = Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean a)).
Proof.
  intros is64 a. unfold PlvRISCV_RocqExport_absW. lean_ops.
  rewrite ite_Nat_le_Z, Z_of_lean_mod, Z_of_lean_halfW, Z_of_lean_maxW.
  unfold regToZ_signed, regToZ_unsigned.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  assert (Hmod : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
    by (apply Z.mod_pos_bound; lia).
  destruct (width_half (bool_of_lean is64) <=? Z_of_lean a mod width_mod (bool_of_lean is64)) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - rewrite Z_of_lean_sub by (rewrite Z_of_lean_mod, Z_of_lean_maxW; lia).
    rewrite Z_of_lean_mod, Z_of_lean_maxW.
    destruct (Z_of_lean a mod width_mod (bool_of_lean is64) <? width_half (bool_of_lean is64)) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
  - rewrite Z_of_lean_mod, Z_of_lean_maxW.
    destruct (Z_of_lean a mod width_mod (bool_of_lean is64) <? width_half (bool_of_lean is64)) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
Qed.

Lemma negW_eq : forall is64 a,
  Z_of_lean (PlvRISCV_RocqExport_negW is64 a) = zToReg (bool_of_lean is64) (- Z_of_lean a).
Proof.
  intros is64 a. unfold PlvRISCV_RocqExport_negW, zToReg. lean_ops.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  assert (Hmod : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
    by (apply Z.mod_pos_bound; lia).
  rewrite Z_of_lean_mod, Z_of_lean_sub by (rewrite Z_of_lean_mod, Z_of_lean_maxW; lia).
  rewrite Z_of_lean_mod, Z_of_lean_maxW.
  pose proof (Z.div_mod (Z_of_lean a) (width_mod (bool_of_lean is64)) ltac:(lia)) as Hdm.
  replace (width_mod (bool_of_lean is64) - Z_of_lean a mod width_mod (bool_of_lean is64))
    with (- Z_of_lean a + (1 + Z_of_lean a / width_mod (bool_of_lean is64)) * width_mod (bool_of_lean is64)) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem equiv_addW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_addW is64 a b) =
  zToReg (bool_of_lean is64) (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) +
                             regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_addW, zToReg, regToZ_unsigned.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_add, !Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
Qed.

Theorem equiv_subW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_subW is64 a b) =
  zToReg (bool_of_lean is64) (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) -
                             regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_subW, zToReg, regToZ_unsigned.
  lean_ops.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  assert (Hb : 0 <= Z_of_lean b mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
    by (apply Z.mod_pos_bound; lia).
  rewrite Z_of_lean_mod, Z_of_lean_add, Z_of_lean_sub by (rewrite Z_of_lean_mod, Z_of_lean_maxW; lia).
  rewrite !Z_of_lean_mod, (Z_of_lean_maxW is64).
  replace (Z_of_lean a mod width_mod (bool_of_lean is64) +
           (width_mod (bool_of_lean is64) - Z_of_lean b mod width_mod (bool_of_lean is64)))
    with ((Z_of_lean a mod width_mod (bool_of_lean is64) -
           Z_of_lean b mod width_mod (bool_of_lean is64)) + 1 * width_mod (bool_of_lean is64)) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem equiv_sltWBool : forall is64 a b,
  bool_of_lean (PlvRISCV_RocqExport_sltWBool is64 a b) =
  (regToZ_signed (bool_of_lean is64) (Z_of_lean a) <? regToZ_signed (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_sltWBool. lean_ops.
  rewrite decide_Nat_lt_Z, !Z_of_lean_mod, !Z_of_lean_add, !Z_of_lean_mod.
  rewrite (Z_of_lean_halfW is64), (Z_of_lean_maxW is64).
  unfold regToZ_signed, regToZ_unsigned.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  set (M := width_mod (bool_of_lean is64)) in *.
  set (H := width_half (bool_of_lean is64)) in *.
  assert (Ha : 0 <= Z_of_lean a mod M < M) by (apply Z.mod_pos_bound; lia).
  assert (Hb : 0 <= Z_of_lean b mod M < M) by (apply Z.mod_pos_bound; lia).
  assert (Hsa : (Z_of_lean a mod M + H) mod M =
                (if Z_of_lean a mod M <? H then Z_of_lean a mod M else Z_of_lean a mod M - M) + H).
  { destruct (Z_of_lean a mod M <? H) eqn:E;
    [apply Z.ltb_lt in E; rewrite Z.mod_small by lia; lia
    | apply Z.ltb_ge in E;
      replace (Z_of_lean a mod M + H) with ((Z_of_lean a mod M - H) + 1 * M) by lia;
      rewrite Z.mod_add by lia; rewrite Z.mod_small by lia; lia]. }
  assert (Hsb : (Z_of_lean b mod M + H) mod M =
                (if Z_of_lean b mod M <? H then Z_of_lean b mod M else Z_of_lean b mod M - M) + H).
  { destruct (Z_of_lean b mod M <? H) eqn:E;
    [apply Z.ltb_lt in E; rewrite Z.mod_small by lia; lia
    | apply Z.ltb_ge in E;
      replace (Z_of_lean b mod M + H) with ((Z_of_lean b mod M - H) + 1 * M) by lia;
      rewrite Z.mod_add by lia; rewrite Z.mod_small by lia; lia]. }
  rewrite Hsa, Hsb.
  set (sa := if Z_of_lean a mod M <? H then Z_of_lean a mod M else Z_of_lean a mod M - M).
  set (sb := if Z_of_lean b mod M <? H then Z_of_lean b mod M else Z_of_lean b mod M - M).
  destruct (sa + H <? sb + H) eqn:E;
    [apply Z.ltb_lt in E; symmetry; apply Z.ltb_lt; lia
    | apply Z.ltb_ge in E; symmetry; apply Z.ltb_ge; lia].
Qed.

Theorem equiv_sltuWBool : forall is64 a b,
  bool_of_lean (PlvRISCV_RocqExport_sltuWBool is64 a b) =
  (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) <? regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_sltuWBool, regToZ_unsigned.
  lean_ops. rewrite decide_Nat_lt_Z, !Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
Qed.

Theorem equiv_sltW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_sltW is64 a b) =
  if regToZ_signed (bool_of_lean is64) (Z_of_lean a) <? regToZ_signed (bool_of_lean is64) (Z_of_lean b)
  then 1 else 0.
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_sltW. lean_ops.
  pose proof (equiv_sltWBool is64 a b) as H.
  unfold ite, dite.
  destruct (PlvRISCV_RocqExport_sltWBool is64 a b); cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
Qed.

Theorem equiv_sltuW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_sltuW is64 a b) =
  if regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) <? regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)
  then 1 else 0.
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_sltuW. lean_ops.
  pose proof (equiv_sltuWBool is64 a b) as H.
  unfold ite, dite.
  destruct (PlvRISCV_RocqExport_sltuWBool is64 a b); cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
Qed.

Theorem equiv_andW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_andW is64 a b) =
  zToReg (bool_of_lean is64) (Z.land (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a))
                                     (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b))).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_andW, zToReg, regToZ_unsigned.
  lean_ops. pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_and andb ltac:(intros [] []; reflexivity)) by lia.
  rewrite Z_of_lean_bitsW, !Z_of_lean_mod, (Z_of_lean_maxW is64), !Hpow.
  destruct (i <? width_bits (bool_of_lean is64)) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.land_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Theorem equiv_orW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_orW is64 a b) =
  zToReg (bool_of_lean is64) (Z.lor (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a))
                                    (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b))).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_orW, zToReg, regToZ_unsigned.
  lean_ops. pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_or orb ltac:(intros [] []; reflexivity)) by lia.
  rewrite Z_of_lean_bitsW, !Z_of_lean_mod, (Z_of_lean_maxW is64), !Hpow.
  destruct (i <? width_bits (bool_of_lean is64)) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Theorem equiv_xorW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_xorW is64 a b) =
  zToReg (bool_of_lean is64) (Z.lxor (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a))
                                     (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b))).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_xorW, zToReg, regToZ_unsigned.
  lean_ops. pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_xor xorb ltac:(intros [] []; reflexivity)) by lia.
  rewrite Z_of_lean_bitsW, !Z_of_lean_mod, (Z_of_lean_maxW is64), !Hpow.
  destruct (i <? width_bits (bool_of_lean is64)) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Theorem equiv_sllW : forall is64 a sh,
  Z_of_lean (PlvRISCV_RocqExport_sllW is64 a sh) =
  plv_sll (bool_of_lean is64) (Z_of_lean a) (Z_of_lean sh).
Proof.
  intros is64 a sh. unfold PlvRISCV_RocqExport_sllW, plv_sll, zToReg, regToZ_unsigned.
  lean_ops. rewrite ite_Nat_le_Z, Z_of_lean_bitsW.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  pose proof (Z_of_lean_nonneg sh) as Hsh.
  rewrite Z.shiftl_mul_pow2 by lia.
  destruct (width_bits (bool_of_lean is64) <=? Z_of_lean sh) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - rewrite Z_of_lean_zero.
    replace (Z_of_lean sh) with ((Z_of_lean sh - width_bits (bool_of_lean is64)) + width_bits (bool_of_lean is64)) by lia.
    rewrite Z.pow_add_r by lia. rewrite <- Hpow.
    rewrite Z.mul_assoc, Z.mod_mul by lia. reflexivity.
  - rewrite Z_of_lean_mod, Z_of_lean_shiftLeft, Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
Qed.

Theorem equiv_srlW : forall is64 a sh,
  Z_of_lean (PlvRISCV_RocqExport_srlW is64 a sh) =
  plv_srl (bool_of_lean is64) (Z_of_lean a) (Z_of_lean sh).
Proof.
  intros is64 a sh. unfold PlvRISCV_RocqExport_srlW, plv_srl, zToReg, regToZ_unsigned.
  lean_ops. rewrite ite_Nat_le_Z, Z_of_lean_bitsW.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  pose proof (Z_of_lean_nonneg sh) as Hsh.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hu : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
    by (apply Z.mod_pos_bound; lia).
  destruct (width_bits (bool_of_lean is64) <=? Z_of_lean sh) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - rewrite Z_of_lean_zero.
    assert (Hle : width_mod (bool_of_lean is64) <= 2 ^ Z_of_lean sh)
      by (rewrite Hpow; apply Z.pow_le_mono_r; lia).
    rewrite Z.div_small by lia. rewrite Z.mod_0_l by lia. reflexivity.
  - rewrite Z_of_lean_shiftRight, Z_of_lean_mod, Z_of_lean_maxW.
    assert (Hlt : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) / 2 ^ Z_of_lean sh <
                       width_mod (bool_of_lean is64)).
    { assert (Hp : 0 < 2 ^ Z_of_lean sh) by (apply Z.pow_pos_nonneg; lia).
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    symmetry. apply Z.mod_small. exact Hlt.
Qed.

Theorem equiv_sraW : forall is64 a sh,
  Z_of_lean (PlvRISCV_RocqExport_sraW is64 a sh) =
  plv_sra (bool_of_lean is64) (Z_of_lean a) (Z_of_lean sh).
Proof.
  intros is64 a sh. unfold PlvRISCV_RocqExport_sraW, plv_sra, zToReg, regToZ_signed, regToZ_unsigned.
  lean_ops. rewrite ite_Nat_le_Z, Z_of_lean_bitsW.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  pose proof (Z_of_lean_nonneg sh) as Hsh.
  set (M := width_mod (bool_of_lean is64)) in *.
  set (H := width_half (bool_of_lean is64)) in *.
  set (W := width_bits (bool_of_lean is64)) in *.
  assert (Hu : 0 <= Z_of_lean a mod M < M) by (apply Z.mod_pos_bound; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  destruct (W <=? Z_of_lean sh) eqn:Ege; [apply Z.leb_le in Ege | apply Z.leb_gt in Ege].
  - rewrite ite_Nat_le_Z, Z_of_lean_mod, (Z_of_lean_halfW is64), (Z_of_lean_maxW is64).
    change (width_half (bool_of_lean is64)) with H. change (width_mod (bool_of_lean is64)) with M.
    assert (Hle : M <= 2 ^ Z_of_lean sh) by (rewrite Hpow; apply Z.pow_le_mono_r; lia).
    destruct (H <=? Z_of_lean a mod M) eqn:Eneg; [apply Z.leb_le in Eneg | apply Z.leb_gt in Eneg].
    + replace (Z_of_lean a mod M <? H) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_sub by (rewrite (Z_of_lean_maxW is64); eval_lean_const; lia).
      rewrite (Z_of_lean_maxW is64). eval_lean_const.
      change (width_mod (bool_of_lean is64)) with M.
      assert (Hdiv : (Z_of_lean a mod M - M) / 2 ^ Z_of_lean sh = -1).
      { replace (Z_of_lean a mod M - M)
          with ((Z_of_lean a mod M - M + 2 ^ Z_of_lean sh) + (-1) * 2 ^ Z_of_lean sh) by lia.
        rewrite Z.div_add by (apply Z.pow_nonzero; lia).
        rewrite Z.div_small by lia. lia. }
      rewrite Hdiv.
      replace (-1) with ((M - 1) + (-1) * M) by lia.
      rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
    + replace (Z_of_lean a mod M <? H) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_zero, Z.div_small by lia. rewrite Z.mod_0_l by lia. reflexivity.
  - rewrite ite_Nat_le_Z, Z_of_lean_mod, (Z_of_lean_halfW is64), (Z_of_lean_maxW is64).
    change (width_half (bool_of_lean is64)) with H. change (width_mod (bool_of_lean is64)) with M.
    destruct (H <=? Z_of_lean a mod M) eqn:Eneg; [apply Z.leb_le in Eneg | apply Z.leb_gt in Eneg].
    + replace (Z_of_lean a mod M <? H) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_mod, Z_of_lean_add.
      rewrite Z_of_lean_sub.
      2:{ rewrite Z_of_lean_shiftLeft, Z_of_lean_sub by (rewrite (Z_of_lean_bitsW is64); lia).
          rewrite (Z_of_lean_bitsW is64), (Z_of_lean_maxW is64). eval_lean_const. rewrite Z.mul_1_l.
          change (width_bits (bool_of_lean is64)) with W. change (width_mod (bool_of_lean is64)) with M.
          rewrite Hpow. apply Z.pow_le_mono_r; lia. }
      rewrite Z_of_lean_shiftRight, Z_of_lean_shiftLeft, Z_of_lean_sub by (rewrite (Z_of_lean_bitsW is64); lia).
      rewrite Z_of_lean_mod, (Z_of_lean_bitsW is64), (Z_of_lean_maxW is64). eval_lean_const. rewrite Z.mul_1_l.
      change (width_bits (bool_of_lean is64)) with W. change (width_mod (bool_of_lean is64)) with M.
      assert (Hmul : 2 ^ (W - Z_of_lean sh) * 2 ^ Z_of_lean sh = M).
      { rewrite <- Z.pow_add_r by lia. replace (W - Z_of_lean sh + Z_of_lean sh) with W by lia.
        symmetry. exact Hpow. }
      replace (Z_of_lean a mod M - M)
        with (Z_of_lean a mod M + (- 2 ^ (W - Z_of_lean sh)) * 2 ^ Z_of_lean sh) by lia.
      rewrite Z.div_add by (apply Z.pow_nonzero; lia).
      replace (Z_of_lean a mod M / 2 ^ Z_of_lean sh + (M - 2 ^ (W - Z_of_lean sh)))
        with ((Z_of_lean a mod M / 2 ^ Z_of_lean sh + - 2 ^ (W - Z_of_lean sh)) + 1 * M) by lia.
      rewrite Z.mod_add by lia. reflexivity.
    + replace (Z_of_lean a mod M <? H) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_shiftRight, Z_of_lean_mod, Z_of_lean_maxW.
      assert (Hlt : 0 <= Z_of_lean a mod M / 2 ^ Z_of_lean sh < M).
      { assert (Hp : 0 < 2 ^ Z_of_lean sh) by (apply Z.pow_pos_nonneg; lia).
        split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
      symmetry. apply Z.mod_small. exact Hlt.
Qed.

Theorem equiv_mulW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_mulW is64 a b) =
  zToReg (bool_of_lean is64) (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) *
                             regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_mulW, zToReg, regToZ_unsigned.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_mul, !Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
Qed.

Theorem equiv_mulhuW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_mulhuW is64 a b) =
  plv_highBits (bool_of_lean is64) (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) *
                                    regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_mulhuW, plv_highBits, zToReg, regToZ_unsigned.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_div, Z_of_lean_mul, !Z_of_lean_mod, (Z_of_lean_maxW is64).
  reflexivity.
Qed.

Lemma neg_div_M : forall p M : Z,
  0 <= p -> 0 < M -> (- p) / M = - ((p + (M - 1)) / M).
Proof.
  intros p M Hp HM.
  pose proof (Z.div_mod p M ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p M ltac:(lia)) as Hmb.
  set (q := p / M) in *. set (r := p mod M) in *.
  destruct (Z.eq_dec r 0) as [Hr|Hr].
  - replace (- p) with (0 + (- q) * M) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_0_l by lia.
    replace (p + (M - 1)) with ((M - 1) + q * M) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
  - replace (- p) with ((M - r) + (- q - 1) * M) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia.
    replace (p + (M - 1)) with ((r - 1) + (q + 1) * M) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Theorem equiv_mulhW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_mulhW is64 a b) =
  plv_highBits (bool_of_lean is64) (regToZ_signed (bool_of_lean is64) (Z_of_lean a) *
                                    regToZ_signed (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_mulhW, plv_highBits, zToReg.
  lean_ops.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  pose proof (isNegW_eq is64 a) as Hna.
  pose proof (isNegW_eq is64 b) as Hnb.
  pose proof (absW_eq is64 a) as Haa.
  pose proof (absW_eq is64 b) as Hab.
  set (sa := PlvRISCV_RocqExport_isNegW is64 a) in *.
  set (sb := PlvRISCV_RocqExport_isNegW is64 b) in *.
  set (p := Nat_mul (PlvRISCV_RocqExport_absW is64 a) (PlvRISCV_RocqExport_absW is64 b)).
  assert (Hp : Z_of_lean p = Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean a) *
                                    regToZ_signed (bool_of_lean is64) (Z_of_lean b))).
  { unfold p. rewrite Z_of_lean_mul, Haa, Hab, Z.abs_mul. reflexivity. }
  assert (Hpnn : 0 <= Z_of_lean p) by (apply Z_of_lean_nonneg).
  destruct sa, sb; cbn [bool_of_lean] in Hna, Hnb; symmetry in Hna; symmetry in Hnb;
    [ apply Z.ltb_ge in Hna; apply Z.ltb_ge in Hnb
    | apply Z.ltb_ge in Hna; apply Z.ltb_lt in Hnb
    | apply Z.ltb_lt in Hna; apply Z.ltb_ge in Hnb
    | apply Z.ltb_lt in Hna; apply Z.ltb_lt in Hnb ];
    lean_bool; lean_ops.
  - rewrite Z_of_lean_mod, Z_of_lean_div, (Z_of_lean_maxW is64).
    replace (regToZ_signed _ (Z_of_lean a) * regToZ_signed _ (Z_of_lean b)) with (Z_of_lean p)
      by (rewrite Hp, Z.abs_eq by nia; reflexivity). reflexivity.
  - rewrite negW_eq. unfold zToReg.
    rewrite Z_of_lean_div, Z_of_lean_add, Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
    rewrite (Z_of_lean_maxW is64). eval_lean_const.
    rewrite <- neg_div_M by lia.
    replace (regToZ_signed _ (Z_of_lean a) * regToZ_signed _ (Z_of_lean b)) with (- Z_of_lean p)
      by (rewrite Hp, Z.abs_neq by nia; lia). reflexivity.
  - rewrite negW_eq. unfold zToReg.
    rewrite Z_of_lean_div, Z_of_lean_add, Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
    rewrite (Z_of_lean_maxW is64). eval_lean_const.
    rewrite <- neg_div_M by lia.
    replace (regToZ_signed _ (Z_of_lean a) * regToZ_signed _ (Z_of_lean b)) with (- Z_of_lean p)
      by (rewrite Hp, Z.abs_neq by nia; lia). reflexivity.
  - rewrite Z_of_lean_mod, Z_of_lean_div, (Z_of_lean_maxW is64).
    replace (regToZ_signed _ (Z_of_lean a) * regToZ_signed _ (Z_of_lean b)) with (Z_of_lean p)
      by (rewrite Hp, Z.abs_eq by nia; reflexivity). reflexivity.
Qed.

Theorem equiv_mulhsuW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_mulhsuW is64 a b) =
  plv_highBits (bool_of_lean is64) (regToZ_signed (bool_of_lean is64) (Z_of_lean a) *
                                    regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_mulhsuW, plv_highBits, zToReg.
  lean_ops.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  pose proof (isNegW_eq is64 a) as Hna.
  pose proof (absW_eq is64 a) as Haa.
  assert (Hbnn : 0 <= regToZ_unsigned (bool_of_lean is64) (Z_of_lean b))
    by (unfold regToZ_unsigned; apply Z.mod_pos_bound; lia).
  set (sa := PlvRISCV_RocqExport_isNegW is64 a) in *.
  destruct sa; cbn [bool_of_lean] in Hna; symmetry in Hna;
    [apply Z.ltb_ge in Hna | apply Z.ltb_lt in Hna]; lean_bool; lean_ops.
  - rewrite Z_of_lean_mod, Z_of_lean_div, Z_of_lean_mul, Z_of_lean_mod, Haa, (Z_of_lean_maxW is64).
    unfold regToZ_unsigned. rewrite Z.abs_eq by lia. reflexivity.
  - rewrite negW_eq. unfold zToReg.
    rewrite Z_of_lean_div, Z_of_lean_add, Z_of_lean_mul, Z_of_lean_mod,
            Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
    rewrite Haa, (Z_of_lean_maxW is64). eval_lean_const.
    unfold regToZ_unsigned in *.
    rewrite <- neg_div_M by nia.
    replace (regToZ_signed (bool_of_lean is64) (Z_of_lean a) * (Z_of_lean b mod width_mod (bool_of_lean is64)))
      with (- (Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean a)) * (Z_of_lean b mod width_mod (bool_of_lean is64))))
      by (rewrite Z.abs_neq by lia; lia). reflexivity.
Qed.

Lemma signed_nz_of_unsigned_nz : forall b z,
  regToZ_unsigned b z <> 0 -> regToZ_signed b z <> 0.
Proof.
  intros b z H. unfold regToZ_signed, regToZ_unsigned in *.
  pose proof (width_facts b) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  assert (0 <= z mod width_mod b < width_mod b) by (apply Z.mod_pos_bound; lia).
  destruct (z mod width_mod b <? width_half b); lia.
Qed.

Lemma signed_intMin_div_m1 : forall b x y,
  regToZ_unsigned b x = width_half b ->
  regToZ_unsigned b y = width_mod b - 1 ->
  (Z.abs (regToZ_signed b x) ÷ Z.abs (regToZ_signed b y)) mod width_mod b = regToZ_unsigned b x.
Proof.
  intros b x y Hx Hy. unfold regToZ_signed, regToZ_unsigned in *.
  pose proof (width_facts b) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  rewrite Hx, Hy.
  replace (width_half b <? width_half b) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (width_mod b - 1 <? width_half b) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (Z.abs (width_half b - width_mod b)) with (width_half b) by lia.
  replace (Z.abs (width_mod b - 1 - width_mod b)) with 1 by lia.
  rewrite Z.quot_1_r, Z.mod_small by lia. reflexivity.
Qed.

Theorem equiv_divW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_divW is64 a b) =
  plv_div (bool_of_lean is64) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_divW, plv_div, zToReg.
  lean_ops. lean_bool.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod, Z_of_lean_maxW, Z_of_lean_zero in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    assert (Hy_nz : regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) <> 0) by exact Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; exact Hy_nz).
    assert (Hsy_nz : regToZ_signed (bool_of_lean is64) (Z_of_lean b) <> 0)
      by (apply signed_nz_of_unsigned_nz; exact Hy_nz).
    pose proof (isNegW_eq is64 a) as Hna.
    pose proof (isNegW_eq is64 b) as Hnb.
    pose proof (absW_eq is64 a) as Haa.
    pose proof (absW_eq is64 b) as Hab.
    set (sa := PlvRISCV_RocqExport_isNegW is64 a) in *.
    set (sb := PlvRISCV_RocqExport_isNegW is64 b) in *.
    set (q := Nat_div (PlvRISCV_RocqExport_absW is64 a) (PlvRISCV_RocqExport_absW is64 b)).
    assert (Hq : Z_of_lean q =
      Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean a)) ÷
      Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean b))).
    { unfold q. rewrite Z_of_lean_div, Haa, Hab, Z.quot_div_nonneg by lia. reflexivity. }
    destruct ((regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) =? width_half (bool_of_lean is64)) &&
              (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? width_mod (bool_of_lean is64) - 1)) eqn:Hovf.
    + apply andb_prop in Hovf. destruct Hovf as [Hax Hby].
      apply Z.eqb_eq in Hax. apply Z.eqb_eq in Hby.
      assert (Hsa_t : sa = Bool_true).
      { destruct sa; [|reflexivity]. cbn [bool_of_lean] in Hna. symmetry in Hna.
        apply Z.ltb_ge in Hna. unfold regToZ_signed in Hna. rewrite Hax in Hna.
        replace (width_half (bool_of_lean is64) <? width_half (bool_of_lean is64)) with false in Hna
          by (symmetry; apply Z.ltb_ge; lia). lia. }
      assert (Hsb_t : sb = Bool_true).
      { destruct sb; [|reflexivity]. cbn [bool_of_lean] in Hnb. symmetry in Hnb.
        apply Z.ltb_ge in Hnb. unfold regToZ_signed in Hnb. rewrite Hby in Hnb.
        replace (width_mod (bool_of_lean is64) - 1 <? width_half (bool_of_lean is64)) with false in Hnb
          by (symmetry; apply Z.ltb_ge; lia). lia. }
      rewrite Hsa_t, Hsb_t. lean_bool. lean_ops.
      rewrite Z_of_lean_mod, (Z_of_lean_maxW is64), Hq.
      apply signed_intMin_div_m1; assumption.
    + destruct sa, sb; cbn [bool_of_lean] in Hna, Hnb; symmetry in Hna; symmetry in Hnb;
        [ apply Z.ltb_ge in Hna; apply Z.ltb_ge in Hnb
        | apply Z.ltb_ge in Hna; apply Z.ltb_lt in Hnb
        | apply Z.ltb_lt in Hna; apply Z.ltb_ge in Hnb
        | apply Z.ltb_lt in Hna; apply Z.ltb_lt in Hnb ];
        lean_bool; lean_ops.
      * rewrite Z_of_lean_mod, Z_of_lean_maxW. f_equal.
        rewrite Hq, Z.abs_eq by lia. rewrite Z.abs_eq with (n := regToZ_signed _ (Z_of_lean b)) by lia.
        reflexivity.
      * rewrite negW_eq. unfold zToReg. f_equal.
        rewrite Hq, Z.abs_eq by lia. rewrite Z.abs_neq with (n := regToZ_signed _ (Z_of_lean b)) by lia.
        rewrite Z.quot_opp_r by lia. lia.
      * rewrite negW_eq. unfold zToReg. f_equal.
        rewrite Hq, Z.abs_neq by lia. rewrite Z.abs_eq with (n := regToZ_signed _ (Z_of_lean b)) by lia.
        rewrite Z.quot_opp_l by lia. lia.
      * rewrite Z_of_lean_mod, Z_of_lean_maxW. f_equal.
        rewrite Hq, Z.abs_neq by lia. rewrite Z.abs_neq with (n := regToZ_signed _ (Z_of_lean b)) by lia.
        rewrite Z.quot_opp_l, Z.quot_opp_r by lia. lia.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? width_mod (bool_of_lean is64) - 1) with false
      by (symmetry; apply Z.eqb_neq; unfold regToZ_unsigned; lia).
    rewrite andb_false_r.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; exact Hb0).
    rewrite Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
    rewrite Z_of_lean_maxW. eval_lean_const.
    replace (-1) with ((width_mod (bool_of_lean is64) - 1) + (-1) * width_mod (bool_of_lean is64)) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
Qed.

Theorem equiv_divuW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_divuW is64 a b) =
  plv_divu (bool_of_lean is64) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_divuW, plv_divu, zToReg.
  lean_ops. lean_bool.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod, Z_of_lean_maxW, Z_of_lean_zero in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; exact Hb0).
    rewrite Z_of_lean_div, !Z_of_lean_mod, (Z_of_lean_maxW is64). unfold regToZ_unsigned.
    assert (Hlt : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) /
                       (Z_of_lean b mod width_mod (bool_of_lean is64)) < width_mod (bool_of_lean is64)).
    { assert (0 <= Z_of_lean a mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
        by (apply Z.mod_pos_bound; lia).
      assert (0 <= Z_of_lean b mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
        by (apply Z.mod_pos_bound; lia).
      assert (0 < Z_of_lean b mod width_mod (bool_of_lean is64)) by lia.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    symmetry. apply Z.mod_small. exact Hlt.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; exact Hb0).
    rewrite Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
    rewrite Z_of_lean_maxW. eval_lean_const. reflexivity.
Qed.

Theorem equiv_remW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_remW is64 a b) =
  plv_rem (bool_of_lean is64) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_remW, plv_rem, zToReg.
  lean_ops. lean_bool.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod, Z_of_lean_maxW, Z_of_lean_zero in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    assert (Hy_nz : regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) <> 0) by exact Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; exact Hy_nz).
    assert (Hsy_nz : regToZ_signed (bool_of_lean is64) (Z_of_lean b) <> 0)
      by (apply signed_nz_of_unsigned_nz; exact Hy_nz).
    pose proof (isNegW_eq is64 a) as Hna.
    pose proof (absW_eq is64 a) as Haa.
    pose proof (absW_eq is64 b) as Hab.
    set (sa := PlvRISCV_RocqExport_isNegW is64 a) in *.
    set (r := Nat_mod (PlvRISCV_RocqExport_absW is64 a) (PlvRISCV_RocqExport_absW is64 b)).
    assert (Hr : Z_of_lean r =
      Z.rem (Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean a)))
            (Z.abs (regToZ_signed (bool_of_lean is64) (Z_of_lean b)))).
    { unfold r. rewrite Z_of_lean_mod, Haa, Hab, Z.rem_mod_nonneg by lia. reflexivity. }
    destruct ((regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) =? width_half (bool_of_lean is64)) &&
              (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? width_mod (bool_of_lean is64) - 1)) eqn:Hovf.
    + apply andb_prop in Hovf. destruct Hovf as [Hax Hby].
      apply Z.eqb_eq in Hax. apply Z.eqb_eq in Hby.
      assert (Hr0 : Z_of_lean r = 0).
      { rewrite Hr. unfold regToZ_signed in *. rewrite Hby.
        replace (width_mod (bool_of_lean is64) - 1 <? width_half (bool_of_lean is64)) with false
          by (symmetry; apply Z.ltb_ge; lia).
        replace (Z.abs (width_mod (bool_of_lean is64) - 1 - width_mod (bool_of_lean is64))) with 1 by lia.
        apply Z.rem_1_r. }
      destruct sa; lean_bool; lean_ops;
        [ rewrite Z_of_lean_mod, Z_of_lean_maxW, Hr0, Z.mod_0_l by lia; reflexivity
        | rewrite negW_eq; unfold zToReg; rewrite Hr0, Z.mod_0_l by lia; reflexivity ].
    + destruct sa; cbn [bool_of_lean] in Hna; symmetry in Hna;
        [apply Z.ltb_ge in Hna | apply Z.ltb_lt in Hna]; lean_bool; lean_ops.
      * rewrite Z_of_lean_mod, Z_of_lean_maxW. f_equal.
        rewrite Hr, Z.abs_eq by lia.
        destruct (Z.le_gt_cases 0 (regToZ_signed (bool_of_lean is64) (Z_of_lean b)));
          [ rewrite Z.abs_eq by lia; reflexivity
          | rewrite Z.abs_neq by lia; rewrite Z.rem_opp_r by lia; reflexivity ].
      * rewrite negW_eq. unfold zToReg. f_equal.
        rewrite Hr, Z.abs_neq by lia. rewrite Z.rem_opp_l by lia.
        destruct (Z.le_gt_cases 0 (regToZ_signed (bool_of_lean is64) (Z_of_lean b)));
          [ rewrite Z.abs_eq by lia; lia
          | rewrite Z.abs_neq by lia; rewrite Z.rem_opp_r by lia; lia ].
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? width_mod (bool_of_lean is64) - 1) with false
      by (symmetry; apply Z.eqb_neq; unfold regToZ_unsigned; lia).
    rewrite andb_false_r.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; exact Hb0).
    rewrite Z_of_lean_mod, Z_of_lean_maxW. reflexivity.
Qed.

Theorem equiv_remuW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_remuW is64 a b) =
  plv_remu (bool_of_lean is64) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_remuW, plv_remu, zToReg.
  lean_ops. lean_bool.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod, Z_of_lean_maxW, Z_of_lean_zero in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; exact Hb0).
    rewrite !Z_of_lean_mod, (Z_of_lean_maxW is64). unfold regToZ_unsigned.
    assert (Hlt : 0 <= Z_of_lean a mod width_mod (bool_of_lean is64) mod
                       (Z_of_lean b mod width_mod (bool_of_lean is64)) < width_mod (bool_of_lean is64)).
    { assert (0 <= Z_of_lean b mod width_mod (bool_of_lean is64) < width_mod (bool_of_lean is64))
        by (apply Z.mod_pos_bound; lia).
      assert (0 < Z_of_lean b mod width_mod (bool_of_lean is64)) by lia.
      pose proof (Z.mod_pos_bound (Z_of_lean a mod width_mod (bool_of_lean is64))
                                  (Z_of_lean b mod width_mod (bool_of_lean is64)) ltac:(lia)).
      lia. }
    symmetry. apply Z.mod_small. exact Hlt.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (regToZ_unsigned (bool_of_lean is64) (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; exact Hb0).
    rewrite Z_of_lean_mod, Z_of_lean_maxW. reflexivity.
Qed.

Theorem equiv_s32Nat : forall a,
  Z_of_lean (PlvRISCV_RocqExport_s32Nat a) = plv_s32 (Z_of_lean a).
Proof.
  intro a. unfold PlvRISCV_RocqExport_s32Nat, plv_s32, zToReg, width_mod.
  lean_ops. rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  change (2 ^ 64) with 18446744073709551616.
  assert (Hb : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  destruct (2147483648 <=? Z_of_lean a mod 4294967296) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - replace (Z_of_lean a mod 4294967296 <? 2147483648) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Z_of_lean_add, Z_of_lean_mod, Z_of_lean_mul. eval_lean_const.
    replace (Z_of_lean a mod 4294967296 - 4294967296)
      with ((Z_of_lean a mod 4294967296 + 4294967295 * 4294967296) + (-1) * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
  - replace (Z_of_lean a mod 4294967296 <? 2147483648) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z_of_lean_mod. eval_lean_const. symmetry. apply Z.mod_small. lia.
Qed.

Theorem equiv_u32Nat : forall a,
  Z_of_lean (PlvRISCV_RocqExport_u32Nat a) = plv_u32 (Z_of_lean a).
Proof.
  intro a. unfold PlvRISCV_RocqExport_u32Nat, plv_u32.
  lean_ops. rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
Qed.

Theorem equiv_jalrTargetW : forall is64 a b,
  Z_of_lean (PlvRISCV_RocqExport_jalrTargetW is64 a b) =
  plv_jalr_target (bool_of_lean is64) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 a b. unfold PlvRISCV_RocqExport_jalrTargetW, plv_jalr_target, plv_lnot.
  lean_ops.
  pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
  set (s := PlvRISCV_RocqExport_addW is64 a b).
  assert (Hs : Z_of_lean s = zToReg (bool_of_lean is64)
    (regToZ_unsigned (bool_of_lean is64) (Z_of_lean a) + regToZ_unsigned (bool_of_lean is64) (Z_of_lean b)))
    by (apply equiv_addW).
  assert (Hs_bnd : 0 <= Z_of_lean s < width_mod (bool_of_lean is64)).
  { rewrite Hs. unfold zToReg. apply Z.mod_pos_bound; lia. }
  assert (Hm2 : Z_of_lean (Nat_mod s 2%Nat) <= Z_of_lean s).
  { rewrite Z_of_lean_mod. eval_lean_const. pose proof (Z.mod_pos_bound (Z_of_lean s) 2 ltac:(lia)).
    pose proof (Z.div_mod (Z_of_lean s) 2 ltac:(lia)).
    assert (0 <= Z_of_lean s / 2) by (apply Z.div_pos; lia). lia. }
  rewrite Z_of_lean_sub by exact Hm2. rewrite Z_of_lean_mod. eval_lean_const.
  rewrite <- Hs. unfold zToReg, regToZ_unsigned.
  set (u := Z_of_lean s) in *.
  assert (Hmask : (Z.lxor (1 mod width_mod (bool_of_lean is64)) (width_mod (bool_of_lean is64) - 1)) mod
                    width_mod (bool_of_lean is64) = width_mod (bool_of_lean is64) - 2).
  { destruct (bool_of_lean is64); reflexivity. }
  rewrite Hmask.
  assert (Hland : Z.land u (width_mod (bool_of_lean is64) - 2) = u - u mod 2).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    - replace (Z.testbit (width_mod (bool_of_lean is64) - 2) 0) with false
        by (destruct (bool_of_lean is64); reflexivity).
      rewrite andb_false_r.
      rewrite Z.bit0_odd. destruct (Z.odd (u - u mod 2)) eqn:Eo; [|reflexivity].
      apply Z.odd_spec in Eo. destruct Eo as [q Hq].
      pose proof (Z.div_mod u 2 ltac:(lia)). lia.
    - destruct (i <? width_bits (bool_of_lean is64)) eqn:Elt;
        [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
      + replace (Z.testbit (width_mod (bool_of_lean is64) - 2) i) with true.
        2:{ symmetry.
            assert (Hsub2 : width_mod (bool_of_lean is64) - 2 =
                            2 * (2 ^ (width_bits (bool_of_lean is64) - 1) - 1)).
            { rewrite Hpow. replace (width_bits (bool_of_lean is64))
                with (1 + (width_bits (bool_of_lean is64) - 1)) at 1 by lia.
              rewrite Z.pow_add_r by lia. lia. }
            rewrite Hsub2. replace i with (Z.succ (i - 1)) by lia.
            rewrite Z.testbit_even_succ by lia.
            replace (2 ^ (width_bits (bool_of_lean is64) - 1) - 1)
              with (Z.ones (width_bits (bool_of_lean is64) - 1)) by (rewrite Z.ones_equiv; lia).
            rewrite Z.testbit_ones_nonneg by lia. apply Z.ltb_lt. lia. }
        rewrite andb_true_r.
        replace i with (Z.succ (i - 1)) by lia.
        pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm.
        pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hmb.
        assert (Hu2 : u - u mod 2 = 2 * (u / 2)) by lia.
        rewrite Hu2, Z.testbit_even_succ by lia.
        destruct (Z.eq_dec (u mod 2) 0) as [Hr0|Hr1].
        * replace u with (2 * (u / 2)) at 1 by lia. rewrite Z.testbit_even_succ by lia. reflexivity.
        * replace u with (2 * (u / 2) + 1) at 1 by lia. rewrite Z.testbit_odd_succ by lia. reflexivity.
      + rewrite Z.bits_above_log2 with (a := width_mod (bool_of_lean is64) - 2);
          [| destruct (bool_of_lean is64); unfold width_mod; lia
           | assert (Z.log2 (width_mod (bool_of_lean is64) - 2) < width_bits (bool_of_lean is64))
               by (apply Z.log2_lt_pow2; [destruct (bool_of_lean is64); unfold width_mod; lia | rewrite <- Hpow; lia]); lia].
        rewrite andb_false_r.
        assert (Hu_even : 0 <= u - u mod 2).
        { pose proof (Z.div_mod u 2 ltac:(lia)).
          assert (0 <= u / 2) by (apply Z.div_pos; lia). lia. }
        symmetry. apply Z.bits_above_log2; [exact Hu_even |].
        destruct (Z.eq_dec (u - u mod 2) 0) as [->|Hz]; [simpl; lia |].
        assert (Z.log2 (u - u mod 2) < width_bits (bool_of_lean is64))
          by (apply Z.log2_lt_pow2; [lia | rewrite <- Hpow; pose proof (Z.mod_pos_bound u 2 ltac:(lia)); lia]).
        lia. }
  assert (Hu_even : 0 <= u - u mod 2).
  { pose proof (Z.div_mod u 2 ltac:(lia)).
    assert (0 <= u / 2) by (apply Z.div_pos; lia). lia. }
  rewrite Hland.
  rewrite Z.mod_small with (b := width_mod (bool_of_lean is64))
    by (pose proof (Z.mod_pos_bound u 2 ltac:(lia)); lia).
  reflexivity.
Qed.

(** ** Unified Top-Level Theorems Over All 43 ALU Ops, 6 Branches, and 7 Loads *)

Theorem equiv_evalPlvAluNat : forall is64 op a b,
  Z_of_lean (PlvRISCV_RocqExport_evalPlvAluNat is64 op a b) =
  eval_plv_alu (bool_of_lean is64) (tr_alu_op op) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 op a b. destruct op; simpl tr_alu_op; simpl eval_plv_alu;
    unfold PlvRISCV_RocqExport_evalPlvAluNat;
    cbv beta iota delta [PlvRISCV_RocqExport_evalPlvAluNat_match_1
         PlvRISCV_RocqExport_PlvAluOp_casesOn PlvRISCV_RocqExport_PlvAluOp_recl].
  - apply equiv_modW.
  - apply equiv_addW.
  - apply equiv_addW.
  - apply equiv_sltW.
  - apply equiv_sltuW.
  - apply equiv_xorW.
  - apply equiv_orW.
  - apply equiv_andW.
  - apply equiv_sllW.
  - apply equiv_srlW.
  - apply equiv_sraW.
  - apply equiv_addW.
  - apply equiv_subW.
  - lean_ops. rewrite equiv_sllW, Z_of_lean_mod, Z_of_lean_bitsW. reflexivity.
  - apply equiv_sltW.
  - apply equiv_sltuW.
  - apply equiv_xorW.
  - lean_ops. rewrite equiv_srlW, Z_of_lean_mod, Z_of_lean_bitsW. reflexivity.
  - lean_ops. rewrite equiv_sraW, Z_of_lean_mod, Z_of_lean_bitsW. reflexivity.
  - apply equiv_orW.
  - apply equiv_andW.
  - rewrite equiv_s32Nat, equiv_addW. reflexivity.
  - rewrite equiv_s32Nat, equiv_sllW. reflexivity.
  - rewrite equiv_s32Nat, equiv_srlW, equiv_u32Nat. reflexivity.
  - rewrite equiv_s32Nat, equiv_sraW, equiv_s32Nat. reflexivity.
  - rewrite equiv_s32Nat, equiv_addW. reflexivity.
  - rewrite equiv_s32Nat, equiv_subW. reflexivity.
  - lean_ops. rewrite equiv_s32Nat, equiv_sllW, Z_of_lean_mod. eval_lean_const. reflexivity.
  - lean_ops. rewrite equiv_s32Nat, equiv_srlW, equiv_u32Nat, Z_of_lean_mod. eval_lean_const. reflexivity.
  - lean_ops. rewrite equiv_s32Nat, equiv_sraW, equiv_s32Nat, Z_of_lean_mod. eval_lean_const. reflexivity.
  - apply equiv_mulW.
  - apply equiv_mulhW.
  - apply equiv_mulhsuW.
  - apply equiv_mulhuW.
  - apply equiv_divW.
  - apply equiv_divuW.
  - apply equiv_remW.
  - apply equiv_remuW.
  - rewrite equiv_s32Nat, equiv_mulW. reflexivity.
  - rewrite equiv_s32Nat, equiv_divW. reflexivity.
  - rewrite equiv_s32Nat, equiv_divuW. reflexivity.
  - rewrite equiv_s32Nat, equiv_remW. reflexivity.
  - rewrite equiv_s32Nat, equiv_remuW. reflexivity.
Qed.

Theorem equiv_evalPlvBranchNat : forall is64 op a b,
  bool_of_lean (PlvRISCV_RocqExport_evalPlvBranchNat is64 op a b) =
  eval_plv_branch (bool_of_lean is64) (tr_branch_op op) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros is64 op a b. destruct op; simpl tr_branch_op; simpl eval_plv_branch;
    unfold PlvRISCV_RocqExport_evalPlvBranchNat;
    cbv beta iota delta [PlvRISCV_RocqExport_evalPlvBranchNat_match_1
         PlvRISCV_RocqExport_PlvBranchOp_casesOn PlvRISCV_RocqExport_PlvBranchOp_recl];
    lean_ops.
  - rewrite decide_Nat_eq_Z, !Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
  - unfold Ne. rewrite decide_not_eq_nat, !Z_of_lean_mod, (Z_of_lean_maxW is64). reflexivity.
  - apply equiv_sltWBool.
  - pose proof (equiv_sltWBool is64 a b) as H.
    destruct (PlvRISCV_RocqExport_sltWBool is64 a b); cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
  - apply equiv_sltuWBool.
  - pose proof (equiv_sltuWBool is64 a b) as H.
    destruct (PlvRISCV_RocqExport_sltuWBool is64 a b); cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
Qed.

Theorem equiv_evalPlvLoadExtNat : forall is64 op v,
  Z_of_lean (PlvRISCV_RocqExport_evalPlvLoadExtNat is64 op v) =
  eval_plv_load_ext (bool_of_lean is64) (tr_load_op op) (Z_of_lean v).
Proof.
  intros is64 op v. destruct op; simpl tr_load_op; simpl eval_plv_load_ext;
    unfold PlvRISCV_RocqExport_evalPlvLoadExtNat;
    cbv beta iota delta [PlvRISCV_RocqExport_evalPlvLoadExtNat_match_1
         PlvRISCV_RocqExport_PlvLoadOp_casesOn PlvRISCV_RocqExport_PlvLoadOp_recl];
    lean_ops; lean_bool.
  - rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
    pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
    assert (Hb : 0 <= Z_of_lean v mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (H256 : 256 <= width_mod (bool_of_lean is64)) by (destruct (bool_of_lean is64); simpl; lia).
    destruct (128 <=? Z_of_lean v mod 256) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E].
    + replace (Z_of_lean v mod 256 <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_mod, Z_of_lean_add, Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
      rewrite Z_of_lean_mod, (Z_of_lean_maxW is64). eval_lean_const. unfold zToReg.
      replace (Z_of_lean v mod 256 - 256)
        with ((Z_of_lean v mod 256 + (width_mod (bool_of_lean is64) - 256)) +
              (-1) * width_mod (bool_of_lean is64)) by lia.
      rewrite Z.mod_add by lia. reflexivity.
    + replace (Z_of_lean v mod 256 <? 128) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_mod. eval_lean_const. unfold zToReg.
      symmetry. apply Z.mod_small. lia.
  - rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
    pose proof (width_facts (bool_of_lean is64)) as [Hpow [H2 [Hhp [Hmp Hbp]]]].
    assert (Hb : 0 <= Z_of_lean v mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
    assert (H65 : 65536 <= width_mod (bool_of_lean is64)) by (destruct (bool_of_lean is64); simpl; lia).
    destruct (32768 <=? Z_of_lean v mod 65536) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E].
    + replace (Z_of_lean v mod 65536 <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_mod, Z_of_lean_add, Z_of_lean_sub by (rewrite Z_of_lean_maxW; eval_lean_const; lia).
      rewrite Z_of_lean_mod, (Z_of_lean_maxW is64). eval_lean_const. unfold zToReg.
      replace (Z_of_lean v mod 65536 - 65536)
        with ((Z_of_lean v mod 65536 + (width_mod (bool_of_lean is64) - 65536)) +
              (-1) * width_mod (bool_of_lean is64)) by lia.
      rewrite Z.mod_add by lia. reflexivity.
    + replace (Z_of_lean v mod 65536 <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_mod. eval_lean_const. unfold zToReg.
      symmetry. apply Z.mod_small. lia.
  - destruct is64; cbn [bool_of_lean].
    + rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
    + rewrite equiv_s32Nat, Z_of_lean_mod. eval_lean_const. reflexivity.
  - rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
  - rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
  - rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
  - rewrite Z_of_lean_mod, Z_of_lean_mul. eval_lean_const. reflexivity.
Qed.

Print Assumptions equiv_evalPlvAluNat.
Print Assumptions equiv_evalPlvBranchNat.
Print Assumptions equiv_evalPlvLoadExtNat.
Print Assumptions equiv_jalrTargetW.
Print Assumptions alu_op_bijection.
