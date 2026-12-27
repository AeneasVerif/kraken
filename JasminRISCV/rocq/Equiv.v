(** * Rocq Equivalence Proof: Back-Translated [JasminRISCV] <-> Upstream Jasmin RISC-V

    Mechanically imports [JasminRISCV.RocqExport] from Lean 4 via [lean4export] +
    [rocq-lean-import] and proves in Rocq (zero [Admitted], zero custom axioms) that
    every back-translated type and semantic function is extensionally equivalent to
    [UpstreamSpec] (upstream [riscv_decl.v], [riscv_instr_decl.v], [riscv.v]).

    Combined with [JasminRISCV/RocqExport.lean] (Lean 4 proof that [RocqExport] =
    [JasminRISCV]) and [JasminRISCV/KrakenBridge.lean] (Lean 4 proof that
    [JasminRISCV] <-> [Kraken.RISCV]), this closes the full round-trip chain:
      Upstream Jasmin Coq/Rocq <-> Back-Translated Lean 4 <-> JasminRISCV <-> Kraken.RISCV.
*)

From Stdlib Require Import ZArith PeanoNat Bool Lia.
From LeanImport Require Import Lean.
From JasminRISCVRocq Require Import UpstreamSpec.

Lean Import "jasmin_riscv.ndjson".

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
  change (Nat_add a (Nat_succ b)) with (Nat_succ (Nat_add a b)).
  simpl. lia.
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
  intros a b.
  change (Decidable_decide (eq a b) (Nat_decEq a b)) with (Nat_beq a b).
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

Lemma ite_Nat_lt : forall (A : Type) (a b : Nat) (t f : A),
  ite A (LT_lt_inst1 Nat instLTNat a b) (Nat_decLt a b) t f =
  if Nat.ltb (nat_of_lean a) (nat_of_lean b) then t else f.
Proof.
  intros A a b t f. unfold ite, dite, Nat_decLt, Nat_decLe, Nat.ltb.
  pose proof (Nat_ble_eq (Nat_succ a) b) as H.
  generalize (Nat_decLe__proof_1 (Nat_succ a) b).
  destruct (Nat_ble (Nat_succ a) b); intro hp; cbn [bool_of_lean nat_of_lean] in H;
    rewrite <- H; reflexivity.
Qed.

Lemma ite_Nat_eq : forall (A : Type) (a b : Nat) (t f : A),
  ite A (eq a b) (Nat_decEq a b) t f =
  if Nat.eqb (nat_of_lean a) (nat_of_lean b) then t else f.
Proof.
  intros A a b t f. unfold ite, dite, Nat_decEq.
  pose proof (Nat_beq_eq a b) as H.
  generalize (Nat_decEq__proof_1 a b).
  destruct (Nat_beq a b); intro hp; cbn [bool_of_lean] in H; rewrite <- H; reflexivity.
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
    unfold dite, Nat_decLe, Decidable_decide.
    cbn [decide].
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
    unfold dite, Nat_decLe, Decidable_decide.
    cbn [decide].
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

(** [Z_of_lean] homomorphisms (avoids unary [nat] blowup on 32-bit literals). *)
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
Proof.
  intros A a b t f. rewrite ite_Nat_le, <- Nat_ble_eq, Nat_ble_Z. reflexivity.
Qed.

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

Ltac lean_ops :=
  cbv beta iota delta [HAdd_hAdd_inst7 instHAdd_inst1 instAddNat Add_add_inst1
                       HSub_hSub_inst7 instHSub_inst1 instSubNat Sub_sub_inst1
                       HMul_hMul_inst7 instHMul_inst1 instMulNat Mul_mul_inst1
                       HDiv_hDiv_inst7 instHDiv_inst1 Nat_instDiv Div_div_inst1
                       HMod_hMod_inst7 instHMod_inst1 Nat_instMod Mod_mod_inst1
                       OfNat_ofNat_inst1 instOfNatNat];
  cbn [hAdd0 add0 hSub0 sub0 hMul0 mul0 hDiv0 div0 hMod0 mod0 ofNat0];
  cbv beta.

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

Ltac eval_one_unary c :=
  let rhs := fresh "rhs" in
  let H := fresh "Hc" in
  evar (rhs : Z);
  assert (H : Z_of_lean c = rhs) by (vm_compute; subst rhs; reflexivity);
  rewrite H; clear H; subst rhs.

Ltac eval_lean_const :=
  repeat match goal with
  | |- context [Z_of_lean (double ?x)] => eval_one_lean_const (double x)
  | |- context [Z_of_lean (Nat_succ (double ?x))] => eval_one_lean_const (Nat_succ (double x))
  | |- context [Z_of_lean (Nat_succ ?x)] => eval_one_unary (Nat_succ x)
  | |- context [Z_of_lean Nat_zero] => rewrite Z_of_lean_zero
  end;
  try (change (2 ^ 32) with 4294967296 in *);
  try (change (2 ^ 31) with 2147483648 in *).

(** ** Bitwise Bridge: [bitwiseAux] <-> [Z.land] / [Z.lor] / [Z.lxor] *)

Lemma bitwiseAux_step : forall f k a b,
  JasminRISCV_RocqExport_bitwiseAux f (Nat_succ k) a b =
  Nat_add
    (ite Nat (eq (f (Decidable_decide (eq (Nat_mod a 2%Nat) 1%Nat) (Nat_decEq (Nat_mod a 2%Nat) 1%Nat))
                    (Decidable_decide (eq (Nat_mod b 2%Nat) 1%Nat) (Nat_decEq (Nat_mod b 2%Nat) 1%Nat)))
                 Bool_true)
             (instDecidableEqBool _ Bool_true) 1%Nat 0%Nat)
    (Nat_mul 2%Nat (JasminRISCV_RocqExport_bitwiseAux f k (Nat_div a 2%Nat) (Nat_div b 2%Nat))).
Proof. reflexivity. Qed.

Lemma bitwiseAux_testbit : forall (f : Bool -> Bool -> Bool) (g : bool -> bool -> bool),
  (forall x y, bool_of_lean (f x y) = g (bool_of_lean x) (bool_of_lean y)) ->
  forall (k a b : Nat) (i : Z),
  (0 <= i)%Z ->
  Z.testbit (Z_of_lean (JasminRISCV_RocqExport_bitwiseAux f k a b)) i =
  if (i <? Z_of_lean k)%Z
  then g (Z.testbit (Z_of_lean a) i) (Z.testbit (Z_of_lean b) i)
  else false.
Proof.
  intros f g Hfg k. induction k as [|k IH]; intros a b i Hi.
  - change (JasminRISCV_RocqExport_bitwiseAux f Nat_zero a b) with Nat_zero.
    rewrite Z_of_lean_zero.
    replace (i <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    apply Z.testbit_0_l.
  - rewrite bitwiseAux_step.
    rewrite Z_of_lean_add, Z_of_lean_mul.
    set (bit := f (Decidable_decide (eq (Nat_mod a 2%Nat) 1%Nat) (Nat_decEq (Nat_mod a 2%Nat) 1%Nat))
                  (Decidable_decide (eq (Nat_mod b 2%Nat) 1%Nat) (Nat_decEq (Nat_mod b 2%Nat) 1%Nat))).
    assert (Hbit : bool_of_lean bit = g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)).
    { unfold bit. rewrite Hfg, decide_Nat_eq_Z, decide_Nat_eq_Z, Z_of_lean_mod, Z_of_lean_mod.
      eval_lean_const.
      f_equal;
      [ rewrite Z.bit0_odd; pose proof (Z_of_lean_nonneg a);
        destruct (Z_of_lean a mod 2 =? 1)%Z eqn:Ea;
        [ apply Z.eqb_eq in Ea; symmetry; apply Z.odd_spec; exists (Z_of_lean a / 2)%Z;
          pose proof (Z.div_mod (Z_of_lean a) 2 ltac:(lia)); lia
        | apply Z.eqb_neq in Ea; destruct (Z.odd (Z_of_lean a)) eqn:Eo; [|reflexivity];
          apply Z.odd_spec in Eo; destruct Eo as [q Hq];
          assert (Hmod : (Z_of_lean a mod 2 = 1)%Z) by (rewrite Hq, Z.add_comm, Z.mul_comm, Z.mod_add by lia; reflexivity);
          lia ]
      | rewrite Z.bit0_odd; pose proof (Z_of_lean_nonneg b);
        destruct (Z_of_lean b mod 2 =? 1)%Z eqn:Eb;
        [ apply Z.eqb_eq in Eb; symmetry; apply Z.odd_spec; exists (Z_of_lean b / 2)%Z;
          pose proof (Z.div_mod (Z_of_lean b) 2 ltac:(lia)); lia
        | apply Z.eqb_neq in Eb; destruct (Z.odd (Z_of_lean b)) eqn:Eo; [|reflexivity];
          apply Z.odd_spec in Eo; destruct Eo as [q Hq];
          assert (Hmod : (Z_of_lean b mod 2 = 1)%Z) by (rewrite Hq, Z.add_comm, Z.mul_comm, Z.mod_add by lia; reflexivity);
          lia ] ]. }
    set (c := ite Nat (eq bit Bool_true) (instDecidableEqBool bit Bool_true) 1%Nat 0%Nat).
    assert (Hc : Z_of_lean c = if bool_of_lean bit then 1%Z else 0%Z).
    { unfold c. destruct bit; reflexivity. }
    rewrite Hc, Hbit.
    change (Z_of_lean 2%Nat) with 2%Z.
    set (rest := JasminRISCV_RocqExport_bitwiseAux f k (Nat_div a 2%Nat) (Nat_div b 2%Nat)).
    pose proof (Z_of_lean_nonneg rest) as Hrest.
    pose proof (Z_of_lean_nonneg k) as Hk.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Z_of_lean_succ.
      replace (0 <? 1 + Z_of_lean k)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z.bit0_odd.
      destruct (g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)).
      * apply Z.odd_spec. exists (Z_of_lean rest). lia.
      * destruct (Z.odd (0 + 2 * Z_of_lean rest))%Z eqn:Eo; [|reflexivity].
        apply Z.odd_spec in Eo. destruct Eo as [q Hq]. lia.
    + replace i with (Z.succ (i - 1))%Z by lia.
      assert (Hlhs : Z.testbit ((if g (Z.testbit (Z_of_lean a) 0) (Z.testbit (Z_of_lean b) 0)
                                 then 1 else 0) + 2 * Z_of_lean rest)%Z (Z.succ (i - 1)) =
                     Z.testbit (Z_of_lean rest) (i - 1)).
      { destruct (g _ _);
        [ replace (1 + 2 * Z_of_lean rest)%Z with (2 * Z_of_lean rest + 1)%Z by lia;
          apply Z.testbit_odd_succ; lia
        | replace (0 + 2 * Z_of_lean rest)%Z with (2 * Z_of_lean rest)%Z by lia;
          apply Z.testbit_even_succ; lia ]. }
      rewrite Hlhs. unfold rest. rewrite IH by lia.
      rewrite Z_of_lean_div, Z_of_lean_div.
      change (Z_of_lean 2%Nat) with (2 ^ 1)%Z.
      rewrite <- !Z.shiftr_div_pow2 by lia.
      rewrite !Z.shiftr_spec by lia.
      replace (i - 1 + 1)%Z with (Z.succ (i - 1))%Z by lia.
      rewrite Z_of_lean_succ.
      replace (Z.succ (i - 1) <? 1 + Z_of_lean k)%Z with (i - 1 <? Z_of_lean k)%Z by
        (destruct (i - 1 <? Z_of_lean k)%Z eqn:E;
         [ apply Z.ltb_lt in E; symmetry; apply Z.ltb_lt; lia
         | apply Z.ltb_ge in E; symmetry; apply Z.ltb_ge; lia ]).
      reflexivity.
Qed.

(** ** Type Bijections Between Back-Translated Lean Types & Upstream Rocq Types *)

Definition tr_register (r : JasminRISCV_Register) : UpstreamSpec.register :=
  match r with
  | JasminRISCV_Register_RA => RA | JasminRISCV_Register_SP => SP
  | JasminRISCV_Register_X5 => X5 | JasminRISCV_Register_X6 => X6
  | JasminRISCV_Register_X7 => X7 | JasminRISCV_Register_X8 => X8
  | JasminRISCV_Register_X9 => X9 | JasminRISCV_Register_X10 => X10
  | JasminRISCV_Register_X11 => X11 | JasminRISCV_Register_X12 => X12
  | JasminRISCV_Register_X13 => X13 | JasminRISCV_Register_X14 => X14
  | JasminRISCV_Register_X15 => X15 | JasminRISCV_Register_X16 => X16
  | JasminRISCV_Register_X17 => X17 | JasminRISCV_Register_X18 => X18
  | JasminRISCV_Register_X19 => X19 | JasminRISCV_Register_X20 => X20
  | JasminRISCV_Register_X21 => X21 | JasminRISCV_Register_X22 => X22
  | JasminRISCV_Register_X23 => X23 | JasminRISCV_Register_X24 => X24
  | JasminRISCV_Register_X25 => X25 | JasminRISCV_Register_X26 => X26
  | JasminRISCV_Register_X27 => X27 | JasminRISCV_Register_X28 => X28
  | JasminRISCV_Register_X29 => X29 | JasminRISCV_Register_X30 => X30
  | JasminRISCV_Register_X31 => X31
  end.

Definition tr_register_inv (r : UpstreamSpec.register) : JasminRISCV_Register :=
  match r with
  | RA => JasminRISCV_Register_RA | SP => JasminRISCV_Register_SP
  | X5 => JasminRISCV_Register_X5 | X6 => JasminRISCV_Register_X6
  | X7 => JasminRISCV_Register_X7 | X8 => JasminRISCV_Register_X8
  | X9 => JasminRISCV_Register_X9 | X10 => JasminRISCV_Register_X10
  | X11 => JasminRISCV_Register_X11 | X12 => JasminRISCV_Register_X12
  | X13 => JasminRISCV_Register_X13 | X14 => JasminRISCV_Register_X14
  | X15 => JasminRISCV_Register_X15 | X16 => JasminRISCV_Register_X16
  | X17 => JasminRISCV_Register_X17 | X18 => JasminRISCV_Register_X18
  | X19 => JasminRISCV_Register_X19 | X20 => JasminRISCV_Register_X20
  | X21 => JasminRISCV_Register_X21 | X22 => JasminRISCV_Register_X22
  | X23 => JasminRISCV_Register_X23 | X24 => JasminRISCV_Register_X24
  | X25 => JasminRISCV_Register_X25 | X26 => JasminRISCV_Register_X26
  | X27 => JasminRISCV_Register_X27 | X28 => JasminRISCV_Register_X28
  | X29 => JasminRISCV_Register_X29 | X30 => JasminRISCV_Register_X30
  | X31 => JasminRISCV_Register_X31
  end.

Theorem register_bijection :
  (forall r, tr_register_inv (tr_register r) = r) /\
  (forall r, tr_register (tr_register_inv r) = r).
Proof. split; intros []; reflexivity. Qed.

Definition tr_signedness (s : JasminRISCV_Signedness) : UpstreamSpec.signedness :=
  match s with
  | JasminRISCV_Signedness_signed => Signed
  | JasminRISCV_Signedness_unsigned => Unsigned
  end.

Definition tr_signedness_inv (s : UpstreamSpec.signedness) : JasminRISCV_Signedness :=
  match s with
  | Signed => JasminRISCV_Signedness_signed
  | Unsigned => JasminRISCV_Signedness_unsigned
  end.

Theorem signedness_bijection :
  (forall s, tr_signedness_inv (tr_signedness s) = s) /\
  (forall s, tr_signedness (tr_signedness_inv s) = s).
Proof. split; intros []; reflexivity. Qed.

Definition tr_wsize (ws : JasminRISCV_WSize) : UpstreamSpec.wsize :=
  match ws with
  | JasminRISCV_WSize_u8 => U8 | JasminRISCV_WSize_u16 => U16
  | JasminRISCV_WSize_u32 => U32 | JasminRISCV_WSize_u64 => U64
  | JasminRISCV_WSize_u128 => U128 | JasminRISCV_WSize_u256 => U256
  end.

Definition tr_wsize_inv (ws : UpstreamSpec.wsize) : JasminRISCV_WSize :=
  match ws with
  | U8 => JasminRISCV_WSize_u8 | U16 => JasminRISCV_WSize_u16
  | U32 => JasminRISCV_WSize_u32 | U64 => JasminRISCV_WSize_u64
  | U128 => JasminRISCV_WSize_u128 | U256 => JasminRISCV_WSize_u256
  end.

Theorem wsize_bijection :
  (forall ws, tr_wsize_inv (tr_wsize ws) = ws) /\
  (forall ws, tr_wsize (tr_wsize_inv ws) = ws).
Proof. split; intros []; reflexivity. Qed.

Definition tr_cond_kind (ck : JasminRISCV_ConditionKind) : UpstreamSpec.condition_kind :=
  match ck with
  | JasminRISCV_ConditionKind_eq => UpstreamSpec.EQ
  | JasminRISCV_ConditionKind_ne => UpstreamSpec.NE
  | JasminRISCV_ConditionKind_lt s => UpstreamSpec.LT (tr_signedness s)
  | JasminRISCV_ConditionKind_ge s => UpstreamSpec.GE (tr_signedness s)
  end.

Definition tr_cond_kind_inv (ck : UpstreamSpec.condition_kind) : JasminRISCV_ConditionKind :=
  match ck with
  | UpstreamSpec.EQ => JasminRISCV_ConditionKind_eq
  | UpstreamSpec.NE => JasminRISCV_ConditionKind_ne
  | UpstreamSpec.LT s => JasminRISCV_ConditionKind_lt (tr_signedness_inv s)
  | UpstreamSpec.GE s => JasminRISCV_ConditionKind_ge (tr_signedness_inv s)
  end.

Theorem cond_kind_bijection :
  (forall ck, tr_cond_kind_inv (tr_cond_kind ck) = ck) /\
  (forall ck, tr_cond_kind (tr_cond_kind_inv ck) = ck).
Proof. split; intros [| |[]|[]]; reflexivity. Qed.

Definition tr_caimm_cond (c : JasminRISCV_RiscvCAimmCond) : UpstreamSpec.riscv_caimm_cond :=
  match c with
  | JasminRISCV_RiscvCAimmCond_bits12Signed => CAimmC_riscv_12bits_signed
  | JasminRISCV_RiscvCAimmCond_bits5Unsigned => CAimmC_riscv_5bits_unsigned
  | JasminRISCV_RiscvCAimmCond_bits2Unsigned => CAimmC_riscv_2bits_unsigned
  end.

Definition tr_caimm_cond_inv (c : UpstreamSpec.riscv_caimm_cond) : JasminRISCV_RiscvCAimmCond :=
  match c with
  | CAimmC_riscv_12bits_signed => JasminRISCV_RiscvCAimmCond_bits12Signed
  | CAimmC_riscv_5bits_unsigned => JasminRISCV_RiscvCAimmCond_bits5Unsigned
  | CAimmC_riscv_2bits_unsigned => JasminRISCV_RiscvCAimmCond_bits2Unsigned
  end.

Theorem caimm_cond_bijection :
  (forall c, tr_caimm_cond_inv (tr_caimm_cond c) = c) /\
  (forall c, tr_caimm_cond (tr_caimm_cond_inv c) = c).
Proof. split; intros []; reflexivity. Qed.

Definition tr_op (op : JasminRISCV_RiscvOp) : UpstreamSpec.riscv_op :=
  match op with
  | JasminRISCV_RiscvOp_ADD => ADD | JasminRISCV_RiscvOp_ADDI => ADDI
  | JasminRISCV_RiscvOp_SUB => SUB | JasminRISCV_RiscvOp_SLT => SLT
  | JasminRISCV_RiscvOp_SLTI => SLTI | JasminRISCV_RiscvOp_SLTU => SLTU
  | JasminRISCV_RiscvOp_SLTIU => SLTIU | JasminRISCV_RiscvOp_AND => AND
  | JasminRISCV_RiscvOp_ANDI => ANDI | JasminRISCV_RiscvOp_OR => OR
  | JasminRISCV_RiscvOp_ORI => ORI | JasminRISCV_RiscvOp_XOR => XOR
  | JasminRISCV_RiscvOp_XORI => XORI | JasminRISCV_RiscvOp_SLL => SLL
  | JasminRISCV_RiscvOp_SLLI => SLLI | JasminRISCV_RiscvOp_SRL => SRL
  | JasminRISCV_RiscvOp_SRLI => SRLI | JasminRISCV_RiscvOp_SRA => SRA
  | JasminRISCV_RiscvOp_SRAI => SRAI | JasminRISCV_RiscvOp_MV => MV
  | JasminRISCV_RiscvOp_LA => LA | JasminRISCV_RiscvOp_LI => LI
  | JasminRISCV_RiscvOp_NOT => NOT | JasminRISCV_RiscvOp_NEG => NEG
  | JasminRISCV_RiscvOp_LOAD s ws => LOAD (tr_signedness s) (tr_wsize ws)
  | JasminRISCV_RiscvOp_STORE ws => STORE (tr_wsize ws)
  | JasminRISCV_RiscvOp_MUL => MUL | JasminRISCV_RiscvOp_MULH => MULH
  | JasminRISCV_RiscvOp_MULHU => MULHU | JasminRISCV_RiscvOp_MULHSU => MULHSU
  | JasminRISCV_RiscvOp_DIV => DIV | JasminRISCV_RiscvOp_DIVU => DIVU
  | JasminRISCV_RiscvOp_REM => REM | JasminRISCV_RiscvOp_REMU => REMU
  | JasminRISCV_RiscvOp_AES32DSI => AES32DSI | JasminRISCV_RiscvOp_AES32DSMI => AES32DSMI
  | JasminRISCV_RiscvOp_AES32ESI => AES32ESI | JasminRISCV_RiscvOp_AES32ESMI => AES32ESMI
  end.

Definition tr_op_inv (op : UpstreamSpec.riscv_op) : JasminRISCV_RiscvOp :=
  match op with
  | ADD => JasminRISCV_RiscvOp_ADD | ADDI => JasminRISCV_RiscvOp_ADDI
  | SUB => JasminRISCV_RiscvOp_SUB | SLT => JasminRISCV_RiscvOp_SLT
  | SLTI => JasminRISCV_RiscvOp_SLTI | SLTU => JasminRISCV_RiscvOp_SLTU
  | SLTIU => JasminRISCV_RiscvOp_SLTIU | AND => JasminRISCV_RiscvOp_AND
  | ANDI => JasminRISCV_RiscvOp_ANDI | OR => JasminRISCV_RiscvOp_OR
  | ORI => JasminRISCV_RiscvOp_ORI | XOR => JasminRISCV_RiscvOp_XOR
  | XORI => JasminRISCV_RiscvOp_XORI | SLL => JasminRISCV_RiscvOp_SLL
  | SLLI => JasminRISCV_RiscvOp_SLLI | SRL => JasminRISCV_RiscvOp_SRL
  | SRLI => JasminRISCV_RiscvOp_SRLI | SRA => JasminRISCV_RiscvOp_SRA
  | SRAI => JasminRISCV_RiscvOp_SRAI | MV => JasminRISCV_RiscvOp_MV
  | LA => JasminRISCV_RiscvOp_LA | LI => JasminRISCV_RiscvOp_LI
  | NOT => JasminRISCV_RiscvOp_NOT | NEG => JasminRISCV_RiscvOp_NEG
  | LOAD s ws => JasminRISCV_RiscvOp_LOAD (tr_signedness_inv s) (tr_wsize_inv ws)
  | STORE ws => JasminRISCV_RiscvOp_STORE (tr_wsize_inv ws)
  | MUL => JasminRISCV_RiscvOp_MUL | MULH => JasminRISCV_RiscvOp_MULH
  | MULHU => JasminRISCV_RiscvOp_MULHU | MULHSU => JasminRISCV_RiscvOp_MULHSU
  | DIV => JasminRISCV_RiscvOp_DIV | DIVU => JasminRISCV_RiscvOp_DIVU
  | REM => JasminRISCV_RiscvOp_REM | REMU => JasminRISCV_RiscvOp_REMU
  | AES32DSI => JasminRISCV_RiscvOp_AES32DSI | AES32DSMI => JasminRISCV_RiscvOp_AES32DSMI
  | AES32ESI => JasminRISCV_RiscvOp_AES32ESI | AES32ESMI => JasminRISCV_RiscvOp_AES32ESMI
  end.

Theorem op_bijection :
  (forall op, tr_op_inv (tr_op op) = op) /\
  (forall op, tr_op (tr_op_inv op) = op).
Proof.
  split; intro op; destruct op; try reflexivity;
    repeat match goal with
    | x : JasminRISCV_Signedness |- _ => destruct x
    | x : JasminRISCV_WSize |- _ => destruct x
    | x : signedness |- _ => destruct x
    | x : wsize |- _ => destruct x
    end; reflexivity.
Qed.

(** ** Per-Operation Equivalence Proofs *)

Local Open Scope Z_scope.

Lemma isNeg32_eq : forall a : Nat,
  bool_of_lean (JasminRISCV_RocqExport_isNeg32 a) = (wsigned (Z_of_lean a) <? 0).
Proof.
  intro a. unfold JasminRISCV_RocqExport_isNeg32. lean_ops.
  rewrite decide_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
  unfold wsigned, wunsigned, M32, H32.
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  assert (Hmod : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  destruct (2147483648 <=? Z_of_lean a mod 4294967296) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E];
    destruct (Z_of_lean a mod 4294967296 <? 2147483648) eqn:E2;
    [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2 | apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2];
    lia.
Qed.

Lemma abs32_eq : forall a : Nat,
  Z_of_lean (JasminRISCV_RocqExport_abs32 a) = Z.abs (wsigned (Z_of_lean a)).
Proof.
  intro a. unfold JasminRISCV_RocqExport_abs32. lean_ops.
  rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
  unfold wsigned, wunsigned, M32, H32.
  change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
  assert (Hmod : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  destruct (2147483648 <=? Z_of_lean a mod 4294967296) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - rewrite Z_of_lean_sub by (rewrite Z_of_lean_mod; eval_lean_const; lia).
    rewrite Z_of_lean_mod. eval_lean_const.
    destruct (Z_of_lean a mod 4294967296 <? 2147483648) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
  - rewrite Z_of_lean_mod. eval_lean_const.
    destruct (Z_of_lean a mod 4294967296 <? 2147483648) eqn:E2;
      [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
Qed.

Theorem equiv_add32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_add32 a b) = riscv_add_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_add32, riscv_add_semi, wrepr, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_add, Z_of_lean_mod, Z_of_lean_mod.
  eval_lean_const. reflexivity.
Qed.

Theorem equiv_sub32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_sub32 a b) = riscv_sub_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_sub32, riscv_sub_semi, wrepr, wunsigned, M32.
  lean_ops.
  rewrite Z_of_lean_mod, Z_of_lean_add, Z_of_lean_sub;
    [| rewrite Z_of_lean_mod; eval_lean_const;
       pose proof (Z.mod_pos_bound (Z_of_lean b) 4294967296 ltac:(lia)); lia].
  rewrite Z_of_lean_mod, Z_of_lean_mod. eval_lean_const.
  replace (Z_of_lean a mod 4294967296 + (4294967296 - Z_of_lean b mod 4294967296))
    with ((Z_of_lean a mod 4294967296 - Z_of_lean b mod 4294967296) + 1 * 4294967296) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem equiv_neg32 : forall a : Nat,
  Z_of_lean (JasminRISCV_RocqExport_neg32 a) = riscv_neg_semi (Z_of_lean a).
Proof.
  intro a. unfold JasminRISCV_RocqExport_neg32, riscv_neg_semi, wrepr, wunsigned, M32.
  lean_ops.
  rewrite Z_of_lean_mod, Z_of_lean_sub;
    [| rewrite Z_of_lean_mod; eval_lean_const;
       pose proof (Z.mod_pos_bound (Z_of_lean a) 4294967296 ltac:(lia)); lia].
  rewrite Z_of_lean_mod. eval_lean_const.
  replace (4294967296 - Z_of_lean a mod 4294967296)
    with (- (Z_of_lean a mod 4294967296) + 1 * 4294967296) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem equiv_not32 : forall a : Nat,
  Z_of_lean (JasminRISCV_RocqExport_not32 a) = riscv_not_semi (Z_of_lean a).
Proof.
  intro a. unfold JasminRISCV_RocqExport_not32, riscv_not_semi, wrepr, wunsigned, M32.
  lean_ops.
  rewrite Z_of_lean_sub;
    [| rewrite Z_of_lean_mod; eval_lean_const;
       pose proof (Z.mod_pos_bound (Z_of_lean a) 4294967296 ltac:(lia)); lia].
  rewrite Z_of_lean_mod. eval_lean_const.
  set (u := Z_of_lean a mod 4294967296).
  assert (Hu : 0 <= u < 4294967296) by (apply Z.mod_pos_bound; lia).
  assert (Hlx : Z.lxor u (4294967296 - 1) = 4294967296 - 1 - u).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.lxor_spec.
    destruct (Z.ltb i 32) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
    - replace (Z.testbit (4294967296 - 1) i) with true by
        (symmetry; change (4294967296 - 1) with (Z.ones 32);
         rewrite Z.testbit_ones_nonneg by lia; apply Z.ltb_lt; lia).
      rewrite xorb_true_r.
      replace (4294967296 - 1 - u) with (Z.lnot u mod 2 ^ 32) by
        (unfold Z.lnot, Z.pred; change (2 ^ 32) with 4294967296;
         replace (- u + -1) with ((4294967296 - 1 - u) + (-1) * 4294967296) by lia;
         rewrite Z.mod_add by lia; rewrite Z.mod_small by lia; reflexivity).
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite Z.lnot_spec by lia. reflexivity.
    - rewrite Z.bits_above_log2; [| lia | destruct (Z.eq_dec u 0) as [->|Hnz]; [simpl; lia |
        assert (Z.log2 u < 32) by (apply Z.log2_lt_pow2; [lia | change (2 ^ 32) with 4294967296; lia]); lia]].
      rewrite Z.bits_above_log2 with (a := 4294967296 - 1); [| lia | simpl; lia].
      symmetry. apply Z.bits_above_log2; [lia |].
      destruct (Z.eq_dec (4294967296 - 1 - u) 0) as [->|Hnz]; [simpl; lia |].
      assert (Z.log2 (4294967296 - 1 - u) < 32) by (apply Z.log2_lt_pow2; [lia | change (2 ^ 32) with 4294967296; lia]).
      lia. }
  rewrite Hlx, Z.mod_small by lia. lia.
Qed.

Theorem equiv_slt32Bool : forall a b : Nat,
  bool_of_lean (JasminRISCV_RocqExport_slt32Bool a b) = (wsigned (Z_of_lean a) <? wsigned (Z_of_lean b)).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_slt32Bool. lean_ops.
  rewrite decide_Nat_lt_Z, !Z_of_lean_mod, !Z_of_lean_add, !Z_of_lean_mod.
  unfold wsigned, wunsigned, M32, H32. eval_lean_const.
  assert (Ha : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  assert (Hb : 0 <= Z_of_lean b mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  assert (Hsa : (Z_of_lean a mod 4294967296 + 2147483648) mod 4294967296 =
                (if Z_of_lean a mod 4294967296 <? 2147483648 then Z_of_lean a mod 4294967296
                 else Z_of_lean a mod 4294967296 - 4294967296) + 2147483648).
  { destruct (Z_of_lean a mod 4294967296 <? 2147483648) eqn:E;
    [apply Z.ltb_lt in E; rewrite Z.mod_small by lia; lia
    | apply Z.ltb_ge in E;
      replace (Z_of_lean a mod 4294967296 + 2147483648) with
        ((Z_of_lean a mod 4294967296 - 2147483648) + 1 * 4294967296) by lia;
      rewrite Z.mod_add by lia; rewrite Z.mod_small by lia; lia]. }
  assert (Hsb : (Z_of_lean b mod 4294967296 + 2147483648) mod 4294967296 =
                (if Z_of_lean b mod 4294967296 <? 2147483648 then Z_of_lean b mod 4294967296
                 else Z_of_lean b mod 4294967296 - 4294967296) + 2147483648).
  { destruct (Z_of_lean b mod 4294967296 <? 2147483648) eqn:E;
    [apply Z.ltb_lt in E; rewrite Z.mod_small by lia; lia
    | apply Z.ltb_ge in E;
      replace (Z_of_lean b mod 4294967296 + 2147483648) with
        ((Z_of_lean b mod 4294967296 - 2147483648) + 1 * 4294967296) by lia;
      rewrite Z.mod_add by lia; rewrite Z.mod_small by lia; lia]. }
  rewrite Hsa, Hsb.
  set (sa := if Z_of_lean a mod 4294967296 <? 2147483648 then Z_of_lean a mod 4294967296
             else Z_of_lean a mod 4294967296 - 4294967296).
  set (sb := if Z_of_lean b mod 4294967296 <? 2147483648 then Z_of_lean b mod 4294967296
             else Z_of_lean b mod 4294967296 - 4294967296).
  destruct (sa + 2147483648 <? sb + 2147483648) eqn:E;
    [apply Z.ltb_lt in E; symmetry; apply Z.ltb_lt; lia
    | apply Z.ltb_ge in E; symmetry; apply Z.ltb_ge; lia].
Qed.

Theorem equiv_sltu32Bool : forall a b : Nat,
  bool_of_lean (JasminRISCV_RocqExport_sltu32Bool a b) = (wunsigned (Z_of_lean a) <? wunsigned (Z_of_lean b)).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_sltu32Bool. lean_ops.
  rewrite decide_Nat_lt_Z, !Z_of_lean_mod. eval_lean_const. reflexivity.
Qed.

Theorem equiv_slt32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_slt32 a b) = riscv_slt_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_slt32, riscv_slt_semi.
  pose proof (equiv_slt32Bool a b) as H.
  unfold ite, dite. destruct (JasminRISCV_RocqExport_slt32Bool a b); simpl in *; rewrite <- H; reflexivity.
Qed.

Theorem equiv_sltu32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_sltu32 a b) = riscv_sltu_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_sltu32, riscv_sltu_semi.
  pose proof (equiv_sltu32Bool a b) as H.
  unfold ite, dite. destruct (JasminRISCV_RocqExport_sltu32Bool a b); simpl in *; rewrite <- H; reflexivity.
Qed.

Theorem equiv_and32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_and32 a b) = riscv_and_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_and32, riscv_and_semi, wrepr, wunsigned, M32.
  lean_ops. apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_and andb ltac:(intros [] []; reflexivity)) by lia.
  rewrite !Z_of_lean_mod. eval_lean_const. change 4294967296 with (2 ^ 32).
  destruct (i <? 32) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.land_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Theorem equiv_or32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_or32 a b) = riscv_or_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_or32, riscv_or_semi, wrepr, wunsigned, M32.
  lean_ops. apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_or orb ltac:(intros [] []; reflexivity)) by lia.
  rewrite !Z_of_lean_mod. eval_lean_const. change 4294967296 with (2 ^ 32).
  destruct (i <? 32) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Theorem equiv_xor32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_xor32 a b) = riscv_xor_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_xor32, riscv_xor_semi, wrepr, wunsigned, M32.
  lean_ops. apply Z.bits_inj'. intros i Hi.
  rewrite (bitwiseAux_testbit Bool_xor xorb ltac:(intros [] []; reflexivity)) by lia.
  rewrite !Z_of_lean_mod. eval_lean_const. change 4294967296 with (2 ^ 32).
  destruct (i <? 32) eqn:Elt; [apply Z.ltb_lt in Elt | apply Z.ltb_ge in Elt].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma shamt_land31 : forall b : Z,
  Z.land (b mod 256) 31 = b mod 32.
Proof.
  intro b. change 31 with (Z.ones 5).
  rewrite Z.land_ones by lia.
  change (2 ^ 5) with 32.
  replace 256 with (32 * 8) by lia.
  rewrite Z.rem_mul_r by lia.
  rewrite Z.mul_comm, Z.mod_add, Z.mod_mod by lia. reflexivity.
Qed.

Theorem equiv_sll32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_sll32 a b) = riscv_sll_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_sll32, riscv_sll_semi, wrepr, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_shiftLeft, !Z_of_lean_mod.
  eval_lean_const. rewrite shamt_land31.
  assert (Hsh : 0 <= Z_of_lean b mod 32 < 32) by (apply Z.mod_pos_bound; lia).
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Theorem equiv_srl32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_srl32 a b) = riscv_srl_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_srl32, riscv_srl_semi, wrepr, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_shiftRight, !Z_of_lean_mod.
  eval_lean_const. rewrite shamt_land31.
  assert (Hsh : 0 <= Z_of_lean b mod 32 < 32) by (apply Z.mod_pos_bound; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hlt : 0 <= Z_of_lean a mod 4294967296 / 2 ^ (Z_of_lean b mod 32) < 4294967296).
  { assert (Hu : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
    assert (Hp : 0 < 2 ^ (Z_of_lean b mod 32)) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
  symmetry. apply Z.mod_small. exact Hlt.
Qed.

Theorem equiv_sra32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_sra32 a b) = riscv_sra_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_sra32, riscv_sra_semi, wrepr, wsigned, wunsigned, M32, H32.
  lean_ops. rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
  rewrite shamt_land31.
  assert (Hsh : 0 <= Z_of_lean b mod 32 < 32) by (apply Z.mod_pos_bound; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hu : 0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  destruct (2147483648 <=? Z_of_lean a mod 4294967296) eqn:E;
    [apply Z.leb_le in E | apply Z.leb_gt in E].
  - replace (Z_of_lean a mod 4294967296 <? 2147483648) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Z_of_lean_mod, Z_of_lean_add.
    rewrite Z_of_lean_sub.
    2:{ rewrite Z_of_lean_shiftLeft, Z_of_lean_sub.
        - rewrite Z_of_lean_mod. eval_lean_const.
          assert (Hpow : 2 ^ (32 - Z_of_lean b mod 32) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
          change (2 ^ 32) with 4294967296 in Hpow. lia.
        - rewrite Z_of_lean_mod. eval_lean_const. lia. }
    rewrite Z_of_lean_shiftRight, Z_of_lean_shiftLeft, Z_of_lean_sub;
      [| rewrite Z_of_lean_mod; eval_lean_const; lia].
    rewrite !Z_of_lean_mod. eval_lean_const. rewrite ?Z.mul_1_l.
    assert (Hmul : 2 ^ (32 - Z_of_lean b mod 32) * 2 ^ (Z_of_lean b mod 32) = 4294967296).
    { rewrite <- Z.pow_add_r by lia. replace (32 - Z_of_lean b mod 32 + Z_of_lean b mod 32) with 32 by lia. reflexivity. }
    replace (Z_of_lean a mod 4294967296 - 4294967296)
      with (Z_of_lean a mod 4294967296 + (- (2 ^ (32 - Z_of_lean b mod 32))) * 2 ^ (Z_of_lean b mod 32)) by lia.
    rewrite Z.div_add by (apply Z.pow_nonzero; lia).
    replace (Z_of_lean a mod 4294967296 / 2 ^ (Z_of_lean b mod 32) +
             (4294967296 - 2 ^ (32 - Z_of_lean b mod 32)))
      with ((Z_of_lean a mod 4294967296 / 2 ^ (Z_of_lean b mod 32) +
             - 2 ^ (32 - Z_of_lean b mod 32)) + 1 * 4294967296) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - replace (Z_of_lean a mod 4294967296 <? 2147483648) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z_of_lean_shiftRight, !Z_of_lean_mod. eval_lean_const.
    assert (Hlt : 0 <= Z_of_lean a mod 4294967296 / 2 ^ (Z_of_lean b mod 32) < 4294967296).
    { assert (Hp : 0 < 2 ^ (Z_of_lean b mod 32)) by (apply Z.pow_pos_nonneg; lia).
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    symmetry. apply Z.mod_small. exact Hlt.
Qed.

Theorem equiv_mul32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_mul32 a b) = riscv_mul_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_mul32, riscv_mul_semi, wrepr, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_mul, !Z_of_lean_mod. eval_lean_const. reflexivity.
Qed.

Theorem equiv_mulhu32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_mulhu32 a b) = riscv_mulhu_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_mulhu32, riscv_mulhu_semi, wrepr, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_mod, Z_of_lean_div, Z_of_lean_mul, !Z_of_lean_mod. eval_lean_const. reflexivity.
Qed.

Lemma neg32_of_lean : forall n : Nat,
  Z_of_lean (JasminRISCV_RocqExport_neg32 n) = (- Z_of_lean n) mod 2 ^ 32.
Proof.
  intro n. rewrite equiv_neg32. unfold riscv_neg_semi, wrepr, wunsigned, M32.
  replace (- (Z_of_lean n mod 2 ^ 32))
    with (- Z_of_lean n + (Z_of_lean n / 2 ^ 32) * 2 ^ 32)
    by (pose proof (Z.div_mod (Z_of_lean n) (2 ^ 32) ltac:(lia)); lia).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma neg_div_M32 : forall p : Z,
  0 <= p -> (- p) / 2 ^ 32 = - ((p + 4294967295) / 4294967296).
Proof.
  intros p Hp.
  pose proof (Z.div_mod p (2 ^ 32) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p (2 ^ 32) ltac:(lia)) as Hmb.
  set (q := p / 2 ^ 32) in *.
  set (r := p mod 2 ^ 32) in *.
  destruct (Z.eq_dec r 0) as [Hr|Hr].
  - replace (- p) with (0 + (- q) * 2 ^ 32) by lia.
    rewrite Z.div_add by lia.
    replace (p + 4294967295) with (4294967295 + q * 4294967296) by lia.
    rewrite Z.div_add by lia.
    change (0 / 2 ^ 32) with 0. change (4294967295 / 4294967296) with 0. lia.
  - replace (- p) with ((2 ^ 32 - r) + (- q - 1) * 2 ^ 32) by lia.
    rewrite Z.div_add by lia.
    rewrite Z.div_small by lia.
    replace (p + 4294967295) with ((r - 1) + (q + 1) * 4294967296) by lia.
    rewrite Z.div_add by lia.
    rewrite Z.div_small by lia. lia.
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

Ltac lean_bool :=
  rewrite ?beq_bool_eval, ?beq_nat_eval, ?ite_bool_eq_true.

Theorem equiv_mulh32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_mulh32 a b) = riscv_mulh_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_mulh32, riscv_mulh_semi, wrepr, M32.
  lean_ops.
  pose proof (isNeg32_eq a) as Hna.
  pose proof (isNeg32_eq b) as Hnb.
  pose proof (abs32_eq a) as Haa.
  pose proof (abs32_eq b) as Hab.
  set (sa := JasminRISCV_RocqExport_isNeg32 a) in *.
  set (sb := JasminRISCV_RocqExport_isNeg32 b) in *.
  set (p := Nat_mul (JasminRISCV_RocqExport_abs32 a) (JasminRISCV_RocqExport_abs32 b)).
  assert (Hp : Z_of_lean p = Z.abs (wsigned (Z_of_lean a) * wsigned (Z_of_lean b))).
  { unfold p. rewrite Z_of_lean_mul, Haa, Hab, Z.abs_mul. reflexivity. }
  assert (Hpnn : 0 <= Z_of_lean p) by (apply Z_of_lean_nonneg).
  destruct sa, sb; cbn [bool_of_lean] in Hna, Hnb; symmetry in Hna; symmetry in Hnb;
    [ apply Z.ltb_ge in Hna; apply Z.ltb_ge in Hnb
    | apply Z.ltb_ge in Hna; apply Z.ltb_lt in Hnb
    | apply Z.ltb_lt in Hna; apply Z.ltb_ge in Hnb
    | apply Z.ltb_lt in Hna; apply Z.ltb_lt in Hnb ];
    lean_bool; lean_ops.
  - (* + * + >= 0 *)
    rewrite Z_of_lean_mod, Z_of_lean_div. eval_lean_const.
    replace (wsigned (Z_of_lean a) * wsigned (Z_of_lean b)) with (Z_of_lean p) by
      (rewrite Hp, Z.abs_eq by nia; reflexivity).
    reflexivity.
  - (* + * - <= 0 *)
    rewrite neg32_of_lean, Z_of_lean_div, Z_of_lean_add. eval_lean_const.
    rewrite <- neg_div_M32 by exact Hpnn.
    replace (wsigned (Z_of_lean a) * wsigned (Z_of_lean b)) with (- Z_of_lean p) by
      (rewrite Hp, Z.abs_neq by nia; lia).
    reflexivity.
  - (* - * + <= 0 *)
    rewrite neg32_of_lean, Z_of_lean_div, Z_of_lean_add. eval_lean_const.
    rewrite <- neg_div_M32 by exact Hpnn.
    replace (wsigned (Z_of_lean a) * wsigned (Z_of_lean b)) with (- Z_of_lean p) by
      (rewrite Hp, Z.abs_neq by nia; lia).
    reflexivity.
  - (* - * - >= 0 *)
    rewrite Z_of_lean_mod, Z_of_lean_div. eval_lean_const.
    replace (wsigned (Z_of_lean a) * wsigned (Z_of_lean b)) with (Z_of_lean p) by
      (rewrite Hp, Z.abs_eq by nia; reflexivity).
    reflexivity.
Qed.

Theorem equiv_mulhsu32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_mulhsu32 a b) = riscv_mulhsu_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_mulhsu32, riscv_mulhsu_semi, wrepr, M32.
  lean_ops.
  pose proof (isNeg32_eq a) as Hna.
  pose proof (abs32_eq a) as Haa.
  assert (Hbnn : 0 <= wunsigned (Z_of_lean b)) by (unfold wunsigned, M32; apply Z.mod_pos_bound; lia).
  set (sa := JasminRISCV_RocqExport_isNeg32 a) in *.
  destruct sa; cbn [bool_of_lean] in Hna; symmetry in Hna;
    [apply Z.ltb_ge in Hna | apply Z.ltb_lt in Hna];
    lean_bool; lean_ops.
  - rewrite Z_of_lean_mod, Z_of_lean_div, Z_of_lean_mul, Z_of_lean_mod, Haa. eval_lean_const.
    unfold wunsigned, M32. change (2 ^ 32) with 4294967296.
    rewrite Z.abs_eq by lia. reflexivity.
  - rewrite neg32_of_lean, Z_of_lean_div, Z_of_lean_add, Z_of_lean_mul, Z_of_lean_mod, Haa.
    eval_lean_const. unfold wunsigned, M32 in *. change (2 ^ 32) with 4294967296 in *.
    rewrite <- neg_div_M32 by nia.
    replace (wsigned (Z_of_lean a) * (Z_of_lean b mod 4294967296))
      with (- (Z.abs (wsigned (Z_of_lean a)) * (Z_of_lean b mod 4294967296))) by
      (rewrite Z.abs_neq by lia; lia).
    reflexivity.
Qed.

Ltac eval_lean_const_in H :=
  repeat (rewrite Z_of_lean_double in H || rewrite Z_of_lean_succ in H || rewrite Z_of_lean_zero in H);
  rewrite ?Z.add_0_r, ?Z.mul_1_l in H;
  cbv [Z.add Z.mul Pos.mul Pos.add Pos.add_carry Pos.succ] in H.

Lemma wsigned_nz_of_wunsigned_nz : forall z : Z,
  wunsigned z <> 0 -> wsigned z <> 0.
Proof.
  intros z H. unfold wsigned, wunsigned, M32, H32 in *.
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648 in *.
  assert (0 <= z mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
  destruct (z mod 4294967296 <? 2147483648); lia.
Qed.

Lemma wsigned_z_of_wunsigned_z : forall z : Z,
  wunsigned z = 0 -> wsigned z = 0.
Proof.
  intros z H. unfold wsigned, wunsigned, M32, H32 in *. rewrite H. reflexivity.
Qed.

Theorem equiv_div32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_div32 a b) = riscv_div_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_div32, riscv_div_semi, wrepr, M32.
  lean_ops. lean_bool.
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod in Hb0; eval_lean_const_in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    replace (wunsigned (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    pose proof (isNeg32_eq a) as Hna.
    pose proof (isNeg32_eq b) as Hnb.
    pose proof (abs32_eq a) as Haa.
    pose proof (abs32_eq b) as Hab.
    assert (Hsb_nz : wsigned (Z_of_lean b) <> 0) by
      (apply wsigned_nz_of_wunsigned_nz; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    set (sa := JasminRISCV_RocqExport_isNeg32 a) in *.
    set (sb := JasminRISCV_RocqExport_isNeg32 b) in *.
    set (q := Nat_div (JasminRISCV_RocqExport_abs32 a) (JasminRISCV_RocqExport_abs32 b)).
    assert (Hq : Z_of_lean q = Z.abs (wsigned (Z_of_lean a)) ÷ Z.abs (wsigned (Z_of_lean b))).
    { unfold q. rewrite Z_of_lean_div, Haa, Hab, Z.quot_div_nonneg by lia. reflexivity. }
    destruct sa, sb; cbn [bool_of_lean] in Hna, Hnb; symmetry in Hna; symmetry in Hnb;
      [ apply Z.ltb_ge in Hna; apply Z.ltb_ge in Hnb
      | apply Z.ltb_ge in Hna; apply Z.ltb_lt in Hnb
      | apply Z.ltb_lt in Hna; apply Z.ltb_ge in Hnb
      | apply Z.ltb_lt in Hna; apply Z.ltb_lt in Hnb ];
      lean_bool; lean_ops.
    + rewrite Z_of_lean_mod. eval_lean_const. f_equal.
      rewrite Hq, Z.abs_eq by lia. rewrite Z.abs_eq with (n := wsigned (Z_of_lean b)) by lia.
      reflexivity.
    + rewrite neg32_of_lean. eval_lean_const. f_equal.
      rewrite Hq, Z.abs_eq by lia. rewrite Z.abs_neq with (n := wsigned (Z_of_lean b)) by lia.
      rewrite Z.quot_opp_r by lia. lia.
    + rewrite neg32_of_lean. eval_lean_const. f_equal.
      rewrite Hq, Z.abs_neq by lia. rewrite Z.abs_eq with (n := wsigned (Z_of_lean b)) by lia.
      rewrite Z.quot_opp_l by lia. lia.
    + rewrite Z_of_lean_mod. eval_lean_const. f_equal.
      rewrite Hq, Z.abs_neq by lia. rewrite Z.abs_neq with (n := wsigned (Z_of_lean b)) by lia.
      rewrite Z.quot_opp_l, Z.quot_opp_r by lia. lia.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (wunsigned (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    eval_lean_const. reflexivity.
Qed.

Theorem equiv_divu32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_divu32 a b) = riscv_divu_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_divu32, riscv_divu_semi, wrepr, M32.
  lean_ops. lean_bool.
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod in Hb0; eval_lean_const_in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    replace (wunsigned (Z_of_lean b) =? 0) with false
      by (symmetry; apply Z.eqb_neq; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    rewrite Z_of_lean_div, !Z_of_lean_mod. eval_lean_const.
    unfold wunsigned, M32. change (2 ^ 32) with 4294967296.
    assert (Hlt : 0 <= Z_of_lean a mod 4294967296 / (Z_of_lean b mod 4294967296) < 4294967296).
    { assert (0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
      assert (0 <= Z_of_lean b mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
      assert (0 < Z_of_lean b mod 4294967296) by lia.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    symmetry. apply Z.mod_small. exact Hlt.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    replace (wunsigned (Z_of_lean b) =? 0) with true
      by (symmetry; apply Z.eqb_eq; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    eval_lean_const. reflexivity.
Qed.

Theorem equiv_rem32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_rem32 a b) = riscv_rem_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_rem32, riscv_rem_semi, wrepr, M32.
  lean_ops. lean_bool.
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod in Hb0; eval_lean_const_in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    pose proof (isNeg32_eq a) as Hna.
    pose proof (abs32_eq a) as Haa.
    pose proof (abs32_eq b) as Hab.
    assert (Hsb_nz : wsigned (Z_of_lean b) <> 0) by
      (apply wsigned_nz_of_wunsigned_nz; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    set (sa := JasminRISCV_RocqExport_isNeg32 a) in *.
    set (r := Nat_mod (JasminRISCV_RocqExport_abs32 a) (JasminRISCV_RocqExport_abs32 b)).
    assert (Hr : Z_of_lean r = Z.rem (Z.abs (wsigned (Z_of_lean a))) (Z.abs (wsigned (Z_of_lean b)))).
    { unfold r. rewrite Z_of_lean_mod, Haa, Hab, Z.rem_mod_nonneg by lia. reflexivity. }
    destruct sa; cbn [bool_of_lean] in Hna; symmetry in Hna;
      [apply Z.ltb_ge in Hna | apply Z.ltb_lt in Hna];
      lean_bool; lean_ops.
    + rewrite Z_of_lean_mod. eval_lean_const. f_equal.
      rewrite Hr, Z.abs_eq by lia.
      destruct (Z.le_gt_cases 0 (wsigned (Z_of_lean b))).
      * rewrite Z.abs_eq by lia. reflexivity.
      * rewrite Z.abs_neq by lia. rewrite Z.rem_opp_r by lia. reflexivity.
    + rewrite neg32_of_lean. eval_lean_const. f_equal.
      rewrite Hr, Z.abs_neq by lia.
      rewrite Z.rem_opp_l by lia.
      destruct (Z.le_gt_cases 0 (wsigned (Z_of_lean b))).
      * rewrite Z.abs_eq by lia. lia.
      * rewrite Z.abs_neq by lia. rewrite Z.rem_opp_r by lia. lia.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    assert (Hsb0 : wsigned (Z_of_lean b) = 0) by
      (apply wsigned_z_of_wunsigned_z; unfold wunsigned, M32; change (2 ^ 32) with 4294967296; lia).
    rewrite Hsb0.
    replace (Z.rem (wsigned (Z_of_lean a)) 0) with (wsigned (Z_of_lean a))
      by (destruct (wsigned (Z_of_lean a)); reflexivity).
    rewrite Z_of_lean_mod. eval_lean_const.
    unfold wsigned, wunsigned, M32, H32.
    change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
    assert (0 <= Z_of_lean a mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
    destruct (Z_of_lean a mod 4294967296 <? 2147483648);
    [ symmetry; apply Z.mod_small; lia
    | replace (Z_of_lean a mod 4294967296 - 4294967296) with (Z_of_lean a mod 4294967296 + (-1) * 4294967296) by lia;
      rewrite Z.mod_add by lia; symmetry; apply Z.mod_small; lia ].
Qed.

Theorem equiv_remu32 : forall a b : Nat,
  Z_of_lean (JasminRISCV_RocqExport_remu32 a b) = riscv_remu_semi (Z_of_lean a) (Z_of_lean b).
Proof.
  intros a b. unfold JasminRISCV_RocqExport_remu32, riscv_remu_semi, wrepr, M32.
  lean_ops. lean_bool.
  match goal with
  | |- context [Nat_beq ?u 0%Nat] =>
      pose proof (Nat_beq_Z u 0%Nat) as Hb0;
      rewrite Z_of_lean_mod in Hb0; eval_lean_const_in Hb0;
      destruct (Nat_beq u 0%Nat) eqn:Eb0
  end; cbn [bool_of_lean] in Hb0.
  - symmetry in Hb0. apply Z.eqb_neq in Hb0.
    rewrite !Z_of_lean_mod. eval_lean_const. rewrite ?Z.mul_1_l. unfold wunsigned, M32.
    change (2 ^ 32) with 4294967296.
    assert (Hlt : 0 <= Z_of_lean a mod 4294967296 mod (Z_of_lean b mod 4294967296) < 4294967296).
    { assert (0 <= Z_of_lean b mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
      assert (0 < Z_of_lean b mod 4294967296) by lia.
      pose proof (Z.mod_pos_bound (Z_of_lean a mod 4294967296) (Z_of_lean b mod 4294967296) ltac:(lia)).
      lia. }
    symmetry. apply Z.mod_small. exact Hlt.
  - symmetry in Hb0. apply Z.eqb_eq in Hb0.
    unfold wunsigned, M32. change (2 ^ 32) with 4294967296.
    replace (Z_of_lean b mod 4294967296) with 0 by lia.
    rewrite Z.mod_0_r, Z_of_lean_mod. eval_lean_const.
    rewrite Z.mod_mod by lia. reflexivity.
Qed.

Theorem equiv_extendTo32 : forall sg ws a,
  Z_of_lean (JasminRISCV_RocqExport_extendTo32 sg ws a) =
  riscv_extend_semi (tr_signedness sg) (tr_wsize ws) (Z_of_lean a).
Proof.
  intros sg ws a. destruct ws, sg;
    unfold JasminRISCV_RocqExport_extendTo32, riscv_extend_semi, wrepr, wunsigned, M32;
    cbv beta iota delta [tr_signedness tr_wsize JasminRISCV_RocqExport_extendTo32_match_3
         JasminRISCV_RocqExport_extendTo32__sparseCasesOn_3
         JasminRISCV_RocqExport_extendTo32_match_1
         JasminRISCV_WSize_casesOn JasminRISCV_WSize_recl JasminRISCV_WSize_ctorIdx
         JasminRISCV_Signedness_casesOn JasminRISCV_Signedness_recl
         Nat_decEq Nat_beq Nat_casesOn Nat_recl Bool_casesOn Bool_recl];
    lean_ops;
    try (rewrite Z_of_lean_mod; eval_lean_const; reflexivity).
  - rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
    assert (Hb : 0 <= Z_of_lean a mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    destruct (128 <=? Z_of_lean a mod 256) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E].
    + replace (Z_of_lean a mod 256 <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_add, Z_of_lean_mod. eval_lean_const.
      replace (Z_of_lean a mod 256 - 256) with ((Z_of_lean a mod 256 + 4294967040) + (-1) * 4294967296) by lia.
      rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
    + replace (Z_of_lean a mod 256 <? 128) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_mod. eval_lean_const. symmetry. apply Z.mod_small. lia.
  - rewrite ite_Nat_le_Z, Z_of_lean_mod. eval_lean_const.
    assert (Hb : 0 <= Z_of_lean a mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
    destruct (32768 <=? Z_of_lean a mod 65536) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E].
    + replace (Z_of_lean a mod 65536 <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite Z_of_lean_add, Z_of_lean_mod. eval_lean_const.
      replace (Z_of_lean a mod 65536 - 65536) with ((Z_of_lean a mod 65536 + 4294901760) + (-1) * 4294967296) by lia.
      rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
    + replace (Z_of_lean a mod 65536 <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z_of_lean_mod. eval_lean_const. symmetry. apply Z.mod_small. lia.
Qed.

(** ** Condition Evaluation & Immediate Checker Equivalence *)

Lemma decide_not_eq_nat : forall a b : Nat,
  bool_of_lean (Decidable_decide (Not (eq a b)) (instDecidableNot (eq a b) (Nat_decEq a b))) =
  negb (Z.eqb (Z_of_lean a) (Z_of_lean b)).
Proof.
  intros a b.
  pose proof (Nat_beq_Z a b) as Heq.
  unfold Decidable_decide, instDecidableNot, Nat_decEq.
  cbn [decide].
  generalize (Nat_decEq__proof_1 a b).
  destruct (Nat_beq a b); intro hp; cbn [bool_of_lean] in Heq;
    rewrite <- Heq; reflexivity.
Qed.

Lemma decide_or_le_nat : forall a b c d : Nat,
  bool_of_lean (Decidable_decide (Or (LE_le_inst1 Nat instLENat a b) (LE_le_inst1 Nat instLENat c d))
    (instDecidableOr _ _ (Nat_decLe a b) (Nat_decLe c d))) =
  orb (Z.leb (Z_of_lean a) (Z_of_lean b)) (Z.leb (Z_of_lean c) (Z_of_lean d)).
Proof.
  intros a b c d.
  pose proof (Nat_ble_Z a b) as H1.
  pose proof (Nat_ble_Z c d) as H2.
  unfold Decidable_decide, instDecidableOr, Nat_decLe.
  cbn [decide].
  generalize (Nat_decLe__proof_1 a b).
  generalize (Nat_decLe__proof_1 c d).
  destruct (Nat_ble a b); destruct (Nat_ble c d); intros hp2 hp1;
    cbn [bool_of_lean] in H1, H2;
    rewrite <- H1, <- H2; reflexivity.
Qed.

Theorem equiv_evalCondKindNat : forall ck x y,
  bool_of_lean (JasminRISCV_RocqExport_evalCondKindNat ck x y) =
  sem_cond_kind (tr_cond_kind ck) (Z_of_lean x) (Z_of_lean y).
Proof.
  intros ck x y. destruct ck as [| |[]|[]];
    unfold JasminRISCV_RocqExport_evalCondKindNat, sem_cond_kind;
    cbv beta iota delta [tr_cond_kind tr_signedness JasminRISCV_RocqExport_evalCondKindNat_match_1
         JasminRISCV_ConditionKind_casesOn JasminRISCV_ConditionKind_recl
         JasminRISCV_Signedness_casesOn JasminRISCV_Signedness_recl];
    lean_ops.
  - rewrite decide_Nat_eq_Z, !Z_of_lean_mod. eval_lean_const. reflexivity.
  - unfold Ne. rewrite decide_not_eq_nat, !Z_of_lean_mod. eval_lean_const. reflexivity.
  - apply equiv_slt32Bool.
  - apply equiv_sltu32Bool.
  - pose proof (equiv_slt32Bool x y) as H.
    destruct (JasminRISCV_RocqExport_slt32Bool x y); cbn [bool_of_lean] in H;
      [ symmetry; apply Z.leb_le; apply Z.ltb_ge; symmetry; exact H
      | symmetry; apply Z.leb_gt; apply Z.ltb_lt; symmetry; exact H ].
  - pose proof (equiv_sltu32Bool x y) as H.
    destruct (JasminRISCV_RocqExport_sltu32Bool x y); cbn [bool_of_lean] in H;
      [ symmetry; apply Z.leb_le; apply Z.ltb_ge; symmetry; exact H
      | symmetry; apply Z.leb_gt; apply Z.ltb_lt; symmetry; exact H ].
Qed.

Theorem equiv_checkCAimmNat : forall chk w,
  bool_of_lean (JasminRISCV_RocqExport_checkCAimmNat chk w) =
  riscv_check_CAimm (tr_caimm_cond chk) (Z_of_lean w).
Proof.
  intros chk w. destruct chk;
    unfold JasminRISCV_RocqExport_checkCAimmNat, riscv_check_CAimm;
    cbv beta iota delta [tr_caimm_cond JasminRISCV_RocqExport_checkCAimmNat_match_1
         JasminRISCV_RiscvCAimmCond_casesOn JasminRISCV_RiscvCAimmCond_recl];
    lean_ops.
  - rewrite decide_or_le_nat, !Z_of_lean_mod. eval_lean_const.
    unfold wsigned, wunsigned, M32, H32.
    change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648.
    assert (Hb : 0 <= Z_of_lean w mod 4294967296 < 4294967296) by (apply Z.mod_pos_bound; lia).
    destruct (Z_of_lean w mod 4294967296 <=? 2047) eqn:E1;
      destruct (4294965248 <=? Z_of_lean w mod 4294967296) eqn:E2;
      destruct (Z_of_lean w mod 4294967296 <? 2147483648) eqn:Es;
      try (apply Z.leb_le in E1); try (apply Z.leb_gt in E1);
      try (apply Z.leb_le in E2); try (apply Z.leb_gt in E2);
      try (apply Z.ltb_lt in Es); try (apply Z.ltb_ge in Es);
      lia.
  - rewrite decide_Nat_le_Z, Z_of_lean_mod. eval_lean_const. unfold wunsigned, M32. change (2 ^ 32) with 4294967296. reflexivity.
  - rewrite decide_Nat_le_Z, Z_of_lean_mod. eval_lean_const. unfold wunsigned, M32. change (2 ^ 32) with 4294967296. reflexivity.
Qed.

(** ** Instruction Validity & Unified Top-Level Theorem Over All 34 RV32IM + Pseudo Ops *)

Theorem equiv_isValidOpNat : forall hasM hasZknd hasZkne op,
  bool_of_lean (JasminRISCV_RocqExport_isValidOpNat hasM hasZknd hasZkne op) =
  is_valid_op (bool_of_lean hasM) (bool_of_lean hasZknd) (bool_of_lean hasZkne) (tr_op op).
Proof.
  intros [] [] [] op; destruct op; try reflexivity;
    repeat match goal with
    | x : JasminRISCV_Signedness |- _ => destruct x
    | x : JasminRISCV_WSize |- _ => destruct x
    end; reflexivity.
Qed.

Definition option_Z_of_lean (o : Option_inst1 Nat) : option Z :=
  match o with
  | Option_none_inst1 _ => None
  | Option_some_inst1 _ n => Some (Z_of_lean n)
  end.

Lemma equiv_mod32 : forall a : Nat,
  Z_of_lean (JasminRISCV_RocqExport_mod32 a) = wunsigned (Z_of_lean a).
Proof.
  intro a. unfold JasminRISCV_RocqExport_mod32, wunsigned, M32.
  lean_ops. rewrite Z_of_lean_mod. eval_lean_const. reflexivity.
Qed.

Theorem equiv_evalRiscvOpNat : forall (op : JasminRISCV_RiscvOp) (a b : Nat),
  option_Z_of_lean (JasminRISCV_RocqExport_evalRiscvOpNat op a b) =
  eval_riscv_op (tr_op op) (Z_of_lean a) (Z_of_lean b).
Proof.
  intros op a b. destruct op; simpl tr_op; simpl eval_riscv_op.
  - exact (f_equal Some (equiv_add32 a b)).
  - exact (f_equal Some (equiv_add32 a b)).
  - exact (f_equal Some (equiv_sub32 a b)).
  - exact (f_equal Some (equiv_slt32 a b)).
  - exact (f_equal Some (equiv_slt32 a b)).
  - exact (f_equal Some (equiv_sltu32 a b)).
  - exact (f_equal Some (equiv_sltu32 a b)).
  - exact (f_equal Some (equiv_and32 a b)).
  - exact (f_equal Some (equiv_and32 a b)).
  - exact (f_equal Some (equiv_or32 a b)).
  - exact (f_equal Some (equiv_or32 a b)).
  - exact (f_equal Some (equiv_xor32 a b)).
  - exact (f_equal Some (equiv_xor32 a b)).
  - exact (f_equal Some (equiv_sll32 a b)).
  - exact (f_equal Some (equiv_sll32 a b)).
  - exact (f_equal Some (equiv_srl32 a b)).
  - exact (f_equal Some (equiv_srl32 a b)).
  - exact (f_equal Some (equiv_sra32 a b)).
  - exact (f_equal Some (equiv_sra32 a b)).
  - exact (f_equal Some (equiv_mod32 a)).
  - exact (f_equal Some (equiv_mod32 a)).
  - exact (f_equal Some (equiv_mod32 a)).
  - exact (f_equal Some (equiv_not32 a)).
  - exact (f_equal Some (equiv_neg32 a)).
  - exact (f_equal Some (equiv_extendTo32 _ _ a)).
  - exact (f_equal Some (equiv_extendTo32 JasminRISCV_Signedness_unsigned _ a)).
  - exact (f_equal Some (equiv_mul32 a b)).
  - exact (f_equal Some (equiv_mulh32 a b)).
  - exact (f_equal Some (equiv_mulhu32 a b)).
  - exact (f_equal Some (equiv_mulhsu32 a b)).
  - exact (f_equal Some (equiv_div32 a b)).
  - exact (f_equal Some (equiv_divu32 a b)).
  - exact (f_equal Some (equiv_rem32 a b)).
  - exact (f_equal Some (equiv_remu32 a b)).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Print Assumptions equiv_evalRiscvOpNat.
Print Assumptions equiv_isValidOpNat.
Print Assumptions equiv_evalCondKindNat.
Print Assumptions equiv_checkCAimmNat.
Print Assumptions register_bijection.
Print Assumptions op_bijection.
