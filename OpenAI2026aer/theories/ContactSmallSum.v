(** OpenAI (2026), proof of Proposition 4.3.
    Integrate the partition and add the estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  LatticeL1ApproximationLaws SummableRealArithmetic.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ConfigurationSum InwardSignedWeight
  ContactCombination ContactSmallPartition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallSum.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation A := (@aer_contact_small_coefficient R m).

(** Source for [aer_contact_small_constant]: blueprint
    eq:ct:group-budget-sum. Each cell has the same radius. *)
Definition aer_contact_small_constant := A*((8*64)^+m).

(** Source for [aer_contact_small_constant_positive]: blueprint
    eq:ct:group-budget-sum. *)
Lemma aer_contact_small_constant_positive : 0 < aer_contact_small_constant.
Proof.
exact (mulr_gt0 (@aer_contact_small_coefficient_positive R m)
  (exprn_gt0 m (ltac:(by lra) : (0:R) < 8*64))).
Qed.

Variables (k : nat) (v : 'I_k -> X -> R) (w : X -> R).
Hypotheses (cv : forall i, K (v i))
  (partition : forall y, w y = A*(\sum_i v i y)).

(** Source for [aer_contact_small_integral]: blueprint
    eq:ct:group-budget-sum. All measures use the same partition. *)
Lemma aer_contact_small_integral (mu : measure) :
    is_measure mu -> is_radon_measure mu ->
    value mu w = A*(\sum_i value mu (v i)).
Proof.
move=> mm rm.
have eqn : w = (fun y => A*(\sum_i v i y)) := funext partition.
have sum := @aer_integral_finite_sum R X mu mm k v (fun i => value mu (v i))
  (fun i => radon_value_integral mm rm (cv i)).
rewrite eqn; exact (radon_valueP (real_total_integral_scale mm A sum)).
Qed.

Variables (N H P Q F : measure) (q C c : R).
Local Notation signed := (@aer_contact_combination R X N H P Q F q C).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).

(** Source for [aer_contact_small_sum]: blueprint
    eq:ct:group-budget-sum. The far part vanishes on the
    support of the given weight. *)
Theorem aer_contact_small_sum (B : R) :
    value F w = 0 -> (k%:R:R) <= (8*64)^+m ->
    0 <= B -> (forall i, signed 0 (v i) <= B) ->
    signed c w <= aer_contact_small_constant * B.
Proof.
move=> far count bn each.
have split : signed c w = A*(\sum_i signed 0 (v i)).
  rewrite /signed /aer_contact_combination far
    (aer_contact_small_integral mn rn) (aer_contact_small_integral mh rh)
    (aer_contact_small_integral mp rp) (aer_contact_small_integral mq rq).
  by rewrite big_split /= !sumrB -!mulr_sumr sumrB -mulr_sumr; ring.
rewrite split /aer_contact_small_constant -mulrA.
apply: (ler_wpM2l (ltW (@aer_contact_small_coefficient_positive R m))).
have sum : (\sum_i signed 0 (v i)) <= \sum_(i < k) B.
  by apply: ler_sum=> i _; exact (each i).
rewrite sumr_const card_ord -mulr_natl in sum.
exact (le_trans sum (ler_wpM2r bn count)).
Qed.
End SmallSum.
