(** OpenAI (2026), proof of Proposition 4.3.
    Integrate the common price on the small cells. *)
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
  ContactCombination ContactSmallPartition ContactSmallSum.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallTest.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation A := (@aer_contact_small_constant R m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_contact_small_loss]: blueprint
    eq:ct:group-budget-sum. The factor four accounts for the
    two groups and the halving of each weight. *)
Definition aer_contact_small_loss (H : R) := A*4*(1+H).

(** Source for [aer_contact_small_loss_positive]: blueprint
    eq:ct:group-budget-sum. *)
Lemma aer_contact_small_loss_positive H :
    0 <= H -> 0 < aer_contact_small_loss H.
Proof.
move=> hn.
exact (mulr_gt0 (mulr_gt0 (@aer_contact_small_constant_positive R m)
  (ltr0n R 4)) (ltac:(by lra) : 0 < 1+H)).
Qed.

Variables (N M P Q F : measure) (q C c : R).
Local Notation signed := (@aer_contact_combination R X N M P Q F q C).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure M) (rh : is_radon_measure M)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Variables (x : X) (r : R).
Let h := r/64.

(** Source for [aer_contact_small_test]: blueprint
    eq:ct:group-budget-sum. The original variation enters only
    through the upper bound B for the budget. *)
Theorem aer_contact_small_test (w : X -> R) (t H eta B : R) :
    0 < r -> 0 <= eta -> E (-t)*h^+m <= (1+H)*B ->
    (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w y-w z|*r <= mdist y z) ->
    (forall y, r < mdist x y -> w y = 0) ->
    value F w = 0 ->
    (forall y v, mdist x y <= r -> aer_inward_signed_weight y h v ->
      (forall z, 3*h/4 <= mdist y z -> v z = 0) ->
      signed 0 v <= 4*(eta*(E (-t)*h^+m))) ->
    signed c w <= aer_contact_small_loss H * eta * B.
Proof.
move=> pos en price span lip off far each.
have hp : 0 < h by rewrite /h; lra.
have [k [z [v [count near test edge partition]]]] :=
  @aer_contact_small_partition R m x r w pos span lip off.
have cv i : K (v i) := (aer_inward_signed_compact hp (test i)).1.
have nn := mulr_ge0 (ler0n R 4) (mulr_ge0 en
  (mulr_ge0 (ltW (real_exponential_positive laws (-t))) (ltW (exprn_gt0 m hp)))).
apply: (le_trans (@aer_contact_small_sum R m k v w cv partition N M P Q F q C c
  mn rn mh rh mp rp mq rq _ far count nn (fun i => each _ _ (near i) (test i) (edge i)))).
apply: (le_trans (ler_wpM2l (ltW (@aer_contact_small_constant_positive R m))
  (ler_wpM2l (ler0n R 4) (ler_wpM2l en price)))).
by rewrite /aer_contact_small_loss !mulrA [A*4*eta*_]mulrAC.
Qed.
End SmallTest.
