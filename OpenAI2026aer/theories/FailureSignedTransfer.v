(** OpenAI (2026), Lemma 7.2. Restoring the multiplier in the signed estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed BVCurveMeasurable BorelFunctionUP BorelFunctionBasic
  MeasurableRealEmbedding.
From mathcomp Require Import normedtype.
From Federer Require Import SummableRealArithmetic MeasureIntegralAlmostEquality
  PushforwardIntegral StieltjesDistributionFunction BoundedSubsetSummability
  MeasurableGraphEquivalence RadonBorelRegularity MeasurableTotalBasic
  BorelRegularMeasureUP.

From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci CompactMaximum BorelFiniteRealProduct
  RealTotalCharacteristicBounds.
From Federer Require Import MeasureSupport RadonMeasureUP RadonSupport TopologicalBorel.
From Federer Require Import PushforwardMeasurableSets MeasureFiniteCharacteristicIntegral
  MeasureIntegralUniqueness CharacteristicBorel.
From OpenAI2026aer Require Import WeightedImage RealIntegrals MassExcess InwardMassSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSignedTransfer.
Variables (R : realType) (X Y : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Variable p : X -> Y.
Hypothesis cp : continuous p.
Local Notation line := (real_line_metric R).
Local Notation int mu1 f0 a := (is_measure_integral mu1 (real_total_integrand f0) a%:E).
Local Notation proj w := (measure_pushforward p (measure_with_density mu (real_total_integrand w))).
Variable S : set Y.
Hypothesis into : forall x, S (p x).
Variables (f : Y -> R) (g : Y -> line) (a : R).
Hypotheses (bg : is_borel_function g) (eqn : forall y, S y -> g y = a* f y).

(** Source for [aer_failure_signed_image]: blueprint ce:failed,
    eq:ce:limitsign. Use the same change of scale for
    the tilt and for the reference measure. *)
Lemma aer_failure_signed_image (w : X -> line) b :
    (forall x, 0 <= w x) -> continuous w ->
    int mu (fun x => f (p x)* w x) b -> int (proj w) g (a* b).
Proof.
move=> wn cw hi.
apply: (aer_weighted_image_integral hm rad cp wn cw bg).
have scaled := real_total_integral_scale hm a hi.
move: scaled; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> x; rewrite (@eqn _ (into x)) mulrA.
Qed.

Variables (H : set Y -> \bar R) (q : R).
Local Notation nu := (measure_pushforward p mu).
Local Notation mass := (aer_mass_excess S nu H q).

(** Source for [aer_failure_signed_mass]: blueprint ce:failed,
    eq:ce:limitsign. The reference term is integrated
    only on the surface. *)
Lemma aer_failure_signed_mass b :
    is_measure H -> mass f b -> mass g (a* b).
Proof.
move=> mh val.
have mn := measure_pushforward_is_measure p hm.
have ae := @aer_inward_projected_surface R Y S X mu p hm into.
exact (aer_inward_mass_agreement mn ae (fun y sy => esym (@eqn y sy))
  (aer_inward_mass_scale mn mh a val)).
Qed.

Variables (D W : X -> line) (C e : R).
Hypotheses (mh : is_measure H) (dn : forall x, 0 <= D x) (cd : continuous D)
  (wn : forall x, 0 <= W x) (cw : continuous W).

(** Source for [aer_failure_signed_transfer]: blueprint ce:failed,
    eq:ce:limitsign. Apply the estimate on the base to the
    two integrals taken on the bundle. *)
Theorem aer_failure_signed_transfer x y z :
    (forall l b d, mass g l -> int (proj D) g b -> int (proj W) g d ->
      2* l <= b+C* d+e) ->
    mass f x -> int mu (fun t => f (p t)* D t) y ->
    int mu (fun t => f (p t)* W t) z ->
    2*(a* x) <= a* y+C*(a* z)+e.
Proof.
move=> signed ix iy iz.
exact (signed _ _ _ (aer_failure_signed_mass mh ix)
  (aer_failure_signed_image dn cd iy) (aer_failure_signed_image wn cw iz)).
Qed.
End FailureSignedTransfer.
