(** OpenAI (2026), Corollary 2.8. The projected measure
    associated with a nonnegative function on the tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import BorelJacobian ProjectionMass.

From Allard Require Import AllardLocalWeightRegularity.
From Federer Require Import MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureRestriction RestrictedIntegralIdentity
  BorelContinuousRegion RealTotalCharacteristicBounds SummableRealFunctionUP
  PushforwardMeasurableSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedBorel.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support mu).
Variable p : X -> X.
Hypotheses (var : allard_local_varifold V) (ou : open U)
  (cp : forall x, U x -> {for x, continuous p}).

(** Source for [aer_projected_borel_preimage]: blueprint st:measures
    and eq:lt:polynomial-dilation. The extension of the projection
    off the tube has no bearing on measurability for the weight. *)
Lemma aer_projected_borel_preimage (A : set X) :
  borel_set A -> measure_measurable mu (p @^-1` A).
Proof.
move=> ba.
pose p0 (x : X) := if pselect (U x) then p x else (0 : X).
have bp : is_borel_function p0 :=
  @borel_continuous_region_extension X X U p 0 (open_borel_set ou) cp.
have mw := allard_local_weight_is_measure var.
have br := allard_local_weight_borel_regular ou var.
have meas := borel_regular_borel_measurable mw br (borel_function_preimage bp ba).
have on x (sx : supp x) : p0 x = p x by rewrite /p0; case: pselect=> //; have := sx.1.
move=> T.
rewrite (aer_weight_on_support var T) (meas (supp `&` T))
  (aer_weight_on_support var (T `&` (p @^-1` A)))
  (aer_weight_on_support var (T `\` (p @^-1` A))).
congr (_ + _)%E; congr (mu _); apply/seteqP; split.
- move=> x [[sx tx] ax]; split=> //; split=> //.
  by move: ax; rewrite /preimage /= (on x sx).
- move=> x [sx [tx ax]]; split; first by split.
  by rewrite /preimage /= (on x sx).
- move=> x [[sx tx] ax]; split=> //; split=> //.
  by move: ax; rewrite /preimage /= (on x sx).
move=> x [sx [tx ax]]; split; first by split.
by rewrite /preimage /= (on x sx).
Qed.
Variable f : X -> R.
Local Notation W := (measure_pushforward p (measure_with_density mu (real_total_integrand f))).

(** Source for [aer_projected_density]: blueprint eq:lt:polynomial-dilation.
    Apply the measurability result to the measure with density
    before pushing it forward. *)
Lemma aer_projected_density :
  (forall x, 0 <= f x) ->
  is_measure W /\ forall A, borel_set A -> measure_measurable W A.
Proof.
move=> fn.
have mm := allard_local_weight_is_measure var.
have pos := real_total_nonnegative_almost mm fn.
split; first exact (measure_pushforward_is_measure p (measure_with_density_is_measure mm pos)).
move=> A ba; apply: pushforward_measurable_from_preimage.
exact (measure_with_density_measurable mm pos (aer_projected_borel_preimage ba)).
Qed.

(** Source for [aer_projected_density_value]: blueprint eq:lt:config-moment
    and eq:lt:polynomial-dilation. The mass on a Borel patch
    equals the given integral over its inverse image. *)
Theorem aer_projected_density_value (A : set X) (w : R) :
  borel_set A ->
  is_measure_integral (measure_restrict mu (p @^-1` A)) (real_total_integrand f) w%:E ->
  W A = w%:E.
Proof.
move=> ba iw.
have mm := allard_local_weight_is_measure var.
have ma := aer_projected_borel_preimage ba.
have ext := (@restricted_integral_zero_extension_iff R X mu mm _ _ _ ma).1 iw.
rewrite /measure_pushforward (measure_with_density_laws mu _ _).
exact (measure_upper_integral_unique (measure_upper_integral_specification _ _) ext.2.1).
Qed.
End ProjectedBorel.
