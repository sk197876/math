(** OpenAI (2026), Lemma 2.4. Approximate a radial smoothing
    function by a finite linear combination of concentric balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import CompactNearbyUniformContinuity EuclideanCoordinateMetric.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialSteps.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Variables (f : V -> R) (p : R -> R) (r : R).
Local Notation q := (fun k : nat => k%:R * r).
Local Notation F := (fun (n : nat) (x : V) =>
  \sum_(i < n) (p (q i)-p (q i.+1)) * chi (B 0 (q i.+1)) x).

(** Source for [aer_steps_off]: blueprint lt:potential.
    Each partial sum vanishes outside its largest ball. *)
Lemma aer_steps_off (n : nat) :
  0 < r -> cz_supported (q n) (F n).
Proof.
move=> rp x far; rewrite /= big1 // => i _.
have off : ~ B 0 (q i.+1) x.
  move=> hx; have nx : N x <= i.+1%:R * r.
    by move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  have le : i.+1%:R * r <= n%:R * r by rewrite ler_pM2r // ler_nat; exact: ltn_ord.
  by move: far; rewrite ltNge (le_trans nx le).
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) off) mulr0.
Qed.

(** Source for [aer_steps_error]: blueprint lt:potential.
    The differences of the successive values telescope. At
    a boundary the indicator of the smaller ball equals one. *)
Lemma aer_steps_error (n : nat) (t : R) (x : V) :
  0 < r ->
  (forall z, 0 <= z -> z <= N x -> N x <= z+r -> `|f x-p z| <= t) ->
  N x <= q n -> `|f x-(F n x + p (q n))| <= t.
Proof.
move=> rp approx; have nn := inner_norm_nonnegative hB x.
elim: n=> [|n ih].
- rewrite /= big_ord0 mul0r add0r=> le.
  by apply: approx=> //; lra.
move=> near.
have mem : B 0 (q n.+1) x.
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
rewrite /= big_ord_recr /= (characteristic_on_set (@CharacteristicFunction.laws R X _) mem)
  mulr1 -addrA subrK.
case: (leP (N x) (q n))=> prev; first exact (ih prev).
rewrite (aer_steps_off rp prev) add0r.
apply: approx; [exact (mulr_ge0 (ler0n R n) (ltW rp))|exact (ltW prev)|].
by move: near; rewrite /= -addn1 natrD mulrDl mul1r.
Qed.

End RadialSteps.
