(** OpenAI (2026), Lemma 2.4. Uniform bounds and first order
    approximation of a smooth compact test. *)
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
From Federer Require Import NormFirstTaylorCompactRemainder NormCompactFunctionBound
  EuclideanCoordinateMetric EuclideanCoordinateTopology NormLinearDomainLaws
  ConvexLocalLipschitz LocalSlopeBound.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialTaylor.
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
Local Notation ball r := [set x : V | N (x-0) <= r].
Local Notation cpt r := (@finite_norm_closed_ball_compact R V m e
  (@coordinate_basisP R m) N hN 0 r).
Variables (f : V -> R) (s : R).

(** Source for [aer_test_supremum]: blueprint lt:potential.
    Boundedness on the supporting ball suffices. *)
Lemma aer_test_supremum :
  cont f -> cz_supported s f -> exists C : R, 0 < C /\ forall x, `|f x| <= C.
Proof.
move=> cf off.
have [C [cp le]] := @norm_class_zero_compact_bounded R V R^o N abs hN hR
  (fun _ => True) (ball s) f (cpt s) (fun _ _ => I) cf.
exists C; split=> // x.
case: (leP (N x) s)=> far; first by apply: le; rewrite /= subr0.
by rewrite (off x far) normr0 ltW.
Qed.

Variable u : 'I_m -> V -> R.
Hypotheses (sf : smooth f) (ofr : cz_supported s f)
  (ou : forall i, cz_supported s (u i)) (pu : forall i, cz_partial i f (u i)).

(** Source for [aer_coordinate_differential]: blueprint lt:potential
    and Federer 3.1.1, p. 211. Evaluate a differential by its
    coordinate partial derivatives. *)
Lemma aer_coordinate_differential (z w : V) :
  exists D : Hom V R^o, diff f z D /\ D w = \sum_i w i * u i z.
Proof.
have [D df] := cz_smooth_derivative sf.
exists (D z); split=> //.
have eq : D z w = \sum_i w i *: D z (e i).
  rewrite -{1}(euclidean_coordinate_expansion w) linear_sum.
  by apply: eq_bigr=> i _; rewrite linearZ.
by rewrite eq; apply: eq_bigr=> i _; rewrite -(cz_partial_value df (pu i)).
Qed.

(** Source for [aer_test_remainder]: blueprint lt:potential and
    Federer 4.1.1, p. 346. The Taylor bound on the ball of
    radius s+1 extends to every centre for increments below one. *)
Lemma aer_test_remainder (t : R) :
  0 < t -> exists d, 0 < d /\ forall z w : V, N w < d ->
    `|f (z+w) - f z - \sum_i w i * u i z| <= t * N w.
Proof.
move=> tp.
have [r [rp rem]] := @norm_first_taylor_compact_remainder R V R^o N abs hN hR
  (fun _ => True) (ball (s+1)) f (sf 1%N) (cpt (s+1)) (fun _ _ => I) t tp.
exists (Num.min r 1); split; first by rewrite lt_min rp ltr01.
move=> z w small; rewrite lt_min in small; move/andP: small=> [wr w1].
case: (leP (N z) (s+1))=> far.
- have [D [df eq]] := aer_coordinate_differential z w.
  have bz : ball (s+1) z by rewrite /= subr0.
  by rewrite -eq; exact (rem z w bz wr D df).
have tri := inner_norm_triangle hB (z+w) (-w).
rewrite addrK inner_normN in tri.
have fz : s < N z by lra.
have fw : s < N (z+w) by lra.
have zero : \sum_i w i * u i z = 0 by apply: big1=> i _; rewrite (ou i fz) mulr0.
by rewrite (ofr fw) (ofr fz) zero !subrr normr0; exact (mulr_ge0 (ltW tp)
  (inner_norm_nonnegative hB w)).
Qed.

End PotentialTaylor.
