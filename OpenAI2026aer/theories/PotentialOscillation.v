(** OpenAI (2026), Lemma 2.4. The oscillation of the convolution
    at unit scale on the observation ball. *)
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
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts WeightedCancellation.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialGradient
  PotentialTaylor PotentialProfile PotentialRemainder PotentialSlope.

From Federer Require Import InnerConvex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialOscillation.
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
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Local Notation mass := (@aer_mass R m).
Local Notation valm P := (aer_integral_value (mu P)).
Local Notation summ := (fun f : V -> R => forall P : meas, integral (mu P) f (valm P f)).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Variables (v : signed) (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed).
Variables (f : V -> R) (u : 'I_m -> V -> R) (C : R).
Hypotheses (test : aer_bounded_test f u 1 C) (eq : aer_gradient_equation v F g).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation cost := (fun j => (\sum_i sizev (F i j) + sizev (g j))).
Local Notation NT := (real_norm_metric_space hN).
Local Notation RT := (real_norm_metric_space hR).
Local Notation U := [set x : NT | N x < 2].
Local Notation H := (fun x : V => conv v f x).
Variable eps : R.
Hypothesis small : aer_gradient_cost F g <= eps.

(** Source for [aer_unit_local_slope]: blueprint lt:potential and
    Federer 2.2.7, p. 64. The mass of v enters the choice of
    the radius in the local slope condition. *)
Lemma aer_unit_local_slope :
  @is_metric_local_slope_bound R NT RT U H (C * eps).
Proof.
move=> x near b high.
have vn := aer_signed_mass_nonnegative v.
have vp : 0 < 1 + sizev v by lra.
pose t := (b - C*eps)/(1 + sizev v).
have tp : 0 < t by rewrite /t divr_gt0 // subr_gt0.
have [r [rp rem]] := aer_signed_remainder test tp.
exists r; split=> // y _ close.
have close' : N (x-y) < r := close.
have wn : N (y-x) = N (x-y) by rewrite -[y-x]opprB inner_normN.
have wr : N (y-x) < r by rewrite wn.
pose w := y-x : V.
pose p := \sum_i w i * conv v (u i) x.
have err : `|H y-H x-p| <= t * N w * sizev v.
  by move: (rem v x w wr); rewrite /w [x+_]addrC subrK.
have lin : `|p| <= C * eps * N w := aer_gradient_slope test eq w near small.
change (is_true (`|H x-H y| <= b * N (x-y))).
rewrite -wn -[H x - H y]opprB normrN.
have add : H y-H x = H y-H x-p+p by rewrite subrK.
rewrite {1}add.
apply: (le_trans (ler_normD _ _)).
apply: (le_trans (lerD err lin)).
rewrite mulrAC -mulrDl.
apply: ler_wpM2r; first exact (inner_norm_nonnegative hB w).
have id : t * (1+sizev v) = b - C * eps by rewrite /t divfK ?(gt_eqF vp).
have less : t * sizev v <= b - C * eps by rewrite -id ler_pM2l // lerDr.
by move: (lerD less (lexx (C*eps))); rewrite subrK.
Qed.

(** Source for [aer_unit_oscillation]: blueprint lt:potential.
    The ball is convex. Applying the global slope bound from
    the origin gives the oscillation with a fixed centre value. *)
Theorem aer_unit_oscillation (x : V) :
  N x < 2 -> `|H x-H 0| <= 2 * C * eps.
Proof.
move=> near.
have en := le_trans (aer_gradient_cost_nonnegative F g) small.
have cn := mulr_ge0 (aer_test_constant test) en.
have cv : is_inner_convex U.
  have id : U = (fun z : V => is_true (N (z-0) < 2)).
    by apply: funext=> z; rewrite /= subr0.
  rewrite id; exact (@norm_open_ball_convex R V N hN 0 2).
have bound := convex_local_slope_bound_global cv cn aer_unit_local_slope.
have oz : U 0 by rewrite /= inner_norm0 ltr0n.
have est : `|H x-H 0| <= C * eps * N (x-0) := bound.2 x 0 near oz.
rewrite subr0 in est.
by rewrite -mulrA mulrC; exact (le_trans est (ler_wpM2l cn (ltW near))).
Qed.

End PotentialOscillation.
