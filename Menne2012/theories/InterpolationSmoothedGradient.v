(** Menne (2012), proof of Lemma 6.1. Positivity of the
    mollifier bounds the norm of the smoothed weak gradient
    by the mollification of its original norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormInequalities FiniteCoordinates Hom RealMetricBackground
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity AdmissibleDeformationRectifiableRestriction
  MeasureIntegralAbsolute MeasureIntegralComparison MeasureIntegralGraphEquivalence
  PartialAbsolutePartsGraph PartialExtendedOrderLoci FiniteSignedRealIntegral SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationSmoothedGradient.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (k f : X -> R) (w : 'I_m -> X -> R).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation W y := ([ffun j : 'I_m => w j y] : X).
Local Notation integral g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation convolution g a := (is_measure_subset_integral Leb U (real_total_integrand
  (fun y : X => g y*k y)) a%:E).

Theorem menne_6_1_smoothed_gradient_bound (D : Hom X R^o) (M : R) :
  measure_measurable Leb U -> (forall y, U y -> 0 <= k y) ->
  (forall y, U y -> N (W y) <= f y) ->
  convolution f M -> (forall j, convolution (w j) (D (e j))) ->
  forall a : X, `|D a| <= M*N a.
Proof.
move=> measured_U k0 majorant I_M coordinates a.
have restrict g b := @restricted_integral_zero_extension_iff R X Leb measure_Leb U
  (real_total_integrand g) b%:E measured_U.
have bound_int := @real_total_integral_scale R X mu measure_mu _ _ (N a) ((restrict _ _).2 I_M).
have coordinate_expansion : (\sum_j a j *: e j) = a.
  have entry i j : ((a i *: e i) j) = a i*(if j == i then 1 else 0).
    by rewrite /coordinate_basis !ffunE; case: (j == i).
  apply/ffunP=> j; rewrite sum_ffunE (bigD1 j) //= entry eqxx mulr1.
  rewrite big1 ?addr0 // => i /negPf ne.
  by rewrite entry eq_sym ne mulr0.
have value : (\sum_j a j*D (e j)) = D a.
  rewrite -{2}coordinate_expansion -(hom_as_linearE D) linear_sum.
  apply: eq_bigr=> j _.
  by rewrite linearZ /=.
have I : integral (fun y : X => \sum_j a j*(w j y*k y)) (\sum_j a j*D (e j)).
  exact: (@finite_signed_real_combination_integral R X [the eqType of 'I_m] mu measure_mu
    (index_enum 'I_m) (fun j y => (w j y*k y : real_line_metric R))
    (fun j => D (e j)) (fun j => a j) (fun j _ => (restrict _ _).2 (coordinates j))).
pose dot y := euclidean_inner_product a (W y).
have same y : (\sum_j a j*(w j y*k y)) = dot y*k y.
  rewrite /dot /euclidean_inner_product mulr_suml; apply: eq_bigr=> j _.
  by rewrite ffunE mulrA.
have D_int : integral (fun y : X => dot y*k y) (D a).
  rewrite value in I.
  have equal : (fun y : X => \sum_j a j*(w j y*k y)) = (fun y : X => dot y*k y).
    by apply: funext=> y; exact: same.
  by rewrite equal in I.
have [b [absolute bound]] := measure_integral_absolute_bound measure_mu D_int.
have dominated : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (fun y : X => dot y*k y)))
    (real_total_integrand (fun y : X => N a*(f y*k y)))).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
    (@measure_restrict_almost_everywhere_set R X Leb measure_Leb U))=> y Uy.
  exists (`|dot y*k y|)%:E,(N a*(f y*k y))%:E; split.
  - exists (dot y*k y)%:E; by rewrite real_total_integrand_graph abse_EFin.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin normrM (ger0_norm (k0 y Uy)) mulrA.
  apply: (@ler_wpM2r R _ (k0 y Uy)).
  apply: le_trans (inner_cauchy IP _ _) _.
  exact: (@ler_wpM2l R _ (inner_norm_nonnegative IP a) _ _ (majorant y Uy)).
have estimate := le_trans bound (measure_integral_monotone measure_mu absolute bound_int dominated).
by rewrite abse_EFin lee_fin mulrC in estimate.
Qed.

End InterpolationSmoothedGradient.
