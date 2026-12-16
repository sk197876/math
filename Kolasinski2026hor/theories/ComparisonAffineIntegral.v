(** Kolasiński, Lemma 10.16(a). Rescale the actual L¹ integral
    under the translation and dilation used to form the Taylor
    polynomial. The rescaled unit ball lies inside the integration
    ball in the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanPositiveAffineIntegral MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureNonnegativeSubsetBound PartialZeroExtension SummableRealFunctionUP
  TotalScalarCutoff RealSubsetIntegralGraph RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonAffineIntegral.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).

Theorem mk2_10_16_comparison_affine_lone (D B : set X) (x : X) (h : R) (f : X -> R) (a : R) :
  0 < h -> measure_measurable Leb D -> (forall y, D y -> B (x+h*:y)) -> (forall y, 0 <= f y) ->
  is_measure_subset_integral Leb B (real_total_integrand f) a%:E ->
  exists c : R, is_measure_subset_integral Leb D (real_total_integrand (fun y => f (x+h*:y))) c%:E /\
    0 <= c <= (h^+m)^-1*a.
Proof.
move=> h0 measured_D inside f0 value_B.
pose cutoff := total_scalar_cutoff B f.
have int_cutoff := (@real_subset_integral_total R X Leb B f cutoff a%:E
  (@total_scalar_cutoff_on R X B f) (@total_scalar_cutoff_off R X B f)).1 value_B.
have inv_pos : 0 < h^-1 by rewrite invr_gt0.
have scaled := @euclidean_positive_affine_integral R m (- (h^-1*:x)) h^-1 cutoff a inv_pos int_cutoff.
have change_of_variables y : (h^-1)^-1*:(y- -(h^-1*:x)) = x+h*:y.
  by rewrite opprK invrK scalerDr scalerA mulfV ?gt_eqF // scale1r addrC.
pose v y := cutoff (x+h*:y).
have int_v : is_measure_integral Leb (real_total_integrand v) ((h^+m)^-1*a)%:E.
  rewrite -exprVn.
  apply: (measure_integral_graph_equivalent _ scaled)=> y z.
  by rewrite !real_total_integrand_graph change_of_variables.
have v0 y : 0 <= v y.
  rewrite /v /cutoff; case: (pselect (B (x+h*:y)))=> By.
  - by rewrite (@total_scalar_cutoff_on R X B f _ By).
  by rewrite (@total_scalar_cutoff_off R X B f _ By).
have [value_D [lower upper]] := @nonnegative_zero_extension_integral_bound R X Leb measure_Leb D
  (real_total_integrand v) _ measured_D int_v (@real_total_nonnegative_almost R X Leb measure_Leb v v0).
pose c := measure_lower_integral Leb (partial_function_zero_extension 0%E D (real_total_integrand v)).
have finite_c : c \is a fin_num by rewrite (ge0_fin_numE lower); exact: le_lt_trans upper (ltry _).
exists (fine c); rewrite fineK //.
split.
- apply: (measure_integral_graph_equivalent _ value_D)=> y z.
  case: (pselect (D y))=> Dy; last by rewrite !partial_function_zero_extension_off.
  rewrite !partial_function_zero_extension_on // !real_total_integrand_graph /v /cutoff.
  by rewrite (@total_scalar_cutoff_on R X B f _ (inside y Dy)).
apply/andP; split.
- by rewrite -lee_fin fineK.
by rewrite -lee_fin fineK.
Qed.

End ComparisonAffineIntegral.
