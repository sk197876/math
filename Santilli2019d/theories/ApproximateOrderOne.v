(** Santilli (2019), Theorem 2.11, p. 1022, base case. An order
    (0,1) approximation has finite approximate metric growth,
    including the puncture in Federer's threshold convention.
    Apply Federer 3.1.16 with tolerances tending to zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions EuclideanApproximateContext
  ApproximateDifferentialAffine EuclideanNoncenteredVitali EuclideanClosedBallVolume
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction CenteredBallRelations CenteredNullSetDensity
  ApproximateMetricGrowth ApproximateGrowthClassOneApproximation MeasureApproximateOrderLimits
  MetricDensities MetricDensityZeroUnions RealPowerNaturalHausdorff
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorExactExpansion PolynomialDiagonalNorm
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateValueMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateOrderOne.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z i := (@ContinuousMultilinear.space R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E F (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN m) (hN l)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation V := (@centered_closed_ball_relation R X).
Local Notation dz W x := (@santilli_2_3_density_zero R m W x).
Variables (A : set X) (f : X -> Y).

Theorem santilli_2_11_order_zero_charts :
  (0 < m)%N ->
  measure_almost_everywhere_on L A [set a | @santilli_2_3_approximately_differentiable R m l A f a 0 1] ->
  exists g : nat -> X -> Y,
    (forall j, norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT (g j) 1%N) /\
    L (A `\` (\bigcup_j [set x | g j x = f x])) = 0%E.
Proof.
move=> m0 approximate.
have finite_growth : measure_almost_everywhere_on L A [set a |
    (measure_approximate_upper_limit L V (partial_metric_growth_quotient A f a) a < +oo)%E].
  apply: (measure_null_subset LM _ approximate)=> a [Aa not_finite]; split; first exact: Aa.
  move=> at_a; apply: not_finite.
  have [density_A [P [degree_P [value_P [_ remainder]]]]] := at_a.2.2.2.
  have constant v : P (a+v) = P a.
    have taylor w := @polynomial_taylor_formula_any_higher_order R (@pchar_num R) E F P 0%N a w degree_P.
    have taylor0 := taylor (0:E); rewrite addr0 in taylor0.
    rewrite (taylor v) taylor0 !big_ord_recl !big_ord0 !addr0 !sform_polynomial_diagonal_value.
    congr (_ *: _); apply: eq_from_tnth=> i; by case: i.
  have [b sparse] := remainder (@ltr01 R).
  have singleton (d : nat) (x : inner_metric_space (IP d)) : (0 < d)%N ->
      @euclidean_lebesgue_measure R d [set x] = 0%E.
    by case: d x => [|d] // x _; exact: positive_euclidean_singleton_null.
  have singleton_null := singleton m a m0.
  have singleton_small : dz [set a] a.
    apply: santilli_2_11_metric_zero_density.
    apply: (@centered_null_set_density_zero R X L [set a] a LM _ singleton_null).
    move=> x r r0; split; first exact: euclidean_closed_ball_positive.
    by rewrite (euclidean_closed_ball_normalized_volume x (ltW r0)) fin_numE.
  have bad_zero := metric_restricted_density_zero_union LM density_A
    (metric_restricted_density_zero_union LM singleton_small sparse).
  apply: le_lt_trans _ (ltry b).
  apply: (measure_approximate_upper_limit_law L V (partial_metric_growth_quotient A f a) a).1.
  apply: santilli_2_11_centered_zero_density.
  apply: (metric_restricted_density_zero_subset LM _ bad_zero).
  move=> x not_in_ray; case: (pselect (A x))=> [Ax | not_A]; last by left.
  right; case: (eqVneq x a)=> [->|different]; first by left.
  right; split; first by split=> //; exact/eqP.
  have power1 := @real_power_natural_exponent R (N m (x-a)) 1%N
    (inner_norm_nonnegative (IP m) _).
  rewrite /mkset add0r power1 expr1.
  have Px : P x = f a.
    by move: (constant (x-a)); rewrite addrC subrK (value_P Aa).
  rewrite Px; rewrite ltNge; apply/negP=> smaller; apply: not_in_ray.
  exists (mdist (f x) (f a)/mdist x a)%:E; split; first by split; first split.
  by rewrite /mkset lee_fin !inner_metric_distanceE.
pose tolerance j : R := (j.+1%:R)^-1.
have tolerance0 j : 0 < tolerance j by rewrite /tolerance invr_gt0 ltr0n.
have approximants j := @federer_3_1_16 R m l (fun i => Z i) (fun i => ev i) (fun i => ZN i)
  (fun i => hZ i) A f finite_growth (tolerance j) (tolerance0 j).
have [g selected] := choice approximants.
exists g; split; first by move=> j; exact: (selected j).1.
apply/eqP; rewrite eq_le (measure_nonnegative LM) andbT.
apply/lee_addgt0Pr=> e e0; rewrite add0e.
pose j := Num.bound e^-1.
have inv0 : 0 < e^-1 by rewrite invr_gt0.
have large : e^-1 < (j.+1%:R : R).
  apply: lt_le_trans (archi_boundP (ltW inv0)) _.
  by rewrite /j ler_nat leqnSn.
have small : tolerance j < e.
  by rewrite /tolerance -[e]invrK (@ltf_pV2 R _ _ (ltr0n R j.+1) inv0).
have cover : A `\` (\bigcup_i [set x | g i x = f x]) `<=` A `\` [set x | f x = g j x].
  move=> x [Ax absent]; split; first exact: Ax.
  by move=> equal; apply: absent; exists j=> //; exact: esym equal.
apply: le_trans (measure_mono LM cover) _.
apply: le_trans (ltW (selected j).2) _.
by rewrite lee_fin; exact: ltW small.
Qed.

End ApproximateOrderOne.
