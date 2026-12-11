(** Allard (1972), 5.5(1), pp. 450–451, for a
    whole-space varifold with Radon first variation.
    The positive-density stratum has the stated tangent
    plane and disintegration. When this stratum is conull,
    3.5(1)(a) gives rectifiability of the varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities
  MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact CenteredBallRelations
  MetricSubsetBackground PartialFunctionUP MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP CompactSupportFunctionUP
  PositiveRadiusLimits.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardSetVarifold AllardVarifoldBlowup AllardVarifoldTangents AllardRectifiabilityCriterion
  AllardLocalVarifolds AllardLocalFirstVariation AllardWholeSpaceVarifold
  AllardFirstVariationDerivative AllardDensityExistence AllardDisintegration
  AllardRectifiableVarifolds AllardRectifiableDisintegration
  AllardRectifiabilityApproximateDensity AllardRectifiabilityVariationDensity
  AllardRectifiabilityAtPoint AllardMetricDensityRepresentation AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityPositive.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation GA := (projection_grassmann R n k.+1).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation KC := (@compactly_supported_continuous_functions R GA).
Local Notation B := (@metric_closed_ball R X).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation eta := (@total_first_variation R n k.+1 V).
Local Notation degree := (@metric_density R X k.+1 mu).
Local Notation positive := [set x : X | (0 < upper_metric_density k.+1 mu x)%E].
Local Notation local := (@allard_whole_space_varifold R n k.+1 V).
Local Notation var := (@allard_local_total_first_variation R n k.+1 setT local).

Theorem allard_5_5_positive_density_stratum :
  is_varifold V -> is_radon_measure eta ->
  measure_almost_everywhere_on mu positive [set a : X | exists (d : R) (T : GA),
    [ /\ 0 < d, partial_function_graph degree a d%:E,
      partial_function_graph (@approximate_tangent_plane R n k.+1 mu) a T,
      (forall W, varifold_tangents V a W ->
        forall A, W A = (d%:E * @set_varifold R n k.+1 (F T) A)%E) &
      forall beta, KC beta ->
        varifold_quotient V a beta r @[r --> 0^'+] --> beta T ]].
Proof.
move=> is_V radon_eta.
have [measure_mu radon_mu] := allard_3_1 is_V.
have is_local := allard_whole_space_varifold_radon is_V.
have measure_var := allard_local_total_first_variation_is_measure is_local.
have finite_local K : compact K -> K `<=` setT -> (var K < +oo)%E.
  move=> compact_K _.
  have [j contains] := allard_compact_origin_ball compact_K.
  pose r : R := j.+1%:R.
  pose G := @metric_open_ball R X (0:X) r.
  have open_G := @metric_open_ball_open R X 0 r.
  have K_G : K `<=` G.
    by move=> x Kx; apply: le_lt_trans (contains x Kx) _; rewrite /r ltr_nat.
  apply: le_lt_trans (measure_mono measure_var K_G) _.
  rewrite (allard_whole_space_variation_open is_V open_G).
  have smaller : G `<=` @metric_closed_ball R X (0:X) r := fun x hx => ltW hx.
  have compare := @measure_mono R X eta (total_first_variation_is_measure is_V) _ _ smaller.
  exact: le_lt_trans compare (radon_compact_finite radon_eta (@euclidean_closed_metric_ball_compact R n 0 r)).
have [finite_density measurable_density] := @allard_5_1_4 R n k.+1 setT local
  openT is_local finite_local.
rewrite /local_varifold_weight allard_whole_space_varifold_ambient in finite_density measurable_density.
have context := radon_derivation_context measure_mu radon_mu.
have approx := @allard_5_5_approximate_density_lower R X k.+1 mu context measurable_density.
have variation_ratio := @allard_4_3_3_finite R n k.+1 V is_V radon_eta.
have [disintegrates _ _] := @allard_3_3 R n k.+1 V is_V.
have all_good := measure_almost_everywhere_and measure_mu
  (measure_almost_everywhere_and measure_mu finite_density variation_ratio)
  (measure_almost_everywhere_and measure_mu approx disintegrates).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono measure_mu _ all_good)=> a
  [[[d density] [q [q0 _ upper_ratio _]]] [approx_at [quotient _]]] positive_a.
have density_eq := ((@metric_density_graph R X k.+1 mu a d%:E).1 density).1.
have d0 : 0 < d by move: positive_a; rewrite /positive density_eq lte_fin.
have upper : (upper_metric_density k.+1 mu a <= d%:E)%E by rewrite density_eq.
have ratio : (positive_radius_upper_limit (fun r => (eta (B a r) / mu (B a r))%E) <= q%:E)%E.
  by rewrite upper_ratio.
have zero := @allard_5_5_variation_density_zero R X k mu eta a d q measure_mu
  (total_first_variation_is_measure is_V) (ltW d0) q0 upper ratio.
have [T [tangent_plane all_tangents value]] :=
  @allard_5_5_at_positive_density_point R n k V a d
    is_V radon_eta d0 density zero (approx_at d density) quotient.
by exists d, T; split.
Qed.

Theorem allard_5_5_rectifiable_of_positive_density :
  (k.+1 <= n)%N -> is_varifold V -> is_radon_measure eta ->
  measure_almost_everywhere mu positive -> is_rectifiable_varifold V.
Proof.
move=> dim is_V radon_eta positive_ae.
have measure_mu := (allard_3_1 is_V).1.
have stratum := (measure_almost_everywhere_on_implication _ _ _).1
  (allard_5_5_positive_density_stratum is_V radon_eta).
apply: (@allard_3_5_1_a_if R n k.+1 V dim is_V).
apply: (measure_almost_everywhere_mono measure_mu _
  (measure_almost_everywhere_and measure_mu positive_ae stratum))=> a [pos at_a].
have [d [T [d0 density tangent_plane _ value]]] := at_a pos.
split; last by exists T.
by exists d; split.
Qed.

End RectifiabilityPositive.
