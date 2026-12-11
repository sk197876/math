(** Federer (1969), 4.5.9 (3), p. 494, in ambient degree one.
    A finite-volume phase with full density at each of its points
    and boundary mass below one must be empty. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext
  DenseMinkowskiInfinite CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentSupportExtensionality CurrentCharacteristicDensity
  IntegralCurrentClassesUP EuclideanCharacteristicCurrent
  EuclideanFundamentalCurrent TopCurrentGlobalConstancy
  TopDensityOpenAlmostConstancy ExteriorGrading FiniteExteriorPowers
  MetricClosedBalls MetricDensities PositiveRadiusLimitBounds
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostPositiveWitness CharacteristicFunctionUP
  CharacteristicFunctionSealed
  SubgraphCoreCoareaTailZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailZeroPhase.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior
  R (R_n R 1) NX x).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hm := (@euclidean_lebesgue_is_measure R 1).
Local Notation bd := (@current_boundary R h2 1 0 setT hFull).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 1 A hA).
Local Notation coarea_cost := (@CurrentMass.value R h2 1 0 setT hFull).

(** Source for [subgraph_core_coarea_tail_zero_phase_empty]: in the
    degree-one branch of Federer 4.5.9 (3), p. 494, replace the
    positive power estimate by the unit mass gap and top constancy. *)
Lemma subgraph_core_coarea_tail_zero_phase_empty (A : set X)
    (hA : measure_measurable Leb A) : (Leb A < +oo)%E ->
  (forall x, A x ->
    ((1/2 : R)%:E <= upper_metric_density 1 (measure_restrict Leb A) x)%E) ->
  @is_locally_rectifiable_current R h2 1 setT hFull 0 (bd (Char A hA)) ->
  (coarea_cost (bd (Char A hA)) < 1)%E -> A `<=` set0.
Proof.
move=> hFinite hDensity hRect hSmall.
have hBd0 := @subgraph_core_coarea_tail_zero_degree_gap R h2 1
  (bd (Char A hA)) hRect hSmall.
have [c hC] := @top_current_global_constancy R h2 0 (Char A hA) hBd0.
pose chi := @CharacteristicFunction.value R X A.
have hChi := @CharacteristicFunction.laws R X A.
pose ov := e_lambda (@coordinate_basis R 1) (ord_tuple 1).
have hField := @current_characteristic_density_integrable R h2 1 1 Leb hm
  (@euclidean_distribution_measure_borel R 1)
  (@euclidean_distribution_measure_compact_finite R 1) A hA ov.
have hAction := @current_characteristic_density_action R h2 1 1 Leb hm
  (@euclidean_distribution_measure_borel R 1)
  (@euclidean_distribution_measure_compact_finite R 1) A hA ov.
have hSpt : @current_support R h2 1 setT hFull 1
    (Char A hA - c *: @euclidean_fundamental_current R h2 1) `<=` ~` setT.
  rewrite {1}hC subrr.
  have hZ := (@current_empty_support_iff_zero R h2 1 1 setT hFull 0).2
    (erefl _).
  by move=> z hz _; exact: hZ z hz.
have hAE := @top_density_open_almost_constant R h2 1 chi hField
  (Char A hA) hAction setT (@openT EZ) c hSpt.
rewrite measure_almost_everywhere_on_whole in hAE.
have hComp : Leb (~` A) <> 0%E.
  move=> hZero; have hSplit := hA setT.
  rewrite setTI setTD hZero adde0
    (@positive_euclidean_whole_volume_infinite R 1 isT) in hSplit.
  by move: hFinite; rewrite -hSplit ltxx.
have [y [hy hyC]] := @measure_almost_positive_set_witness R X Leb hm
  (~` A) [set x | chi x = c] hComp hAE.
have hc : c = 0 by rewrite -hyC /chi (characteristic_off_set hChi hy).
have hNull : Leb A = 0%E.
  apply: (measure_null_subset hm _ hAE) => z hzA hEq.
  by move: hEq; rewrite /= /chi (characteristic_on_set hChi hzA) hc => /eqP;
    rewrite oner_eq0.
move=> x hx.
have hBound : (upper_metric_density 1 (measure_restrict Leb A) x <= 0)%E.
  apply: (@positive_radius_upper_eventual_bound R
    (metric_ball_density 1 (measure_restrict Leb A) x) 0 1 ltr01).
  move=> r _.
  have hL : Leb (A `&` @metric_closed_ball R X x r) = 0%E.
    apply: (measure_null_subset hm _ hNull); by move=> z [hz _].
  by rewrite /metric_ball_density /measure_restrict hL mul0e.
have hX := le_trans (hDensity x hx) hBound.
have hHalf : 0 < (1/2 : R) by rewrite divr_gt0 ?ltr01 ?ltr0n.
by move: hX; rewrite lee_fin leNgt hHalf.
Qed.

End SubgraphCoreCoareaTailZeroPhase.
