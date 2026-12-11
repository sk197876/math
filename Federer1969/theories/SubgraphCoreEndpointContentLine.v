(** Federer (1969), 4.5.9(5), p. 492. In base dimension one, a
    projected phase whose boundary mass is below one is empty. This
    gives the same positive content-density implication as p. 493. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormOpenDomainLaws NormalTopSlab
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanCharacteristicCurrent CurrentBoundary CurrentMassSealed
  IntegralCurrentClassesUP MeasureRestriction MeasureUP MeasureBasic
  MeasureAlmostBasic
  MeasurableFunctionUP SummableRealFunctionUP MetricClosedBalls
  MetricDensities MetricDensityZero MetricDensityNumericalBounds
  HausdorffMeasure HausdorffLengthUP HausdorffDiameterCost
  HausdorffSubcriticalMetricDensity MetricScaleEnvelope
  GaussGreenExteriorNormal SubgraphCurrentHead SubgraphCoreRelativeBallGeometry
  SubgraphCoreEndpointProjectionSet SubgraphCoreEndpointDensity
  SubgraphCoreEndpointCylinderGeometry SubgraphCoreEndpointContentComparison
  SubgraphCoreCoareaTailZeroPhase.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointContentLine.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation H d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (H 2)).
Local Notation Z := (inner_metric_space (H 1)).
Local Notation p := (@normal_top_projection R 1).
Local Notation NX := (inner_norm (H 2)).
Local Notation L := (@euclidean_lebesgue_measure R 1).
Local Notation hL := (euclidean_lebesgue_is_measure R 1).
Local Notation Full := (fun _ : Z => True).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R (R_n R 1) (inner_norm (H 1)) x).
Local Notation Char V hV := (@euclidean_characteristic_current R h2 1 V hV).
Local Notation bd := (@current_boundary R h2 1 0 Full hFull).
Local Notation M := (@CurrentMass.value R h2 1 0 Full hFull).
Local Notation rect := (@is_locally_rectifiable_current R h2 1 Full hFull 0).
Local Notation phi := (@hausdorff_scale_measure R X 1 +oo).
Variable f : R_n R 1 -> R.
Variable N : set Z.
Local Notation E := (subgraph_current_jump f).
Local Notation D := (@subgraph_core_endpoint_set R 1 f).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation Q s := ([set x : Z | s <= f x]).
Local Notation P a s := (@subgraph_core_endpoint_projected_ball R 1 f N a s).
Hypothesis hF : is_measure_measurable_function L (real_total_integrand f).
Hypothesis hN : N `<=` E.
Hypothesis hHN : hausdorff_measure 0 N = 0%E.
Hypothesis hNormals : forall b, (E `\` N) b -> exists u : Z,
  forall s : R, (lo b < s%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R 1 (Q s) b u.

(** Source for [subgraph_core_endpoint_content_zero_density_line]:
    the one-dimensional branch of the comparison L subset M in
    Federer 4.5.9(5), p. 492, using the integer mass gap for the
    projected boundary. A quadratic slack in the radius is allowed. *)
Theorem subgraph_core_endpoint_content_zero_density_line (a : X)
    (mu : set X -> \bar R) :
  is_measure mu ->
  (forall r : R, 0 < r -> exists s : R, r < s < 2 * r /\
    exists hP : measure_measurable L (P a s),
      rect (bd (Char (P a s) hP)) /\
      (r%:E * M (bd (Char (P a s) hP)) <=
       mu (metric_closed_ball a (2 * r)) + (r^+2)%:E)%E) ->
  upper_metric_density 1 mu a = 0%E ->
  upper_metric_density 1 (measure_restrict phi D) a = 0%E.
Proof.
move=> hm hSelect hZero.
have hmPhi : is_measure phi := @metric_scale_envelope_measure R X
  (@nonempty_metric_sets R X) (fun z => val z)
  (fun z => hausdorff_diameter_cost 1 (val z)) +oo%E
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
have hmD := measure_restrict_is_measure hmPhi D.
pose alpha := euclidean_unit_ball_volume R 1.
have hAlpha : 0 < alpha := (euclidean_unit_ball_volumeE R 1).2.
pose eps := (1 / (8 * alpha) : R).
have hEps : 0 < eps by rewrite /eps divr_gt0 ?mulr_gt0 ?ltr0n.
have [d [hd hSmall]] :=
  (@metric_upper_density_zero_iff_small R X 1 mu a hm).1 hZero eps hEps.
have hNull := @subgraph_core_endpoint_vertical_preimage_null R 1 0 N hHN.
apply: (@metric_upper_density_zero_iff_small R X 1
  (measure_restrict phi D) a hmD).2 => e he.
exists (Num.min (d/2) (1/4)); split.
- by rewrite lt_min !divr_gt0 ?ltr0n.
move=> r /andP [hr hR]; move: hR; rewrite lt_min=> /andP [hrd hrQuarter].
have h2r : 0 < 2 * r by rewrite mulr_gt0 ?ltr0n.
have hNear : 0 < 2 * r < d.
  apply/andP; split; first exact h2r.
  by move: hrd; rewrite ltr_pdivlMr ?ltr0n // mulrC.
have hMu := @metric_ball_density_value_bound R X 1 mu a (2 * r) eps
  h2r (hSmall (2 * r) hNear).
have eCost : eps * (alpha * (2 * r)^+1) = r/4.
  rewrite /eps expr1; field; by rewrite ?mulf_neq0 ?gt_eqF ?pnatr_eq0.
rewrite eCost in hMu.
have [s [/andP [hrs hs2] [hP [hRect hMass]]]] := hSelect r hr.
pose V := P a s.
pose U := [set y : X | NX (y-a) < s].
have hOpen := @subgraph_core_norm_ball_open R 2 a s.
have hPos x : V x ->
    ((1/2:R)%:E <= upper_metric_density 1 (measure_restrict L V) x)%E.
  exact: (@subgraph_core_endpoint_projected_upper_density R 0 f U N
    hF hOpen hN hNormals x).
have eDist y : mdist a y = NX (y-a).
  by rewrite inner_metric_distanceE -[a-y]opprB inner_normN.
have hBase : V `<=` metric_closed_ball (p a : Z) (2 * r).
  move=> x [[y [_ hy] <-] _].
  have hD := (@subgraph_core_endpoint_projection_distance R 1 a y).1.
  change (is_true (NX (y-a) < s)) in hy.
  rewrite eDist in hD.
  exact: le_trans hD (ltW (lt_trans hy hs2)).
have hFinite : (L V < +oo)%E.
  apply: le_lt_trans (@measure_mono R Z L hL _ _ hBase) _.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // ltry.
have hRadius : r^+2 < (1/4) * r by rewrite expr2 (ltr_pM2r hr).
have hSl : ((r/4)%:E + (r^+2)%:E < r%:E)%E.
  rewrite -EFinD lte_fin; lra.
have hStrict := le_lt_trans (le_trans hMass (leeD hMu (lexx _))) hSl.
have hUnit : (M (bd (Char V hP)) < 1)%E.
  case: (ltP (M (bd (Char V hP))) 1%E)=> // hBig.
  have hRE : (0 <= r%:E)%E by rewrite lee_fin ltW.
  have h := lee_wpmul2l hRE hBig.
  by move: (le_lt_trans h hStrict); rewrite mule1 ltxx.
have hEmpty := @subgraph_core_coarea_tail_zero_phase_empty R h2 V hP
  hFinite hPos hRect hUnit.
have hSub : D `&` metric_closed_ball a r `<=` p @^-1` N.
  move=> y [hy hyB]; apply: contrapT => hyN.
  have hY : U y.
    change (is_true (mdist a y <= r)) in hyB.
    rewrite eDist in hyB; exact: le_lt_trans hyB hrs.
  apply: (hEmpty (p y)); split; last exact hyN.
  by exists y; split.
have hNoMass := @measure_null_subset R X phi hmPhi _ _ hSub hNull.
by rewrite /metric_ball_density /measure_restrict hNoMass mul0e lee_fin ltW.
Qed.
End SubgraphCoreEndpointContentLine.
