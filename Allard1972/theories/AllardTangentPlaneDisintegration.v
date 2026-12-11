(** Allard (1972), end of the proof of 5.5(1), p. 451.
    Use 3.4(3) on the plane tangent to identify the
    disintegration with evaluation at its plane. This
    determines the plane independently of the tangent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities MetricClosedBalls
  EuclideanBallVolume RealMetricBackground MetricPairDistance PartialFunctionUP
  CompactSupportFunctionUP CompactSupportUniformBound
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness RadonMeasureUP SummableRealFunctionUP SummableRealArithmetic
  HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardPlaneCarrier AllardDisintegration AllardVarifoldBlowup AllardVarifoldTangents AllardWeakTopology
  AllardMetricDensityRepresentation AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentPlaneDisintegration.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GA).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation plane T := (@set_varifold R n k (F T)).
Variables (V W : set GB -> \bar R) (a : X) (d : R).
Local Notation C := (@metric_closed_ball R X (0 : X) 1).

Theorem allard_5_5_plane_disintegration (T : GA) :
  (0 < k)%N -> is_varifold V -> varifold_tangents V a W ->
  0 < d -> partial_function_graph (metric_density k (varifold_weight V)) a d%:E ->
  (forall beta, KC beta -> cvg (varifold_quotient V a beta r @[r --> 0^'+])) ->
  (forall A, W A = (d%:E * plane T A)%E) ->
  forall beta, KC beta -> varifold_disintegration V a beta = beta T.
Proof.
move=> k0 is_V tangent d0 density quotient plane_value beta compact_beta.
have [is_W _] := (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have measure_W := varifold_measure is_W.
have grp := @allard_plane_varifold_graph R n k T (F T)
  (@allard_plane_carrier_rectifiable R n k T k0) (@subset_refl X (F T)).
have plane_ae : measure_almost_everywhere W [set z : GB | z.2 = T].
  rewrite /measure_almost_everywhere plane_value grp /measure_pushforward.
  have -> : (fun x : X => ((x,T) : GB)) @^-1` (~` [set z : GB | z.2 = T]) = set0.
    by apply/seteqP; split=> // x hx; exfalso; exact: hx (erefl T).
  by rewrite (measure_empty (measure_restrict_is_measure (@hausdorff_measure_is_measure R X k) (F T)))
    mule0.
have [M [M0 bound]] := compact_support_uniform_bound compact_beta.
pose integrand (z : GB) := beta z.2.
have continuous_integrand : continuous (integrand : GB -> S).
  move=> z; exact: continuous_comp (@grassmann_bundle_plane_continuous R n k z)
    (compact_beta.1 z.2).
have int_beta := @allard_ball_integral_exists R n k W is_W integrand M 0 1
  continuous_integrand (fun z => bound z.2).
have int_one := @allard_ball_integral_exists R n k W is_W (fun _ => 1) 1 0 1
  (fun _ => ltac:(exact: cvg_cst)) (fun _ => ltac:(by rewrite normr1)).
have int_const := real_total_integral_scale measure_W (beta T) int_one.
have int_same : measure_almost_equal W
  (real_total_integrand (fun z : GB => beta T * (if `[< C z.1 >] then 1 else 0)))
  (real_total_integrand (fun z : GB => if `[< C z.1 >] then beta z.2 else 0)).
  apply: (measure_almost_everywhere_mono measure_W _ plane_ae)=> z same.
  rewrite /partial_function_agreement.
  exists (if `[< C z.1 >] then beta T else 0)%:E.
  by rewrite !real_total_integrand_graph same; case: asboolP=> _; rewrite ?mulr0 ?mulr1.
have integral := measure_integral_almost_equal measure_W int_const int_same.
have value := EFin_inj (measure_integral_unique int_beta integral).
have density_norm := (@allard_density_graph_inner_norm R n k a (varifold_weight V) d%:E).2 density.
rewrite (@allard_ball_integral_one R n k W is_W 0 1)
  (@allard_3_4_2 R n k V W a d 1 is_V density_norm tangent ltr01) expr1n mulr1 in value.
have limit := @allard_3_4_3 R n k V W a d is_V density_norm tangent quotient beta compact_beta.
rewrite value (mulrC (beta T) (d*alpha)) in limit.
have nonzero : d*alpha != 0 by rewrite mulf_neq0 ?gt_eqF //; exact: (euclidean_unit_ball_volumeE R k).2.
apply: (mulIf nonzero).
by rewrite !(mulrC _ (d*alpha)).
Qed.

Lemma allard_5_5_distinguish_planes (T T' : GA) :
  (forall beta, KC beta -> beta T = beta T') -> T = T'.
Proof.
move=> same.
pose beta (P : GA) := mdist T P.
have cont_beta : continuous (beta : GA -> S).
  move=> P.
  have pair : @continuous_at GA (GA*GA)%type P (fun Q => (T,Q)).
    exact: (@cvg_pair GA GA GA (nbhs P) (nbhs T) (nbhs P)
      (nbhs_filter P) (nbhs_filter T) (nbhs_filter P) (fun _ => T) id
      (ltac:(exact: cvg_cst)) cvg_id).
  exact: (continuous_comp pair (@metric_pair_distance_continuous R GA (T,P))).
have test : KC beta.
  split; first exact: cont_beta.
  exact: (@subclosed_compact GA _ setT (@real_function_support_closed R GA beta)
    (@projection_grassmann_compact R n k) (subsetT _)).
have distance := same beta test.
rewrite /beta mdistxx in distance.
exact: (@mdist_positivity R GA T T' (esym distance)).
Qed.

End TangentPlaneDisintegration.
