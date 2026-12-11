(** Allard (1972), end of the proof of 5.5(1), p. 451.
    The disintegration identifies every plane tangent
    with one plane. The two inclusions for the approximate
    tangent cone identify the same plane in the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities MetricClosedBalls
  PartialFunctionUP MeasureUP MeasureBasic MeasureRestriction RadonMeasureUP
  MeasureApproximateTangentUP CompactSupportFunctionUP PositiveRadiusLimits.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardOrthogonalProjectors
  AllardVarifoldBlowup AllardVarifoldTangents AllardFirstVariationFunctional AllardDisintegration
  AllardRectifiableVarifolds AllardRectifiabilityTangentPlane
  AllardTangentPlaneDisintegration AllardApproximatePlaneFromTangents
  AllardPlaneDirectionsInTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityAtPoint.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation GA := (projection_grassmann R n k.+1).
Local Notation KC := (@compactly_supported_continuous_functions R GA).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation B := (@metric_closed_ball R X).
Variables (V : set GB -> \bar R) (a : X) (d : R).
Local Notation mu := (varifold_weight V).
Local Notation eta := (@total_first_variation R n k.+1 V).
Local Notation degree := (@metric_density R X k.+1 mu).
Local Notation low t := (partial_function_preimage degree [set s | (s < (t:R)%:E)%E]).

Theorem allard_5_5_at_positive_density_point :
  is_varifold V -> is_radon_measure eta -> 0 < d -> partial_function_graph degree a d%:E ->
  upper_metric_density k eta a = 0%E ->
  (forall c, c < d ->
    (positive_radius_upper_limit (fun r => (mu (low c `&` B a r) / mu (B a r))%E) <= 0)%E) ->
  (forall beta, KC beta -> cvg (varifold_quotient V a beta r @[r --> 0^'+])) ->
  exists T : GA, [ /\
    partial_function_graph (@approximate_tangent_plane R n k.+1 mu) a T,
    (forall W, varifold_tangents V a W ->
      forall A, W A = (d%:E * @set_varifold R n k.+1 (F T) A)%E) &
    forall beta, KC beta -> varifold_quotient V a beta r @[r --> 0^'+] --> beta T ].
Proof.
move=> is_V radon_eta d0 density zero approx quotient.
have upper : (upper_metric_density k.+1 mu a < +oo)%E.
  by rewrite ((@metric_density_graph R X k.+1 mu a d%:E).1 density).1 ltry.
have [_ [W tangent]] := @allard_3_4_1 R n k.+1 V a is_V upper.
have [T classify] := @allard_5_5_tangent_is_plane R n k V W a d
  is_V radon_eta tangent d0 density zero approx.
have value beta : KC beta -> varifold_disintegration V a beta = beta T.
  exact: (@allard_5_5_plane_disintegration R n k.+1 V W a d T
    (ltn0Sn k) is_V tangent d0 density quotient classify beta).
have every C : varifold_tangents V a C ->
    forall A, C A = (d%:E * @set_varifold R n k.+1 (F T) A)%E.
  move=> tangent_C.
  have [T' classify_C] := @allard_5_5_tangent_is_plane R n k V C a d
    is_V radon_eta tangent_C d0 density zero approx.
  have equal : T = T'.
    apply: (@allard_5_5_distinguish_planes R n k.+1 T T')=> beta compact_beta.
    rewrite -(value beta compact_beta).
    exact: (@allard_5_5_plane_disintegration R n k.+1 V C a d T'
      (ltn0Sn k) is_V tangent_C d0 density quotient classify_C beta compact_beta).
  by rewrite equal.
have subset := @allard_5_5_approximate_tangent_subset R n k.+1 V a d T
  (ltn0Sn k) is_V upper every.
have superset := @allard_5_5_plane_directions_in_tangent R n k.+1 V W a d T
  (ltn0Sn k) is_V tangent d0 classify.
have plane_graph : partial_function_graph (@approximate_tangent_plane R n k.+1 mu) a T.
  apply/approximate_tangent_planeE.
  have image : [set v | exists w, (set_val T : Hom E E) w = v] = F T.
    apply/seteqP; split=> v.
    - move=> [w <-]; exact: orthogonal_projector_idempotent (projection_grassmannP T) w.
    - by move=> fixed_v; exists v.
  by rewrite image; apply/seteqP; split.
exists T; split=> // beta compact_beta.
by rewrite -(value beta compact_beta) /varifold_disintegration; exact: quotient.
Qed.

End RectifiabilityAtPoint.
