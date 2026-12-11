(** Allard (1972), proof of 5.3, pp. 449–450.
    Equality of the normalised mass at almost every
    centre, followed by Fubini, gives affine planes
    carrying the weight on the corresponding ellipsoids. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardStationaryRadialTangency
  AllardStationaryConicalDensity AllardStationaryEllipsoid AllardStationaryEllipsoidFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryEllipsoidPlanes.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation U := (metric_open_ball (0:X) r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation C := (@metric_closed_ball R X).
Local Notation B := (@metric_open_ball R X).
Local Notation F := (@allard_5_3_ellipsoid R n r).
Local Notation plane := (@allard_5_3_affine_plane R n k).

Theorem allard_5_3_ellipsoid_planes :
  0 < r -> allard_local_varifold V -> eta U = 0%E -> (mu U < +oo)%E ->
  measure_support mu (0:X) ->
  (forall (b : X) u lambda, C b u `<=` U -> 0 < lambda < 1 ->
    mu (C (lambda *: b) (lambda*u)) = ((lambda^+k)%:E * mu (C b u))%E) ->
  measure_almost_everywhere_on mu U [set a : X | exists c : R,
    partial_function_graph (metric_density k mu) a c%:E /\ fine (mu U) <= c*alpha*r^+k] ->
  measure_almost_everywhere_on ambient (pi @^-1` U) [set z : GB |
    plane z 0 /\ measure_almost_everywhere_on mu (F z.1) (plane z)].
Proof.
move=> r0 is_V stationary finite_mass support_0 conical good_centres.
have measure_mu := allard_local_weight_is_measure is_V.
have everywhere_centres : measure_almost_everywhere mu (U `&` [set a : X | exists c : R,
    partial_function_graph (metric_density k mu) a c%:E /\ fine (mu U) <= c*alpha*r^+k]).
  have U_ae : measure_almost_everywhere mu U.
    exact: (@allard_local_weight_null_outside R n k U V (~` U) is_V (fun _ hx => hx)).
  have valid := (measure_almost_everywhere_on_implication mu _ _).1 good_centres.
  apply: (measure_almost_everywhere_mono measure_mu _
    (measure_almost_everywhere_and measure_mu U_ae valid))=> a [a_U at_a].
  by split; last exact: at_a a_U.
apply: (@allard_5_3_ellipsoid_planes_through_origin R n k r V is_V support_0).
apply: (@allard_5_3_ellipsoid_fubini R n k r V is_V finite_mass).
apply: (measure_almost_everywhere_mono measure_mu _ everywhere_centres)=> a [in_U [c [density centre]]].
have ar : 0 < r-N a.
  have in_ball : mdist (0:X) a < r := in_U.
  by move: in_ball; rewrite inner_metric_distanceE sub0r inner_normN subr_gt0.
have ellipsoid_E : [set z : GB | F z.1 a] = pi @^-1` B a (r-N a).
  apply/seteqP; split=> z.
  - change (N (z.1-a)+N a < r -> mdist a z.1 < r-N a).
    by rewrite inner_metric_distanceE -[a-z.1]opprB inner_normN ltrBrDr.
  - change (mdist a z.1 < r-N a -> N (z.1-a)+N a < r).
    by rewrite inner_metric_distanceE -[a-z.1]opprB inner_normN ltrBrDr.
change (measure_almost_everywhere_on ambient [set z : GB | F z.1 a] [set z : GB | plane z a]).
rewrite ellipsoid_E.
apply: (@allard_radial_tangency_open_ball R n k U V a (r-N a) is_V ar)=> t range_t.
exact: (@allard_5_3_radial_tangency_at_good_centre R n k r V a t c r0 is_V
  stationary finite_mass conical range_t density centre).
Qed.

End StationaryEllipsoidPlanes.
