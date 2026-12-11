(** Federer (1969), 4.3.17(1), pp. 457–458. The actual tangent
    conclusion passes through ordinary agreement on a neighbourhood.
    Equality of the small-ball variations preserves the tangent data. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness ExteriorGrading CurrentSpaces CurrentSupportGeometry
  CurrentWholeSupportClosed CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentOrientationSealed CurrentDensityAction
  EuclideanFullDomainMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  MeasureApproximateTangentUP MetricDensities MetricDensityZero
  MetricDensityNumericalBounds PositiveRadiusLimitCongruence
  AdmissibleDeformationRectifiableLocal CurrentTangentStatement
  CurrentTangentLocalMass CurrentTangentRescaling CurrentTangentLocalFlat
  CurrentTangentGermLimit CurrentTangentResidualLimit
  CurrentTangentOrientationPerturbation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDataGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation O T hT := (@CurrentOrientation.value
  R h2 n m Full hFull T hT).
Local Notation Tangent T hT := (@current_has_original_tangent_limit
  R h2 n m T hT).
Variables (T Q : C) (hT : Rep T) (hQ : Rep Q).
Variable b : X.
Local Notation pt := (@euclidean_full_domain_point R n b).
Hypothesis hGerm : ~ spt (T - Q) b.

(** Source for [current_tangent_germ_density_data]:
    The variations of any two represented currents agreeing near b have the
    same upper and lower density at b and the same zero-density tests in
    3.2.16. This supports Federer 4.3.17(1), pp. 457–458. *)
Lemma current_tangent_germ_density_data :
  let mu := G T hT in let nu := G Q hQ in
  [/\ @upper_metric_density R XT m mu b = @upper_metric_density R XT m nu b,
    @lower_metric_density R XT m mu b = @lower_metric_density R XT m nu b &
    measure_approximate_tangent_cone hNX mu m b =
      measure_approximate_tangent_cone hNX nu m b].
Proof.
move=> mu nu.
pose W := ~` spt (T - Q).
have hW : @open XT W := closed_openC
  (@current_whole_support_closed R h2 n m hFull (T - Q)).
have e : measure_restrict mu W = measure_restrict nu W.
  apply: funext=> A; rewrite /measure_restrict.
  symmetry; exact: (@current_tangent_germ_variation R h2 n m hFull
    T Q hT hQ (W `&` A) (fun _ hx => hx.1)).
have [hMuU hMuL] := @metric_density_open_restrict R XT m mu W b hW hGerm.
have [hNuU hNuL] := @metric_density_open_restrict R XT m nu W b hW hGerm.
have hMuT := @approximate_tangent_cone_open_restrict R X NX hNX mu m W b hW
  hGerm.
have hNuT := @approximate_tangent_cone_open_restrict R X NX hNX nu m W b hW
  hGerm.
by rewrite -hMuU -hMuL -hMuT e hNuU hNuL hNuT.
Qed.

(** Source for [current_tangent_germ_weighted_orientation]:
    The weighted orienting vector in 4.3.17(1), p. 458, agrees
    at an actual common positive-density germ. *)
Lemma current_tangent_germ_weighted_orientation (d : R)
    (v w : exterior_power X m) :
  partial_function_graph (@metric_density R XT m (G T hT)) b d%:E ->
  partial_function_graph (@metric_density R XT m (G Q hQ)) b d%:E ->
  partial_function_graph (O T hT) pt v ->
  partial_function_graph (O Q hQ) pt w -> d *: v = d *: w.
Proof.
move=> hDT hD hV hw.
pose D := T-Q.
pose hDRep := @represented_current_difference R h2 n m Full hFull T Q hT hQ.
pose sigma := G D hDRep.
pose W := ~` spt D.
have hW : @open XT W := closed_openC
  (@current_whole_support_closed R h2 n m hFull D).
have hCarried := @current_open_ambient_variation_carried R h2 n m Full hFull D
  hDRep.
have hWNull : measure_restrict sigma W = (fun _ : set XT => 0%E).
  apply: funext=> A; rewrite /measure_restrict.
  exact: (@measure_null_subset R XT sigma
    (@current_open_ambient_variation_measure R h2 n m Full hFull D hDRep)
    (W `&` A) W (fun _ hx => hx.1) hCarried).
have hZero : @upper_metric_density R XT m sigma b = 0%E.
  rewrite -(@metric_density_open_restrict R XT m sigma W b hW hGerm).1.
  rewrite hWNull /upper_metric_density.
  have e : @metric_ball_density R XT m (fun _ => 0%E) b =
      (fun _ : R => 0%E).
    apply: funext=> r; by rewrite /metric_ball_density /= mul0e.
  rewrite e.
  exact: (@positive_radius_limits_constant R 0%E).1.
exact: (@current_tangent_weighted_orientation_perturbation R h2 n m b hFull
  T Q hT hQ hDRep d d v w hDT hD hV hw hZero).
Qed.

(** Source for [current_tangent_pass_to_germ]:
    An original orientation value of the target at b, which exists almost
    everywhere for the local rectifiable current, determines the very same
    weighted vector and local flat limit as the germ. This supports Federer
    4.3.17(1), pp. 457–458. *)
Lemma current_tangent_pass_to_germ (v : exterior_power X m) :
  partial_function_graph (O T hT) pt v -> Tangent Q hQ b -> Tangent T hT b.
Proof.
move=> hV [d [w [P [hd [hD [hw [hP hL]]]]]]].
have [eU eL eCone] := current_tangent_germ_density_data.
have hDT : partial_function_graph (@metric_density R XT m (G T hT)) b d%:E.
  by rewrite metric_density_graph eU eL -metric_density_graph.
have eWeight := @current_tangent_germ_weighted_orientation d v w hDT hD
  hV hw.
exists d,v,P; split; first exact hd.
split; first exact hDT.
split; first exact hV.
split; first by rewrite eCone eWeight.
apply: (@current_tangent_add_vanishing_error R h2 n m T Q P b) _ hL.
apply: (@current_tangent_rescale_germ_limit R h2 n m (T-Q) 0 0 b).
- by rewrite subr0.
exact: (@current_tangent_rescale_zero R h2 n m b).
Qed.
End CurrentTangentDataGerm.
