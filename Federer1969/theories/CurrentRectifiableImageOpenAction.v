(** Federer (1969), 4.1.31, p. 391:
    restrict the preceding ambient image
    action to the original open
    target of a diffeomorphism.
    The original target tests extend
    by zero with exactly the
    same point values. No support,
    mass or Radon premise is added. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces
  CurrentDensityAction CurrentOpenRestriction LipschitzUP FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzTargetNeighbourhood
  CurrentRectifiableSourceUP HausdorffMeasure MeasureIntegralGraphEquivalence
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableImageOpenAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation Full := (fun _ : Y=>True).
Local Notation hFull := (fun (y : Y) (_ : True)=>@norm_full_domain_interior R Y NY y).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hV : forall y,V y->norm_domain_interior NY V y.
Variable f : X -> Y.
Hypothesis hImage : forall x,U x->V (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Variable T : @current_space R h2 n U hU m.
Hypothesis hFlat : @is_flat_current R h2 n m U hU T.
Local Notation QFull := (@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U Full hU hFull f (fun _ _=>Logic.I) hLocal T hFlat).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U V hU hV f hImage hLocal T hFlat).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m).

(** Source for [current_rectifiable_image_open_action]:
    every original target test in
    the diffeomorphism image formula of
    4.1.31, p. 391, has
    the same Hausdorff pairing integral
    as its ambient zero extension.
    This is a consequence of
    the original target-neighbourhood law of
    4.1.14, p. 371. *)
Theorem current_rectifiable_image_open_action
    (w : Y -> exterior_power Y m) :
  @is_current_density_action R h2 nu m H w QFull ->
  @is_current_rectifiable_source R h2 nu m V hV w Q.
Proof.
move=> hAction phi.
pose extension := @current_open_test_extension R h2 nu m V Full hV hFull
  (fun _ _=>Logic.I) phi.
have hIntegral := hAction extension.
have hRestriction := @current_flat_lipschitz_target_neighbourhood_restriction
  R h2 n nu m U V Full hU hV hFull f hImage
  (fun _ _=>Logic.I) (fun _ _=>Logic.I) hLocal T hFlat.
have hValue := @current_open_restriction_evaluation R h2 nu m V Full hV hFull
  (fun _ _=>Logic.I) QFull phi.
rewrite hRestriction in hValue.
rewrite -hValue in hIntegral.
apply: (measure_integral_graph_equivalent _ hIntegral)=> y r.
rewrite !real_total_integrand_graph.
by rewrite (@current_open_test_extension_values R h2 nu m V Full hV hFull
  (fun _ _=>Logic.I) phi y).
Qed.
End RectifiableImageOpenAction.
