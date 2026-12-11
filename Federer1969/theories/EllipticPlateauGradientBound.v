(** Federer (1969), 5.2.3, p. 537: the differential of
    the cutoff test agrees with Df on the smaller open ball,
    so its square integral bounds the inner square integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness NormClassOneUP NormRegularity
  NormDifferentialUP NormDifferentialLocalAgreement NormOpenDomainLaws
  CurrentMapDifferential CurrentClassOneCompactPlateau EuclideanLebesgueDimensions
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralComparison
  RealSubsetIntegralGraph TotalScalarCutoff SummableRealFunctionUP RealTotalCharacteristicBounds
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PlateauGradientBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable f : X -> Y.
Variable phi : X -> R.
Variable b : X.
Variable r : R.
Local Notation S := [set x : T | U x].
Local Notation Br := [set x : T | NX (x-b) < r].
Local Notation F := (fun x => phi x *: f x).
Local Notation D := (@current_map_differential R m k U).
Local Notation p := (fun x : T => N (D f x) ^+ 2).
Local Notation q := (fun x : T => N (D F x) ^+ 2).

(** Source for [elliptic_plateau_gradient_square_bound]:
    the inner gradient bound just after the quadratic
    estimate in Federer 5.2.3, p. 537. *)
Theorem elliptic_plateau_gradient_square_bound (a s : R) :
  norm_class GX GY U f 1%N ->
  Br `<=` S ->
  (forall x, Br x -> phi x = 1) ->
  is_measure_subset_integral mu Br (real_total_integrand p) a%:E ->
  is_elliptic_gradient_square U (D F) s ->
  a <= s.
Proof.
move=> hF hBU hOne ha hs.
have hClass := (@norm_class_firstP R X Y NX NY GX GY U f).1 hF.
have hAgree (x : T) : Br x -> D F x = D f x.
  move=> hx.
  have [delta [hd hB]] := @norm_open_ball_domain_interior R X NX GX b r x hx.
  apply: current_map_differential_unique.
  apply: (@norm_differential_local_agreement R X Y NX NY GX U U f F x (D f x) delta) => //.
  - by move=> z hz _; rewrite (hOne _ (hB z hz)) scale1r.
  - exact: (@current_class_one_map_differential_actual R m k U f hClass x (@hBU x hx)).
pose hm := euclidean_lebesgue_is_measure R m.
have hCut (A : set T) g z :=
  (@real_subset_integral_total R T mu A g (total_scalar_cutoff A g) z%:E
    (fun x hx => total_scalar_cutoff_on g hx) (fun x hx => total_scalar_cutoff_off g hx)).1.
have hI := @hCut Br p a ha.
have hJ := @hCut S q s hs.
have hPoint (x : T) : total_scalar_cutoff Br p x <= total_scalar_cutoff S q x.
  case: (pselect (Br x))=> hx.
  - by rewrite (total_scalar_cutoff_on p hx) (total_scalar_cutoff_on q (@hBU x hx))
      (hAgree x hx).
  rewrite (total_scalar_cutoff_off p hx).
  case: (pselect (S x))=> hxU.
  - rewrite (total_scalar_cutoff_on q hxU); exact: sqr_ge0.
  - by rewrite (total_scalar_cutoff_off q hxU).
have h := @measure_integral_monotone R T mu hm _ _ _ _ hI hJ
  (@real_total_pointwise_order_almost R T mu hm _ _ hPoint).
by move: h; rewrite lee_fin.
Qed.
End PlateauGradientBound.
