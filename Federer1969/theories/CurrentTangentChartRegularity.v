(** Federer (1969), 4.3.16, pp. 456–457. The rescaled chart
    preserves the original first differentiability class. A
    global Lipschitz bound supplies the actual differential cap
    used in the compact homotopy estimate of 4.1.14. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLipschitzBound AffineMaps EuclideanAffineSmooth
  EuclideanHomOperator HomSpaceTopology NormOperatorNormUP
  EuclideanLebesgueDimensions
  MeasureAlmostUP MeasureAlmostBasic CurrentCompactMajorantApproximationUP
  CurrentTangentChartScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartRegularity.
Variable R : realType.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable f : X -> Y.

(** Source for [current_tangent_chart_rescale_class]: the affine
    recentering and scaling of the chart in Federer 4.3.16,
    p. 456, use the actual composition rule of 3.1.11, p. 220. *)
Lemma current_tangent_chart_rescale_class k (b : X) (r : R) :
  norm_class hNX hNY Full f k ->
  norm_class hNX hNY Full (@current_tangent_chart_rescale R n p f b r) k.
Proof.
move=> hF.
pose c (x : X) := b + r^-1 *: x.
have hAff0 : is_affine_map (fun _ : X => b).
  by move=> x y a d hAD; rewrite -scalerDl hAD scale1r.
have hAffId : is_affine_map (fun x : X => x).
  exact: (@linear_affine_map R X X (@linear_id R X)).
have hAff : is_affine_map c := affine_map_add hAff0
  (affine_map_scale r^-1 hAffId).
have hC := @euclidean_affine_map_smooth R n n Full hFull c hAff k.
have hComp := @norm_class_compose_on R X X Y NX NX NY hNX hNX hNY
  Full Full c f k (fun _ _ => Logic.I) hC hF.
have hConst := @norm_class_constant R X Y NX NY hNX hNY
  Full (f b) k hFull.
have hDiff := @norm_class_subtract R X Y NX NY hNX hNY Full
  (fun x => f (c x)) (fun _ => f b) k hComp hConst.
exact: (@norm_class_scale R X Y NX NY hNX hNY Full _ r k hDiff).
Qed.

(** Source for [current_tangent_chart_differential_cap]: the
    rescaled chart's actual global Lipschitz bound controls the
    original differential norm in the use of 4.1.14, p. 371,
    on p. 457. *)
Lemma current_tangent_chart_differential_cap (c : R) :
  norm_class hNX hNY Full f 1%N -> 0 <= c ->
  (forall x y, NY (f x - f y) <= c * NX (x - y)) ->
  @is_current_ae_differential_majorant R n p Full f (fun _ => c).
Proof.
move=> hF hc hLip.
have [D hD] := (@norm_class_firstP R X Y NX NY hNX hNY Full f).1 hF.
have hm := euclidean_lebesgue_is_measure R n.
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))
  => x _ hx.
have hDx := norm_class_one_differential hD hx.
exists (D x); split; first exact hDx.
apply: hom_operator_norm_least; first exact hc.
exact: (@norm_differential_global_lipschitz_bound R X Y NX NY hNX hNY
  f x (D x) c hDx hLip).
Qed.
End CurrentTangentChartRegularity.
