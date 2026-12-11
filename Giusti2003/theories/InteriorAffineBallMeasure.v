(** Giusti (2003), §10.3, 10.34–10.35.
    Translate and dilate the original unit ball. The affine
    coordinate map carries its Lebesgue measure with the
    usual factor of the radius to the dimension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormTopologyAdapters InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueTranslation AffineDilation ProjectedVolumeDilation
  MeasureUP MeasureRestriction PartialZeroExtension MeasurePushforward MeasureScaleIntegral MeasureSubsetIntegral
  ScaledSubsetIntegralTransport MeasureIntegralGraphEquivalence PartialFunctionPrecomposition
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasurableFunctionUP MeasurableGraphEquivalence MeasureAlmostUP
  PushforwardMeasurabilityTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorAffineBallMeasure.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Definition giusti_10_35_ball_coordinate (x : E) : E := a+r*:x.
Definition giusti_10_35_ball_coordinate_inverse (x : E) : E := r^-1*:(x-a).
Local Notation f := giusti_10_35_ball_coordinate.
Local Notation g := giusti_10_35_ball_coordinate_inverse.
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].

Lemma giusti_10_35_ball_coordinate_cancel : cancel f g.
Proof.
move=> x.
change (r^-1*:((a+r*:x)-a) = x).
rewrite addrAC subrr add0r scalerA (mulVf (lt0r_neq0 hr)).
by rewrite scale1r.
Qed.
Lemma giusti_10_35_ball_coordinate_inverse_cancel : cancel g f.
Proof.
move=> x.
change (a+r*:(r^-1*:(x-a)) = x).
by rewrite scalerA (mulfV (lt0r_neq0 hr)) scale1r [a+(x-a)]addrC subrK.
Qed.

Lemma giusti_10_35_ball_coordinate_membership x : B x <-> U (f x).
Proof.
change (`|x| < 1 <-> NX (f x-a) < r).
rewrite /f addrAC subrr add0r inner_normZ (ger0_norm (ltW hr)) -inner_norm_topologyE.
have e : (r*NX x < r) = (NX x < 1).
  by rewrite -{2} [r]mulr1 (ltr_pM2l hr).
by rewrite e.
Qed.

Lemma giusti_10_35_ball_coordinate_image_measure (S : set E) :
  Leb (f @` S) = ((r^+m)%:E*Leb S)%E.
Proof.
pose c := @affine_dilation R X 0 r.
have e : f @` S = [set a + y | y in c @` S].
  apply/seteqP; split.
  - move=> y [x hx <-]; exists (c x); first by exists x.
    by rewrite /f /c /affine_dilation scaler0 add0r.
  move=> y [z [x hx <-] <-]; exists x=> //.
  by rewrite /f /c /affine_dilation scaler0 add0r.
by rewrite e euclidean_lebesgue_translation /c euclidean_affine_dilation_volume ger0_norm ?ltW.
Qed.

Lemma giusti_10_35_ball_coordinate_pushforward :
  measure_pushforward f Leb = measure_scale (r^+m)^-1 Leb.
Proof.
pose v := @affine_dilation R X 0 r^-1.
have hri : 0 < r^-1 by rewrite invr_gt0.
have e S : f @^-1` S = v @` [set -a + y | y in S].
  apply/seteqP; split.
  - move=> x hx; exists (-a+f x).
    + by exists (f x).
    by rewrite /v /affine_dilation scaler0 add0r /f addrA addNr add0r scalerA mulVf ?gt_eqF // scale1r.
  move=> x [y [z hz <-] <-].
  change (S (f (v (-a+z)))).
  by rewrite /f /v /affine_dilation scaler0 add0r scalerA mulfV ?gt_eqF // scale1r addrA subrr add0r.
apply: funext=> S.
rewrite /measure_pushforward /measure_scale e /v euclidean_affine_dilation_volume
  (ger0_norm (ltW hri)) exprVn euclidean_lebesgue_translation.
by [].
Qed.

Theorem giusti_10_35_ball_coordinate_integral (u : E -> R) v :
  is_measure_subset_integral Leb U (real_total_integrand u) v%:E ->
  is_measure_subset_integral Leb B (real_total_integrand (fun x => u (f x))) ((r^+m)^-1*v)%:E.
Proof.
move=> hu.
have hEq : f @^-1` U = B.
  apply/seteqP; split=> x; [exact: (giusti_10_35_ball_coordinate_membership x).2|exact: (giusti_10_35_ball_coordinate_membership x).1].
have hc : 0 < (r^+m)^-1 by rewrite invr_gt0 exprn_gt0.
have h := @scaled_subset_integral_transport R E E Leb Leb hLeb hLeb f (r^+m)^-1 U
  (real_total_integrand u) v%:E (can_inj giusti_10_35_ball_coordinate_cancel) hc
  giusti_10_35_ball_coordinate_pushforward hu.
rewrite hEq -EFinM in h.
apply: (measure_integral_graph_equivalent _ h)=> x z.
rewrite !partial_function_zero_extension_graph.
split; first by move=> [[hx hz]|h0]; [left; split=> //|right].
by move=> [[hx hz]|h0]; [left; split=> //|right].
Qed.
Lemma giusti_10_35_restricted_ball_coordinate_pushforward :
  measure_pushforward f (measure_restrict Leb B) = measure_scale (r^+m)^-1 (measure_restrict Leb U).
Proof.
have e : B=f @^-1` U.
  apply/seteqP; split=> x; [exact: (giusti_10_35_ball_coordinate_membership x).1|exact: (giusti_10_35_ball_coordinate_membership x).2].
apply: funext=> S.
rewrite /measure_pushforward /measure_restrict e -preimage_setI.
change ((measure_pushforward f Leb) (U `&` S) = (measure_scale (r^+m)^-1 Leb) (U `&` S)).
by rewrite giusti_10_35_ball_coordinate_pushforward.
Qed.

Lemma giusti_10_35_ball_coordinate_measurable (T : topologicalType) (u : E -> T) :
  is_measure_measurable_function (measure_restrict Leb U) (partial_function_total u) ->
  is_measure_measurable_function (measure_restrict Leb B) (partial_function_total (fun x => u (f x))).
Proof.
move=> hu.
have hc : 0 < (r^+m)^-1 by rewrite invr_gt0 exprn_gt0.
have hPush : is_measure_measurable_function (measure_pushforward f (measure_restrict Leb B)) (partial_function_total u).
  rewrite giusti_10_35_restricted_ball_coordinate_pushforward.
  exact: (@measure_scale_measurable_function R E (measure_restrict Leb U) (measure_restrict_is_measure hLeb U)
    (r^+m)^-1 T (partial_function_total u) hu).
have h := @measurable_function_pushforward_precompose R E E T f (measure_restrict Leb B)
  (partial_function_total u) (can_inj giusti_10_35_ball_coordinate_cancel) hPush.
apply: (measurable_function_graph_equivalent _ h)=> x z.
by [].
Qed.

Lemma giusti_10_35_ball_coordinate_almost_everywhere (P : set E) :
  measure_almost_everywhere (measure_restrict Leb U) P ->
  measure_almost_everywhere (measure_restrict Leb B) (f @^-1` P).
Proof.
rewrite /measure_almost_everywhere preimage_setC.
change (measure_restrict Leb U (~`P)=0 -> measure_pushforward f (measure_restrict Leb B) (~`P)=0).
by rewrite giusti_10_35_restricted_ball_coordinate_pushforward /measure_scale=> ->; rewrite mule0.
Qed.
End InteriorAffineBallMeasure.
