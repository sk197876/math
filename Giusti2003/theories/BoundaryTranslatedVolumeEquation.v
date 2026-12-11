(** Giusti (2003), Proposition 10.1 and Theorem 10.3. The
    interior weak volume equation has the same constant
    coefficients in translated coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  EllipticSystemForms SymmetricForms.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryTranslationTest BoundaryInteriorPatchGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslatedVolumeEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation z := ((2*r)*:(@coordinate_basis R m ord0)).
Local Notation B := [set x : E | `|x| < r].
Local Notation U := [set x : E | NX (x-z) < r].
Local Notation inv := (fun x : X => -z+x).
Local Notation tau := (fun x : X => z+x).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation d S f := (@current_map_differential R m k S f).
Variables (A : S_m H R^o 2) (F : X -> H) (g : X -> Y).

Theorem giusti_10_1_translated_volume_equation :
  (forall phi, is_elliptic_system_test B phi -> exists s : R,
    I (mu B) (fun x => elliptic_form_value A (F x) (d B phi x)) s /\
    I (mu B) (fun x => dot (g x) (phi x)) s) ->
  forall theta, is_elliptic_system_test U theta -> exists s : R,
    I (mu U) (fun x => elliptic_form_value A (F (inv x)) (d U theta x)) s /\
    I (mu U) (fun x => dot (g (inv x)) (theta x)) s.
Proof.
move=> hWeak theta hTheta.
have [_ [_ [_ [_ [eIm [eU eB]]]]]] := @giusti_10_1_translated_interior_ball R n r r hr (lexx r).
have hBO x (hx : B x) : norm_domain_interior NX B x.
  have e : B = [set y : E | NX y < r].
    by apply/seteqP; split=> y; rewrite /= inner_norm_topologyE.
  rewrite e; apply: (@giusti_10_3_round_patch_interior R n r x).
  by move: hx; rewrite e.
have hV x (hx : U (tau x)) : norm_domain_interior NX [set y : E | U (tau y)] x.
  rewrite eB; apply: hBO.
  by change ([set y : E | U (tau y)] x) in hx; rewrite eB in hx.
pose phi x := theta (tau x).
have [hPhi hdPhi] := @giusti_10_1_translate_system_test R m k U z hV theta hTheta.
rewrite eB in hPhi hdPhi.
have [s [hs hg]] := hWeak phi hPhi.
exists s; split; last first.
- have h := @giusti_10_1_translation_patch_integral R m (-z)%R U (fun x => dot (g x) (phi x)) s.
  rewrite eIm in h.
  have e0 : (fun x => dot (g (inv x)) (phi (inv x))) = fun x => dot (g (inv x)) (theta x).
    by apply: funext=> x; rewrite /phi addNKr.
  by rewrite -e0; exact: h hg.
have h := @giusti_10_1_translation_patch_integral R m (-z)%R U
  (fun x => elliptic_form_value A (F x) (d B phi x)) s.
rewrite eIm in h.
apply: (@measure_integral_almost_equal R E (mu U) (hm U) _ _ _ (h hs)).
apply: (@measure_almost_everywhere_mono R E (mu U) (hm U) _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
have hBX : B (inv x).
  by change ([set y : E | B (inv y)] x); rewrite eU.
have hd0 := @hdPhi (inv x) hBX.
change (d B phi (inv x) = d U theta (z+(-z+x))) in hd0.
rewrite addNKr in hd0.
exists ((elliptic_form_value A (F (inv x)) (d U theta x))%:E).
rewrite !real_total_integrand_graph.
split; last by [].
by change ((elliptic_form_value A (F (inv x)) (d B phi (inv x)))%:E =
  (elliptic_form_value A (F (inv x)) (d U theta x))%:E); rewrite hd0.
Qed.
End BoundaryTranslatedVolumeEquation.
