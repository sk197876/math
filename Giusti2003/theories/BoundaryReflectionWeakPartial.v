(** Giusti (2003), Lemma 3.4, pp. 95–96. The classical
    differential on each open half identifies the weak derivative
    of the reflected Lipschitz function almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  FiniteCoordinates EuclideanCoordinateMetric EuclideanLebesgueDimensions Hom OrthogonalMaps
  HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionPartial BoundaryReflectionAlmost.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionWeakPartial.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation sgn i := (if i == ord0 then (-1:R) else 1).
Variable r : R.
Local Notation B := [set x : E | NX x < r].
Local Notation U := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation V := [set x : E | NX x < r /\ x ord0 < 0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variable u : X -> R^o.
Local Notation folded := (fun x => u (fold x)).

Local Lemma giusti_3_4_lower_half_ball_interior x : V x -> norm_domain_interior NX V x.
Proof.
move=> [hb hx].
have [a [ha hA]] := @giusti_10_3_round_patch_interior R n r x hb.
have hd : 0 < -(x ord0) by rewrite oppr_gt0.
exists (Order.min a (-(x ord0))); split; first by rewrite lt_min ha hd.
move=> y; rewrite lt_min=> /andP[hyA hyD].
split; first exact (hA y hyA).
change (is_true ((x+y) ord0 < 0)).
rewrite !ffunE.
have hy0 := le_trans (ler_norm (y ord0)) (@euclidean_coordinate_norm_bound R m ord0 y).
have hy1 := le_lt_trans hy0 hyD.
lra.
Qed.

Lemma giusti_3_4_folded_classical_partial x (D G : Hom X R^o) :
  B x -> x ord0 <> 0 ->
  has_norm_differential NX NS U u (fold x) D -> has_norm_differential NX NS B folded x G ->
  forall i : 'I_m, G (e i) = if x ord0 < 0 then sgn i*D (e i) else D (e i).
Proof.
move=> hB hx hD hG i.
case: (ltP (x ord0) 0)=> hd.
- have hxV : V x := conj hB hd.
  have hV := giusti_3_4_lower_half_ball_interior hxV.
  have hSub : V `<=` (fun y => U (Q y)).
    move=> y hy.
    have hQy : V (Q (Q y)) by rewrite giusti_3_4_flat_reflectionK.
    have h : ((Q : E -> E) @` U) (Q (Q y)) by rewrite giusti_3_4_reflected_half_ball.
    case: h=> z hz he.
    by rewrite -(can_inj (@giusti_3_4_flat_reflectionK R n) he).
  have hD0 : has_norm_differential NX NS U u (Q x) D by move: hD; rewrite /giusti_3_4_flat_fold hd.
  have [hRef hBasis] := @giusti_3_4_reflected_differential R n u U V x D hV hSub hD0.
  have hG0 := @norm_differential_restrict R X R^o NX NS B V folded x G (fun y (hy : V y) => hy.1) hV hG.
  have hF := @norm_differential_domain_agreement R X R^o NX NS GX V folded (fun y => u (Q y)) x G
    (fun y (hy : V y) => ltac:(by rewrite /giusti_3_4_flat_fold hy.2)) hG0.
  by rewrite (norm_differential_unique GX GS hF hRef) hBasis.
have hd0 : 0 < x ord0.
  have hn : x ord0 != 0 by apply/eqP.
  by rewrite lt_neqAle eq_sym hn.
have eFold : fold x = x by rewrite /giusti_3_4_flat_fold (le_gtF hd).
rewrite eFold in hD.
have hU := norm_differential_interior hD.
have hG0 := @norm_differential_restrict R X R^o NX NS B U folded x G (fun y (hy : U y) => hy.1) hU hG.
have hF := @norm_differential_domain_agreement R X R^o NX NS GX U folded u x G
  (fun y (hy : U y) => ltac:(by rewrite /giusti_3_4_flat_fold (le_gtF (ltW hy.2)))) hG0.
exact: (congr1 (fun T : Hom X R^o => T (e i)) (norm_differential_unique GX GS hF hD)).
Qed.

Theorem giusti_3_4_folded_weak_partial_ae (i : 'I_m) (du dw : X -> R) :
  measure_almost_everywhere (mu U) [set x : E | U x /\ exists D, has_norm_differential NX NS U u x D /\ du x=D (e i)] ->
  measure_almost_everywhere (mu B) [set x : E | B x /\ exists G, has_norm_differential NX NS B folded x G /\ dw x=G (e i)] ->
  measure_almost_everywhere (mu B) [set x : E | dw x = if x ord0 < 0 then sgn i*du (fold x) else du x].
Proof.
move=> hu hw.
have h := @giusti_3_4_even_reflection_almost R n r _ hu.
apply: (@measure_almost_everywhere_mono R E (mu B) (hm B) _ _ _
  (@measure_almost_everywhere_and R E (mu B) (hm B) _ _ h hw))=> x [[hx [_ [D [hD hDu]]]] [hb [G [hG hDw]]]].
change (dw x = if x ord0 < 0 then sgn i*du (fold x) else du x).
case: (ltP (x ord0) 0)=> hd.
- by rewrite hDw hDu (@giusti_3_4_folded_classical_partial x D G hb hx hD hG i) hd.
have eF : fold x=x by rewrite /giusti_3_4_flat_fold (le_gtF hd).
by rewrite hDw (@giusti_3_4_folded_classical_partial x D G hb hx hD hG i) (le_gtF hd) -hDu eF.
Qed.
End BoundaryReflectionWeakPartial.
