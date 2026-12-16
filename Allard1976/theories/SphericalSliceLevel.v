(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    Use the negative squared distance as the smooth level function
    for the open spherical cuts in Allard (1972), 4.10(2). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype num_normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanSquaredNormAnalytic
  InnerMetric InnerNorm InnerNormInequalities FiniteCoordinates HilbertFormCompactness RealNormUP NormMetric Hom
  RealMetricBackground NormMetricScaleContinuity NormMetricContinuity AnalyticSourceTranslation NormAnalyticLocal
  NormAnalyticUP NormAnalyticArithmeticLocal NormRegularity NormClassOneUP NormDifferentialUP
  DifferentialGradientUP DifferentialGradientConstruction IntervalBumpFunctions LipschitzUP
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostBasic HausdorffLipschitzImages ScalarCurveMultiplicityFinite.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalSliceLevel.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation S := (real_line_metric R).
Local Notation N := (inner_norm IP).
Local Notation GN := (inner_norm_real_norm IP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation abs := (fun z : R^o => `|z|).
Variable a : X.

Definition allard_almgren_radial_level (x : X) : R := -(N (x-a))^+2.

Theorem allard_almgren_3_radial_level_data :
  continuous (allard_almgren_radial_level : X -> S) /\
  norm_class_all_orders GN GS setT allard_almgren_radial_level /\
  exists (D : X -> Hom E R^o) (grad : X -> E),
    (forall x, has_norm_differential N abs setT allard_almgren_radial_level x (D x)) /\
    forall x, is_differential_gradient (@euclidean_inner_product R n) (D x) (grad x).
Proof.
have cont_norm : continuous (fun x : X => (N (x-a) : S)).
  apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> x y.
  rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  have h := @real_norm_change_bound R E N GN (x-a) (y-a).
  have difference : (x-a)-(y-a)=x-y by rewrite opprB addrA subrK.
  by rewrite difference in h.
have cont_poly : continuous (fun t : S => (-(t^+2) : S)).
  have equal : (fun t : S => (-(t^+2) : S)) = fun t => (-(t*t) : S).
    by apply: funext=> t; rewrite expr2.
  rewrite equal=> t; exact: (cvgN (cvgM (@cvg_id _ (nbhs t)) (@cvg_id _ (nbhs t)))).
split.
- change (continuous ((fun t : S => (-(t^+2) : S)) \o (fun x : X => (N (x-a) : S)))).
  move=> x; exact: (continuous_comp (cont_norm x) (cont_poly (N (x-a)))).
have translated := @norm_analytic_source_translation R E R^o N abs GN GS setT
  (fun x => (N x)^+2) (-a) (@euclidean_squared_norm_analytic R n).
have norm_analytic_a : @norm_analytic R E R^o N abs GN GS setT (fun x => (N (x-a))^+2).
  have equal : (fun x : E => (N (-a+x))^+2)=(fun x : E => (N (x-a))^+2) by apply: funext=> x; rewrite addrC.
  by rewrite -equal.
have analytic : @norm_analytic R E R^o N abs GN GS setT allard_almgren_radial_level.
  move=> x _; exact: (@norm_analytic_at_negate R E R^o N abs GN GS setT (fun x => (N (x-a))^+2) x (norm_analytic_a x Logic.I)).
have smooth := @norm_analytic_class_all_orders R E R^o N abs GN GS setT allard_almgren_radial_level analytic.
split=> //.
have [D actual] := (@norm_class_firstP R E R^o N abs GN GS setT allard_almgren_radial_level).1 (smooth 1%N).
have gradients x := @finite_differential_gradient_exists R E (@euclidean_inner_product R n) IP n
  (@coordinate_basis R n) (@coordinate_basisP R n) (D x).
have [grad field] := choice gradients.
exists D,grad; split; last exact field.
by move=> x; exact: (norm_class_one_differential actual (a:=x) Logic.I).
Qed.

End SphericalSliceLevel.

Section SphericalSliceLevelNull.
Variables (R : realType) (c : R).
Local Notation S := (real_line_metric R).
Local Notation Leb := (@lebesgue_scalar_measure R).

Theorem allard_almgren_3_radial_level_preimage_null (A : set S) :
  0 < c -> Leb A=0%E -> Leb [set r : S | c < r /\ A (-(r^+2))]=0%E.
Proof.
move=> c0 null.
pose q t := c^+2+Num.max 0 (-t-c^+2).
pose h t := Num.sqrt (q t).
have c_q t : c^+2 <= q t by rewrite /q lerDl le_max lexx.
have q0 t : 0 <= q t := le_trans (sqr_ge0 _) (c_q t).
have h0 t : 0 <= h t := sqrtr_ge0 _.
have square t : (h t)^+2=q t := sqr_sqrtr (q0 t).
have c_h t : c <= h t.
  by rewrite -(ler_sqr (ltW c0) (h0 t)) square.
have twice0 : 0 < 2*c by rewrite mulr_gt0 ?ltr0n.
have lips : is_metric_lipschitz_bound setT (h : S -> S) (2*c)^-1.
  split; first by rewrite invr_ge0 ltW.
  move=> x y _ _; rewrite !real_line_metric_distanceE [(2*c)^-1*_]mulrC.
  rewrite ler_pdivlMr //.
  have lower : 2*c <= h x+h y by rewrite mulr_natl mulr2n; exact: lerD (c_h x) (c_h y).
  have same : (h x-h y)*(h x+h y)=q x-q y by rewrite -!square; ring.
  have sizes : `|h x-h y|*(h x+h y)=`|q x-q y|.
    by rewrite -[h x+h y in LHS](ger0_norm (addr_ge0 (h0 x) (h0 y))) -normrM same.
  apply: le_trans (ler_wpM2l (normr_ge0 (h x-h y)) lower) _.
  have q_difference : q x-q y=Num.max 0 (-x-c^+2)-Num.max 0 (-y-c^+2).
    by rewrite /q opprD addrACA addrN add0r.
  rewrite sizes q_difference.
  have bound := @max0_lipschitz R (-x-c^+2) (-y-c^+2).
  have difference : (-x-c^+2)-(-y-c^+2)=-(x-y) by ring.
  by rewrite difference normrN in bound.
have null_image : Leb (h @` A)=0%E.
  have bound := @hausdorff_lipschitz_image_bound R S S h (2*c)^-1 1 lips A.
  rewrite !scalar_hausdorff_one_lebesgue null mule0 in bound.
  apply/eqP; rewrite eq_le (measure_nonnegative (@lebesgue_scalar_is_measure R)) andbT.
  exact bound.
apply: (@measure_null_subset R S Leb (@lebesgue_scalar_is_measure R) _ (h @` A) _ null_image).
move=> r [cr Ar]; exists (-(r^+2)); first exact Ar.
have r0 := ltW (lt_trans c0 cr).
have difference0 : 0 <= r^+2-c^+2 by rewrite subr_ge0 (ler_sqr (ltW c0) r0) ltW.
by rewrite /h /q opprK (max_r difference0) addrC subrK sqrtr_sqr ger0_norm.
Qed.

End SphericalSliceLevelNull.
