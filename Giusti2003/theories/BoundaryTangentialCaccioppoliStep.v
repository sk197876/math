(** Giusti (2003), section 10.2, equation (10.21). Apply (10.20)
    to the tangential derivative, which still has the homogeneous
    equation and the flat zero condition. Its squared value is
    controlled by the preceding gradient as a column of that gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderLimit VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryLocalHalfCubeCaccioppoli.
From Giusti2003 Require Import BoundaryTangentialGradientColumn.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialCaccioppoliStep.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mu := (measure_restrict Leb half).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I mu (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I mu (fun x => (NH (f x))^+2) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation e := (@coordinate_basis R m).
Local Notation W r s := (has_weak_derivative (@giusti_10_7_half_cube_interior R n r) (gt_one_coordinate_multiindex s)).
Variables (A : S_m H R^o 2) (c B : R).
Hypotheses (hc : 0 < c) (hB : 0 < B)
  (hAB : (symmetric_operator_norm GH.1 NS A <= B%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w))
  (hSep : is_separable_normed_space GH).

Theorem giusti_10_21_tangential_gradient_energy_step alpha : 0 < alpha -> alpha < 1 ->
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (u v : X -> Y) (F G : X -> H) (s : 'I_n) (theta : nat -> X -> Y)
    (a b bF : R) (a_j b_j : nat -> R),
    (forall phi, is_elliptic_system_test (Q r) phi -> I mu (fun x => elliptic_form_value A (G x) (D phi x)) 0) ->
    (forall j, W r (lift ord0 s) (fun x => u x j) (fun x => v x j)) ->
    (forall j, W r (lift ord0 s) (fun x => u x j) (fun x => F x (e (lift ord0 s)) j)) ->
    I (measure_restrict Leb (Q r)) (fun x => (NH (F x))^+2) bF ->
    (forall j, is_elliptic_system_test half (theta j)) -> MY v a -> MH G b ->
    (forall j, MY (fun x => theta j x-v x) (a_j j)) ->
    (forall j, MH (fun x => D (theta j) x-G x) (b_j j)) -> Lim a_j -> Lim b_j ->
    exists d, I (measure_restrict Leb (Q (r*alpha))) (fun x => (NH (G x))^+2) d /\
      d <= (C/r^+2)*bF.
Proof.
move=> hAlpha hAlpha1.
have [L [hL hStep]] := @giusti_10_20_scaled_half_cube_caccioppoli R n k A c B hc hB hAB hRank hSep alpha hAlpha hAlpha1.
pose C := B*L^+2/c.
have hC : 0 <= C := divr_ge0 (mulr_ge0 (ltW hB) (sqr_ge0 L)) (ltW hc).
exists C; split=> // r hr u v F G s theta a b bF a_j b_j hEq hV hF hFi hTheta hVa hGb hVE hGE hLA hLB.
have [a' [d [ha [hd hBnd]]]] := @hStep r hr v G theta a b a_j b_j hEq hTheta hVa hGb hVE hGE hLA hLB.
have hLe := @giusti_10_21_weak_gradient_column_square R m k (Q r) (@giusti_10_7_half_cube_interior R n r)
  (@giusti_10_20_half_cube_measurable R n r) (lift ord0 s) u v F a' bF hV hF ha hFi.
exists d; split=> //.
have hUp := le_trans hBnd (@ler_wpM2l R _ (mulr_ge0 (ltW hB) (sqr_ge0 (L/r))) _ _ hLe).
have eC : (C/r^+2)*bF = (B*(L/r)^+2*bF)/c by rewrite /C exprMn exprVn; ring.
by rewrite eC ler_pdivlMr // mulrC.
Qed.
End BoundaryTangentialCaccioppoliStep.
