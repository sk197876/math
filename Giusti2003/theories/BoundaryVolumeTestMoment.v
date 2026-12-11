(** Giusti (2003), Proposition 10.1, p. 351, and Theorem 10.3, p. 352.
    Apply Lemma 8.1 to the squared-cutoff forward quotient to bound
    the backward difference that occurs in the volume-load test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric NormClassOneUP NormRegularity NormRegularityBilinear
  DifferenceQuotientBasics NormHigherCurveDerivativeUP VectorDaniellHypotheses
  EllipticSystemForms EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit.
From Giusti2003 Require Import TangentialWeakSquareBound BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundaryDirectionalMoment BoundaryCutoffClassOne TangentialDifferenceSmoothTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeTestMoment.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation MN f := (is_measure_measurable_function mu (partial_function_total (f : E -> YN))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Hypotheses (hU : measure_measurable Leb U) (hSep : is_separable_normed_space GY).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).
Variable zeta : X -> R^o.
Variable J : X -> Hom X R^o.
Hypotheses (hZ : is_norm_class_one_field NX NS setT zeta J)
  (hSmoothZ : norm_class_all_orders GX GS U zeta).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation C f := (fun x : X => (zeta x)^+2*:Q f x).
Local Notation Z f := (fun x : X => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation G f D := (@giusti_10_1_squared_cutoff_gradient R E H zeta (Q D) (Z f)).
Local Notation T f := (difference_quotient_dir (C f) e (-t)).

Theorem giusti_10_3_volume_test_square_moment (u : X -> Y) (Du : X -> H)
    (u_j : nat -> X -> Y) (D_j : nat -> X -> H) (a b : R) (a_j b_j d_j : nat -> R) :
  (forall j, is_elliptic_system_test U (u_j j) /\ is_norm_class_one_field NX NY setT (u_j j) (D_j j)) ->
  MN (C u) -> I (SqY (C u)) a -> I (SqH (G u Du)) b ->
  (forall j, MN (fun x => C (u_j j) x-C u x) /\ I (SqY (fun x => C (u_j j) x-C u x)) (a_j j)) ->
  (forall j, I (SqH (G (u_j j) (D_j j))) (b_j j)) ->
  (forall j, I (SqH (fun x => G (u_j j) (D_j j) x-G u Du x)) (d_j j)) ->
  M (fun x => G u Du x e) ->
  (forall j, M (fun x => G (u_j j) (D_j j) x e) /\
    M (fun x => (G (u_j j) (D_j j) x-G u Du x) e)) ->
  is_measure_measurable_function mu (real_total_integrand (SqY (fun x => G u Du x e))) ->
  (forall j, is_measure_measurable_function mu (real_total_integrand (SqY (fun x => G (u_j j) (D_j j) x e))) /\
    is_measure_measurable_function mu (real_total_integrand (SqY (fun x => (G (u_j j) (D_j j) x-G u Du x) e)))) ->
  Lim a_j -> Lim d_j ->
  exists c, M (T u) /\ I (SqY (T u)) c /\ 0 <= c <= b.
Proof.
move=> hSmooth hu ha hb hUerr hDmom hDerr hG hDG hGM hDM hAL hDL.
have [d [hd /andP[_ hdB]]] := @giusti_8_1_unit_direction_square_moment R n.+1 k E mu hm e he (G u Du) b hGM hb.
have hApproxMom j := @giusti_8_1_unit_direction_square_moment R n.+1 k E mu hm e he
  (G (u_j j) (D_j j)) (b_j j) (hDM j).1 (hDmom j).
have [b' hb'] := choice hApproxMom.
have [d' [hd' hLimD]] := @giusti_8_1_unit_direction_square_limit R n.+1 k E mu hm e he
  (fun j x => G (u_j j) (D_j j) x-G u Du x) d_j (fun j => (hDM j).2) hDerr hDL.
have hSmoothC j : is_elliptic_system_test U (C (u_j j)) /\
    is_norm_class_one_field NX NY setT (C (u_j j)) (G (u_j j) (D_j j)).
  split.
  - apply: (@giusti_10_3_tangential_smooth_cutoff R n k e hE (u_j j) _ t (hSmooth j).1)=> z.
    have ee : (fun x => (zeta x)^+2 : R^o) = fun x => zeta x*:zeta x.
      by apply: funext=> x; rewrite expr2.
    rewrite ee.
    exact: (@norm_class_scalar_product R X R^o NX NS GX GS U zeta zeta z (hSmoothZ z) (hSmoothZ z)).
  exact: (@giusti_10_1_squared_cutoff_quotient_class_one R n.+1 k zeta J hZ (u_j j) (D_j j) (hSmooth j).2 e t).
have subE (P1 P2 : H) (x : X) : (P1-P2) x = P1 x-P2 x.
  have heq : (P1-P2) x+P2 x = P1 x by rewrite -hom_addE subrK.
  by rewrite -heq addrK.
have hGradErr j : M (fun x => G (u_j j) (D_j j) x e-G u Du x e) /\
    I (SqY (fun x => G (u_j j) (D_j j) x e-G u Du x e)) (d' j).
  have ee : (fun x => G (u_j j) (D_j j) x e-G u Du x e) =
      fun x => (G (u_j j) (D_j j) x-G u Du x) e.
    by apply: funext=> x; rewrite subE.
  by rewrite ee; split; [exact: (hDG j).2 | exact: (hd' j).1].
have htN : -t != 0 by rewrite oppr_eq0.
have [c [hc [hI /andP[h0 hB]]]] := @giusti_8_1_tangential_weak_square R n k hU hSep e (-t) hE htN
  (C u) (fun x => G u Du x e) (fun j => C (u_j j)) (fun j => G (u_j j) (D_j j)) a d
  a_j b' d' hu ha hG hd hSmoothC hUerr hAL
  (fun j => conj (hDG j).1 (hb' j).1) hGradErr hLimD.
exists c; split=> //; split=> //.
by rewrite h0 (le_trans hB hdB).
Qed.
End BoundaryVolumeTestMoment.
