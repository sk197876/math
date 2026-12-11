(** Giusti (2003), Lemma 8.1 and Proposition 10.1, pp. 262–263, 350–351.
    Bound the square moment of a tangential first difference
    quotient by the square moment of the full weak gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormMetricScaleContinuity Hom NormClassOneUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit
  MeasurableTotalBasic BorelFunctionBasic EllipticL2SquaredIntegral EllipticIntegrationByParts
  EuclideanDistributionMeasureContext VectorDaniellHypotheses EllipticSystemForms.
From Giusti2003 Require Import BoundaryDirectionalMoment TangentialWeakSquareBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialFirstMoment.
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
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation YN := (real_norm_metric_space GY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Hypotheses (hU : measure_measurable Leb U) (hSep : is_separable_normed_space GY).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).

Local Lemma giusti_8_1_directional_evaluation_measurable (P : X -> H) :
  M HT P -> M YT (fun x => P x e).
Proof.
move=> hP.
have hB := @hom_evaluation_bounded R n.+1 k e.
have hC : continuous (fun p : HT => (p e : YT)).
  have [L [hL hEq]] := hB.
  apply: (@metric_fixed_lipschitz_continuous R HT YT _ L hL)=> p q.
  rewrite !inner_metric_distanceE.
  have heq : (p-q) e = p e-q e.
    exact: (linearB (hom_as_linear (@hom_evaluation R n.+1 k e))).
  by move: (hEq (p-q)); rewrite hom_evaluationE heq.
exact: (@measurable_total_borel_postcomposition R E HT YT mu hm P (fun p => p e)
  hP (continuous_borel_function hC)).
Qed.

Theorem giusti_8_1_tangential_weak_gradient_square (u : X -> Y) (Du : X -> H)
    (u_j : nat -> X -> Y) (D_j : nat -> X -> H) (a b : R) (a_j b_j d_j : nat -> R) :
  (forall j, is_elliptic_system_test U (u_j j) /\ is_norm_class_one_field NX NY setT (u_j j) (D_j j)) ->
  M YN u -> I (SqY u) a -> M HT Du -> I (SqH Du) b ->
  (forall j, M YN (fun x => u_j j x-u x) /\ I (SqY (fun x => u_j j x-u x)) (a_j j)) ->
  (forall j, M HT (D_j j) /\ I (SqH (D_j j)) (b_j j)) ->
  (forall j, M HT (fun x => D_j j x-Du x) /\ I (SqH (fun x => D_j j x-Du x)) (d_j j)) ->
  Lim a_j -> Lim d_j ->
  exists c, M YT (difference_quotient_dir u e t) /\ I (SqY (difference_quotient_dir u e t)) c /\ 0 <= c <= b.
Proof.
move=> hSmooth hu ha hD hb hA hj hErr hAL hDL.
have hSq (P : X -> H) : M HT P ->
    is_measure_measurable_function mu (real_total_integrand (SqY (fun x => P x e))).
  move=> hP.
  have hV := @giusti_8_1_directional_evaluation_measurable P hP.
  exact: (@elliptic_total_l2_squared_integral R E mu Y (@euclidean_inner_product R k) hY
    (fun x => P x e) hm hV).1.
have [v [hv hvB]] := @giusti_8_1_unit_direction_square_moment R n.+1 k E mu hm e he Du b (hSq Du hD) hb.
have hEach j := @giusti_8_1_unit_direction_square_moment R n.+1 k E mu hm e he (D_j j) (b_j j)
  (hSq _ (hj j).1) (hj j).2.
have [v_j hvj] := choice hEach.
have [w_j [hwj hWL]] := @giusti_8_1_unit_direction_square_limit R n.+1 k E mu hm e he
  (fun j x => D_j j x-Du x) d_j (fun j => hSq _ (hErr j).1) (fun j => (hErr j).2) hDL.
have hErr' j : M YT (fun x => D_j j x e-Du x e) /\
    I (SqY (fun x => D_j j x e-Du x e)) (w_j j).
  have eF : (fun x => (D_j j x-Du x) e) = fun x => D_j j x e-Du x e.
    apply: funext=> x.
    exact: (linearB (hom_as_linear (@hom_evaluation R n.+1 k e))).
  rewrite -eF; split; first exact: giusti_8_1_directional_evaluation_measurable (hErr j).1.
  exact: (hwj j).1.
have [c [hc [hi /andP[hc0 hcv]]]] := @giusti_8_1_tangential_weak_square R n k hU hSep e t hE ht
  u (fun x => Du x e) u_j D_j a v a_j v_j w_j hu ha
  (giusti_8_1_directional_evaluation_measurable hD) hv hSmooth hA hAL
  (fun j => conj (giusti_8_1_directional_evaluation_measurable (hj j).1) (hvj j).1) hErr' hWL.
exists c; split=> //; split=> //.
by rewrite hc0 (le_trans hcv (andP hvB).2).
Qed.
End BoundaryTangentialFirstMoment.
