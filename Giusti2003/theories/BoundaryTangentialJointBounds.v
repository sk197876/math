(** Giusti (2003), Theorem 10.5, p. 354. The tangential
    difference estimate supplies a uniform bound on the joint
    value and gradient norm of the localized quotients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP NormRegularity
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic EllipticL2 SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryCutoffQuotientApproximation
  BoundarySmoothTestMoments BoundaryTangentialFirstMoment BoundaryMeasurableDifferenceMoment.
From Giusti2003 Require Import BoundaryTangentialCutoffMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialJointBounds.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variables (e : X) (t : R).
Hypothesis hE : normal e = 0.
Hypotheses (hSepY : is_separable_normed_space (inner_norm_real_norm hY))
  (hSepH : is_separable_normed_space (inner_norm_real_norm hH)).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation Z f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation C f := (fun x => eta x*:Q f x).
Local Notation G f F := (@giusti_10_1_cutoff_gradient R E H eta (Q F) (Z f)).
Local Notation Vmoment f p := (M YT f /\ I (SqY f) p).
Local Notation Gmoment f p := (M HT f /\ I (SqH f) p).
Local Notation K := (8*(t^-1)^+2).

Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation D f := (@current_map_differential R n.+1 k setT f).

Local Notation hmu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).

Theorem giusti_10_5_cutoff_difference_joined_bound (u : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) (a b B : R) (a_j b_j : nat -> R) :
  measure_measurable Leb half -> NX e <= 1 -> t != 0 ->
  (forall j, is_elliptic_system_test half (theta j)) -> Vmoment u a -> Gmoment F b ->
  (forall j, Vmoment (fun x => theta j x-u x) (a_j j)) ->
  (forall j, Gmoment (fun x => D (theta j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  (exists c, I (SqH (fun x => eta x*:Q F x)) c /\ c <= B) ->
  exists p q, Vmoment (C u) p /\ Gmoment (G u F) q /\ p+q <= b+2*(B+L^+2*b).
Proof.
move=> hHalf he ht hTheta hu hF hV hF0 hLa hLb [s [hs hS]].
have hC1 j : is_norm_class_one_field NX NY setT (theta j) (D (theta j)).
  have h := (@elliptic_test_whole_extension R n.+1 k half (theta j) (hTheta j)).1.
  exact: (@current_map_differential_class_one_field R n.+1 k setT (theta j) (h 1%N)).
have [q hQ] := choice (fun j => (@giusti_10_3_smooth_test_quadratic_moments R n.+1 k half
  (theta j) (hTheta j)).2).
have [a0 [hU0 [ha0 /andP[_ hA]]]] := @giusti_8_1_tangential_weak_gradient_square R n k hHalf hSepY e t hE he ht
  u F theta (fun j => D (theta j)) a b a_j q b_j (fun j => conj (hTheta j) (hC1 j))
  (elliptic_inner_norm_measurable hmu hu.1) hu.2 hF.1 hF.2
  (fun j => conj (elliptic_inner_norm_measurable hmu (hV j).1) (hV j).2) hQ hF0 hLa hLb.
have [hFq [b0 [hb0 _]]] := @giusti_8_1_tangential_measurable_difference_moment R n H dotH hH hSepH
  e t hE F b hF.1 hF.2.
have [p0 [q0 [hpM [hp [/andP[_ hP] [hqM [hq /andP[_ hQ0]]]]]]]] :=
  @giusti_10_5_cutoff_gradient_moment_from_principal R n.+1 k half eta J L hEta hL hEtaB hJ
    (Q u) (Q F) a0 s hU0 hFq ha0 hs.
exists p0,q0; split; first by split.
split; first by split.
apply: lerD; first exact: le_trans hP hA.
apply: le_trans hQ0 _.
exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ (lerD hS (@ler_wpM2l R _ (sqr_ge0 L) _ _ hA))).
Qed.
End BoundaryTangentialJointBounds.
