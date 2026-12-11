(** Giusti (2003), Theorem 10.5, p. 354. Each fixed tangential
    difference quotient, localized by the cutoff, lies in the
    closure of compact tests in the joint value and gradient norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP NormRegularity
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryCutoffQuotientApproximation
  BoundaryCutoffClassOne TangentialDifferenceSmoothTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialApproximation.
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

Theorem giusti_10_5_cutoff_difference_approximation (u : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) (a b : nat -> R) :
  norm_class_all_orders GX GS half eta ->
  (forall j, is_elliptic_system_test half (theta j)) ->
  (forall j, Vmoment (fun x => theta j x-u x) (a j)) ->
  (forall j, Gmoment (fun x => D (theta j) x-F x) (b j)) ->
  Lim a -> Lim b ->
  exists p q : nat -> R,
    (forall j, is_elliptic_system_test half (C (theta j))) /\
    (forall j, Vmoment (fun x => C (theta j) x-C u x) (p j)) /\
    (forall j, Gmoment (fun x => D (C (theta j)) x-G u F x) (q j)) /\ Lim p /\ Lim q.
Proof.
move=> hInf hTheta hV hF hA hB.
have [p [q [hp [hq [hP hQ]]]]] := @giusti_10_1_cutoff_quotient_approximation R n k e t hE hSepY hSepH
  eta J L hEta hL hEtaB hJ u F theta (fun j => D (theta j)) a b hV hF hA hB.
exists p,q; split.
- move=> j; exact: (@giusti_10_3_tangential_smooth_cutoff R n k e hE (theta j) eta t (hTheta j) hInf).
split=> //; split; last by split.
move=> j.
have hC := (@elliptic_test_whole_extension R n.+1 k half (theta j) (hTheta j)).1.
have hC1 := @current_map_differential_class_one_field R n.+1 k setT (theta j) (hC 1%N).
have eD : D (C (theta j)) = G (theta j) (D (theta j)).
  apply: funext=> x.
  have h := @giusti_10_1_single_cutoff_quotient_class_one R n.+1 k eta J hEta (theta j) (D (theta j)) hC1 e t.
  exact: (@current_map_differential_unique R n.+1 k setT _ x _
    (@norm_class_one_differential R X Y NX NY setT _ _ h x Logic.I)).
by rewrite eD.
Qed.
End BoundaryTangentialApproximation.
