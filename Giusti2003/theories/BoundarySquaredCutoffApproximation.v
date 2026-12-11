(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–353.
    Form the actual squared-cutoff test, the backward quotient,
    and their smooth quadratic approximants. Lemma 8.1 bounds
    the backward quotient by the squared-cutoff gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityBilinear CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2.
From Giusti2003 Require Import BoundaryPrincipalEnergy TangentialDifferenceTest BoundarySquaredCutoff BoundaryTangentialFirstMoment
  BoundaryMeasurableDifferenceMoment BoundaryCutoffClassOne TangentialDifferenceSmoothTest TangentialTestGradient.
From Giusti2003 Require Import BoundaryMeasurableDifferenceLimit BoundaryCutoffQuotientApproximation
  BoundarySmoothTestMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySquaredCutoffApproximation.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (M YT f /\ I (SqY f) a).
Local Notation MH f a := (M HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation Z f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation eta2 := (fun x => (eta x)^+2 : R^o).
Local Notation J2 := (fun x => (2*eta x)*:J x).
Local Notation C f := (fun x => eta2 x*:Q f x).
Local Notation G f F := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q F) (Z f)).
Local Notation G2 f F := (@giusti_10_1_cutoff_gradient R E H eta2 (Q F)
  (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J2 x))).
Local Notation test f := (giusti_10_3_tangential_test e eta f t).

Local Lemma giusti_10_3_squared_cutoff_gradientE (f : X -> Y) (F : X -> H) : G2 f F = G f F.
Proof.
apply: funext=> x.
have eZ : hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J2 x) = (2*eta x)*:Z f x.
  apply: hom_ext=> y.
  rewrite hom_scaleE !hom_compE hom_scaleE.
  change (((2*eta x)*J x y)*:Q f x = (2*eta x)*:(J x y*:Q f x)).
  symmetry; exact: scalerA.
by rewrite /giusti_10_1_cutoff_gradient /giusti_10_1_squared_cutoff_gradient eZ.
Qed.

Theorem giusti_10_3_squared_cutoff_test_approximation (u : X -> Y) (Du : X -> H)
    (u_j : nat -> X -> Y) a b (a_j b_j : nat -> R) :
  (forall j, is_elliptic_system_test half (u_j j)) ->
  MY u a -> MH Du b ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-Du x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  exists c d q, MH (G u Du) d /\ MY (test u) c /\ c <= d /\ MH (B (G u Du)) q /\
  exists p_j q_j : nat -> R,
    (forall j, MY (fun x => test (u_j j) x-test u x) (p_j j)) /\
    (forall j, MH (fun x => D (test (u_j j)) x-B (G u Du) x) (q_j j)) /\
    Lim p_j /\ Lim q_j.
Proof.
move=> huj hu hDu hErr hDErr hA hB.
have hEta2 := @giusti_10_1_cutoff_square_class_one R n.+1 eta J hEta.
have [hEta2B hJ2] := @giusti_10_1_cutoff_square_bounds R n.+1 eta J L hL hEtaB hJ.
have hL2 := mulr_ge0 (ler0n R 2) hL.
have [v [d [hv [_ [hD0 _]]]]] :=
  @giusti_10_1_cutoff_quotient_moment R n k e t hE hSepY hSepH eta2 J2 (2*L) hEta2 hL2 hEta2B hJ2
    u Du a b hu hDu.
rewrite giusti_10_3_squared_cutoff_gradientE in hD0.
have [p [q [hp [hq [hLp hLq]]]]] :=
  @giusti_10_1_cutoff_quotient_approximation R n k e t hE hSepY hSepH eta2 J2 (2*L) hEta2 hL2 hEta2B hJ2
    u Du u_j (fun j => D (u_j j)) a_j b_j hErr hDErr hA hB.
have eG := giusti_10_3_squared_cutoff_gradientE.
have hq' j : MH (fun x => G (u_j j) (D (u_j j)) x-G u Du x) (q j).
  move: (hq j).
  by rewrite !eG.
have hSmooth j : is_norm_class_one_field NX NY setT (u_j j) (D (u_j j)).
  have h := (@elliptic_test_whole_extension R n.+1 k half (u_j j) (huj j)).1.
  exact: (@current_map_differential_class_one_field R n.+1 k setT (u_j j) (h 1%N)).
have hC j : is_elliptic_system_test half (C (u_j j)).
  apply: (@giusti_10_3_tangential_smooth_cutoff R n k e hE (u_j j) eta2 t (huj j))=> l.
  have eSq : eta2 = fun x => eta x*:eta x by apply: funext=> x; rewrite expr2.
  rewrite eSq.
  exact: (@norm_class_scalar_product R X R^o NX NS GX GS half eta eta l (hInf l) (hInf l)).
have hCG j : is_norm_class_one_field NX NY setT (C (u_j j)) (G (u_j j) (D (u_j j))).
  exact: (@giusti_10_1_squared_cutoff_quotient_class_one R n.+1 k eta J hEta
    (u_j j) (D (u_j j)) (hSmooth j) e t).
have heq j : D (C (u_j j)) = G (u_j j) (D (u_j j)).
  apply: funext=> x; exact: (@current_map_differential_unique R n.+1 k setT _ x _
    (@norm_class_one_differential R X Y NX NY setT _ _ (hCG j) x Logic.I)).
have hG j : exists q0, MH (G (u_j j) (D (u_j j))) q0.
  have [_ h] := @giusti_10_3_smooth_test_quadratic_moments R n.+1 k half (C (u_j j)) (hC j).
  by rewrite -heq.
have [g_j hg] := choice hG.
have [c [hcM [hcI /andP[_ hcB]]]] :=
  @giusti_8_1_tangential_weak_gradient_square R n k hHalf hSepY e (-t) hE he
    ltac:(by rewrite oppr_eq0) (C u) (G u Du) (fun j => C (u_j j))
    (fun j => G (u_j j) (D (u_j j))) v d p g_j q
    (fun j => conj (hC j) (hCG j)) (elliptic_inner_norm_measurable hm hv.1) hv.2 hD0.1 hD0.2
    (fun j => conj (elliptic_inner_norm_measurable hm (hp j).1) (hp j).2) hg hq' hLp hLq.
have [hbM [d' [hbI _]]] := @giusti_8_1_tangential_measurable_difference_moment
  R n H dotH hH hSepH e (-t) hE (G u Du) d hD0.1 hD0.2.
exists c,d,d'; split; first exact: hD0.
split; first by split.
split; first exact: hcB.
split; first by split.
have [p' [hp' hLp']] := @giusti_10_3_measurable_difference_limit R n Y dotY hY hSepY
  e (-t) hE (C u) (fun j => C (u_j j)) p hp hLp.
have [q' [hq'' hLq']] := @giusti_10_3_measurable_difference_limit R n H dotH hH hSepH
  e (-t) hE (G u Du) (fun j => G (u_j j) (D (u_j j))) q hq' hLq.
exists p',q'; split; first exact: hp'.
split; last by split.
move=> j.
have e' : D (test (u_j j)) = B (G (u_j j) (D (u_j j))).
  apply: funext=> x.
  exact: (@giusti_10_3_tangential_test_gradient R n k (u_j j) (D (u_j j)) eta J (hSmooth j) hEta e t x).
by rewrite e'.
Qed.
End BoundarySquaredCutoffApproximation.
