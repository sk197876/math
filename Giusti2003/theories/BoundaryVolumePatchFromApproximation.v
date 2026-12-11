(** Giusti (2003), Proposition 10.1 and Theorem 10.3, equations
    (10.8) and (10.11). Combine the volume test and frozen
    coercivity for an approximated zero-trace solution on the
    half-space, using the specified patch and cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential EuclideanRankOneInner
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2 EllipticL2SquaredIntegral
  SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup.
From Giusti2003 Require Import TangentialDifferenceTest BoundaryPrincipalEnergy BoundaryVolumePatchEstimate BoundaryMeasurableDifferenceMoment
  BoundaryTangentialFirstMoment BoundaryCoefficientMeasurability TangentialDifferenceSmoothTest BoundaryCutoffClassOne.
From Giusti2003 Require Import BoundaryActualVolumeTest BoundaryFrozenConstantLimit BoundaryFrozenPerturbation
  BoundarySmoothTestMoments BoundaryLocalisedFieldMeasurability BoundaryCutoffQuotientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumePatchFromApproximation.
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
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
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
Variables (P K : set E).
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPH : P `<=` half) (hK : closed K)
  (hOff : forall x, ~ K x -> eta x = 0)
  (hInside : forall x, half x -> (K x \/ K (x+(-t)*:e)) -> P x).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation Z f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation G f F := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q F) (Z f)).
Local Notation C f := (fun x => eta x*:Q f x).
Local Notation W f F := (@giusti_10_1_cutoff_gradient R E H eta (Q F) (Z f)).

Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H).
Variables (M l : R).
Variable domain : set X.
Variable frozen : S_m H R^o 2.
Variable c : R.
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation shifted := (fun x => A (x+t*:e)).
Local Notation cut := (fun x => eta x*:Q Du x).
Local Notation alpha := (c/2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)))
  (hM : 0 < M) (hA : forall x, (op (A x) <= M%:E)%E).
Hypotheses (hc : 0 < c) (hFrozen : (op frozen <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value frozen (rank_one v w) (rank_one v w))
  (hLip : forall x y, domain x -> domain y -> (op (A y-A x)%R <= (l*NX (y-x))%:E)%E)
  (hVSupp : forall x, G u Du x <> 0 -> domain x /\ domain (x+t*:e))
  (hZSupp : forall x, Z u x <> 0 -> domain (x+t*:e))
  (hOsc : forall x, W u Du x <> 0 -> (op (frozen-shifted x)%R <= alpha%:E)%E).
Local Notation load f := (fun x => dotY (g x) (f x)).
Local Notation pair F := (fun x => elliptic_form_value (A x) (Du x) (F x)).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  exists s, I (load theta) s /\ I (pair (D theta)) s.

Theorem giusti_10_3_volume_patch_from_approximation (u_j : nat -> X -> Y)
    a b g0 (a_j b_j : nat -> R) :
  0 <= l ->
  (forall j, is_elliptic_system_test half (u_j j)) ->
  MY u a -> MH Du b -> MY g g0 ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-Du x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  let C1 := 2*((2*M+1)/alpha+1) in
  let C2 := 2*((alpha+1)/alpha^+2) in
  Mf HT cut /\ exists h, I (SqH cut) h /\
    h <= (C1*L^+2+3*C2*(l^+2))*b+3*C2*g0.
Proof.
move=> hl huj hu hDu hg hUE hDE hLA hLB C1 C2.
have hAlpha : 0 < alpha by rewrite divr_gt0 ?ltr0n.
have hSmooth j : is_norm_class_one_field NX NY setT (u_j j) (D (u_j j)).
  have h := (@elliptic_test_whole_extension R n.+1 k half (u_j j) (huj j)).1.
  exact: (@current_map_differential_class_one_field R n.+1 k setT (u_j j) (h 1%N)).
have hG j : exists q, MH (D (u_j j)) q.
  exact: (@giusti_10_3_smooth_test_quadratic_moments R n.+1 k half (u_j j) (huj j)).2.
have [r_j hr] := choice hG.
have [u0 [huM [hu0 /andP[_ huB]]]] :=
  @giusti_8_1_tangential_weak_gradient_square R n k hHalf hSepY e t hE he ht
    u Du u_j (fun j => D (u_j j)) a b a_j r_j b_j
    (fun j => conj (huj j) (hSmooth j)) (elliptic_inner_norm_measurable hm hu.1) hu.2 hDu.1 hDu.2
    (fun j => conj (elliptic_inner_norm_measurable hm (hUE j).1) (hUE j).2) hr hDE hLA hLB.
have [hQ [q0 [hq0 _]]] := @giusti_8_1_tangential_measurable_difference_moment
  R n H dotH hH hSepH e t hE Du b hDu.1 hDu.2.
have [_ [hCut hZ]] := @giusti_10_3_localised_field_components R n.+1 k half eta J hEta (Q u) (Q Du) huM hQ.
have hCutI := (@elliptic_total_l2_squared_integral R E mu H dotH hH cut hm hCut).1.
have [v0 [w0 [_ [_ [hw0 _]]]]] :=
  @giusti_10_1_cutoff_quotient_moment R n k e t hE hSepY hSepH eta J L hEta hL hEtaB hJ u Du a b hu hDu.
have [p_j [q_j [_ [hq [_ hQL]]]]] :=
  @giusti_10_1_cutoff_quotient_approximation R n k e t hE hSepY hSepH eta J L hEta hL hEtaB hJ
    u Du u_j (fun j => D (u_j j)) a_j b_j hUE hDE hLA hLB.
have hOnce j : is_elliptic_system_test half (C (u_j j)).
  exact: (@giusti_10_3_tangential_smooth_cutoff R n k e hE (u_j j) eta t (huj j) hInf).
have eD j : D (C (u_j j)) = W (u_j j) (D (u_j j)).
  apply: funext=> x.
  have h := @giusti_10_1_single_cutoff_quotient_class_one R n.+1 k eta J hEta
    (u_j j) (D (u_j j)) (hSmooth j) e t.
  exact: (@current_map_differential_unique R n.+1 k setT _ x _
    (@norm_class_one_differential R X Y NX NY setT _ _ h x Logic.I)).
have hOnceM j : is_elliptic_system_test half (C (u_j j)) /\ Mf HT (D (C (u_j j))).
  split; first exact: hOnce j.
  have [_ [p [hp _]]] := @giusti_10_3_smooth_test_quadratic_moments R n.+1 k half (C (u_j j)) (hOnce j).
  exact: hp.
have [p [hp hP0]] := @giusti_10_1_frozen_constant_limit R n.+1 k half hHalf frozen c M hc hM hFrozen hRank
  hSepH (W u Du) (fun j => C (u_j j)) w0 q_j hw0.1 hw0.2 hOnceM
  (fun j => ltac:(rewrite eD; exact: hq j)) hQL.
have hShift z1 z2 : is_borel_function (fun x : E => (elliptic_form_value (shifted x) z1 z2 : RT)).
  have eShift : (fun x : E => (elliptic_form_value (shifted x) z1 z2 : RT)) =
      (fun x : E => (elliptic_form_value (A (@euclidean_translation R n.+1 (t*:e) x)) z1 z2 : RT)).
    by apply: funext=> x; rewrite /euclidean_translation addrC.
  by rewrite eShift; exact: (@giusti_10_3_chart_shifted_coefficient_borel R n.+1 k A hAB e t z1 z2).
have [energy [hEnergy hCoercive]] := @giusti_10_1_weak_frozen_perturbation R n.+1 k half shifted frozen
  (W u Du) w0 c M alpha p (ltW hM) (ltW hAlpha) hShift (fun x _ => hA (x+t*:e)) hOsc
  hw0.1 hw0.2 hp hP0.
have eAlpha : c-alpha = alpha.
  apply/eqP; rewrite -subr_eq0.
  have eHalf : c-alpha-alpha = c-2*alpha by ring.
  by rewrite eHalf [2*(c*2^-1)]mulrCA mulfV ?pnatr_eq0 // mulr1 subrr.
rewrite eAlpha in hCoercive.
have [hV [hPsi hTest]] := @giusti_10_3_actual_volume_tangential_test R n k e t hE he ht
  hHalf hSepY hSepH eta J L hEta hInf hL hEtaB hJ P K hP hPH hK hOff hInside
  A u g Du M hAB hM hA hWeak u_j a b g0 a_j b_j huj hu hDu hg hUE hDE hLA hLB.
have hPsi' s : I (SqH (G u Du)) s ->
    exists v, Mf YT (giusti_10_3_tangential_test e eta u t) /\
      I (SqY (giusti_10_3_tangential_test e eta u t)) v /\ v <= s.
  move=> hs.
  have [v [[hv hi] hB]] := hPsi s hs.
  by exists v.
split; first exact: hCut.
exact (@giusti_10_3_volume_patch_estimate R n k e t hE he ht A u g Du eta J domain l hLip
  alpha M L w0 u0 b g0 q0 energy hAlpha (ltW hM) hl hL
  (fun x _ => hA x) hAB hEtaB hJ hVSupp hZSupp hDu.1 hQ hw0.1 hZ hV hg.1 hDu.2 hq0
  hw0.2 hu0 huB hg.2 hCutI hPsi' hTest hEnergy hCoercive).
Qed.
End BoundaryVolumePatchFromApproximation.
