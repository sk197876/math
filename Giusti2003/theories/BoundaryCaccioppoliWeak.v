(** Giusti (2003), section 10.2, equations (10.19)–(10.20).
    Use the squared cutoff in the weak homogeneous equation and
    coercivity on the gradient of the singly cut-off solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityBilinear NormHigherCurveDerivativeUP Hom CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms RealMetricBackground BorelFunctionUP BorelFunctionBasic
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction PartialFunctionBasic MeasurableFunctionUP
  MeasurableTotalBasic SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderLimit LatticeL1ApproximationLaws
  VectorDaniellPairingMeasurability VectorDaniellHypotheses RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryCutoffFieldMoment BoundarySquaredCutoff
  BoundarySmoothTestMoments BoundaryFrozenConstantLimit BoundaryVolumeWeakTestPassage BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryCaccioppoliSmoothTests BoundarySingleCutoffApproximation.
From Giusti2003 Require Import BoundaryCaccioppoliCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCaccioppoliWeak.
Variables (R : realType) (m k : nat).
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (M YT f /\ I (SqY f) a).
Local Notation MH f a := (M HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation rank_one := (@euclidean_rank_one_hom R m k).

Variables (A : S_m H R^o 2) (c B L : R).
Hypotheses (hc : 0 < c) (hB : 0 < B) (hAB : (op A <= B%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hSep : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS setT eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (P K V : set E).
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hK : compact K) (hKP : K `&` U `<=` P)
  (hOff : forall x, ~ K x -> eta x=0)
  (hVU : V `<=` U) (hVM : measure_measurable Leb V)
  (hEtaV : forall x, V x -> eta x = 1 /\ J x=0).
Local Notation e f g := (fun x => elliptic_form_value A (f x) (g x)).
Local Notation C z f := (fun x => z x*:f x).
Local Notation W j z f F := (fun x => hom_comp (scalar_coefficient_linear_map (f x)) (j x)+z x*:F x).
Local Notation e2 := (fun x => (eta x)^+2 : R^o).
Local Notation J2 := (fun x => (2*eta x)*:J x).
Local Notation P0 u x := (hom_comp (scalar_coefficient_linear_map (u x)) (J x)).

Theorem giusti_10_20_homogeneous_weak_caccioppoli_majorized (u : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R) (w : E -> R) (d0 : R) :
  I w d0 -> measure_almost_everywhere mu [set x | elliptic_form_value A (P0 u x) (P0 u x) <= w x] ->
  (forall phi, is_elliptic_system_test P phi -> I (e F (D phi)) 0) ->
  (forall j, is_elliptic_system_test U (theta j)) ->
  MY u a -> MH F b ->
  (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  exists d, is_measure_integral (measure_restrict Leb V) (real_total_integrand (SqH F)) d%:E /\
    c*d <= d0.
Proof.
move=> hW0 hMajor hWeak hTheta hu hF hVE hGE hLA hLB.
have hOnce j : is_elliptic_system_test U (C eta (theta j)).
  apply: (@giusti_10_20_cutoff_smooth_test R m k U U eta (theta j) K hU hK _ hOff hInf (hTheta j)).
  by move=> x [_ hx].
have hInf2 : norm_class_all_orders GX GS setT e2.
  move=> q.
  have h := @norm_class_scalar_product R X R^o NX NS GX GS setT eta eta q (hInf q) (hInf q).
  have eq2 : (fun x => eta x*:eta x) = e2 by apply: funext=> x; rewrite expr2.
  by rewrite eq2 in h.
have hTwice j : is_elliptic_system_test P (C e2 (theta j)).
  apply: (@giusti_10_20_cutoff_smooth_test R m k U P e2 (theta j) K hP hK hKP _ hInf2 (hTheta j)).
  by move=> x hx; rewrite hOff // expr0n.
have eDeriv j : D (C eta (theta j)) = W J eta (theta j) (D (theta j)) /\
    D (C e2 (theta j)) = W J2 e2 (theta j) (D (theta j)).
  split; apply: funext=> x;
    have [h1 h2] := @giusti_10_20_cutoff_test_gradients R m k U eta J (theta j) hEta (hTheta j) x.
  - exact: h1.
  rewrite h2.
  congr (_+_); apply: hom_ext=> y.
  rewrite !hom_scaleE !hom_compE !hom_scaleE.
  change ((2*eta x)*:(J x y*:theta j x) = (((2*eta x)*J x y)*:theta j x)).
  by rewrite scalerA.
have hW (z : X -> R^o) (Jz : X -> Hom X R^o) Lz :
    is_norm_class_one_field NX NS setT z Jz -> 0 <= Lz ->
    (forall x, `|z x| <= 1) -> (forall x y, `|Jz x y| <= Lz*NX y) ->
    exists p q, MY (C z u) p /\ MH (W Jz z u F) q.
  move=> hz hLz hZ hJz.
  have [hpM [hqM [p [q [hp [_ [hq _]]]]]]] :=
    @giusti_10_1_cutoff_field_square_moment R m k U z Jz hz u F Lz hLz hZ hJz a b hu.1 hu.2 hF.1 hF.2.
  have ew : @giusti_10_1_cutoff_gradient R E H z F (fun x => hom_comp (scalar_coefficient_linear_map (u x)) (Jz x)) = W Jz z u F.
    by apply: funext=> x; rewrite /giusti_10_1_cutoff_gradient addrC.
  rewrite ew in hqM.
  exists p,q; split; first by split.
  split=> //.
  have eq : SqH (@giusti_10_1_cutoff_gradient R E H z F (fun x => hom_comp (scalar_coefficient_linear_map (u x)) (Jz x))) = SqH (W Jz z u F).
    by apply: funext=> x; rewrite (congr1 (fun Z : X -> H => Z x) ew).
  by rewrite eq in hq.
have [p [q [hp hq]]] := hW eta J L hEta hL hEtaB hJ.
have [p_j [q_j [_ [hQj [_ hLq]]]]] := @giusti_10_20_cutoff_approximation R m k U eta J L
  hEta hL hEtaB hJ u F theta (fun j => D (theta j)) a_j b_j hVE hGE hLA hLB.
have hOnceM j : is_elliptic_system_test U (C eta (theta j)) /\ M HT (D (C eta (theta j))).
  split; first exact: hOnce j.
  have [_ [r [hr _]]] := @giusti_10_3_smooth_test_quadratic_moments R m k U _ (hOnce j).
  exact: hr.
have [f [hf hCoercive]] := @giusti_10_1_frozen_constant_limit R m k U hUM A c B hc hB hAB hRank hSep
  (W J eta u F) (fun j => C eta (theta j)) q q_j hq.1 hq.2 hOnceM
  (fun j => ltac:(rewrite (eDeriv j).1; exact: hQj j)) hLq.
have hEta2 := @giusti_10_1_cutoff_square_class_one R m eta J hEta.
have [hEtaB2 hJ2] := @giusti_10_1_cutoff_square_bounds R m eta J L hL hEtaB hJ.
have hL2 : 0 <= 2*L := mulr_ge0 (ler0n R 2) hL.
have [r [s [hr hs]]] := hW e2 J2 (2*L) hEta2 hL2 hEtaB2 hJ2.
have [r_j [s_j [hRj [hSj [hLr hLs]]]]] := @giusti_10_20_cutoff_approximation R m k U e2 J2 (2*L)
  hEta2 hL2 hEtaB2 hJ2 u F theta (fun j => D (theta j)) a_j b_j hVE hGE hLA hLB.
have hA0 p0 q0 : is_borel_function (fun _ : E => (elliptic_form_value A p0 q0 : RT)).
  apply: continuous_borel_function.
  exact: cst_continuous.
have hZero := @real_total_zero_integral R E mu hm.
have hNull f0 : I (fun x => @euclidean_inner_product R k 0 (f0 x)) 0.
  have e0 : (fun x => @euclidean_inner_product R k 0 (f0 x)) = fun _ : X => (0:R).
    by apply: funext=> x; rewrite (bil0l (inner_bilinear hY)).
  by rewrite e0.
have hG0 : MY (fun _ => 0) 0.
  split; first exact: (@measurable_total_constant R E YT mu hm 0).
  have e0 : SqY (fun _ => 0) = fun _ : X => (0:R) by apply: funext=> x; rewrite inner_norm0 expr0n.
  by rewrite e0.
have hTests j : exists t, I (fun x => @euclidean_inner_product R k 0 (C e2 (theta j) x)) t /\
    I (e F (D (C e2 (theta j)))) t.
  exists 0; split; first exact: (@hNull (C e2 (theta j))).
  exact: (@hWeak (C e2 (theta j)) (hTwice j)).
have hSJ j : MH (fun x => D (C e2 (theta j)) x-W J2 e2 u F x) (s_j j).
  have eF := (eDeriv j).2.
  have eDiff : (fun x => D (C e2 (theta j)) x-W J2 e2 u F x) =
      (fun x => W J2 e2 (theta j) (D (theta j)) x-W J2 e2 u F x).
    by apply: funext=> x; rewrite (congr1 (fun Z : X -> H => Z x) eF).
  have eSq : SqH (fun x => D (C e2 (theta j)) x-W J2 e2 u F x) =
      SqH (fun x => W J2 e2 (theta j) (D (theta j)) x-W J2 e2 u F x).
    by apply: funext=> x; rewrite (congr1 (fun Z : X -> H => Z x) eDiff).
  split; [by rewrite eDiff; exact: (hSj j).1|by rewrite eSq; exact: (hSj j).2].
have [t [ht hT]] := @giusti_10_3_volume_test_passage R m k U (fun _ => A) F (fun _ => 0) hA0 B hB (fun _ => hAB)
  (C e2 u) (W J2 e2 u F) (fun j => C e2 (theta j)) (fun j => D (C e2 (theta j)))
  b 0 r s r_j s_j hF.1 hF.2 hG0.1 hG0.2 hr.1 hr.2 hs.1 hs.2 hRj
  hSJ hLr hLs hTests.
have et : t=0 := EFin_inj (measure_integral_unique ht (hNull (C e2 u))).
rewrite et in hT.
have eW : W J2 e2 u F = fun x => (2*eta x)*:hom_comp (scalar_coefficient_linear_map (u x)) (J x)+(eta x)^+2*:F x.
  apply: funext=> x; congr (_+_); apply: hom_ext=> y.
  rewrite !hom_scaleE !hom_compE !hom_scaleE.
  change ((((2*eta x)*J x y)*:u x) = (2*eta x)*:(J x y*:u x)).
  by rewrite scalerA.
have eTest : e F (W J2 e2 u F) =
    e F (fun x => (2*eta x)*:hom_comp (scalar_coefficient_linear_map (u x)) (J x)+(eta x)^+2*:F x).
  apply: funext=> x.
  exact: (congr1 (fun v => elliptic_form_value A (F x) v) (congr1 (fun Z : X -> H => Z x) eW)).
rewrite eTest in hT.
have hBound := @giusti_10_20_homogeneous_cutoff_energy_majorized R E m k mu hm A u F eta J
  w c q f d0 hW0 hf hT hMajor hCoercive.
have [_ [d [hd hdQ]]] := @giusti_10_3_square_moment_restrict R E H (@euclidean_hom_inner_product R m k) hH
  Leb hLeb U V hVU hVM (W J eta u F) q hq.1 hq.2.
exists d; split; last exact: le_trans (@ler_wpM2l R c (ltW hc) _ _ hdQ) hBound.
apply: (@measure_integral_almost_equal R E (measure_restrict Leb V) (measure_restrict_is_measure hLeb V) _ _ _ hd).
apply: (@measure_almost_everywhere_mono R E (measure_restrict Leb V) (measure_restrict_is_measure hLeb V) _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb V))=> x hx.
exists ((NH (F x))^+2)%:E; rewrite !real_total_integrand_graph.
have [eEta eJ] := @hEtaV x hx.
have eComp : hom_comp (scalar_coefficient_linear_map (u x)) (J x) = 0.
  rewrite eJ; apply: hom_ext=> y.
  rewrite hom_compE !hom_zeroE.
  change ((0:R)*:u x=0).
  exact: scale0r.
by rewrite eEta eComp add0r scale1r.
Qed.

Theorem giusti_10_20_homogeneous_weak_caccioppoli (u : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R) :
  (forall phi, is_elliptic_system_test P phi -> I (e F (D phi)) 0) ->
  (forall j, is_elliptic_system_test U (theta j)) ->
  MY u a -> MH F b ->
  (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  exists d, is_measure_integral (measure_restrict Leb V) (real_total_integrand (SqH F)) d%:E /\
    c*d <= B*L^+2*a.
Proof.
move=> hWeak hTheta hu hF hVE hGE hLA hLB.
pose w x := B*L^+2*(NY (u x))^+2.
have hW : I w (B*L^+2*a) := @real_total_integral_scale R E mu hm _ a (B*L^+2) hu.2.
apply: (@giusti_10_20_homogeneous_weak_caccioppoli_majorized u F theta a b a_j b_j w _ hW _
  hWeak hTheta hu hF hVE hGE hLA hLB).
apply: (@measure_almost_everywhere_mono R E mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
exact: (@giusti_10_20_cutoff_energy_pointwise R E m k A u J B L x (ltW hB) hL hAB (hJ x)).
Qed.
End BoundaryCaccioppoliWeak.
