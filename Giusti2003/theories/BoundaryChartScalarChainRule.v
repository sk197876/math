(** Giusti (2003), section 8.5 and Theorem 10.3. Apply the
    classical chart chain rule to interior mollifications. The
    unit Jacobian and the bounded chart differential pass that
    identity to the weak first derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateTopology EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional SphereIntegralParametric
  InnerNorm InnerNormInequalities InnerMetric InnerProductUP Bilinear
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormClassOneComposition NormClassOneDirectionalField NormClassOneActualField NormClassOneRestriction
  NormRegularity NormRegularityOperations CurrentMapDifferential
  EllipticTestGradient EllipticLocalMeasurability EllipticIntegrationByParts GradientKernelConvolution
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableAlmostModification FiniteBorelProductRestriction
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpClosure ExtendedRealOrderLimit RealErrorOrderLimit
  SummableRealFunctionUP SummableRealArithmetic RealScalarOrderLimits VectorDaniellPairingMeasurability.
From GT2001 Require Import WeakDerivative LocalMollification SobolevTraceGradientApproximation
  SobolevClassicalGradient SobolevClassicalDerivative SobolevLocalIntegrability MollificationLpRestriction.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartCoefficient BallBoundaryChartImage BoundaryChartPullbackLp
  BoundaryLocalMeanConvergence BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Giusti2003 Require Import BoundaryScalarPairingMoment BoundaryMollifierSequence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartScalarChainRule.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation DX := (Hom X X).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hD := (@euclidean_hom_inner_productP R m m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hD).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Variables (U : set XT) (P : set XT).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E))
  (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPS : P `<=` small) (hStrip : small `<=` strip)
  (hPM : measure_measurable Leb (P : set E)).
Variable mass : R.
Local Notation mu := (measure_restrict Leb (P : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (P : set E)).
Local Notation nu := (measure_restrict Leb (U : set E)).
Local Notation V := (chart @` (P : set E)).
Local Notation tau := (measure_restrict Leb V).
Local Notation hn := (measure_restrict_is_measure hLeb V).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Hypotheses (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).

Variable i : 'I_m.
Definition giusti_10_3_chart_direction x := if pselect (small x) then D x (e i) else 0.

Local Notation direction := giusti_10_3_chart_direction.

Lemma giusti_10_3_chart_direction_on x : P x -> direction x = D x (e i).
Proof. by move=> hx; rewrite /giusti_10_3_chart_direction; case: pselect=> // h; case: h; exact: @hPS x hx. Qed.

Lemma giusti_10_3_chart_direction_bound x : NX (direction x) <= 3.
Proof.
rewrite /giusti_10_3_chart_direction; case: pselect=> hx; last by rewrite inner_norm0 ler0n.
have hChart := @giusti_8_5_ball_boundary_chart_regular R n r hr.
have hd := @current_map_differential_actual R m m strip chart hChart x (@hStrip x hx).
have h := @giusti_8_5_spherical_differential_norm R n r hr x (D x) hd hx (e i).
by rewrite coordinate_basis_inner_norm mulr1 in h.
Qed.

Lemma giusti_10_3_chart_direction_measurable l : M (fun x => direction x l).
Proof.
have hCont := @elliptic_gradient_hilbert_continuous R m m strip chart
  (@giusti_8_5_ball_boundary_chart_regular R n r hr 1%N).
have hM := @elliptic_restricted_continuous_field_measurable R m DX
  (@euclidean_hom_inner_product R m m) hD strip P D (subset_trans hPS hStrip) hCont.
pose q := hom_comp (@field_coordinate_functional R m l) (@hom_evaluation R m m (e i)).
have hq L0 : Num.norm (q L0) <= inner_norm hD L0.
  by rewrite /q hom_compE hom_evaluationE; exact: (@hom_entry_le_norm R m m L0 i l).
have hRaw := @giusti_10_3_scalar_projection_measurable R E DX
  (@euclidean_hom_inner_product R m m) hD mu hm q (hom_linear q) hq D hM.
apply: (@measurable_function_almost_equal R E ST mu hm _ _ hRaw).
apply: (@measure_almost_equal_total R E ST mu _ _).2.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
by change (q (D x) = direction x l); rewrite giusti_10_3_chart_direction_on // /q hom_compE hom_evaluationE.
Qed.

Local Lemma chart_ltwo_error_local_lone (f_j : nat -> X -> R) (f : X -> R) a :
  (forall j, L mu (fun x => f_j j x-f x) /\ I mu (fun x => (f_j j x-f x)^+2) (a j)) ->
  Lim a -> @locally_lone_converges R m P f_j f.
Proof.
move=> hErr.
apply: (@giusti_10_3_square_error_local_lone R m P mass hMass0 hMass f_j f
  (fun j x => (f_j j x-f x)^+2) a (fun j => (hErr j).2) (fun j => (hErr j).1.2.1)).
- move=> j; exact: (@giusti_10_3_square_of_measurable R E mu hm _ (hErr j).1.2.1).
by move=> j x.
Qed.

Theorem giusti_10_3_chart_scalar_weak_derivative (f : X -> R) (w : 'I_m -> X -> R) s a0 :
  0 < s -> V `<=` @gt_7_3_interior_domain R m U s ->
  L nu f ->
  (forall l, L nu (w l) /\ @has_weak_derivative R m U hU 1%N
    (gt_one_coordinate_multiindex l) f (w l)) ->
  I tau (fun x => (NX ([ffun l => w l x] : X))^+2) a0 ->
  let v x := dot ([ffun l => w l (chart x)] : X) (direction x) in
  L mu v /\ (exists a, I mu (fun x => (v x)^+2) a /\ 0 <= a <= 9*a0) /\
  @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => f (chart x)) v.
Proof.
move=> hs hV hf hw hA0 v.
have [hVM _] := @giusti_8_5_ball_chart_measurable_image R n r hr P hPS hPM.
have hVU : V `<=` U.
  move=> x hx; have [d [hd hB]] := hV x hx.
  apply: hB; by rewrite subrr inner_norm0 (ltW (lt_trans hs hd)).
have hLp f0 : L nu f0 -> L tau f0.
  move=> hF.
  have [hLP _] := @gt_7_2_restriction_lp_bound R E nu (measure_restrict_is_measure hLeb U)
    2 ltac:(by rewrite ler1n) V (@measure_restrict_measurable R E Leb U V hVM) f0 hF.
  by rewrite (@measure_restrict_nested_subset R E Leb U V hVU) in hLP.
have hPull z := @giusti_10_3_chart_pullback_scalar_lp R n r hr P hPS z.
have hChange z a := (@giusti_8_5_ball_chart_change_of_variables R n r hr P z (a:R)%:E hPS).2.
have hfl : L mu (fun x => f (chart x)) := (hPull _ (hLp _ hf)).1.
have hW l : L mu (fun x => w l (chart x)) := (hPull _ (hLp _ (hw l).1)).1.
have hWm l : M (fun x => ([ffun l0 => w l0 (chart x)] : X) l).
  have e0 : (fun x => ([ffun l0 => w l0 (chart x)] : X) l) = fun x => w l (chart x).
    by apply: funext=> x; rewrite ffunE.
  by rewrite e0; exact: (hW l).2.1.
have [hvl [va [hva hvaB]]] := @giusti_10_3_scalar_pairing_ltwo R E m mu hm
  (fun x => [ffun l => w l (chart x)]) direction 3 a0
  hWm giusti_10_3_chart_direction_measurable giusti_10_3_chart_direction_bound
  (ler0n R 3) (hChange _ _ hA0).
split; first exact: hvl.
split.
- exists va; split=> //.
  have e9 : (3:R)^+2=9 by rewrite expr2 -natrM.
  by rewrite -e9.
have [f_j [P_j [a [b [hClass [hF [hG [hLa hLb]]]]]]]] :=
  @giusti_10_3_mollification_quadratic_sequence R m U hU hUM V s hVM hs hV f w
    (ltn0Sn n) hf hw.
pose g_j j x := f_j j (chart x).
pose F_j j x := hom_comp (P_j j (chart x)) (D x).
pose v_j j x := dot (gt_classical_gradient (P_j j) (chart x)) (direction x).
have hC j : is_norm_class_one_field NX NS P (g_j j) (F_j j).
  have [D0 hD0] := (@norm_class_firstP R X X NX NX GX GX strip chart).1
    (@giusti_8_5_ball_boundary_chart_regular R n r hr 1%N).
  have eD0 x (hx : strip x) : D0 x = D x.
    symmetry; exact: (@current_map_differential_unique R m m strip chart x (D0 x)
      (norm_class_one_differential hD0 hx)).
  have hC0 := @norm_class_one_composite_field R X X R^o NX NX NS GX GX GS strip
    (@gt_7_3_interior_domain R m U s) chart (f_j j) D0 (P_j j) hD0 (hClass j).
  have hSub x (hx : P x) : strip x /\ @gt_7_3_interior_domain R m U s (chart x).
    split; first exact: @hStrip x (@hPS x hx).
    apply: hV; by exists x.
  have hC1 := @norm_class_one_field_open_restriction R X R^o NX NS _ P _
    _ hSub hP hC0.
  apply: (@norm_class_one_actual_field R X R^o NX NS GX GS P (g_j j) (F_j j)).
  - by exists (fun x => hom_comp (P_j j (chart x)) (D0 x)).
  move=> x hx; rewrite /F_j -(eD0 x (hSub x hx).1).
  exact: (norm_class_one_differential hC1 hx).
have hFerr j : L mu (fun x => g_j j x-f (chart x)) /\
    I mu (fun x => (g_j j x-f (chart x))^+2) (a j).
  split; [exact: (hPull _ (hF j).1).1 | exact: hChange _ _ (hF j).2].
have hGerr j : L mu (fun x => v_j j x-v x) /\
    exists d, I mu (fun x => (v_j j x-v x)^+2) d /\ 0 <= d <= (3:R)^+2*b j.
  pose p x := (gt_classical_gradient (P_j j) (chart x)-[ffun l => w l (chart x)] : X).
  have hp l : M (fun x => p x l).
    have hpL := (hPull _ ((hG j).2.2 l)).1.
    have eP : (fun x => p x l) = fun x => gt_classical_gradient (P_j j) (chart x) l-w l (chart x).
      by apply: funext=> x; rewrite /p !ffunE.
    by rewrite eP; exact: hpL.2.1.
  have hD0 := @giusti_10_3_scalar_pairing_ltwo R E m mu hm p direction 3 (b j) hp
    giusti_10_3_chart_direction_measurable giusti_10_3_chart_direction_bound (ler0n R 3) (hChange _ _ (hG j).2.1).
  have eP : (fun x => dot (p x) (direction x)) = fun x => v_j j x-v x.
    by apply: funext=> x; rewrite /p /v_j /v (bilBl (inner_bilinear hX)).
  have eSq : (fun x => (dot (p x) (direction x))^+2) = fun x => (v_j j x-v x)^+2.
    exact: (congr1 (fun q : X -> R => fun x => (q x)^+2) eP).
  by rewrite eP eSq in hD0.
have [b0 hb0] := choice (fun j => (hGerr j).2).
have hLb0 : Lim b0.
  apply: (@real_integral_error_comparison_limit R b0 (fun j => (3:R)^+2*b j) 0).
  - move=> j; have /andP[h0 hB] := (hb0 j).2.
    by rewrite subr0 (ger0_norm h0).
  by move: (@real_scalar_order_limit R b 0 ((3:R)^+2) hLb); rewrite mulr0.
have hLoc z (hz : L mu z) : @locally_integrable R m P z :=
  @gt_7_22_lp_locally_integrable R m P 2 mass z ltac:(by rewrite ltr1n) hMass0 hMass hz.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R m P hP 1%N (gt_one_coordinate_multiindex i)
  (fun x => f (chart x)) v g_j v_j (hLoc _ hfl) (hLoc _ hvl)
  (@chart_ltwo_error_local_lone _ _ _ hFerr hLa)
  (@chart_ltwo_error_local_lone _ _ _ (fun j => conj (hGerr j).1 (hb0 j).1) hLb0))=> j.
have hAdd (u z : X -> R) :
    L mu (fun x => u x-z x) -> L mu z -> L mu u.
  move=> hu hz; have hL := @total_scalar_lp_add R E mu hm _ _ _ hu hz.
  have eL : (fun x => u x-z x+z x) = u by apply: funext=> x; rewrite subrK.
  by rewrite eL in hL.
apply: (@gt_7_22_classical_first_weak_derivative_on R m P hP _ _ i _ (hC j)
  (hLoc _ (hAdd _ _ (hFerr j).1 hfl)) (hLoc _ (hAdd _ _ (hGerr j).1 hvl)))=> x hx.
rewrite /v_j /F_j hom_compE giusti_10_3_chart_direction_on // /euclidean_inner_product.
have eEval (L0 : Hom X R^o) y : L0 y = \sum_l L0 (e l)*y l.
  rewrite -{1}(@euclidean_coordinate_expansion R m y) (linear_sum (hom_as_linear L0)).
  apply: eq_bigr=> l _.
  change (L0 (y l*:e l) = L0 (e l)*y l).
  rewrite (linZ (hom_linear L0)).
  change (y l*L0 (e l) = L0 (e l)*y l).
  exact: mulrC.
rewrite eEval; by apply: eq_bigr=> l _; rewrite /gt_classical_gradient ffunE.
Qed.
End BoundaryChartScalarChainRule.
