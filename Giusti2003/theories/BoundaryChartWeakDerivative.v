(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    The gradient transformed by the spherical chart is the weak
    gradient of the transformed solution, by smooth approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates FieldCoordinateFunctional EuclideanCoordinateHom EuclideanHomInnerCharts SphereIntegralParametric GradientKernelConvolution
  InnerNormInequalities RealNormUP NormMetric HilbertFormCompactness NormDifferentialUP
  NormClassOneUP NormClassOneLaws NormClassOneComposition NormClassOneRestriction NormClassOneLinearPostcompose
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevClassicalDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartImage
  BallBoundaryChartLipschitz BoundaryChartEnergyIntegral.
From Giusti2003 Require Import BoundaryChartApproximation BoundaryLocalMeanConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartWeakDerivative.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R n.+1 k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation e := (@coordinate_basis R n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable P : set XT.
Hypotheses (hP : P `<=` small) (hStrip : P `<=` strip).
Hypothesis hOpen : forall x, P x -> norm_domain_interior NX P x.
Local Notation U := (chart @` (P : set E)).
Local Notation mu := (measure_restrict Leb (P : set E)).
Local Notation nu := (measure_restrict Leb U).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation Local u := (@locally_integrable R n.+1 P u).
Variable mass : R.
Hypotheses (hMass0 : 0 <= mass) (hMass : mu setT = mass%:E).
Variable D : X -> Hom X X.
Hypothesis hD : is_norm_class_one_field NX NX strip chart D.
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).

Theorem giusti_10_3_chart_weak_gradient (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) (a b : nat -> R) (i : 'I_n.+1) (l : 'I_k) :
  (forall j, is_norm_class_one_field NX NY U (u_j j) (F_j j)) ->
  (forall j, I nu (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, I nu (fun x => (NH (F_j j x-F x))^+2) (b j)) ->
  (forall j, is_measure_measurable_function mu
    (real_total_integrand (fun x => (NH (Push (F_j j) x-Push F x))^+2))) ->
  Lim a -> Lim b ->
  let v x := u (chart x) l in
  let w x := Push F x (e i) l in
  let v_j j x := u_j j (chart x) l in
  let w_j j x := Push (F_j j) x (e i) l in
  Local v -> Local w -> (forall j, Local (v_j j) /\ Local (w_j j)) ->
  (forall j, is_measure_measurable_function mu (total_scalar_function (fun x => v_j j x-v x)) /\
    is_measure_measurable_function mu (real_total_integrand (fun x => (v_j j x-v x)^+2)) /\
    is_measure_measurable_function mu (total_scalar_function (fun x => w_j j x-w x)) /\
    is_measure_measurable_function mu (real_total_integrand (fun x => (w_j j x-w x)^+2))) ->
  @has_weak_derivative R n.+1 P hOpen 1%N (gt_one_coordinate_multiindex i) v w.
Proof.
move=> hSmooth hU hF hMeas hA hB v w v_j w_j hv hw hFields hErrors.
pose K : R := Num.sqrt (n.+1)%:R*3.
have hK : 0 <= K by rewrite /K mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hBound x (hx : P x) : inner_norm (@euclidean_hom_inner_productP R n.+1 n.+1) (D x) <= K.
  exact (@giusti_8_5_spherical_differential_hilbert_norm R n r x (D x) hr (@hP x hx)
    (@norm_class_one_differential R X X NX NX strip chart D hD x (@hStrip x hx))).
have [hV [_ [d [hd hLimD]]]] := @giusti_8_5_chart_quadratic_approximation R n k r hr P hP D K hK hBound
  u F u_j F_j a b hU hF hMeas hA hB.
have hCoord (z : Y) : `|z l| <= NY z.
  have h := @euclidean_coordinate_bound R k z l.
  by rewrite coordinate_basis_inner_norm mulr1 in h.
have hDomV j x : (v_j j x-v x)^+2 <= (NY (u_j j (chart x)-u (chart x)))^+2.
  have h := hCoord (u_j j (chart x)-u (chart x)).
  rewrite !ffunE in h.
  rewrite -(ler_sqr (normr_ge0 _) (inner_norm_nonnegative _ _)) in h.
  by rewrite -normrX (ger0_norm (sqr_ge0 _)) in h.
have hDomW j x : (w_j j x-w x)^+2 <= (NH (Push (F_j j) x-Push F x))^+2.
  have h := @hom_entry_le_norm R n.+1 k (Push (F_j j) x-Push F x) i l.
  have subE (C T : H) (y : X) : (C-T) y = C y-T y.
    have he : (C-T) y+T y = C y by rewrite -hom_addE subrK.
    by rewrite -he addrK.
  rewrite subE !ffunE in h.
  rewrite -(ler_sqr (normr_ge0 _) (inner_norm_nonnegative _ _)) in h.
  rewrite -normrX (ger0_norm (sqr_ge0 _)) in h.
  exact h.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R n.+1 P hOpen 1%N
  (gt_one_coordinate_multiindex i) v w v_j w_j hv hw).
- exact: (@giusti_10_3_square_error_local_lone R n.+1 P mass hMass0 hMass v_j v
    _ a hV (fun j => (hErrors j).1) (fun j => (hErrors j).2.1) hDomV hA).
- exact: (@giusti_10_3_square_error_local_lone R n.+1 P mass hMass0 hMass w_j w
    _ d (fun j => (hd j).1) (fun j => (hErrors j).2.2.1) (fun j => (hErrors j).2.2.2) hDomW hLimD).
move=> j.
pose pj := @field_coordinate_functional R k l.
have hp : norm_bounded_linear NY NS pj.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r; exact: hCoord x.
have hComposite := @norm_class_one_composite_field R X X Y NX NX NY GX GX GY
  strip U chart (u_j j) D (F_j j) hD (hSmooth j).
have hRestrict : is_norm_class_one_field NX NY P (fun x => u_j j (chart x)) (Push (F_j j)).
  apply: (@norm_class_one_field_open_restriction R X Y NX NY _ P _ _ _ hOpen hComposite).
  move=> x hx; split; first exact: (@hStrip x hx).
  by exists x.
have hScalar := @norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS P
  (fun x => u_j j (chart x)) (Push (F_j j)) pj hRestrict hp.
exact: (@gt_7_22_classical_first_weak_derivative R n.+1 P hOpen (v_j j) _ i hScalar
  (hFields j).1 (hFields j).2).
Qed.
End BoundaryChartWeakDerivative.
