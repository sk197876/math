(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Transfer the signed weak equation with a volume load to the
    flattened patch, using the pulled-back test and its derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  NormDifferentialDirectional NormDifferentialLocal CurrentMapDifferential EllipticSystemForms SymmetricForms EllipticTestGradient
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartImage BoundaryChartEnergyIntegral BoundaryChartTestPullback.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartVolumeEquation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation dot := (@euclidean_inner_product R k).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable B : set E.
Hypotheses (hB : B `<=` small) (hStrip : B `<=` strip).
Local Notation U := (chart @` B).
Hypothesis hOpen : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb B).
Local Notation hMu := (measure_restrict_is_measure hLeb B).
Local Notation nu := (measure_restrict Leb U).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation d S f := (@current_map_differential R n.+1 k S f).
Variable D : X -> Hom X X.
Hypotheses (hD : forall x, strip x -> has_norm_differential NX NX strip chart x (D x))
  (hInverse : forall x, strip x -> cancel (D (chart x)) (D x)).
Variable A : X -> S_m H R^o 2.
Variable Du : X -> H.
Variable g : X -> Y.
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D A).
Local Notation Push P := (@giusti_8_5_chart_gradient R n k r D P).

Theorem giusti_10_3_chart_volume_equation :
  (forall phi, is_elliptic_system_test U phi -> exists a : R,
    I nu (fun x => elliptic_form_value (A x) (Du x) (d U phi x)) a /\
    I nu (fun x => dot (g x) (phi x)) a) ->
  forall theta, is_elliptic_system_test B theta -> exists a : R,
    I mu (fun x => elliptic_form_value (Aflat x) (Push Du x) (d B theta x)) a /\
    I mu (fun x => dot (g (chart x)) (theta x)) a.
Proof.
move=> hWeak theta hTheta.
have hUS : U `<=` strip.
  move=> y [x hx <-]; exact: (@giusti_8_5_ball_boundary_chart_strip R n r x (@hStrip x hx)).
have eU : chart @` U = B.
  apply/seteqP; split.
  - by move=> y [v [x hx <-] <-]; rewrite giusti_8_5_ball_boundary_chart_involutive.
  move=> y hy; exists (chart y); first by exists y.
  exact: giusti_8_5_ball_boundary_chart_involutive.
pose phi x := theta (chart x).
have hPhi : is_elliptic_system_test U phi.
  apply: (@giusti_8_5_chart_test_pullback R n k r hr U hUS hOpen theta).
  by rewrite eU.
have [a [hA hg]] := hWeak phi hPhi.
exists a; split; last first.
  have h := (@giusti_8_5_ball_chart_change_of_variables R n r hr B
    (fun x => dot (g x) (phi x)) a%:E hB).2 hg.
  have e : (fun x => dot (g (chart x)) (phi (chart x))) = fun x => dot (g (chart x)) (theta x).
    by apply: funext=> x; rewrite /phi giusti_8_5_ball_boundary_chart_involutive.
  by rewrite e in h.
have h := (@giusti_10_3_chart_energy_integral R n k r hr D hInverse A B Du (d U phi) a%:E hB hStrip).2 hA.
have e x (hx : B x) : Push (d U phi) x = d B theta x.
  have hPhys : U (chart x) by exists x.
  have hDifferential := @current_map_differential_actual R n.+1 k U phi hPhi.1 (chart x) hPhys.
  have hCompose := @giusti_8_5_chart_gradient_differential R n k r D hD U phi (d U phi) x
    (@hStrip x hx) hDifferential.
  have hIn y (hy : B y) : strip y /\ U (chart y) by split; [exact: (@hStrip y hy) | exists y].
  have hThetaD := @current_map_differential_actual R n.+1 k B theta hTheta.1 x hx.
  have hInt := norm_differential_interior hThetaD.
  have hRestr := @norm_differential_restrict R X Y NX NY (fun y => strip y /\ U (chart y)) B
    (fun y => phi (chart y)) x (Push (d U phi) x) hIn hInt hCompose.
  have ePhi : (fun y => phi (chart y)) = theta by apply: funext=> y; rewrite /phi giusti_8_5_ball_boundary_chart_involutive.
  rewrite ePhi in hRestr.
  exact: (@norm_differential_unique R X Y NX NY GX GY B theta x _ _ hRestr hThetaD).
apply: (@measure_integral_almost_equal R E mu hMu _ _ _ h).
apply: (@measure_almost_everywhere_mono R E mu hMu _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb B))=> x hx.
exists ((elliptic_form_value (Aflat x) (Push Du x) (d B theta x))%:E).
by rewrite !real_total_integrand_graph e.
Qed.
End BoundaryChartVolumeEquation.
