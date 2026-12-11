(** Giusti (2003), section 8.5 and equation (10.57).
    Restrict the physical divergence equation to the part of
    the ball covered by the chart and flatten its boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  FiniteCoordinates NormRegularity
  NormDifferentialDirectional NormDifferentialLocal NormOpenDomainLaws NormClassZeroComposition
  NormClassOneUP NormClassZeroArithmetic NormBoundedLinearTopology InnerNormedTopology CurrentMapDifferential EllipticSystemForms SymmetricForms EllipticTestGradient
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartImage BallBoundaryChartInverse BoundaryChartEnergyIntegral BoundaryChartPatchRestriction
  BoundaryChartZeroTraceTest BoundaryChartVolumeEquation.
From Giusti2003 Require Import BoundaryVolumeEquationRestriction.
From Federer Require Import EuclideanHomInnerCharts.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux.
From Giusti2003 Require Import BoundaryDivergenceEquationRestriction BoundaryChartDivergenceEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallFlattenedDivergence.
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
Local Notation XT := (real_norm_metric_space GX).
Local Notation ball := [set x : E | `|x| < r].
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hKO : forall x, K x -> norm_domain_interior NX K x)
  (hStrip : small `<=` strip).
Local Notation B := (half `&` K).
Local Notation physical := (chart @` B).
Local Notation mu := (measure_restrict Leb B).
Local Notation nu := (measure_restrict Leb ball).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation d S f := (@current_map_differential R n.+1 k S f).
Variable A : X -> S_m H R^o 2.
Variable Du : X -> H.
Variable f : X -> H.
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D A).
Local Notation Push P := (@giusti_8_5_chart_gradient R n k r D P).

Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation form := (S_m H R^o 2).

Theorem giusti_10_57_ball_flattened_divergence_equation (L : form) :
  (forall P Q, elliptic_form_value L P Q=dotH P Q) ->
  (forall phi, is_elliptic_system_test ball phi -> exists a : R,
    I nu (fun x => elliptic_form_value (A x) (Du x) (d ball phi x)) a /\
    I nu (fun x => dotH (f x) (d ball phi x)) a) ->
  let load x := giusti_10_42_divergence_flux
    (@giusti_8_5_chart_coefficient R n k r D (fun _ => L) x) (Push f x) in
  forall theta, is_elliptic_system_test B theta -> exists a : R,
    I mu (fun x => elliptic_form_value (Aflat x) (Push Du x) (d B theta x)) a /\
    I mu (fun x => dotH (load x) (d B theta x)) a.
Proof.
move=> hL hWeak load.
have [hBS [hBU hBM]] := @giusti_8_5_localised_patch_geometry R n r hr K hKM hK.
have hBSt := subset_trans hBS hStrip.
have hO x (hx : B x) : norm_domain_interior NX B x.
  have [d1 [h1 hHalf]] := @giusti_8_5_flat_half_space_interior R n x hx.1.
  have [d2 [h2 hKx]] := @hKO x hx.2.
  exists (Order.min d1 d2); split; first by rewrite lt_min h1 h2.
  move=> y; rewrite lt_min=> /andP[hy1 hy2].
  exact: (conj (hHalf y hy1) (hKx y hy2)).
have hChart := @giusti_8_5_ball_boundary_chart_regular R n r hr.
have hChart0 := @norm_class_continuous R X X NX NX GX GX strip chart 0%N (hChart 0%N).
have hConst := @norm_class_zero_constant R X X NX NX GX B (0:X) hO.
have eP : physical = [set y | strip y /\ B (chart y)].
  apply/seteqP; split=> y.
  - move=> [x hx <-]; split.
    + exact: (@giusti_8_5_ball_boundary_chart_strip R n r x (@hBSt x hx)).
    by rewrite giusti_8_5_ball_boundary_chart_involutive.
  move=> [_ h]; exists (chart y)=> //.
  exact: giusti_8_5_ball_boundary_chart_involutive.
have hP : forall x, physical x -> norm_domain_interior NX physical x.
  rewrite eP; move=> x hx.
  exact: (@norm_class_zero_composite_interior R X X X NX NX NX strip B chart
    (fun _ => 0) hChart0 hConst x hx).
have hBallO x : ball x -> norm_domain_interior NX ball x.
  move=> hx.
  have eU : ball = [set y : E | NX (y-0) < r].
    apply/seteqP; split=> y; by rewrite /= subr0 inner_norm_topologyE.
  rewrite eU; apply: (@norm_open_ball_domain_interior R X NX GX 0 r x).
  by rewrite subr0 -inner_norm_topologyE.
have hLocal := @giusti_10_57_weak_divergence_equation_restrict R n.+1 k ball physical
  hBallO hBU hBM A (fun _ => L) Du f.
have hWeakL phi (hPhi : is_elliptic_system_test ball phi) := hWeak phi hPhi.
have hEquiv W theta : (fun x => elliptic_form_value L (f x) (d W theta x)) =
    (fun x => dotH (f x) (d W theta x)).
  by apply: funext=> x; rewrite hL.
have hLocal' : forall phi, is_elliptic_system_test physical phi -> exists a : R,
    I (measure_restrict Leb physical) (fun x => elliptic_form_value
      (A x) (Du x) (d physical phi x)) a /\
    I (measure_restrict Leb physical) (fun x => dotH (f x) (d physical phi x)) a.
  move=> phi hPhi.
  have hArg theta (hTh : is_elliptic_system_test ball theta) := hWeakL theta hTh.
  have hArg' theta (hTh : is_elliptic_system_test ball theta) :
    exists a : R, I nu (fun x => elliptic_form_value (A x) (Du x) (d ball theta x)) a /\
      I nu (fun x => elliptic_form_value L (f x) (d ball theta x)) a.
    by rewrite hEquiv; exact: hArg.
  by move: (hLocal hArg' phi hPhi); rewrite hEquiv.
have hD x (hx : strip x) := @current_map_differential_actual R n.+1 n.+1 strip chart hChart x hx.
have [F [hF hInv]] := @giusti_8_5_ball_chart_inverse_differential R n r hr.
have hEq x (hx : strip x) : F x = D x.
  symmetry; exact: (@current_map_differential_unique R n.+1 n.+1 strip chart x (F x) (norm_class_one_differential hF hx)).
have hI x (hx : strip x) : cancel (D (chart x)) (D x).
  have hx' := @giusti_8_5_ball_boundary_chart_strip R n r x hx.
  rewrite -(@hEq x hx) -(@hEq (chart x) hx').
  exact: (@hInv x hx).2.
exact: (@giusti_10_3_chart_divergence_equation R n k r hr B hBS hBSt hP D hD hI A Du f L hL hLocal').
Qed.
End BoundaryBallFlattenedDivergence.
