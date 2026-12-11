(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Identify the full gradient of the localised pullback of a
    smooth zero-trace approximant and its support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  NormRegularity NormClassOneUP NormClassOneDirectionalField NormHigherCurveDerivativeUP
  EuclideanDistributionMeasureContext SmoothCompactSet CurrentMapDifferential
  FiniteCoordinates EllipticSystemForms EllipticTestExtension.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BoundaryChartEnergyIntegral
  DifferenceQuotientCutoffEnergy.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartCutoffGradient.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | (0 < normal x)%R].
Variable r : R.
Hypothesis hr : (0 < r)%R.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation ball := [set x : E | (`|x| < r)%R].
Variable D : X -> Hom X X.
Hypothesis hD : forall x, strip x -> has_norm_differential NX NX strip chart x (D x).
Variable theta : X -> Y.
Hypothesis hTheta : is_elliptic_system_test ball theta.
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Hypothesis hChi : norm_class_all_orders GX GS setT chi.
Hypothesis hJ : is_norm_class_one_field NX NS setT chi J.
Variable K : set E.
Hypotheses (hK : compact K) (hKS : K `<=` strip) (hOff : forall x, ~ K x -> chi x = 0).
Local Notation d f := (@current_map_differential R n.+1 k setT f).
Local Notation push F := (@giusti_8_5_chart_gradient R n k r D F).

Theorem giusti_10_3_chart_localised_gradient x :
  d (fun y => chi y*:theta (chart y)) x =
  chi x*:push (d theta) x + hom_comp (@scalar_coefficient_linear_map R Y (theta (chart x))) (J x).
Proof.
pose v y := chi y*:theta (chart y).
have hTest := @giusti_10_3_chart_zero_trace_test R n k r hr theta chi K hTheta hChi hK hKS hOff.
have [hV _] := @elliptic_test_whole_extension R n.+1 k half v hTest.
have [hThetaFull _] := @elliptic_test_whole_extension R n.+1 k ball theta hTheta.
have hFullV y := @current_map_differential_actual R n.+1 k setT v hV y Logic.I.
case: (pselect (K x))=> hx.
- have hStrip := @hKS x hx.
  have hCompose0 := @giusti_8_5_chart_gradient_differential R n k r D hD setT theta (d theta) x hStrip
    (@current_map_differential_actual R n.+1 k setT theta hThetaFull (chart x) Logic.I).
  have eDom : (fun y => strip y /\ setT (chart y)) = strip.
    by apply/seteqP; split=> y; [case | move=> hy; split].
  rewrite eDom in hCompose0.
  have hChiD := @norm_class_one_differential R X R^o NX NS setT chi J hJ x Logic.I.
  have hV0 := @norm_differential_restrict R X Y NX NY setT strip v x (d v x)
    (fun _ _ => Logic.I) (norm_differential_interior hCompose0) (hFullV x).
  have hJ0 := @norm_differential_restrict R X R^o NX NS setT strip chi x (J x)
    (fun _ _ => Logic.I) (norm_differential_interior hCompose0) hChiD.
  exact: (@norm_differential_unique R X Y NX NY GX GY strip v x _ _ hV0
    (@giusti_10_1_cutoff_differential R X Y NX NY GX GY strip chi (fun y => theta (chart y))
      x (J x) (push (d theta) x) hJ0 hCompose0)).
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R n.+1)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKT.
have hVOff y (hy : ~ K y) : v y = 0 by rewrite /v hOff // scale0r.
have hV0 := @norm_differential_zero_off_compact R X Y NX NY GX GY C v (d v) hVOff hFullV x hx.
have hJ0 := @norm_differential_zero_off_compact R X R^o NX NS GX GS C chi J hOff
  (fun y => @norm_class_one_differential R X R^o NX NS setT chi J hJ y Logic.I) x hx.
rewrite /v in hV0.
rewrite hV0 (@hOff x hx) hJ0 scale0r add0r.
apply: hom_ext=> y.
rewrite hom_compE !hom_zeroE /scalar_coefficient_linear_map /=.
by rewrite scale0r.
Qed.
End BoundaryChartCutoffGradient.
