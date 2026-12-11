(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Localise a zero-trace sequence on the physical ball and obtain
    smooth half-space tests converging with their actual gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP NormClassOneUP NormRegularity NormHigherCurveDerivativeUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext SmoothCompactSet
  NormClassOneDirectionalField CurrentMapDifferential EllipticSystemForms
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderLimit.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartImage BoundaryChartEnergyIntegral BoundaryChartApproximation BoundaryChartZeroTraceTest
  BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundaryChartCutoffGradient BoundaryChartLocalisationLimit BoundaryChartPatchRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartZeroTraceApproximation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NDD := (inner_norm (@euclidean_hom_inner_productP R n.+1 n.+1)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation ball := [set x : E | `|x| < r].
Variable S : set E.
Hypotheses (hS : compact S) (hSM : measure_measurable Leb S) (hSmall : S `<=` small)
  (hStrip : S `<=` strip) (hRadius : forall x, S x -> `|x| < r/2).
Local Notation P := (half `&` S).
Local Notation mu := (measure_restrict Leb ball).
Local Notation nu := (measure_restrict Leb P).
Local Notation lambda := (measure_restrict Leb half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation d f := (@current_map_differential R n.+1 k setT f).
Variable D : X -> Hom X X.
Hypothesis hD : forall x, strip x -> has_norm_differential NX NX strip chart x (D x).
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Variable L : R.
Hypotheses (hChi : norm_class_all_orders GX GS setT chi)
  (hChiD : is_norm_class_one_field NX NS setT chi J)
  (hL : 0 <= L) (hChiB : forall x, `|chi x| <= 1)
  (hJB : forall x y, `|J x y| <= L*NX y)
  (hChiOff : forall x, ~ S x -> chi x = 0).
Local Notation C u := (fun x => u (chart x)).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation valC u := (fun x : X => chi x*:C u x).
Local Notation Z u := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (C u x)) (J x)).
Local Notation gradC u F := (@giusti_10_1_cutoff_gradient R E H chi (Push F) (Z u)).

Theorem giusti_10_3_chart_zero_trace_sequence (u : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) (a b : nat -> R) :
  (forall j, is_elliptic_system_test ball (theta j)) ->
  (forall j, M mu YT (fun x => theta j x-u x) /\ I mu (fun x => (NY (theta j x-u x))^+2) (a j)) ->
  (forall j, M mu HT (fun x => d (theta j) x-F x) /\ I mu (fun x => (NH (d (theta j) x-F x))^+2) (b j)) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NH (Push (d (theta j)) x-Push F x))^+2))) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NY (valC (theta j) x-valC u x))^+2))) ->
  (forall j, is_measure_measurable_function nu
    (real_total_integrand (fun x => (NH (gradC (theta j) (d (theta j)) x-gradC u F x))^+2))) ->
  Lim a -> Lim b ->
  (forall j, is_elliptic_system_test half (valC (theta j))) /\
  exists c d0 : nat -> R,
    (forall j, I lambda (fun x => (NY (valC (theta j) x-valC u x))^+2) (c j)) /\
    (forall j, I lambda (fun x => (NH (d (valC (theta j)) x-gradC u F x))^+2) (d0 j)) /\
    Lim c /\ Lim d0.
Proof.
move=> hTheta hA hB hMD hMV hMC hAL hBL.
split.
- move=> j; exact: (@giusti_10_3_chart_zero_trace_test R n k r hr (theta j) chi S
    (hTheta j) hChi hS hStrip hChiOff).
have [a' [ha' hAL']] := @giusti_10_3_chart_restrict_physical_approximation R n r hr S hSM hRadius
  Y (@euclidean_inner_product R k) hY (fun j x => theta j x-u x) a hA hAL.
have [b' [hb' hBL']] := @giusti_10_3_chart_restrict_physical_approximation R n r hr S hSM hRadius
  H (@euclidean_hom_inner_product R n.+1 k) hH (fun j x => d (theta j) x-F x) b hB hBL.
pose K : R := Num.sqrt (n.+1)%:R*3.
have hK : 0 <= K by rewrite /K mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hBound x (hx : P x) : NDD (D x) <= K.
  exact: (@giusti_8_5_spherical_differential_hilbert_norm R n r x (D x) hr
    (@hSmall x hx.2) (@hD x (@hStrip x hx.2))).
have hST := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R n.+1)) hS.
change (@compact XT ((fun x : X => x) @` S)) in hST.
rewrite image_id in hST.
pose S0 := @Build_smooth_compact_set R X NX GX setT S (fun _ _ => Logic.I) hST.
have hOff x : ~ S x -> chi x = 0 /\ J x = 0.
  move=> hx; split; first exact: (@hChiOff x hx).
  exact: (@norm_differential_zero_off_compact R X R^o NX NS GX GS S0 chi J hChiOff
    (fun y => @norm_class_one_differential R X R^o NX NS setT chi J hChiD y Logic.I) x hx).
have [c [p [hc [hp [hC hP]]]]] := @giusti_10_3_chart_localisation_limit R n k r hr S hSM hSmall D K hK hBound
  chi J L hL hChiB hJB hOff u F theta (fun j => d (theta j)) a' b'
  (fun j => (ha' j).2.1) (fun j => (hb' j).2.1) hMD hMV hMC hAL' hBL'.
exists c,p; split=> //; split; last by split.
move=> j.
have e : d (valC (theta j)) = gradC (theta j) (d (theta j)).
  apply: funext=> x.
  exact: (@giusti_10_3_chart_localised_gradient R n k r hr D hD (theta j) (hTheta j)
    chi J hChi hChiD S hS hStrip hChiOff x).
by rewrite e; exact: hp j.
Qed.
End BoundaryChartZeroTraceApproximation.
