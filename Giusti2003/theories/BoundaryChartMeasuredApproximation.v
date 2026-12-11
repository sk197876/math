(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Localise the physical zero-trace sequence, retaining both
    quadratic convergence and measurability on the half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormRegularity
  NormHigherCurveDerivativeUP CurrentMapDifferential EllipticSystemForms
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RestrictedTotalLone TotalScalarCutoff VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz BoundaryChartEnergyIntegral
  BoundaryPrincipalEnergy BoundaryChartZeroTraceTest BoundaryChartCutoffGradient.
From Giusti2003 Require Import BoundaryChartLocalisedMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartMeasuredApproximation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hKC : compact K) (hKS : K `<=` strip) (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hStrip : small `<=` strip).
Local Notation P := (half `&` K).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb ball).
Local Notation lambda := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation hl := (measure_restrict_is_measure hLeb half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation c := (Num.sqrt (n.+1)%:R*3 : R).
Local Notation B0 := ((n.+1)%:R*c^+2).
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation d theta := (@current_map_differential R n.+1 k setT theta).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Hypothesis hInf : norm_class_all_orders GX GS setT chi.
Variable L : R.
Hypotheses (hChi : is_norm_class_one_field NX NS setT chi J)
  (hL : 0 <= L) (hChiB : forall x, `|chi x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y)
  (hOff : forall x, ~ K x -> chi x = 0 /\ J x = 0).
Local Notation U u := (fun x => u (chart x)).
Local Notation Z u := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (U u x)) (J x)).
Local Notation C u := (fun x => chi x*:U u x).
Local Notation G u F := (@giusti_10_1_cutoff_gradient R E H chi (Push F) (Z u)).

Theorem giusti_10_3_chart_measurable_approximation (u : E -> YT) (F : E -> HT)
    (theta : nat -> X -> Y) (a b : nat -> R) :
  (forall j, is_elliptic_system_test ball (theta j)) ->
  (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a j)) ->
  (forall j, M nu HT (fun x => d (theta j) x-F x) /\ I nu (SqH (fun x => d (theta j) x-F x)) (b j)) ->
  Lim a -> Lim b ->
  (forall j, is_elliptic_system_test half (C (theta j))) /\
    exists p q : nat -> R,
    (forall j, M lambda YT (fun x => C (theta j) x-C u x) /\
    I lambda (SqY (fun x => C (theta j) x-C u x)) (p j)) /\
    (forall j, M lambda HT (fun x => d (C (theta j)) x-G u F x) /\
    I lambda (SqH (fun x => d (C (theta j)) x-G u F x)) (q j)) /\
    Lim p /\ Lim q.
Proof.
move=> hTheta hA hB hLA hLB.
have hOffChi x (hx : ~ K x) : chi x = 0 := (@hOff x hx).1.
split.
- move=> j; exact: (@giusti_10_3_chart_zero_trace_test R n k r hr (theta j) chi K
    (hTheta j) hInf hKC hKS hOffChi).
have hD x (hx : strip x) := @current_map_differential_actual R n.+1 n.+1 strip chart
  (@giusti_8_5_ball_boundary_chart_regular R n r hr) x hx.
have hEach j : exists pq : R*R,
    M lambda YT (fun x => C (theta j) x-C u x) /\
    I lambda (SqY (fun x => C (theta j) x-C u x)) pq.1 /\ 0 <= pq.1 <= a j /\
    M lambda HT (fun x => d (C (theta j)) x-G u F x) /\
    I lambda (SqH (fun x => d (C (theta j)) x-G u F x)) pq.2 /\ 0 <= pq.2 <= 2*(B0*b j+L^+2*a j).
  pose Ue x := theta j x-u x.
  pose Fe x := d (theta j) x-F x.
  have [hM [hHM [p [q [hp [hpB [hq hqB]]]]]]] :=
    @giusti_10_3_chart_localised_moment R n k r hr K hKM hK hStrip chi J L
      hChi hL hChiB hJ hOff Ue Fe (a j) (b j) (hA j).1 (hA j).2 (hB j).1 (hB j).2.
  have eU : C Ue = fun x => C (theta j) x-C u x.
    by apply: funext=> x; rewrite /Ue scalerBr.
  have eD : G Ue Fe = fun x => d (C (theta j)) x-G u F x.
    apply: funext=> x.
    rewrite (@giusti_10_3_chart_localised_gradient R n k r hr D hD (theta j)
      (hTheta j) chi J hInf hChi K hKC hKS hOffChi x).
    apply: hom_ext=> y.
    rewrite /giusti_10_1_cutoff_gradient /giusti_8_5_chart_gradient /Ue /Fe.
    have subE (A B : H) (z : X) : (A-B) z = A z-B z.
      have h : (A-B) z+B z = A z by rewrite -hom_addE subrK.
      by rewrite -h addrK.
    rewrite subE !hom_addE !hom_scaleE !hom_compE !subE.
    change (chi x*:(d (theta j) (chart x) (D x y) - F (chart x) (D x y)) +
      J x y*:(theta j (chart x)-u (chart x)) =
      chi x*:d (theta j) (chart x) (D x y)+J x y*:theta j (chart x)-
        (chi x*:F (chart x) (D x y)+J x y*:u (chart x))).
    by rewrite !scalerBr opprD addrACA.
  have eU2 : SqY (C Ue) = SqY (fun x => C (theta j) x-C u x).
    by apply: funext=> x; rewrite /Ue scalerBr.
  rewrite eU in hM; rewrite eU2 in hp; rewrite eD in hHM hq.
  exists (p,q); cbn [fst snd].
  exact (conj hM (conj hp (conj hpB (conj hHM (conj hq hqB))))).
have [pq hpq] := choice hEach.
exists (fun j => (pq j).1), (fun j => (pq j).2); split.
- by move=> j; split; [exact: (hpq j).1 | exact: (hpq j).2.1].
split.
- by move=> j; split; [exact: (hpq j).2.2.2.1 | exact: (hpq j).2.2.2.2.1].
split.
- apply: (@real_integral_error_comparison_limit R _ a 0)=> // j.
  have /andP[h0 hBnd] := (hpq j).2.2.1.
  by rewrite subr0 (ger0_norm h0).
apply: (@real_integral_error_comparison_limit R _ (fun j => 2*(B0*b j+L^+2*a j)) 0).
- move=> j; have /andP[h0 hBnd] := (hpq j).2.2.2.2.2.
  by rewrite subr0 (ger0_norm h0).
have hL0 := @real_scalar_order_limit R a 0 (L^+2) hLA.
have hB0 := @real_scalar_order_limit R b 0 B0 hLB.
rewrite mulr0 in hL0.
rewrite mulr0 in hB0.
have hSum := @real_finite_order_limit_sum R _ _ 0 0 hB0 hL0.
rewrite add0r in hSum.
by move: (@real_scalar_order_limit R _ 0 2 hSum); rewrite mulr0.
Qed.
End BoundaryChartMeasuredApproximation.
