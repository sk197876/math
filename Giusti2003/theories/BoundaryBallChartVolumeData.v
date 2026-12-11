(** Giusti (2003), section 8.5, Theorem 10.3, and (10.61).
    Localise the physical weak solution and its smooth approximants
    through the boundary chart. On the plateau the localised fields
    give the original signed equation with the transformed coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters InnerProductUP NormBoundedLinearTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormRegularity
  NormHigherCurveDerivativeUP CurrentMapDifferential EllipticSystemForms SymmetricForms
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum
  EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableAlmostModification
  AdmissibleDeformationRectifiableRestriction BorelRegularMeasureUP EllipticTestExtension
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RestrictedTotalLone TotalScalarCutoff VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz BoundaryChartEnergyIntegral
  BoundaryPrincipalEnergy BoundaryChartZeroTraceTest BoundaryChartCutoffGradient BoundaryBallFlattenedEquation.
From Giusti2003 Require Import BoundaryChartLocalisedMoment BoundaryChartMeasuredApproximation
  BoundaryChartVolumeLoad BoundaryVolumeEquationLift BoundaryRoundPatchMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallChartVolumeData.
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
Local Notation dot := (@euclidean_inner_product R k).
Local Notation Gradient S f := (@current_map_differential R n.+1 k S f).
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

Variables (S : set E) (A A' : X -> S_m H R^o 2).
Hypotheses (hSM : measure_measurable Leb S)
  (hSO : forall x, S x -> norm_domain_interior NX S x)
  (hSK : S `<=` K)
  (hOne : forall x, S x -> chi x = 1 /\ J x = 0).
Local Notation Q := (half `&` S).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D A).
Hypothesis hAeq : forall x, S x -> Aflat x = A' x.

Theorem giusti_10_3_ball_chart_volume_data (u g : X -> Y) (F : X -> H)
    (theta : nat -> X -> Y) a b g0 (a_j b_j : nat -> R) :
  M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
  M nu YT g -> I nu (SqY g) g0 ->
  (forall phi, is_elliptic_system_test ball phi -> exists s : R,
    I nu (fun x => elliptic_form_value (A x) (F x) (Gradient ball phi x)) s /\
    I nu (fun x => dot (g x) (phi x)) s) ->
  (forall j, is_elliptic_system_test ball (theta j)) ->
  (forall j, M nu YT (fun x => theta j x-u x) /\ I nu (SqY (fun x => theta j x-u x)) (a_j j)) ->
  (forall j, M nu HT (fun x => Gradient ball (theta j) x-F x) /\
    I nu (SqH (fun x => Gradient ball (theta j) x-F x)) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  (forall phi, is_elliptic_system_test Q phi -> exists s : R,
    I lambda (fun x => dot (C g x) (phi x)) s /\
    I lambda (fun x => elliptic_form_value (A' x) (G u F x) (d phi x)) s) /\
  (forall j, is_elliptic_system_test half (C (theta j))) /\
  (exists u0 f0 g1 : R,
    M lambda YT (C u) /\ I lambda (SqY (C u)) u0 /\ 0 <= u0 <= a /\
    M lambda HT (G u F) /\ I lambda (SqH (G u F)) f0 /\ 0 <= f0 <= 2*(B0*b+L^+2*a) /\
    M lambda YT (C g) /\ I lambda (SqY (C g)) g1 /\ 0 <= g1 <= g0) /\
  exists p q : nat -> R,
    (forall j, M lambda YT (fun x => C (theta j) x-C u x) /\
      I lambda (SqY (fun x => C (theta j) x-C u x)) (p j)) /\
    (forall j, M lambda HT (fun x => d (C (theta j)) x-G u F x) /\
      I lambda (SqH (fun x => d (C (theta j)) x-G u F x)) (q j)) /\
    Lim p /\ Lim q.
Proof.
move=> hu ha hF hb hg hg0 hWeak hSmooth hAE hBE hA hB.
have hSsmall x (hx : S x) := @hK x (@hSK x hx).
have hQeq := @giusti_10_3_ball_flattened_volume_equation R n k r hr S
  hSM hSsmall hSO hStrip A F g hWeak.
have hQH : Q `<=` half by move=> x [].
have hHalfBasis := @giusti_10_3_half_space_measurable R n.
have hQM := @measure_measurable_intersection R E Leb hLeb half S hHalfBasis hSM.
have hAgree x (hx : Q x) : Aflat x = A' x /\ Push F x = G u F x /\ g (chart x) = C g x.
  have [hChi1 hJ0] := @hOne x hx.2.
  have eZ : Z u x = 0.
    by apply: hom_ext=> y; rewrite hJ0 hom_compE !hom_zeroE /scalar_coefficient_linear_map /= scale0r.
  rewrite /giusti_10_1_cutoff_gradient hChi1 !scale1r eZ addr0.
  by split; first exact: hAeq hx.2.
split.
- exact: (@giusti_10_3_weak_volume_equation_extend_test R n.+1 k half Q hQH hQM Aflat A'
    (Push F) (G u F) (fun x => g (chart x)) (C g) hAgree hQeq).
have hBE' j : M nu HT (fun x => d (theta j) x-F x) /\
    I nu (SqH (fun x => d (theta j) x-F x)) (b_j j).
  have [hOn _] := @elliptic_test_restricted_gradient R n.+1 k ball (theta j) (hSmooth j).
  have hID := @measure_restrict_almost_everywhere_set R E Leb hLeb ball.
  have hE : measure_almost_equal nu (partial_function_total (fun x : E => (Gradient ball (theta j) x-F x : HT)))
      (partial_function_total (fun x : E => (d (theta j) x-F x : HT))).
    apply: (@measure_almost_equal_total R E HT nu _ _).2.
    apply: (@measure_almost_everywhere_mono R E nu (measure_restrict_is_measure hLeb ball) _ _ _ hID)=> x hx.
    change (Gradient ball (theta j) x-F x = d (theta j) x-F x).
    by rewrite hOn.
  split.
  - exact: (@measurable_function_almost_equal R E HT nu (measure_restrict_is_measure hLeb ball) _ _ (hBE j).1 hE).
  apply: (@measure_integral_almost_equal R E nu (measure_restrict_is_measure hLeb ball) _ _ _ (hBE j).2).
  apply: (@measure_almost_everywhere_mono R E nu (measure_restrict_is_measure hLeb ball) _ _ _ hID)=> x hx.
  exists ((NH (d (theta j) x-F x))^+2)%:E; rewrite !real_total_integrand_graph.
  by rewrite hOn.
have [hSmooth' hApprox] := @giusti_10_3_chart_measurable_approximation R n k r hr K hKC hKS hKM hK hStrip chi J
  hInf L hChi hL hChiB hJ hOff u F theta a_j b_j hSmooth hAE hBE' hA hB.
split; first exact: hSmooth'.
split; last exact: hApprox.
have [hU [hGrad [u0 [f0 [hU0 [hUB [hF0 hFB]]]]]]] :=
  @giusti_10_3_chart_localised_moment R n k r hr K hKM hK hStrip chi J L hChi hL hChiB hJ hOff u F a b
    hu ha hF hb.
have [g1 [hG [hG0 hGB]]] := @giusti_10_3_chart_localised_volume_load R n k r hr K hKM hK hStrip chi J L
  hChi hL hChiB hJ hOff g g0 hg hg0.
by exists u0,f0,g1.
Qed.
End BoundaryBallChartVolumeData.
