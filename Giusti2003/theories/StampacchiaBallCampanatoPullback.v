(** Giusti (2003), section 10.4, pp. 368–370.
    Transfer the endpoint of Theorems 10.12 and 10.13 to the cubes
    of Theorem 2.14. An enclosing ball contributes its radius to
    the power m and the measure distortion contributes the inverse
    Lipschitz constant to the same power. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerProductUP InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric VectorDaniellHypotheses CompleteMetricUP
  CoveringFamilyUP MetricClosedBalls LipschitzUP BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasurableNormedFunctionUP MeasurableNormedBasic MeasurableTotalNormedArithmetic BVDerivativeLocalIntegrability.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergMeanField
  StampacchiaCubeMeans CampanatoBMOEndpoint.
From Giusti2003 Require Import JohnNirenbergCellMeans.
From Giusti2003 Require Import StampacchiaCubeImageGeometry StampacchiaMappedCellMoment
  StampacchiaCubeComparisonOscillation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaBallCampanatoPullback.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation corner := ([ffun _ : 'I_m => (-1:R)] : X).
Local Notation Root := (@giusti_calderon_zygmund_domain R m corner 2).
Local Notation S := (@giusti_jn_cube R m Root).
Local Notation Q := (@giusti_jn_cube_domain R m Root).
Local Notation mass := (@giusti_jn_cube_mass R m Root).
Local Notation ball := (@metric_closed_ball R E ((0:X):E) (1:R)).
Local Notation mu D := (measure_restrict Leb D).
Local Notation hmu D := (measure_restrict_is_measure hm D).
Local Notation I D f b := (is_measure_integral (mu D) (real_total_integrand f) b%:E).
Variables (F G : E -> E) (L K : R).
Hypotheses (hFG : cancel F G) (hGF : cancel G F)
  (hF : is_metric_lipschitz_bound setT F L) (hG : is_metric_lipschitz_bound setT G K)
  (hK : 0 < K)
  (hMap : forall r, 0 < r -> forall x, NX (F x)<r <-> forall i, Num.norm (x i)<r).
Variables (W : lmodType R) (N : W -> R).
Hypotheses (hN : is_real_norm N) (hSep : is_separable_normed_space hN)
  (hComplete : is_complete_metric_space (real_norm_metric_space hN)).
Local Notation T := (real_norm_metric_space hN).
Variable v : E -> W.
Local Notation u := (@giusti_jn_vector_cutoff R E W Root (fun x => v (F x))).
Local Notation y := (@giusti_2_14_cube_integral R m Root W N hN u).
Local Notation osc := (@giusti_jn_oscillation R m Root W N u y).
Local Notation factor := (K^+m*(1+L*Num.sqrt m%:R)^+m).

Theorem giusti_10_63_ball_campanato_pullback B :
  0 <= B -> is_measurable_normed_function Leb (partial_function_total (u : E -> T)) ->
  is_measure_summable Leb (real_total_integrand (fun x => N (u x))) ->
  (forall (b : E) r, ball b -> 0 < r -> exists c d,
    I (ball `&` metric_open_ball b r) (fun x => (N (v x-c))^+2) d /\ d <= B^+2*r^+m) ->
  forall s : S, osc s / mass s <= 2*Num.sqrt factor*B.
Proof.
move=> hB hU hSum hOsc s.
have hL := hF.1.
have hLip x z : NX (F x-F z) <= L*NX (x-z).
  have h := hF.2 x z Logic.I Logic.I.
  by rewrite !inner_metric_distanceE in h.
have [b [r [hb [hr [hrV hSub]]]]] := @giusti_10_63_cube_image_enclosing_ball R m F L hL hLip hMap s.
pose P := ball `&` metric_open_ball b r.
have hPM : measure_measurable Leb P.
  apply: (@measure_measurable_intersection R E Leb hm).
  - apply: (@borel_regular_borel_measurable R E Leb hm (euclidean_lebesgue_borel_regular R m)).
    exact: closed_borel_set (@metric_closed_ball_closed R E ((0:X):E) 1).
  apply: (@borel_regular_borel_measurable R E Leb hm (euclidean_lebesgue_borel_regular R m)).
  exact: open_borel_set (@metric_open_ball_open R E b r).
have [c [d [hd hD]]] := @hOsc b r hb hr.
have [q [hq /andP[hq0 hQ]]] := @giusti_10_63_bilipschitz_cell_moment R m F G L K hFG hGF hF hG hK
  (Q s) P (fun x => (N (v x-c))^+2) d hPM hSub (fun x => sqr_ge0 _) hd.
have hQu : I (Q s) (fun x => (N (u x-c))^+2) q.
  apply: (@measure_integral_almost_equal R E (mu (Q s)) (hmu (Q s)) _ _ _ hq).
  apply: (@measure_almost_everywhere_mono R E (mu (Q s)) (hmu (Q s)) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (Q s)))=> x hx.
  exists ((N (v (F x)-c))^+2)%:E.
  rewrite !real_total_integrand_graph /giusti_jn_vector_cutoff.
  have hx0 := @giusti_jn_cube_within R m Root s x hx.
  by case: pselect.
have hUF := @measurable_normed_function_for_restricted_measure R E W N hN Leb hm (Q s)
  (partial_function_total (u : E -> T)) hU.
have hConst := @measurable_normed_total_constant R E W N hN (mu (Q s)) (hmu (Q s)) (-c).
have hShift := @measurable_normed_total_add R E W N hN (mu (Q s)) (hmu (Q s)) u (fun _ => -c) hUF hConst.
have hm0 := @giusti_jn_cube_mass_positive R m Root s.
have hmE : mu (Q s) setT = (mass s)%:E.
  by rewrite /measure_restrict setIT; exact: (@giusti_jn_cube_measure R m Root s).2.
have hL0 : 0 <= 1+L*Num.sqrt m%:R by apply: addr_ge0 ler01 _; exact: mulr_ge0 hL (sqrtr_ge0 _).
have hFactor : 0 <= factor := mulr_ge0 (exprn_ge0 _ (ltW hK)) (exprn_ge0 _ hL0).
pose W0 := Num.sqrt factor*B.
have hW0 : 0 <= W0 := mulr_ge0 (sqrtr_ge0 _) hB.
have hQD := le_trans hQ (@ler_wpM2l R (K^+m) (exprn_ge0 _ (ltW hK)) _ _ hD).
have e0 : K^+m*(B^+2*r^+m) = W0^+2*mass s.
  by rewrite hrV /W0 (exprMn 2) sqr_sqrtr //; ring.
rewrite e0 in hQD.
have [a [_ [ha hA]]] := @giusti_10_15_quadratic_to_mean_oscillation R E W N hN (mu (Q s)) (hmu (Q s))
  (fun x => u x-c) (mass s) q W0 hm0 hmE hq0 hW0 hShift.1 hQu hQD.
have hC := @giusti_2_14_cube_oscillation_from_comparison R m Root W N hN hSep hComplete
  u s c a hU.1 hSum ha.
have hmInv : 0 <= (mass s)^-1 by rewrite invr_ge0; exact: ltW hm0.
have hFirst : osc s / mass s <= (2*a)/mass s :=
  @ler_wpM2r R (mass s)^-1 hmInv _ _ hC.
apply: le_trans hFirst _.
have e1 : (2*a)/mass s = 2*(a/mass s) by ring.
have e2 : 2*Num.sqrt factor*B = 2*W0 by rewrite /W0; ring.
rewrite e1 e2.
exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ hA).
Qed.
End StampacchiaBallCampanatoPullback.
