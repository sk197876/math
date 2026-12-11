(** Giusti (2003), section 10.3, proof of Lemma 10.1. Identify
    the frozen coefficient error with a square-integrable
    divergence load in the Hilbert space of gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates EuclideanCoordinateTopology CoordinateProjection Hom
  HomCompositionDeterminant FiniteNormMetricPolish InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticIntegrationByParts EllipticL2 EllipticL2Domination EllipticL2SquaredIntegral EllipticSymbolOperator Bilinear
  TotalScalarMeasurability RealTotalMeasurabilityProjection MeasurableGraphEquivalence PartialNormPower RealPowerNaturalHausdorff RealPower
  ExtendedPositivePower
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableTotalBasic RealNormUP NormMetric
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar BorelFunctionUP
  MeasureIntegralAlmostEquality LatticeL1ApproximationLaws.
From Giusti2003 Require Import BoundaryCoefficientMeasurability DirichletFieldMeasurability BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDivergenceCoefficientFlux.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation G := (inner_norm_real_norm hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation b j := (r1 (e j.1) (d j.2)).
Local Notation a := (@elliptic_form_value R H).
Local Notation op := (symmetric_operator_norm G.1 (fun z : R^o => Num.norm z)).

Definition giusti_10_42_divergence_flux (A : Form) (P : H) : H :=
  \sum_(j : J) a A P (b j) *: b j.

Lemma giusti_10_42_divergence_flux_pairing (A : Form) (P Q : H) :
  dot (giusti_10_42_divergence_flux A P) Q = a A P Q.
Proof.
have hDot := inner_bilinear hH.
have hA := (elliptic_form_symmetric_bilinear A).1.
have expansion : Q = \sum_(j : J) Q (e j.1) j.2 *: b j.
  have hPair (f : J -> H) : (\sum_(ij : J) f ij) = \sum_(i < m) \sum_(j < k) f (i,j).
    rewrite [in RHS]pair_bigA.
    by apply: eq_bigr=> -[i j] _.
  rewrite [in RHS]hPair.
  rewrite {1}(hom_rank_one_sum Q).
  apply: eq_bigr=> i _.
  apply: hom_ext=> x.
  rewrite rank_one_hom_value -{1}(euclidean_coordinate_expansion (Q (e i))) scaler_sumr hom_sumE.
  apply: eq_bigr=> j _.
  by rewrite hom_scaleE rank_one_hom_value !scalerA mulrC.
rewrite /giusti_10_42_divergence_flux (bilinear_suml hDot).
rewrite [in RHS]expansion (bilinear_sumr hA).
apply: eq_bigr=> -[i j] _ /=.
rewrite (bilZl hDot) euclidean_rank_one_operator_pairing euclidean_inner_symmetric
  euclidean_inner_basis (bilZr hA).
by rewrite !scalar_scaleE mulrC.
Qed.

Lemma giusti_10_42_divergence_flux_bound (A : Form) (P : H) omega :
  0 <= omega -> (op A <= omega%:E)%E ->
  N (giusti_10_42_divergence_flux A P) <= omega*N P.
Proof.
move=> h0 hA; pose Q := giusti_10_42_divergence_flux A P.
change (is_true (N Q <= omega*N P)).
case: (eqVneq Q 0)=> [->|hQ].
- by rewrite inner_norm0 mulr_ge0 //; exact: inner_norm_nonnegative hH P.
have hN : 0 < N Q by rewrite inner_norm_gt0.
have hBound := @elliptic_form_value_bound R H N G A omega hA P Q.
have eQ : a A P Q = (N Q)^+2.
  rewrite inner_norm_sqr.
  exact: esym (@giusti_10_42_divergence_flux_pairing A P Q).
rewrite eQ (ger0_norm (sqr_ge0 _)) expr2 in hBound.
by move: hBound; rewrite (ler_pM2r hN).
Qed.

Variable U : set E.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g v := (is_measure_integral mu (real_total_integrand g) v%:E).
Local Notation sq f := (fun x => (N (f x))^+2).
Variable A : X -> Form.
Variable F : X -> H.
Local Notation flux := (fun x => giusti_10_42_divergence_flux (A x) (F x)).
Hypothesis hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)).

Theorem giusti_10_42_divergence_flux_square_moment omega u :
  0 <= omega -> (forall x, U x -> (op (A x) <= omega%:E)%E) ->
  M F -> I (sq F) u ->
  M flux /\ exists v, I (sq flux) v /\ 0 <= v <= omega^+2*u.
Proof.
move=> h0 hA hF hI.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  d (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H N G _ _ hBasis.
have hM : M flux.
  apply: (@giusti_10_61_finite_coordinate_field_measurable R E H J dot hH mu hm hSep
    (fun j x => a (A x) (F x) (b j)) (fun j => b j))=> j.
  have hC := @measurable_total_constant R E T mu hm (b j).
  have hPair := @giusti_10_3_chart_total_pairing_measurable R m k A hB U F (fun _ => b j) hF hC.
  apply: (@real_total_scalar_measurable R E mu hm).
  exact: (@real_total_measurability_projection R E mu hm _ hPair).
split; first exact: hM.
case: (eqVneq omega 0)=> [e0|ho].
- exists 0; split; last by rewrite e0 expr0n // mul0r lexx.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ (@real_total_zero_integral R E mu hm)).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  have h := @giusti_10_42_divergence_flux_bound (A x) (F x) omega h0 (hA x hx).
  rewrite e0 mul0r in h.
  have hN : N (flux x) = 0 by apply/eqP; rewrite eq_le h inner_norm_nonnegative.
  exists (0 : \bar R).
  by rewrite !real_total_integrand_graph hN expr0n.
have hw0 : 0 < omega by rewrite lt_def ho h0.
have hU0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (N (F x))) hI.
rewrite lee_fin in hU0.
have hLf := @giusti_quadratic_mean_norm R E H dot hH mu hm
  F u hU0 hF hI.
have hD : measure_almost_everywhere mu
    [set x : E | exists v w, partial_function_graph (partial_function_total (flux : E -> T)) x v /\
      partial_function_graph (partial_function_total (F : E -> T)) x w /\ N v <= omega*N w].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists (flux x), (F x); do 2! split=> //.
  exact: (@giusti_10_42_divergence_flux_bound (A x) (F x) omega h0 (hA x hx)).
have [v [hv [hv0 hvB]]] := @elliptic_l2_domination_finite R E H H dot dot hH hH mu hm
  (partial_function_total flux) (partial_function_total F) omega (Num.sqrt u) hw0 hM hF hLf hD.
have hS := @elliptic_total_l2_squared_integral R E mu H dot hH flux hm hM.
rewrite hv /extended_positive_power (real_power_natural_exponent 2%N hv0) in hS.
exists (v^+2); split; first exact: hS.
apply/andP; split; first exact: sqr_ge0 v.
have h := lerXn2r 2 hv0 (mulr_ge0 h0 (sqrtr_ge0 _)) hvB.
by rewrite exprMn sqr_sqrtr // in h.
Qed.
End BoundaryDivergenceCoefficientFlux.
