(** Giusti (2003), section 10.3, equations (10.44) and (10.45).
    Contract the difference of the frozen and original coefficients
    with the weak Hessian. Its quadratic moment has the square of the
    coefficient modulus as a factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates EuclideanCoordinateTopology CoordinateProjection Hom
  HomCompositionDeterminant FiniteNormMetricPolish InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticCoordinateEnergy EllipticSystemForms EllipticIntegrationByParts EllipticL2 EllipticL2Domination EllipticL2SquaredIntegral EllipticSymbolOperator Bilinear
  TotalScalarMeasurability RealTotalMeasurabilityProjection MeasurableGraphEquivalence PartialNormPower RealPowerNaturalHausdorff RealPower
  ExtendedPositivePower
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableTotalBasic RealNormUP NormMetric
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar BorelFunctionUP
  MeasureIntegralAlmostEquality LatticeL1ApproximationLaws.
From Federer Require Import EuclideanCoordinateMetric RegularityHomColumns EllipticFiniteTestIntegrals TotalScalarLpUP NormHigherCurveDerivativeUP.
From Giusti2003 Require Import BoundaryCoefficientMeasurability DirichletEuclideanMeasurability
  BoundaryScalarProjectionMoment BoundaryRestrictedSquareMajorant BoundaryNormalFluxIdentity
  BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryGradientCoordinateLtwo.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianCoefficientContraction.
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

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Local Notation coef A i j l z := (elliptic_coefficient A i j l z).

Definition giusti_10_44_hessian_contraction (A : Form) (W : 'I_m -> H) : Y :=
  \sum_(i < m) flux A (W i) (e i).

Lemma giusti_10_44_hessian_contraction_coordinates (A : Form) (W : 'I_m -> H) j :
  giusti_10_44_hessian_contraction A W j =
  \sum_(i < m) \sum_(l < m) \sum_(z < k) coef A i j l z * W i (e l) z.
Proof.
have valueE (u : 'I_m -> Y) : (\sum_i u i) j = \sum_i u i j.
  by rewrite sum_ffunE.
rewrite /giusti_10_44_hessian_contraction valueE.
apply: eq_bigr=> i _.
rewrite -[flux A (W i) (e i) j](euclidean_inner_basis _ j).
rewrite -euclidean_inner_symmetric -euclidean_rank_one_operator_pairing.
rewrite (inner_symmetric hH) giusti_10_42_divergence_flux_pairing.
rewrite [in LHS](elliptic_coordinate_hom_expansion (W i))
  (bilinear_suml (elliptic_form_symmetric_bilinear A).1) [in RHS]pair_bigA.
apply: eq_bigr=> -[l z] _ /=.
rewrite (bilZl (elliptic_form_symmetric_bilinear A).1) scalar_scaleE mulrC.
congr (_*_).
exact: (elliptic_form_symmetric_bilinear A).2 _ _.
Qed.

Variable U : set E.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation I g v := (is_measure_integral mu (real_total_integrand g) v%:E).
Local Notation sq f := (fun x => (N (f x))^+2).
Variable A : X -> Form.
Variable W : 'I_m -> X -> H.
Local Notation cW := (fun x => giusti_10_44_hessian_contraction (A x) (fun i => W i x)).
Hypothesis hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)).

Theorem giusti_10_44_hessian_contraction_square omega (p : 'I_m -> R) :
  0 <= omega -> (forall x, U x -> (op (A x) <= omega%:E)%E) ->
  (forall i, M (W i) /\ I (sq (W i)) (p i)) ->
  MY cW /\ exists d0, I (fun x => (NY (cW x))^+2) d0 /\
    0 <= d0 <= ((m*k)%:R)*omega^+2*(\sum_i p i).
Proof.
move=> h0 hA hW.
pose Z i x := flux (A x) (W i x).
have hMoment i := @giusti_10_42_divergence_flux_square_moment R m k U A (W i) hB
  omega (p i) h0 hA (hW i).1 (hW i).2.
have [v hv] := choice (fun i => (hMoment i).2).
have hCoord i := @giusti_10_26_gradient_coordinate_ltwo R m k E mu hm (Z i) (v i)
  (hMoment i).1 (hv i).1.
pose L j x := \sum_(i < m) Z i x (e i) j.
have e0 x j : cW x j = L j x.
  by rewrite ?/giusti_10_44_hessian_contraction /L sum_ffunE.
have hL j := @giusti_10_3_finite_scalar_lp_sum R E mu hm 2 (ltr1n R 2) 'I_m
  (fun i x => Z i x (e i) j) (fun i => hCoord i i j).
have hMeas : MY cW.
  apply: (@giusti_10_61_euclidean_value_measurable R E k mu hm cW)=> j.
  have eL : (fun x => cW x j) = L j := funext (fun x => e0 x j).
  by rewrite eL; exact: (hL j).2.1.
split; first exact hMeas.
have hp0 i : 0 <= v i := (andP (hv i).2).1.
have hpB i : v i <= omega^+2 * p i := (andP (hv i).2).2.
have hP i j : exists q, I (fun x => (Z i x (e i) j)^+2) q /\ 0 <= q <= v i.
  apply: (@giusti_10_3_square_moment_from_majorant R E Leb hLeb U _ _ _ (hCoord i i j) (hv i).1)=> x _.
  have h := le_trans (@euclidean_coordinate_norm_bound R k j (Z i x (e i)))
    (@regularity_hom_column_le_norm R m k (Z i x) i).
  have eSq : (Z i x (e i) j)^+2 = Num.norm (Z i x (e i) j)^+2.
    by rewrite -normrX ger0_norm ?sqr_ge0.
  by rewrite eSq (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH _)).
have hEach j : exists q, I (fun x => (L j x)^+2) q /\ 0 <= q <= m%:R*(\sum_i v i).
  have [c hc] := choice (fun i => hP i j).
  have [z [hz hBound]] := @giusti_10_3_weak_sum_square_moment R E Leb hLeb U 'I_m
    (fun i x => Z i x (e i) j) c (hL j) (fun i => (hc i).1).
  have [hpz hzb] := andP hBound.
  rewrite card_ord in hzb.
  exists z; split; first exact hz.
  apply/andP; split; first exact hpz.
  apply: le_trans hzb _.
  apply: (@ler_wpM2l R m%:R (ler0n R m) _ _).
  by apply: ler_sum=> i _; exact: (andP (hc i).2).2.
have [q hq] := choice hEach.
exists (\sum_j q j); split.
- have h := @elliptic_finite_test_integrals_sum R E mu hm 'I_k _ _ (fun j => (hq j).1).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  have es : (\sum_(j < k) (L j x)^+2) = (NY (cW x))^+2.
    rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite e0 expr2.
  by rewrite !real_total_integrand_graph es.
apply/andP; split.
- by apply: sumr_ge0=> j _; exact: (andP (hq j).2).1.
have hB0 : (\sum_i v i) <= omega^+2*(\sum_i p i).
  by rewrite mulr_sumr; apply: ler_sum=> i _; exact: hpB.
have hB1 : (\sum_j q j) <= \sum_(j < k) m%:R*(omega^+2*(\sum_i p i)).
  by apply: ler_sum=> j _; exact: le_trans (andP (hq j).2).2 (ler_wpM2l (ler0n R m) hB0).
apply: le_trans hB1 _.
have e1 : (\sum_(j < k) m%:R*(omega^+2*(\sum_i p i))) =
      ((m*k)%:R)*omega^+2*(\sum_i p i).
  rewrite sumr_const card_ord -mulr_natl natrM.
  ring.
by rewrite e1 lexx.
Qed.
End BoundaryHessianCoefficientContraction.
