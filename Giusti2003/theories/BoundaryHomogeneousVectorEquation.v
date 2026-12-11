(** Giusti (2003), §§10.1–10.2, equations (10.15) and (10.19).
    The signed coordinate equations and the vector weak equation
    are equivalent for the constant homogeneous form. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom Bilinear NormDifferentialUP CurrentMapDifferential
  Distributions SmoothTestEvaluation SymmetricMultiIndices SymmetricMonomialTuples
  DistributionIteratedDerivative EllipticSystemForms EllipticTestExtension EllipticSymbolOperator
  EllipticIntegrationByParts SymmetricForms
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP SummableRealArithmetic.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Federer Require Import EllipticFiniteTestIntegrals LatticeL1ApproximationLaws MeasureIntegralUniqueness
  RealSubsetIntegralGraph RealSubsetIntegralAgreement TotalScalarLpUP.
From GT2001 Require Import WeakDerivative.
From Giusti2003 Require Import BoundaryVolumeCoordinateEquation BoundaryVectorTestCoordinates
  BoundaryTangentialWeakEquation DirichletTestGradientEmbedding SquareIntegrablePairing SquareIntegrableQuotient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousVectorEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Sub g a := (is_measure_subset_integral Leb U (real_total_integrand g) a%:E).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Variable A : S_m H R^o 2.
Local Notation coeff := (elliptic_coefficient A).
Local Notation form := (elliptic_form_value A).
Local Notation full f := (d setT f).
Local Notation flux F i j x := (\sum_(l < m) \sum_(z < k) coeff i j l z*(F x (e l) z)).
Local Notation signed F j phi := (fun x => \sum_(i < m) (flux F i j x)*tv (derive (word i) phi) x).

Local Lemma giusti_10_5_homogeneous_form_coordinates (F G : H) :
  form F G = \sum_(j < k) \sum_(i < m)
    (\sum_(l < m) \sum_(z < k) coeff i j l z*(F (e l) z))*(G (e i) j).
Proof.
rewrite (elliptic_form_symmetric_bilinear A).2.
have hb := (elliptic_form_symmetric_bilinear A).1.
rewrite {1}(@hom_rank_one_sum R m k G) {1}(@hom_rank_one_sum R m k F).
rewrite (bilinear_suml hb) [in RHS]exchange_big.
apply: eq_bigr=> i _.
rewrite (bilinear_sumr hb).
have eTerm l : form (euclidean_rank_one_hom (e i) (G (e i))) (euclidean_rank_one_hom (e l) (F (e l))) =
   \sum_(j < k) \sum_(z < k) coeff i j l z*F (e l) z*G (e i) j.
  rewrite rank_one_coefficient_expansion.
  by apply: eq_bigr=> j _; apply: eq_bigr=> z _; ring.
transitivity (\sum_(l < m) \sum_(j < k) \sum_(z < k) coeff i j l z*(F (e l) z)*(G (e i) j)).
  apply: eq_bigr=> l _; exact: eTerm.
rewrite exchange_big; apply: eq_bigr=> j _.
rewrite mulr_suml; apply: eq_bigr=> l _.
by rewrite mulr_suml.
Qed.

Lemma giusti_10_5_homogeneous_coordinates_from_vector (F : X -> H) :
  (forall phi, is_elliptic_system_test U phi -> I (fun x => form (F x) (full phi x)) 0) ->
  forall j phi, Sub (signed F j phi) 0.
Proof.
move=> hWeak j phi.
have hEq theta : is_elliptic_system_test U theta -> exists a,
  I (fun x => form (F x) (d U theta x)) a /\ I (fun x => dot (0:Y) (theta x)) a.
  move=> hTheta; exists 0; split.
  - have h := hWeak theta hTheta.
    have [hOn _] := @elliptic_test_restricted_gradient R m k U theta hTheta.
    apply: (@measure_integral_almost_equal R E mu hm _ _ _ h).
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
    exists ((form (F x) (full theta x))%:E); rewrite !real_total_integrand_graph.
    by rewrite hOn.
  have ez : (fun x => dot (0:Y) (theta x)) = fun _ : X => (0:R).
    by apply: funext=> x; rewrite (bil0l (inner_bilinear (@euclidean_inner_productP R k))).
  by rewrite ez; exact: real_total_zero_integral hm.
have [q [hq h]] := @giusti_10_3_coordinate_volume_equation R m k U hU hUM (fun _ => A) F (fun _ => 0) hEq j phi.
have e0 : (fun x : X => (- (0:Y) j)*tv phi x) = fun _ : X => (0:R).
  by apply: funext=> x; rewrite ffunE oppr0 mul0r.
rewrite e0 in hq.
have hZ := (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).1 (@real_total_zero_integral R E mu hm).
have eq := EFin_inj (measure_integral_unique hq hZ).
rewrite eq oppr0 in h.
apply: (@real_subset_integral_agreement R E Leb U _ _ _ _ h)=> x hx.
apply: eq_bigr=> i _.
rewrite mulr_suml; apply: eq_bigr=> l _.
by rewrite mulr_suml.
Qed.

Lemma giusti_10_5_homogeneous_vector_from_coordinates (F : X -> H) :
  (forall j phi, Sub (signed F j phi) 0) ->
  forall f, is_elliptic_system_test U f -> I (fun x => form (F x) (full f x)) 0.
Proof.
move=> hSigned f hf.
have [phi [_ hGrad]] := @giusti_10_5_vector_test_coordinates R m k U hU f hf.
have hSum := @elliptic_finite_test_subset_integrals_sum R E Leb hLeb U [the finType of 'I_k]
  (fun j => signed F j (phi j)) (fun _ => 0) (fun j => hSigned j (phi j)).
have e0 : (\sum_(j < k) (0:R))=0 by apply: big1.
rewrite e0 in hSum.
apply: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).2.
apply: (@real_subset_integral_agreement R E Leb U _ _ _ _ hSum)=> x hx.
rewrite giusti_10_5_homogeneous_form_coordinates.
apply: eq_bigr=> j _; apply: eq_bigr=> i _.
by rewrite -(hGrad i j x) giusti_10_15_dirichlet_test_gradient_representativeE.
Qed.

Theorem giusti_10_5_homogeneous_vector_partial (s : 'I_m) (F G : X -> H) (mass : R) :
  0 <= mass -> mu setT=mass%:E ->
  (forall l z, total_scalar_lp mu (2:R)%:E (fun x => F x (e l) z) /\
    total_scalar_lp mu (2:R)%:E (fun x => G x (e l) z) /\
    has_weak_derivative hU (gt_one_coordinate_multiindex s) (fun x => F x (e l) z) (fun x => G x (e l) z)) ->
  (forall f, is_elliptic_system_test U f -> I (fun x => form (F x) (full f x)) 0) ->
  forall f, is_elliptic_system_test U f -> I (fun x => form (G x) (full f x)) 0.
Proof.
move=> hMass hMassE hEq hF.
apply: (@giusti_10_5_homogeneous_vector_from_coordinates G).
apply: (@giusti_10_5_homogeneous_coordinate_system_partial R m U hU k A mass hMass hMassE s
  (fun l z x => F x (e l) z) (fun l z x => G x (e l) z) hEq).
exact: (@giusti_10_5_homogeneous_coordinates_from_vector F hF).
Qed.
End BoundaryHomogeneousVectorEquation.
