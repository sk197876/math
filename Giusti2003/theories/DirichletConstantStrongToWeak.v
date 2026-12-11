(** Giusti (2003), section 10.3, equations (10.40)–(10.41).
    For a constant form, use the actual coordinate weak second
    derivatives to pair the strong load with each vector test.
    The integration by parts puts a minus sign on that load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanCoordinateTopology GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateFunctional InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality SummableRealFunctionUP
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  MeasureIntegralGraphEquivalence EllipticSystemForms EllipticSymbolOperator EllipticScalarTestValues EuclideanCoordinateMetric EllipticTestExtension
  LinearSubspaceRepresentationUP SubspaceCarrier SymmetricForms HomInnerCoordinates EuclideanStiefelInnerSplitting
  MeasureSubsetIntegral EllipticFiniteTestIntegrals RestrictedIntegralIdentity FiniteBorelProductRestriction
  SummableRealArithmetic MeasureIntegralUniqueness.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest WeakDerivative.
From Giusti2003 Require Import DirichletConstantFormIntegral.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryVectorTestCoordinates
  DirichletTestGradientEmbedding DirichletVolumeFunctional SquareIntegrablePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletConstantStrongToWeak.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Local Notation diff phi := (@current_map_differential R m k U phi).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Local Notation FF := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation vf := (@subspace_val R FF S).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation tG := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation tV := (@giusti_10_61_test_values R m k U hU).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation dDot := (@euclidean_hom_inner_product R m k).
Local Notation vDot := (@euclidean_inner_product R k).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set E) (real_total_integrand f) a%:E).
Variable A : S_m H R^o 2.
Variables (F : X -> H) (W : 'I_m -> X -> H) (g : X -> Y).
Hypothesis hUM : measure_measurable Leb (U : set E).
Local Notation coef ij kl := (elliptic_coefficient A ij.1 ij.2 kl.1 kl.2).
Local Notation Val f ij x := (f x (e ij.1) ij.2).
Local Notation Sg j x := (\sum_(i < m) \sum_(l < m) \sum_(b < k)
  elliptic_coefficient A i j l b * W i x (e l) b).

Theorem giusti_10_41_constant_strong_to_weak :
  (forall i l j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => F x (e l) j) (fun x => W i x (e l) j)) ->
  measure_almost_everywhere mu [set x : E | forall j, g x j = -Sg j x] ->
  forall theta, is_elliptic_system_test U theta -> exists a : R,
    Int (fun x => elliptic_form_value A (F x) (D theta x)) a /\
    Int (fun x => vDot (g x) (theta x)) a.
Proof.
move=> hW hSg theta hTheta.
have [p [hP hDP]] := @giusti_10_5_vector_test_coordinates R m k U hU theta hTheta.
have hI (f : E -> R) b : Sub f b -> Int f b.
  exact: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).2.
have hdP (ij : I) x : tv (derive (word ij.1) (p ij.2)) x = Val (D theta) ij x.
  case: ij=> [i j]; by rewrite -hDP giusti_10_15_dirichlet_test_gradient_representativeE.
have hPt j x : tv (p j) x=theta x j by rewrite -(hP j x) giusti_10_61_test_valuesE.
have hChoice (ij kl : I) : exists z : R,
    Int (fun x => Val F kl x*Val (D theta) ij x) z /\
      Int (fun x => Val (W ij.1) kl x*theta x ij.2) (-z).
  have [_ _ hTest] := hW ij.1 kl.1 kl.2.
  have [z [hD0 hD1]] := hTest (p ij.2).
  exists z; split.
  - apply: (measure_integral_graph_equivalent _ (hI _ _ hD0))=> x w.
    by rewrite !real_total_integrand_graph hdP.
  have hD1' := hI _ _ hD1.
  rewrite expr1 mulN1r in hD1'.
  apply: (measure_integral_graph_equivalent _ hD1')=> x w.
  by rewrite !real_total_integrand_graph hPt.
have hRows ij : exists z : I -> R, forall kl : I,
    Int (fun x => Val F kl x*Val (D theta) ij x) (z kl) /\
      Int (fun x => Val (W ij.1) kl x*theta x ij.2) (-z kl).
  have [z hz] := choice (hChoice ij).
  by exists z.
have [z hz] := choice hRows.
pose t := \sum_(ij : I) \sum_(kl : I) coef ij kl * z ij kl.
have hLeft : Int (fun x => \sum_(ij : I) \sum_(kl : I)
    coef ij kl*(Val F kl x*Val (D theta) ij x)) t.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> ij.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> kl.
  exact: (@real_total_integral_scale R E mu hm _ _ _ (hz ij kl).1).
have hRight : Int (fun x => \sum_(ij : I) \sum_(kl : I)
    coef ij kl*(Val (W ij.1) kl x*theta x ij.2)) (-t).
  rewrite /t -sumrN.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> ij.
  rewrite -sumrN.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm I)=> kl.
  rewrite -mulrN; exact: (@real_total_integral_scale R E mu hm _ _ _ (hz ij kl).2).
exists t; split.
- apply: (measure_integral_graph_equivalent _ hLeft)=> x w.
  rewrite !real_total_integrand_graph giusti_10_32_constant_form_coordinates.
  suff -> : (\sum_(ij : I) \sum_(kl : I) coef ij kl * Val F ij x * Val (D theta) kl x) =
    \sum_(ij : I) \sum_(kl : I) coef ij kl*(Val F kl x*Val (D theta) ij x) by [].
  rewrite exchange_big.
  apply: eq_bigr=> ij _; apply: eq_bigr=> kl _.
  by rewrite giusti_10_32_constant_coefficient_symmetric mulrA.
have hR := @real_total_integral_scale R E mu hm _ _ (-1) hRight.
rewrite mulN1r opprK in hR.
apply: (@measure_integral_almost_equal R E mu hm _ _ _ hR).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hSg)=> x hx.
exists ((vDot (g x) (theta x))%:E).
rewrite !real_total_integrand_graph; split=> //.
congr (_%:E).
rewrite /vDot /euclidean_inner_product.
under [in RHS]eq_bigr do rewrite hx mulNr.
rewrite sumrN mulN1r.
congr (-_).
have hPair (f : I -> R) : (\sum_(ij : I) f ij) = \sum_(i < m) \sum_(j < k) f (i,j).
  rewrite [in RHS]pair_bigA.
  by apply: eq_bigr=> -[i j] _.
rewrite [in LHS]hPair exchange_big.
apply: eq_bigr=> j _.
rewrite mulr_suml.
apply: eq_bigr=> i _.
rewrite [in LHS]hPair mulr_suml.
apply: eq_bigr=> l _.
rewrite mulr_suml.
by apply: eq_bigr=> b _; rewrite mulrA.
Qed.
End DirichletConstantStrongToWeak.
