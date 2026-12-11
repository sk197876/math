(** Giusti (2003), section 10.4, equation (10.61), p. 369.
    The scalar variational pairings are the system's weak equation
    with the actual differential of each vector test. The volume
    field is signed as it occurs on the right of (10.61). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateFunctional InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality SummableRealFunctionUP
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  EllipticSystemForms EllipticScalarTestValues EuclideanCoordinateMetric.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest.
From Giusti2003 Require Import DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeVectorEquation.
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
Variables (g : X -> Y) (F : X -> 'I_m -> 'I_k -> R^o).
Local Notation Du := (fun x => @giusti_10_61_assemble_gradient R m k (F x)).
Local Notation dDot := (@euclidean_hom_inner_product R m k).
Local Notation vDot := (@euclidean_inner_product R k).

Theorem giusti_10_61_vector_dirichlet_equation :
  (forall (p : {ffun 'I_k -> DT}), exists a : R,
    Int (fun x => \sum_(ij : 'I_m * 'I_k) F x ij.1 ij.2 * tv (derive (word ij.1) (p ij.2)) x) a /\
    Int (fun x => \sum_(j < k) g x j * tv (p j) x) a) ->
  forall theta, is_elliptic_system_test U theta -> exists a : R,
    Int (fun x => dDot (Du x) (diff theta x)) a /\
    Int (fun x => vDot (g x) (theta x)) a.
Proof.
move=> hWeak theta hTheta.
have [p [hp _]] := @elliptic_system_test_scalar_coordinates R m k U hU theta hTheta.
pose p0 : {ffun 'I_k -> DT} := [ffun j => p j].
have [a [hA hB]] := hWeak p0.
have hAE := @measure_restrict_almost_everywhere_set R E Leb hLeb U.
have hEntry x i j (hx : U x) :
    tv (derive (word i) (p0 j)) x = diff theta x (e i) j.
  pose P := @field_coordinate_functional R k j.
  have hP : norm_bounded_linear NY NS P.
    exists 1; split; first exact: ler01.
    move=> w; change (`|w j| <= 1*NY w).
    by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
  have ht := @current_map_differential_actual R m k U theta hTheta.1 x hx.
  have ht' := @norm_differential_postcompose R X Y R^o NX NY NS GX U theta x (diff theta x) P ht hP.
  have hLoc : forall y, U y -> P (theta y) = tv (p0 j) y.
    by move=> y hy; rewrite /p0 ffunE hp //.
  have hDp := @norm_differential_domain_agreement R X R^o NX NS GX U
    (fun y => P (theta y)) (tv (p0 j)) x _ hLoc ht'.
  by rewrite (@gt_7_22_first_test_derivative R m U hU (p0 j) i x _ hx hDp) hom_compE.
exists a; split.
- apply: (@measure_integral_almost_equal R E mu hm _ _ _ hA).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  exists ((dDot (Du x) (diff theta x))%:E).
  rewrite !real_total_integrand_graph; split=> //.
  rewrite giusti_10_61_gradient_pairing.
  congr (_%:E); apply: eq_bigr=> ij _.
  by rewrite hEntry.
apply: (@measure_integral_almost_equal R E mu hm _ _ _ hB).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
exists ((vDot (g x) (theta x))%:E).
rewrite !real_total_integrand_graph; split=> //.
rewrite /euclidean_inner_product.
congr (_%:E); apply: eq_bigr=> j _.
by rewrite /p0 ffunE hp.
Qed.
End DirichletVolumeVectorEquation.
