(** Giusti (2003), Proposition 10.2, pp. 358–359.
    Reassemble the scalar load and the coefficient pairing
    as the signed equation for the actual vector tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanCoordinateTopology GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateFunctional InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality SummableRealFunctionUP
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  MeasureIntegralGraphEquivalence EllipticSystemForms EllipticScalarTestValues EuclideanCoordinateMetric EllipticTestExtension
  LinearSubspaceRepresentationUP SubspaceCarrier SymmetricForms HomInnerCoordinates EuclideanStiefelInnerSplitting.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryVectorTestCoordinates
  DirichletTestGradientEmbedding DirichletVolumeFunctional SquareIntegrablePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletConstantVectorEquation.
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
Local Notation build F := (fun x => @giusti_10_61_assemble_gradient R m k (F x)).
Local Notation dDot := (@euclidean_hom_inner_product R m k).
Local Notation vDot := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (f : X -> H) (g : X -> Y) (F : X -> 'I_m -> 'I_k -> R^o).
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_32_constant_vector_equation :
  (forall (p : {ffun 'I_k -> DT}), exists b : R,
    Int (fun x => a (build F x) (build (fun y i j => vf (tG p (i,j)) y) x)) b /\
    Int (fun x => (\sum_(ij : I) f x (e ij.1) ij.2*vf (tG p ij) x) +
      (\sum_(j < k) g x j*tv (p j) x)) b) ->
  forall theta, is_elliptic_system_test U theta -> exists b : R,
    Int (fun x => a (build F x) (D theta x)) b /\
    Int (fun x => dDot (f x) (D theta x)+vDot (g x) (theta x)) b.
Proof.
move=> hWeak theta hTheta.
have [p [hP hDP]] := @giusti_10_5_vector_test_coordinates R m k U hU theta hTheta.
have [b [hL hR]] := hWeak p.
have eD x : build (fun y i j => vf (tG p (i,j)) y) x = D theta x.
  apply: hom_ext=> y.
  rewrite -[y]euclidean_coordinate_expansion !linear_sum.
  apply: eq_bigr=> i _; rewrite !linearZ; congr (_ *: _).
  by apply/ffunP=> j; rewrite giusti_10_61_assembled_gradientE hDP.
exists b; split.
- apply: (measure_integral_graph_equivalent _ hL)=> x z.
  by rewrite !real_total_integrand_graph eD.
apply: (measure_integral_graph_equivalent _ hR)=> x z.
rewrite !real_total_integrand_graph.
suff -> : ((\sum_(ij : I) f x (e ij.1) ij.2*vf (tG p ij) x) +
    (\sum_(j < k) g x j*tv (p j) x)) =
  dDot (f x) (D theta x)+vDot (g x) (theta x) by [].
rewrite /dDot /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY m e (@coordinate_basisP R m)
  m e (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)).
rewrite /vDot /euclidean_inner_product.
congr (_+_).
- rewrite [in RHS]pair_bigA.
  by apply: eq_bigr=> -[i j] _ /=; rewrite hDP.
by apply: eq_bigr=> j _; rewrite -(hP j x) giusti_10_61_test_valuesE.
Qed.
End DirichletConstantVectorEquation.
