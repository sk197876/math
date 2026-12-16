(** MK2, Lemma 7.6. Pass the stationary scalar-coordinate tests
    to the vector distribution used to state the weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates EllipticCoordinateEnergy
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  Distributions CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SymmetricMonomialTuples SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import SquareIntegrablePairing DirichletTestGradientEmbedding.
From MK2 Require Import EllipticOperators WeakVectorTestCoordinates DirichletGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletStationaryDistribution.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation V := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation S := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation Grad := (@mk2_7_6_gradient_field R m k T mu hm).
Local Notation lift := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).

Theorem mk2_7_6_test_gradient_stationarity_distribution (DG : H -> Hom H R^o) (Du : X -> H) :
  (forall phi : {ffun 'I_k -> S}, is_measure_integral mu
     (real_total_integrand (fun x => DG (Du x) (Grad (lift phi) x))) 0%E) ->
  @mk2_6_2_L_action R m k U hU U DG Du 0.
Proof.
move=> hSta theta.
rewrite setIid.
have hZero : value (0 : DD) theta = 0.
  change (hom_as_linear (hom_as_linear value 0) theta = 0).
  by rewrite linear0 hom_as_linearE hom_zeroE.
rewrite hZero oppr0.
apply: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).1.
have [f [_ hf]] := @mk2_6_11_weak_vector_test_coordinates R m k U hU theta.
pose phi := [ffun i => f i].
have hEq x (hx : U x) : Grad (lift phi) x = grad theta x.
  rewrite [LHS]elliptic_coordinate_hom_expansion [RHS]elliptic_coordinate_hom_expansion.
  apply: eq_bigr=> [[i j]] _.
  rewrite mk2_7_6_gradient_field_entry giusti_10_15_dirichlet_test_gradient_representativeE /phi ffunE.
  by rewrite hf.
apply: (@measure_integral_almost_equal R T mu hm _ _ _ (hSta phi)).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
exists (DG (Du x) (grad theta x))%:E.
by rewrite !real_total_integrand_graph hEq.
Qed.
End DirichletStationaryDistribution.
