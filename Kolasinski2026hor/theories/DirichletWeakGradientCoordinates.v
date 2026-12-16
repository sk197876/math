(** MK2, Lemma 7.6. Scalar-coordinate Sobolev representatives
    of the direct method give the vector-valued weak gradient
    in Definition 6.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates Hom InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SummableIncreasingLimits EllipticFiniteTestIntegrals.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From MK2 Require Import VectorSobolevTrace WeakVectorTestCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletWeakGradientCoordinates.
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
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation Test := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Local Lemma integral_replace_on_domain (f g : X -> R) b :
  Sub f b -> (forall x, U x -> f x=g x) -> Int g b.
Proof.
move=> hsub he.
apply: (@summable_total_almost_equal_integral R T mu hm f g _ _).
- exact: (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).2 hsub.
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
exact: he x hx.
Qed.

Theorem mk2_7_6_vector_weak_gradient_of_coordinates (u : X -> Y) (F : X -> H) :
  (forall (i : 'I_m) (j : 'I_k), has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => F x (ex i) j)) ->
  @mk2_6_2_vector_weak_gradient R m k U hU u F.
Proof.
move=> hWeak i theta.
have [f [hf hDf]] := @mk2_6_11_weak_vector_test_coordinates R m k U hU theta.
have hEq j : exists b : R,
    Sub (fun x => u x j*diff i (f j) x) b /\
    Sub (fun x => F x (ex i) j*sv (f j) x) (-b).
  have [_ _ h] := hWeak i j.
  have [b [h1 h2]] := h (f j).
  exists b; split; first exact h1.
  by rewrite expr1 mulN1r in h2.
have [c hC] := choice hEq.
have hFirst j : Int (fun x => u x j*grad theta x (ex i) j) (c j).
  apply: integral_replace_on_domain (hC j).1 _=> x hx.
  by rewrite hDf.
have hLast j : Int (fun x => F x (ex i) j*tv theta x j) (-c j).
  apply: integral_replace_on_domain (hC j).2 _=> x hx.
  by rewrite hf.
exists (\sum_(j < k) c j); split.
- exact: (@elliptic_finite_test_integrals_sum R T mu hm [the finType of 'I_k] _ _ hFirst).
rewrite -sumrN.
exact: (@elliptic_finite_test_integrals_sum R T mu hm [the finType of 'I_k] _ _ hLast).
Qed.
End DirichletWeakGradientCoordinates.
