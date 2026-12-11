(** Giusti (2003), Theorem 10.3, p. 353, (10.4) and (10.10).
    The signed load with divergence data has the density
    D_i f^i - g, with both terms in the original Lebesgue space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralAgreement EllipticFiniteTestIntegrals
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalScalarLpLattice.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryNormalFluxIdentity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDivergenceLoad.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation deriv i theta := (tv (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation LP := (total_scalar_lp mu p%:E).
Variables fi dfi : 'I_m -> X -> R.
Variable g : X -> R.
Local Notation load := (fun x : X => (\sum_(i < m) dfi i x)-g x).

Theorem giusti_10_3_differentiated_divergence_load :
  LP g -> (forall i, LP (dfi i) /\ Weak i (fi i) (dfi i)) ->
  LP load /\
  forall (theta : DT) c,
    Sub (fun x => (\sum_(i < m) fi i x*deriv i theta x)+g x*tv theta x) c ->
    Sub (fun x => load x*tv theta x) (-c).
Proof.
move=> hG hF.
have hSum := @giusti_10_3_finite_scalar_lp_sum R T mu hMu p hp [the finType of 'I_m] dfi
  (fun i => (hF i).1).
split; first exact: (@total_scalar_lp_subtract R T mu hMu _ _ _ hSum hG).
move=> theta c hC.
have hEach i : exists a, Sub (fun x => fi i x*deriv i theta x) a /\
    Sub (fun x => dfi i x*tv theta x) (-a).
  have [_ _ hTest] := (hF i).2.
  have [a [hT hDT]] := hTest theta; exists a; split=> //.
  by rewrite expr1 mulN1r in hDT.
have [a hA] := choice hEach.
have hS1 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U [the finType of 'I_m]
  _ a (fun i => (hA i).1).
have hS2 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U [the finType of 'I_m]
  _ (fun i => -a i) (fun i => (hA i).2).
rewrite sumrN in hS2.
have hI f c0 := @restricted_integral_zero_extension_iff R T Leb hm U (real_total_integrand f) c0%:E hUM.
have hG0 := real_total_integral_subtract hMu ((hI _ _).2 hC) ((hI _ _).2 hS1).
have hG1 : Sub (fun x => g x*tv theta x) (c-\sum_i a i).
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hI _ _).1 hG0)).
  by move=> x hx; ring.
have hL := real_total_integral_subtract hMu ((hI _ _).2 hS2) ((hI _ _).2 hG1).
have eC : -\sum_i a i-(c-\sum_i a i) = -c by ring.
rewrite eC in hL.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hI _ _).1 hL)).
by move=> x hx; rewrite /load mulrBl mulr_suml.
Qed.
End BoundaryDivergenceLoad.
