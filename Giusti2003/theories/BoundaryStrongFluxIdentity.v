(** Giusti (2003), p. 352, (10.10). Once the weak derivatives
    of all flux terms exist, their sum equals the signed load
    almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralAgreement EllipticFiniteTestIntegrals
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation WeakDensityLocal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryStrongFluxIdentity.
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
Variable I : finType.
Variable direction : I -> 'I_m.
Variables F V : I -> X -> R.
Variable load : X -> R.
Local Notation delta := (fun x : X => (\sum_j V j x)-load x).

Theorem giusti_10_10_signed_flux_density :
  (forall j, Weak (direction j) (F j) (V j)) ->
  (forall theta : DT, exists b : R, Sub (fun x => load x*tv theta x) b /\
    Sub (fun x => \sum_j F j x*deriv (direction j) theta x) (-b)) ->
  measure_almost_everywhere mu [set x : T | \sum_j V j x = load x].
Proof.
move=> hV hEq.
have hTest (theta : DT) : Sub (fun x => delta x*tv theta x) 0.
  have hSigned j : exists a, Sub (fun x => F j x*deriv (direction j) theta x) a /\
      Sub (fun x => V j x*tv theta x) (-a).
    have [_ _ hTest] := hV j.
    have [a [h1 h2]] := hTest theta; exists a; split=> //.
    by rewrite expr1 mulN1r in h2.
  have [a hA] := choice hSigned.
  have hSum1 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U I _ a (fun j => (hA j).1).
  have hSum2 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U I _
    (fun j => -a j) (fun j => (hA j).2).
  rewrite sumrN in hSum2.
  have [b [hLoad hTotal]] := hEq theta.
  have eb := EFin_inj (measure_integral_unique hSum1 hTotal).
  rewrite eb opprK in hSum2.
  have hI f c := @restricted_integral_zero_extension_iff R T Leb hm U (real_total_integrand f) c%:E hUM.
  have hL := real_total_integral_subtract hMu ((hI _ _).2 hSum2) ((hI _ _).2 hLoad).
  rewrite subrr in hL.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hI _ _).1 hL)).
  by move=> x hx; rewrite /delta mulrBl mulr_suml.
have hAE := @gt_7_3_zero_test_density R m U hU delta hTest.
have hOn := (@measure_almost_everywhere_on_implication R T Leb U _).1 hAE.
have hRestrict := @measure_restrict_almost_everywhere R T Leb hm U _ hOn.
have hUae := @measure_restrict_almost_everywhere_set R T Leb hm U.
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _
  (@measure_almost_everywhere_and R T mu hMu _ _ hUae hRestrict)).
by move=> x [hx h]; exact: subr0_eq (h hx).
Qed.
End BoundaryStrongFluxIdentity.
