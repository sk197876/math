(** Gilbarg and Trudinger (2001), section 7.5, (7.22), p. 153.
    On a finite-measure domain, the finite-exponent Sobolev
    derivatives have unique representatives up to null sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP Distributions SymmetricMultiIndices
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral
  SummableRealFunctionUP RestrictedTotalLone RealSubsetIntegralGraph TotalScalarCutoff
  TotalScalarLpUP TotalScalarLpLattice TotalScalarPairing AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative SobolevLonePassage.
From GT2001 Require Import WeakDensitySummable WeakDerivativeUniqueness.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevUniqueness.
Variables (R : realType) (n i : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation Sub f := (is_measure_subset_integral Leb U (real_total_integrand f) 0%:E).

Theorem gt_7_22_weak_derivative_unique_lp (p mass : R)
    (alpha : symmetric_indices n i) (u v w : X -> R) :
  1 < p -> 0 <= mass -> mu setT = mass%:E ->
  @has_weak_derivative R n U hU i alpha u v ->
  @has_weak_derivative R n U hU i alpha u w ->
  total_scalar_lp mu p%:E v -> total_scalar_lp mu p%:E w ->
  measure_almost_everywhere mu [set x : XT | v x = w x].
Proof.
move=> hp hm hMass hv hw hV hW.
pose d x := v x-w x.
pose f := total_scalar_cutoff U d.
have hDiff := @total_scalar_lp_subtract R XT mu hMu p%:E v w hV hW.
have h1 := @gt_7_5_finite_mass_lone R XT mu hMu p hp mass d hm hMass hDiff.
have hF := (@restricted_total_lone_cutoff_iff R XT Leb hLeb U d hUM).1 h1.
have hb := total_scalar_lone_absolute_integral hLeb hF.
have hTest (theta : DT) : Sub (fun x => f x*tv theta x).
  have hSource := @gt_7_3_weak_density_difference_test R n i U hU hUM alpha u v w theta hv hw.
  pose y x := f x*tv theta x.
  have hOn x : U x -> y x = d x*tv theta x by move=> hx; rewrite /y /f total_scalar_cutoff_on.
  have hOff x : ~ U x -> y x = 0 by move=> hx; rewrite /y /f total_scalar_cutoff_off ?mul0r.
  have h := (@real_subset_integral_total R XT Leb U _ y 0%:E hOn hOff).1 hSource.
  exact: (@real_subset_integral_total R XT Leb U y y 0%:E (fun _ _ => erefl) hOff).2 h.
have hZero := @gt_7_3_summable_zero_density R n U hU f _ hF.2.1 hb hTest.
have hZeroU := @measure_restrict_almost_everywhere R XT Leb hLeb U _ hZero.
have hIn := @measure_restrict_almost_everywhere_set R XT Leb hLeb U.
have hBoth := @measure_almost_everywhere_and R XT mu hMu _ _ hZeroU hIn.
apply: (@measure_almost_everywhere_mono R XT mu hMu _ _ _ hBoth)=> x [hZ hx].
have he := hZ hx.
rewrite /f total_scalar_cutoff_on // in he.
exact: subr0_eq he.
Qed.
End SobolevUniqueness.
