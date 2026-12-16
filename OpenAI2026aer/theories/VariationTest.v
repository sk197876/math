(** OpenAI (2026), Corollary 2.8. The variation on an
    open set bounds the pairing with a signed test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RealIntegralFunctionalUP RealIntegralFunctional RadonCompactScalarIntegral
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice
  VectorFunctionLattice CompactUniformNorm DaniellIntegralUP DaniellVariationUP
  DaniellVariation DaniellVariationFunctionals CompactDaniellTotalVariation
  CompactSupportRadonRepresentation VectorVariationSupremum ExtendedRealBoundsUP
  CompactOpenContentUP RadonPositiveCompactOpenContent RadonPositiveCompactUniqueness.
From Federer Require Import LatticeDominatedDifference.
From OpenAI2026aer Require Import TotalVariation.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities HilbertFormCompactness MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import MassVariation ScalarSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariationTest.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variable A : (X -> R) -> R.
Variable rho : set X -> \bar R.
Hypothesis tv : aer_total_variation A rho.
Local Notation mr := (aer_total_measure tv).
Local Notation rr := (aer_total_radon tv).
Local Notation F := (radon_positive_compact_integral mr rr).
Local Notation iF := (radon_positive_compact_integral_laws mr rr).


(** Source for [aer_total_variation_test]: blueprint eq:st:variation
    and Federer (1969), 2.5.14, p. 107. Use the absolute value
    of the signed test in the formula for the mass of an open set. *)
Theorem aer_total_variation_test (U : set X) (g : X -> R) :
  open U -> K g -> (forall x, `|g x| <= 1) -> real_function_support g `<=` U ->
  (`|A g|%:E <= rho U)%E.
Proof.
move=> ou kg gb sg.
pose h x := `|g x|.
have kh : K h.
  have hi := lattice_absolute_difference_member
    (@compactly_supported_continuous_functions_lattice R X) kg
    (@compactly_supported_zero_function R X).
  have eq : h = (fun x => `|g x-0|) by apply: funext=> x; rewrite subr0.
  by rewrite eq.
have sh : real_function_support h `<=` U.
  apply: (subset_trans _ sg); apply: real_function_support_in_closed_set.
  - exact: real_function_support_closed.
  by move=> x out; rewrite /h (real_function_zero_off_support out) normr0.
have ph : pos h by split=> // x; rewrite /h normr_ge0.
have [r [ri sr]] := aer_total_supremum tv ph.
apply: (le_trans _ (le_trans (lexx r%:E) _)).
- apply: (extended_real_supremum_upper sr).
  by exists g; split=> //; split=> // x; exact (lexx _).
have content := @radon_positive_compact_open_content R X rho mr rr F
  (radon_locally_compact rr) iF.
apply: (extended_real_supremum_upper (content U ou)).
exists h; split; last exact (measure_integral_unique ri (iF ph)).
by split=> //; split=> // x; rewrite /h normr_ge0 gb.
Qed.
End VariationTest.

Section SelectionTest.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation K := (@compactly_supported_continuous_functions R X).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variables (a : R_n R m -> R) (count : X -> \bar R).
Variables (A delta d B J w : R) (q : nat).
Local Notation U := [set x : X | inner_norm hA x < 1].
Local Notation err := ((J+A*((8+4*q%:R)*B))*d).
Hypothesis sel : aer_ball_selection a mn rn mm rm count A delta d B J w q.

(** Source for [aer_selected_test]: blueprint eq:lt:scalar-mass,
    eq:lt:weighted-scalar. The estimate holds for every signed
    test of norm at most one supported on the inner ball. *)
Lemma aer_selected_test (g : X -> R) :
  K g -> (forall x, `|g x| <= 1) -> real_function_support g `<=` U ->
  `|aer_mass_action mn rn mm rm q%:R g| <= err.
Proof.
move=> kg gb sg.
have [rho tv] := aer_ball_variation sel.
have ou : open U.
  have eq : U = [set x : X | mdist (0 : X) x < 1].
    by apply: funext=> x; rewrite /= metric_sym inner_metric_distanceE subr0.
  by rewrite eq; exact: metric_open_ball_open.
rewrite -lee_fin; apply: (le_trans (aer_total_variation_test tv ou kg gb sg)).
apply: (le_trans _ (aer_ball_mass sel tv)).
by rewrite -{1}(adde0 (rho U)); apply: leeD (lexx _) (measure_nonnegative mm _).
Qed.
End SelectionTest.
