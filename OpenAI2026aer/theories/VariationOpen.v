(** OpenAI (2026), Section 2, (2.5), and Lemma 2.5.
    The mass of an open set from compact continuous tests. *)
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
From OpenAI2026aer Require Import TotalVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariationOpen.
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

(** Source for [aer_total_variation_unique]: blueprint eq:st:variation
    and Federer (1969), 2.5.14, p. 107. A Radon measure is
    determined by its integrals on the positive cone. *)
Lemma aer_total_variation_unique (nu : set X -> \bar R) :
  aer_total_variation A nu -> rho = nu.
Proof.
move=> tn; apply: funext.
apply: (@radon_positive_compact_integral_unique R X rho nu mr (aer_total_measure tn)
  rr (aer_total_radon tn) F iF)=> f pf.
have [r [ri sr]] := aer_total_supremum tv pf.
have [n [ni sn]] := aer_total_supremum tn pf.
by rewrite (measure_integral_unique (iF pf) ri) (extended_real_supremum_unique sr sn).
Qed.

(** Source for [aer_total_variation_open]: blueprint eq:lt:scalar-mass,
    eq:st:variation and Federer (1969), 2.5.14, p. 107. Apply
    the two supremum formulae in succession. *)
Theorem aer_total_variation_open (U : set X) (b : R) :
  open U -> (forall g, K g -> (forall x, `|g x| <= 1) ->
    real_function_support g `<=` U -> `|A g| <= b) ->
  (rho U <= b%:E)%E.
Proof.
move=> ou bound.
have content := @radon_positive_compact_open_content R X rho mr rr F
  (radon_locally_compact rr) iF.
apply: (extended_real_supremum_least (content U ou))=> t [f [[kf [rangef sub]] ->]].
have pf : pos f by split=> // x; exact (andP (rangef x)).1.
have [r [ri sr]] := aer_total_supremum tv pf.
rewrite (measure_integral_unique (iF pf) ri).
apply: (extended_real_supremum_least sr)=> v [g [[kg gf] ->]].
rewrite lee_fin; apply: (bound g kg).
- move=> x; exact (le_trans (gf x) (andP (rangef x)).2).
apply: (subset_trans _ sub).
apply: real_function_support_in_closed_set; first exact (@real_function_support_closed R X f).
move=> x out; apply/eqP; rewrite -normr_le0.
by apply: (le_trans (gf x)); rewrite (real_function_zero_off_support out).
Qed.
End VariationOpen.
