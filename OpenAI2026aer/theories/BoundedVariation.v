(** OpenAI (2026), Lemma 2.5. Representation of the
    coefficients in the distributional equation by finite measures. *)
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
From Federer Require Import CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP MonotoneDaniellIntegralUP DaniellIntegralNegation
  DaniellIntegralAlgebra DaniellSpaceCompactness.
From Federer Require Import CompactPositiveConeExtension PositiveDifferenceFunctional
  DaniellVariationBounds RadonBorelRegularity UniformFunctionNormUP UniformFunctionNorm
  CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  PartialLinearMap HahnBanach.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedVariation.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variable A : (X -> R) -> R.
Variable E : R.
Hypotheses (hx : hausdorff_space X) (lx : locally_compact (@setT X)).
Local Notation lat := (@compactly_supported_continuous_functions_lattice R X).

(** Source for [aer_bounded_daniell]: blueprint lt:scalar,
    eq:lt:gradient-equation and Federer (1969), 2.5.13, p. 106.
    A uniform bound on compact tests gives the required order bound. *)
Lemma aer_bounded_daniell :
  is_linear_functional_on_functions K A ->
  (forall (f : X -> R) (s : R), K f -> 0 <= s ->
    (forall x, `|f x| <= s) -> A f <= E*s) ->
  is_daniell_integral K A.
Proof.
move=> lin bound.
apply: (compact_support_order_bounded_daniell hx lx lin)=> f [kf fn].
have norm := compact_support_uniform_norm_specification kf.
exists (E * compact_support_uniform_norm f)=> g [kg [gn le]].
apply: (bound g _ kg (uniform_function_norm_nonnegative norm))=> x.
rewrite (ger0_norm (gn x)).
exact (le_trans (le x) (le_trans (ler_norm _) (uniform_function_norm_bound norm x))).
Qed.

(** Source for [aer_positive_representation]: blueprint lt:scalar
    and Federer (1969), 2.5.5, pp. 96–97, and 2.5.14, p. 107.
    Bound the whole mass by applying the order interval formula
    to compact tests between zero and one. *)
Theorem aer_positive_representation (P : (X -> R) -> R) :
  is_daniell_integral K A -> is_daniell_positive_variation K A P ->
  (forall g, K g -> (forall x, `|g x| <= 1) -> A g <= E) ->
  exists mu : set X -> \bar R, [ /\ is_measure mu, is_radon_measure mu,
    (mu setT <= E%:E)%E &
    is_real_integral_functional mu K (positive_difference_functional P) ].
Proof.
move=> da hp bound.
have dp := positive_variation_monotone_daniell lat da hp.
have [dr agree] := @compact_positive_difference_daniell R X P hx lx
  (monotone_daniell_integral_add dp) (monotone_daniell_integral_scale dp)
  (@daniell_positive_variation_nonnegative R X K A P lat da hp).
have [mu [mm [rm im]]] := compact_support_radon_representation hx lx dr.
exists mu; split=> //.
have ip : is_real_integral_functional mu pos P.
  by move=> f pf; rewrite -(agree f pf); exact (im f pf.1).
have content := @radon_positive_compact_open_content R X mu mm rm P lx ip.
apply: (extended_real_supremum_least (content setT openT))=> v [f [[kf [ran sub]] ->]].
have pf : pos f by split=> // x; exact (andP (ran x)).1.
rewrite lee_fin; apply: (daniell_positive_variation_least hp pf)=> g [kg [gn le]].
apply: (bound g kg)=> x; rewrite (ger0_norm (gn x)).
exact (le_trans (le x) (andP (ran x)).2).
Qed.
End BoundedVariation.
