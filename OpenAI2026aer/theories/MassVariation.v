(** OpenAI (2026), Section 2, (2.5). The variation of
    projected mass minus a multiple of reference volume. *)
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
From OpenAI2026aer Require Import TotalVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassVariation.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Local Notation F := (radon_compact_integral mn rn).
Local Notation G := (radon_compact_integral mm rm).
Local Notation fi := (radon_compact_integral_laws mn rn).
Local Notation gi := (radon_compact_integral_laws mm rm).
Variable Q : R.

(** Source for [aer_mass_action]: blueprint st:measures,
    eq:st:ML, on the common space of the two Radon measures. *)
Definition aer_mass_action (f : X -> R) := F f - Q * G f.

(** Source for [aer_mass_action_value]: blueprint eq:st:ML
    and Federer (1969), 2.4.2, p. 81. *)
Lemma aer_mass_action_value (f : X -> R) (u w : R) :
  K f -> int nu f u -> int mu f w -> aer_mass_action f = u - Q*w.
Proof.
move=> kf ui wi.
have fu : F f = u by have he := measure_integral_unique (fi kf) ui; injection he.
have gw : G f = w by have he := measure_integral_unique (gi kf) wi; injection he.
by rewrite /aer_mass_action fu gw.
Qed.

(** Source for [aer_mass_daniell]: blueprint st:measures
    and Federer (1969), 2.5.13, p. 106. On the interval
    from zero to u the projected integral of u is an upper bound. *)
Lemma aer_mass_daniell : 0 <= Q -> is_daniell_integral K aer_mass_action.
Proof.
move=> qn.
have L := @compactly_supported_continuous_functions_lattice R X.
have fd := real_integral_functional_is_monotone_daniell mn L fi.
have gd := real_integral_functional_is_monotone_daniell mm L gi.
have fl := daniell_compact_support_linear (monotone_daniell_is_daniell fd).
have gl := daniell_compact_support_linear (monotone_daniell_is_daniell gd).
apply: (compact_support_order_bounded_daniell (radon_hausdorff rn)
  (radon_locally_compact rn)).
- split.
  + move=> f g kf kg; rewrite /aer_mass_action (fl.1 f g kf kg) (gl.1 f g kf kg).
    by ring.
  move=> c f kf; rewrite /aer_mass_action (fl.2 c f kf) (gl.2 c f kf).
  by ring.
move=> u [ku un]; exists (F u)=> f [kf [fn le]].
have nn : 0 <= G f.
  rewrite -(daniell_integral_zero (monotone_daniell_is_daniell gd) kf).
  exact (monotone_daniell_integral_monotone gd (@compactly_supported_zero_function R X) kf fn).
apply: (le_trans _ (monotone_daniell_integral_monotone fd kf ku le)).
by rewrite /aer_mass_action lerBlDr lerDl; exact (mulr_ge0 qn nn).
Qed.

(** Source for [aer_mass_variation]: blueprint eq:st:variation
    and Federer (1969), 2.5.14, p. 107. *)
Theorem aer_mass_variation :
  0 <= Q -> exists rho, aer_total_variation aer_mass_action rho.
Proof.
move=> qn; exact (aer_total_variation_exists (radon_hausdorff rn)
  (radon_locally_compact rn) (aer_mass_daniell qn)).
Qed.
End MassVariation.
