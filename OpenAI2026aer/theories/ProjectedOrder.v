(** OpenAI (2026), Lemmas 2.5 and 2.7. Estimate the
    projected mass on arbitrary subsets by the reference
    volume and the total variation. *)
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
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerMetric MeasureBinaryAddition MeasureScaleIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum.
From OpenAI2026aer Require Import TotalVariation MassVariation ScalarScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedOrder.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (nu mu rho : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variable Q : R.
Local Notation act := (aer_mass_action mn rn mm rm Q).
Hypothesis tv : aer_total_variation act rho.
Local Notation mr := (aer_total_measure tv).
Local Notation rr := (aer_total_radon tv).
Local Notation F := (radon_positive_compact_integral mn rn).
Local Notation G := (radon_positive_compact_integral mm rm).
Local Notation H := (radon_positive_compact_integral mr rr).
Local Notation law := (@radon_positive_compact_integral_laws R X).

(** Source for [aer_projected_order_test]: blueprint eq:st:variation.
    Test the supremum defining variation with the positive
    function itself. *)
Lemma aer_projected_order_test (f : X -> R) :
  pos f -> `|F f-Q*G f| <= H f.
Proof.
move=> pf.
have [r [ri sr]] := aer_total_supremum tv pf.
have val := aer_mass_action_value mn rn mm rm Q pf.1 (@law _ mn rn f pf) (@law _ mm rm f pf).
have hi : (`|act f|%:E <= r%:E)%E.
  apply: (extended_real_supremum_upper sr).
  exists f; split=> //; split; first exact pf.1.
  by move=> x; rewrite (ger0_norm (pf.2 x)).
rewrite -val -lee_fin (measure_integral_unique (@law _ mr rr f pf) ri).
exact hi.
Qed.

(** Source for [aer_projected_order]: blueprint lt:config,
    estimate of the mass over the exceptional fibres. Apply
    the order theorem for Radon measures to the sum of the
    scaled volume and the total variation. *)
Theorem aer_projected_order :
  0 < Q -> (mu setT < +oo)%E ->
  forall A, (nu A <= Q%:E * mu A + rho A)%E.
Proof.
move=> qp fin.
have [ms rs] := aer_scalar_scale_radon qp mm rm fin.
have mc := measure_binary_addition_is_measure ms mr.
have rc := radon_measure_binary_addition ms mr rs rr.
apply: (radon_positive_compact_integral_comparison mn mc rn rc (@law _ mn rn) (@law _ mc rc)).
move=> f pf.
rewrite (radon_positive_compact_integral_binary_addition ms mr rs rr mc rc pf).
have eq := EFin_inj (measure_integral_unique (@law _ ms rs f pf)
  (aer_scalar_scale_integral qp mm (@law _ mm rm f pf))).
rewrite eq addrC -lerBlDr.
exact (le_trans (ler_norm _) (aer_projected_order_test pf)).
Qed.
(** Source for [aer_reference_order]: blueprint eq:lt:scalar-mass.
    Retain the other sign for lower bounds on the projected
    mass of a patch of given reference volume. *)
Theorem aer_reference_order :
  0 < Q -> (mu setT < +oo)%E ->
  forall A, (Q%:E * mu A <= nu A + rho A)%E.
Proof.
move=> qp fin.
have [ms rs] := aer_scalar_scale_radon qp mm rm fin.
have mc := measure_binary_addition_is_measure mn mr.
have rc := radon_measure_binary_addition mn mr rn rr.
apply: (radon_positive_compact_integral_comparison ms mc rs rc (@law _ ms rs) (@law _ mc rc)).
move=> f pf.
rewrite (radon_positive_compact_integral_binary_addition mn mr rn rr mc rc pf).
have eq := EFin_inj (measure_integral_unique (@law _ ms rs f pf)
  (aer_scalar_scale_integral qp mm (@law _ mm rm f pf))).
rewrite eq addrC -lerBlDr.
apply: (le_trans (ler_norm _)).
by rewrite -opprB normrN; exact (aer_projected_order_test pf).
Qed.
End ProjectedOrder.
