(** OpenAI (2026), Lemma 2.9. Estimating the error only after
    the reference measure has been subtracted. *)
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
From Federer Require Import LatticeDominatedDifference SummableRealArithmetic.
From OpenAI2026aer Require Import TotalVariation.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities HilbertFormCompactness MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import MassVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedTestError.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation lattice := (@compactly_supported_continuous_functions_lattice R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variable q : R.
Local Notation M := (aer_mass_action mn rn mm rm q).
Local Notation F := (radon_compact_integral mn rn).
Local Notation G := (radon_compact_integral mm rm).
Local Notation Fi := (radon_compact_integral_laws mn rn).
Local Notation Gi := (radon_compact_integral_laws mm rm).

(** Source for [aer_mass_action_add]: blueprint eq:st:ML.
    The two measures are Radon measures on the same space. *)
Lemma aer_mass_action_add (f g : X -> R) :
  K f -> K g -> M (fun x => f x + g x) = M f + M g.
Proof.
move=> kf kg.
have hi := real_total_integral_add mn (Fi kf) (Fi kg).
have hj := real_total_integral_add mm (Gi kf) (Gi kg).
rewrite (aer_mass_action_value mn rn mm rm q (function_lattice_add lattice kf kg) hi hj).
by rewrite /aer_mass_action; ring.
Qed.

Variable rho : set X -> \bar R.
Hypothesis tv : aer_total_variation M rho.
Local Notation mr := (aer_total_measure tv).
Local Notation rr := (aer_total_radon tv).
Local Notation R0 := (radon_compact_integral mr rr).
Local Notation Ri := (radon_compact_integral_laws mr rr).

(** Source for [aer_mass_action_error]: blueprint eq:lt:gaussian-curved.
    The first majorant controls the chart error and the second
    the terms on the transition region of the cut-off. *)
Theorem aer_mass_action_error (f g u v : X -> R) (a b : R) :
  K f -> K g -> K u -> K v -> 0 <= a -> 0 <= b ->
  (forall x, `|f x+g x| <= a*u x + b*v x) ->
  `|M f + M g| <= a * R0 u + b * R0 v.
Proof.
move=> kf kg ku kv an bn high.
have pw : pos (fun x => a*u x + b*v x).
  split; last by move=> x; exact (le_trans (normr_ge0 _) (high x)).
  exact (function_lattice_add lattice (function_lattice_scale lattice an ku)
    (function_lattice_scale lattice bn kv)).
have [c [ci sup]] := aer_total_supremum tv pw.
have h := real_total_integral_add mr (real_total_integral_scale mr a (Ri ku))
  (real_total_integral_scale mr b (Ri kv)).
rewrite -(EFin_inj (measure_integral_unique ci h)) -lee_fin -aer_mass_action_add //.
apply: (extended_real_supremum_upper sup).
by exists (fun x => f x+g x); split=> //; split=> //; exact (function_lattice_add lattice kf kg).
Qed.
End SignedTestError.
