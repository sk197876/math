(** OpenAI (2026), Section 2, (2.5). The Radon measure
    associated with the variation of a scalar functional. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TotalVariation.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variable A : (X -> R) -> R.

(** Source for [aer_total_variation]: blueprint st:measures,
    eq:st:variation and Federer (1969), 2.5.6, p. 98.
    Taking absolute values in the supremum is equivalent
    to allowing both signs of a linear test. *)
Record aer_total_variation (rho : set X -> \bar R) : Prop := {
  aer_total_measure : is_measure rho;
  aer_total_radon : is_radon_measure rho;
  aer_total_supremum : forall f, pos f -> exists b : R, int rho f b /\
    is_extended_real_supremum (symmetric_functional_absolute_values K A f) b%:E
}.

(** Source for [aer_total_variation_exists]: blueprint eq:st:variation
    and Federer (1969), 2.5.5–6, pp. 96–98, and 2.5.14, p. 107.
    Represent the sum of the two variations by a Radon measure. *)
Theorem aer_total_variation_exists :
  hausdorff_space X -> locally_compact (@setT X) ->
  is_daniell_integral K A -> exists rho, aer_total_variation rho.
Proof.
move=> hx lx da.
have L := @compactly_supported_continuous_functions_lattice R X.
have hp := daniell_positive_variation_specification L da.
have hn := daniell_negative_variation_specification L da.
have [dr eq] := compact_daniell_total_variation_laws hx lx da hp hn.
have [rho [mr [rr ir]]] := compact_support_radon_representation hx lx dr.
exists rho; constructor=> // f pf.
have fi := ir f pf.1.
rewrite (eq f pf) in fi.
eexists; split; first exact fi.
exact (@finite_variation_sum_supremum_laws R X K A (compact_support_vector_lattice R X)
  (daniell_integral_add da) f _ _ pf (hp f pf) (hn f pf)).
Qed.
End TotalVariation.
