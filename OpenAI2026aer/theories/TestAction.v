(** OpenAI (2026), Lemma 2.5. Linearity of integration
    against a finite signed measure on compact continuous tests. *)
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
  PartialLinearMap HahnBanach RealNormUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates HilbertFormCompactness
  AffineGroupTopology BorelRegularMeasureUP.
From Federer Require Import CompactSupportSummability SummableRealArithmetic
  BorelRegularMeasureUP TopologicalBorel Hom.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned
  BoundedRepresentation CompactAction CompactSigned TestCoordinates TestExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestAction.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation C := (compact_function_space R X).
Local Notation ev := (@compact_function_evaluate R X).
Local Notation ce := (@compact_function_space_specification R X).
Local Notation cn := (@compact_function_space_norm R X).
Local Notation hn := (@compact_function_space_norm_laws R X).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Local Notation valm P := (aer_integral_value (mu P)).

(** Source for [aer_compact_test_integral]: blueprint eq:lt:gradient-equation
    and Federer (1969), 2.5.13, p. 106. *)
Lemma aer_compact_test_integral (u : C) (P : meas) :
  is_measure_integral (mu P) (real_total_integrand (ev u)) (valm P (ev u))%:E.
Proof.
have mm := aer_measure_law P.
have finite Z : (mu P Z < +oo)%E.
  apply: (le_lt_trans (measure_mono mm (subsetT Z))).
  by rewrite (aer_mass_value P) ltry.
have [r ri] := @compactly_supported_summable R X (mu P) mm
  (fun Z bz => borel_regular_borel_measurable mm (aer_measure_regular P) bz)
  (fun Z _ => finite Z) _ (compact_function_evaluation_member ce u).
by rewrite (aer_integral_value_eq ri).
Qed.

(** Source for [aer_compact_test_linear]: blueprint eq:lt:gradient-equation.
    Linearity holds on the whole normed space of compact tests. *)
Lemma aer_compact_test_linear (v : signed) : linear (fun u : C => (act v (ev u) : R^o)).
Proof.
move=> c u w /=.
have eq (P : meas) := aer_integral_value_eq
  (real_total_integral_add (aer_measure_law P)
    (@real_total_integral_scale R X _ (aer_measure_law P) _ _ c
      (aer_compact_test_integral u P)) (aer_compact_test_integral w P)).
rewrite (compact_function_evaluation_add ce) (compact_function_evaluation_scale ce).
rewrite /aer_act !eq.
change (c * valm v.1 (ev u) + valm v.1 (ev w) -
  (c * valm v.2 (ev u) + valm v.2 (ev w)) =
  c * (valm v.1 (ev u)-valm v.2 (ev u)) + (valm v.1 (ev w)-valm v.2 (ev w))).
by ring.
Qed.
End TestAction.
