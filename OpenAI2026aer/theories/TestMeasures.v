(** OpenAI (2026), Lemma 2.5. Coefficient measures for
    a functional on a subspace of a finite product. *)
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
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned
  BoundedRepresentation CompactAction CompactSigned TestCoordinates TestExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestMeasures.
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
Variable I : finType.
Local Notation T := (GRing.Lmodule.clone R (I -> C) _).
Local Notation norm := (@aer_test_sum R C I cn).

(** Source for [aer_test_measures]: blueprint lt:scalar
    and eq:lt:gradient-equation. Extend the functional,
    restrict to each factor and represent each restriction. *)
Theorem aer_test_measures (G : T -> R^o -> Prop) (E : R) :
  0 <= E -> linear_graph G ->
  (forall u z s, G u z -> 0 <= s ->
    (forall i x, `|ev (u i) x| <= s) -> z <= E*s) ->
  exists L : I -> signed, (forall i, sizev (L i) <= 2*E) /\
    forall u z, G u z -> z = \sum_i act (L i) (ev (u i)).
Proof.
move=> en graph bd.
have bound u z (gu : G u z) : z <= E * norm u.
  apply: (bd u z _ gu).
  - by apply: sumr_ge0=> i _; exact (real_seminorm_nonnegative hn.1 _).
  move=> i x.
  exact (le_trans (compact_function_evaluation_bound ce (u i) x)
    (aer_test_sum_bound hn.1 u i)).
have extensions := @aer_test_extension R C I cn E hn.1 en G graph bound.
destruct extensions as [F [bf agree]].
have [L acts] := choice (fun i => @aer_compact_signed R m (F i) E en (bf i)).
exists L; split; first by move=> i; exact (acts i).1.
move=> u z gu; rewrite (agree u z gu).
by apply: eq_bigr=> i _; rewrite (acts i).2.
Qed.
End TestMeasures.
