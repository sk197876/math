(** OpenAI (2026), Lemma 2.5. Realise a linear functional
    on compact continuous functions as a signed measure. *)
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
  BoundedRepresentation CompactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactSigned.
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

(** Source for [aer_compact_finite]: blueprint eq:lt:gradient-equation.
    Record the finite mass and the Borel regularity of each
    Radon measure obtained by representation. *)
Lemma aer_compact_finite (mu : set X -> \bar R) (E : R) :
  is_measure mu -> is_radon_measure mu -> (mu setT <= E%:E)%E ->
  exists P : aer_finite_measure R m, aer_measure_value P = mu /\ aer_mass P <= E.
Proof.
move=> mm rm bd.
have finite : mu setT \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans bd (ltry _)).
have mass := esym (fineK finite).
exists (@Build_aer_finite_measure R m mu _ mm (radon_borel_regular mm rm) mass).
by split=> //=; rewrite -lee_fin -mass.
Qed.

(** Source for [aer_compact_signed]: blueprint eq:lt:gradient-equation.
    The two measures in the signed representation have total
    mass at most twice the bound for the functional. *)
Theorem aer_compact_signed (T : {linear C -> R^o}) (E : R) :
  0 <= E -> (forall u, T u <= E * cn u) ->
  exists v : signed, sizev v <= 2*E /\ forall u : C, act v (ev u) = T u.
Proof.
move=> en bound.
have hx := @metric_hausdorff R X.
have lx := @inner_space_locally_compact R V _ hB m _ (@coordinate_basisP R m).
have representation := @aer_bounded_representation R X
  (fun f => T (aer_compact_vector f)) E hx lx (@aer_compact_action_linear R X T)
    (@aer_compact_action_bound R X T E en bound).
destruct representation as [mu [nu [[mm rm] [mn rn] bm bn pair]]].
have [P [ep bp]] := aer_compact_finite mm rm bm.
have [Q [eq bq]] := aer_compact_finite mn rn bn.
exists (P,Q); split.
- by rewrite /aer_signed_mass /= mulr_natl mulr2n; exact (lerD bp bq).
move=> u.
have [p [q [pi qi same]]] := pair (ev u) (compact_function_evaluation_member ce u).
rewrite /aer_act /= ep eq (aer_integral_value_eq pi) (aer_integral_value_eq qi).
by rewrite -same aer_compact_vector_inverse.
Qed.
End CompactSigned.
