(** OpenAI (2026), Lemma 2.5. Pass between the normed
    space of compact continuous functions and its evaluations. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactAction.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation C := (compact_function_space R X).
Local Notation ev := (@compact_function_evaluate R X).
Local Notation ce := (@compact_function_space_specification R X).
Local Notation cn := (@compact_function_space_norm R X).
Local Notation hn := (@compact_function_space_norm_laws R X).

(** Source for [aer_compact_vector]: blueprint lt:scalar
    and Federer (1969), 2.5.20, p. 114. Only the values on
    compactly supported continuous functions are used. *)
Definition aer_compact_vector (f : X -> R) := xget (0 : C) [set u | ev u = f].

(** Source for [aer_compact_vector_value]: blueprint lt:scalar
    and Federer (1969), 2.5.20, p. 114. *)
Lemma aer_compact_vector_value f : K f -> ev (aer_compact_vector f) = f.
Proof.
move=> kf; exact (@xgetPex _ (0 : C) [set u | ev u = f]
  (compact_function_evaluation_surjective ce kf)).
Qed.

(** Source for [aer_compact_vector_inverse]: blueprint lt:scalar
    and Federer (1969), 2.5.20, p. 114. *)
Lemma aer_compact_vector_inverse (u : C) : aer_compact_vector (ev u) = u.
Proof.
apply: (compact_function_evaluation_injective ce).
exact (aer_compact_vector_value (compact_function_evaluation_member ce u)).
Qed.

Variable T : {linear C -> R^o}.
Local Notation action := (fun f => T (aer_compact_vector f)).

(** Source for [aer_compact_action_linear]: blueprint lt:scalar,
    eq:lt:gradient-equation and Federer (1969), 2.5.13, p. 106. *)
Lemma aer_compact_action_linear : is_linear_functional_on_functions K action.
Proof.
split.
- move=> f g kf kg.
  have [u <-] := compact_function_evaluation_surjective ce kf.
  have [v <-] := compact_function_evaluation_surjective ce kg.
  by rewrite -(compact_function_evaluation_add ce) !aer_compact_vector_inverse linearD.
move=> c f kf; have [u <-] := compact_function_evaluation_surjective ce kf.
by rewrite -(compact_function_evaluation_scale ce) !aer_compact_vector_inverse linearZ.
Qed.

(** Source for [aer_compact_action_bound]: blueprint lt:scalar,
    eq:lt:gradient-equation and Federer (1969), 2.5.19, p. 113.
    Domination by the norm also bounds the opposite value. *)
Lemma aer_compact_action_bound (E : R) :
  0 <= E -> (forall u, T u <= E * cn u) ->
  forall (f : X -> R) (s : R), K f -> 0 <= s ->
    (forall x, `|f x| <= s) -> `|action f| <= E*s.
Proof.
move=> en bound f s kf sn le.
have [u ue] := compact_function_evaluation_surjective ce kf.
have norm := compact_support_uniform_norm_specification (compact_function_evaluation_member ce u).
have us : cn u <= s.
  by apply: (uniform_function_norm_least norm sn); rewrite ue.
rewrite -ue aer_compact_vector_inverse ler_norml.
have neg := bound (-u); rewrite linearN (real_seminorm_negate hn.1) in neg.
have hi := ler_wpM2l en us.
apply/andP; split; last exact (le_trans (bound u) hi).
by rewrite -lerN2 opprK; exact (le_trans neg hi).
Qed.
End CompactAction.
