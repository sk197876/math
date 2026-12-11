(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    Finite Borel regular measures that agree on an
    intersection-stable open basis agree on all subsets.
    The basis may include the empty set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals ereal topology.
From Federer Require Import MeasureUP MeasureBasic BorelFamilyUP
  BorelFamilyBasic BorelFamilyRedundancy GeneratedBorel TopologicalBorel
  BorelRegularMeasureUP BorelMeasureAgreement
  FiniteMeasurableDifferenceValue MeasureCountableAdditivity
  NonnegativeSumUP NonnegativeSumSupport DynkinFamilyUP DynkinBorelCriterion
  CountableOpenBaseUP CountableBaseLindelof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.

Section FiniteMeasureBasis.
Variables (R : realType) (X : topologicalType).
Variables (mu nu : set X -> \bar R).

Theorem allard_finite_borel_regular_agreement_on_basis
    (U : nat -> set X) (P : set (set X)) :
  is_countable_open_base U ->
  (forall A, P A -> open A) ->
  (forall A B, P A -> P B -> P (A `&` B)) ->
  (forall O, open O -> forall x, O x -> exists A, P A /\ A x /\ A `<=` O) ->
  is_measure mu -> is_measure nu -> is_borel_regular_measure mu ->
  is_borel_regular_measure nu -> (mu setT < +oo)%E -> (nu setT < +oo)%E ->
  mu setT = nu setT ->
  (forall A, P A -> mu A = nu A) -> mu = nu.
Proof.
move=> basis_U open_P intersection_P refine_P measure_mu measure_nu
  regular_mu regular_nu finite_mu finite_nu equal_total equal_basis.
pose F := [set A : set X | borel_set A /\ mu A = nu A].
have dynkin_F : is_dynkin_family F.
  constructor.
  - by split; first exact: open_borel_set openT.
  - move=> A B [borel_A eq_A] [borel_B eq_B] A_B; split.
      exact: borel_set_difference borel_B borel_A.
    have measurable_A_mu := borel_regular_borel_measurable measure_mu regular_mu borel_A.
    have measurable_A_nu := borel_regular_borel_measurable measure_nu regular_nu borel_A.
    have finite_B_mu := le_lt_trans (measure_mono measure_mu (subsetT B)) finite_mu.
    have finite_B_nu := le_lt_trans (measure_mono measure_nu (subsetT B)) finite_nu.
    by rewrite (finite_measurable_difference_value measure_mu measurable_A_mu A_B finite_B_mu)
      (finite_measurable_difference_value measure_nu measurable_A_nu A_B finite_B_nu)
      eq_A eq_B.
  - move=> C in_F disjoint_C.
    have borel_C i : borel_set (C i) := (in_F i).1.
    split.
      by apply: borel_set_countable_union; [exact: countableP | move=> i _].
    have measurable_C_mu i := borel_regular_borel_measurable measure_mu regular_mu (borel_C i).
    have measurable_C_nu i := borel_regular_borel_measurable measure_nu regular_nu (borel_C i).
    rewrite (@measure_sequence_disjoint_additivity R X mu measure_mu C measurable_C_mu disjoint_C).
    rewrite (@measure_sequence_disjoint_additivity R X nu measure_nu C measurable_C_nu disjoint_C).
    by apply: nonnegative_sum_ext=> i _; exact: (in_F i).2.
have P_T : forall A, P A -> A `<=` setT by move=> A _; exact: subsetT.
pose G := generated_borel_family P_T.
have gen_G := generated_borel_family_specification P_T.
have P_F : P `<=` F by move=> A pA; split; [exact: open_borel_set (open_P A pA) | exact: equal_basis].
have G_F := dynkin_generated_borel_inclusion gen_G intersection_P dynkin_F P_F.
have open_G O : open O -> G O.
  move=> open_O.
  pose Q := [set A | P A /\ A `<=` O].
  have cover : O `<=` \bigcup_(A in Q) A.
    by move=> x Ox; have [A [pA [Ax A_O]]] := refine_P O open_O x Ox; exists A.
  have [C [C_Q [countable_C O_C]]] := @countable_base_open_subcover X U O Q basis_U
    (fun A hA => open_P A hA.1) cover.
  have equal : O = \bigcup_(A in C) A.
    by apply/seteqP; split=> // x [A CA Ax]; exact: (C_Q A CA).2 x Ax.
  rewrite equal.
  apply: (@borel_family_indexed_union X [the choiceType of set X]
    setT G (generated_borel_family_laws gen_G) C id countable_C).
  move=> A CA; change (G A).
  exact: (@generated_borel_family_contains X setT P G gen_G A (C_Q A CA).1).
have borel_G := generated_borel_family_least (borel_sets_specification X)
  (generated_borel_family_laws gen_G) open_G.
apply: (borel_regular_measures_agree measure_mu measure_nu regular_mu regular_nu).
by move=> A borel_A; exact: (G_F A (borel_G A borel_A)).2.
Qed.

End FiniteMeasureBasis.
