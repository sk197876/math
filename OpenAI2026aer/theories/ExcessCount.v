(** OpenAI (2026), Lemma 5.1. Upper count exception. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureHull
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic CommonBorelHulls
  CountableOrderIntervals ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  SubsetIntegralAlmostConstantLower SubsetIntegralUpperConstant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section ExcessCount.
Variables (R : realType) (X : topologicalType).
Variables (H : set X -> \bar R) (K : set X) (q : nat).
Local Notation line := (extended_real_line R).
Variable N : X -> line.
Local Notation Y := ([set x | q%:R%:E < N x]).
Local Notation int B u := (is_measure_subset_integral H B (partial_function_total N) u).
Hypotheses (mh : is_measure H) (bh : is_borel_regular_measure H)
  (bk : borel_set K) (fk : H K < +oo)
  (qp : (0 < q)%N) (mn : is_measure_measurable_function H (partial_function_total N))
  (integer : forall y, Y y -> q.+1%:R%:E <= N y).

Local Lemma excess_measurable : measure_measurable H Y.
Proof.
have ho : @open [the topologicalType of line] [set y | q%:R%:E < y].
  exact: order_strict_upper_ray_open.
have hi := measurable_function_open_preimage mn ho.
have eqn : partial_function_preimage (partial_function_total N)
    [set y | q%:R%:E < y] = Y.
  apply/seteqP; split=> x; first by move=> [y [<- hi0]].
  by move=> hx; exists (N x).
by rewrite eqn in hi.
Qed.

(** Source for [aer_excess_count_exception]: blueprint ex:bottom.
    Use the integer gap only for counts larger than q.
    Missing entries decrease the signed error. *)
Theorem aer_excess_count_exception :
    exists S, [ /\ borel_set S, S `<=` K,
      forall B u, borel_set B -> B `<=` S -> int B u ->
        q.+1%:R%:E * H B <= u &
      forall B u, borel_set B -> B `<=` K `\` S -> int B u ->
        u <= q%:R%:E * H B ].
Proof.
have mk := borel_regular_borel_measurable mh bh bk.
have ma := measure_measurable_intersection mh mk excess_measurable.
have [S [bs [inc [sk [eqn _]]]]] :=
  @common_borel_hull_inside R X H H K (K `&` Y) mh mh bh bh bk (@subIsetl X K Y).
have ms := borel_regular_borel_measurable mh bh bs.
have sf := le_lt_trans (measure_mono mh sk) fk.
have hull := measure_hull_of_finite_equal_measure mh inc ms eqn (ltac:(by rewrite eqn)).
have null : H (S `\` Y) = 0.
  have test := measure_hull_test hull (measure_measurable_complement excess_measurable).
  have e : (~` Y) `&` (K `&` Y) = set0.
    by apply/seteqP; split=> [x [ny [_ hy]]|x []]; apply: ny.
  by rewrite e (measure_empty mh) setIC -setDE in test.
exists S; split=> // B u bb sub iu.
- have cp : (0 < q.+1%:R :> R)%R by rewrite ltr0n.
  apply: (subset_integral_almost_positive_constant_lower mh
    (borel_regular_borel_measurable mh bh bb) cp iu).
  apply: (measure_null_subset mh _ null)=> x [bx out].
  split; first exact (sub _ bx).
  move=> hy; apply: out; exists (N x); split=> //; exact (@integer x hy).
have cp : (0 < q%:R :> R)%R by rewrite ltr0n.
apply: (subset_integral_positive_constant_upper_bound mh
  (borel_regular_borel_measurable mh bh bb) cp _ iu)=> x j bx <-.
have [kx out] := sub _ bx.
rewrite leNgt; apply/negP=> hy; exact (out (inc _ (conj kx hy))).
Qed.
End ExcessCount.
