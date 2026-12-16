(** Allard and Almgren (1976), Section 3, equation (6), p. 90.
    The actual extended cardinality on a compact support portion
    is Lebesgue measurable as a function of the sphere radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology bigop.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableExtendedRationalRays
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  BorelRegularMeasureUP TopologicalBorel LebesgueScalarMeasure NonnegativeSum.
From Allard1976 Require Import SphereCountMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereExtendedCount.
Variables (R : realType) (X : metricType R) (S : set X) (a : X).
Local Notation Y := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation fibre r := (S `&` [set x : X | mdist a x = r]).
Local Notation count r := (nonnegative_sum (fibre r) (fun _ => (1:R)%:E)).
Local Notation F := (partial_function_total (fun r : Y => (count r : extended_real_line R))).
Local Notation card F := (#|`F|%:R : R).

Theorem allard_almgren_3_6_actual_sphere_count_measurable :
  compact S -> is_measure_measurable_function L F.
Proof.
move=> compact_S.
have all_defined : measure_almost_everywhere L (partial_function_domain F).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
apply: ((measurable_extended_rational_upper_rays_iff LM all_defined).2)=> q.
rewrite partial_function_total_preimage.
apply: (@borel_regular_borel_measurable R Y L LM (lebesgue_scalar_borel_regular R)).
pose c := (ratr q : R).
change (borel_set [set r : Y | (c%:E < count r)%E]).
have C0 r : (0 <= count r)%E := nonnegative_sum_nonnegative _ _.
case: (ltP c 0)=> c_sign.
- have -> : [set r : Y | (c%:E < count r)%E] = setT.
    apply/seteqP; split=> r; first by [].
    move=> _; apply: lt_le_trans (C0 r).
    by rewrite lte_fin.
  exact: open_borel_set openT.
have finite_sum (G : {fset X}) :
    (\sum_(x <- G) (1:R)%:E)%E = (card G)%:E.
  by rewrite sumEFin big_seq_fsetE sumr_const cardT cardfE cardE -mulr_natl mulr1.
pose threshold n := [set r : Y | exists f : 'I_n.+1 -> X, injective f /\ forall i, fibre r (f i)].
have equal : [set r : Y | (c%:E < count r)%E] =
    \bigcup_(n in [set n : nat | c < (n.+1%:R:R)]) threshold n.
  apply/seteqP; split=> r.
  - move=> large.
    change (is_true (c%:E < count r)%E) in large.
    have enough : exists G : {fset X}, (forall x, x \in G -> fibre r x) /\ c < card G.
      apply: contrapT=> none.
      have bound : (count r <= c%:E)%E.
        apply: nonnegative_sum_least=> G G_in.
        rewrite finite_sum lee_fin leNgt; apply/negP=> above.
        by apply: none; exists G.
      by move: large; rewrite ltNge bound.
    have [G [G_in size]] := enough.
    have n0 : (0 < #|`G|)%N.
      have positive := le_lt_trans c_sign size.
      by move: positive; rewrite ltr0n.
    pose n := #|`G|.-1.
    have count_eq : n.+1 = #|`G| by rewrite /n prednK.
    exists n; first by rewrite /mkset count_eq.
    have arity : n.+1 = #|{: G}| by rewrite count_eq cardfE.
    pose enumerate (i : 'I_n.+1) : G := @enum_val _ (predT : pred G) (cast_ord arity i).
    pose f (i : 'I_n.+1) := val (enumerate i).
    exists f; split.
    + move=> i j eq.
      have enumerated : enumerate i = enumerate j := val_inj eq.
      have casted : cast_ord arity i = cast_ord arity j.
        exact: (@enum_val_inj _ (predT : pred G) _ _ enumerated).
      exact: (@cast_ord_inj _ _ arity i j casted).
    move=> i; exact: G_in _ (valP (enumerate i)).
  move=> [n nc [f [inj f_in]]].
  pose G := [fset f i | i : 'I_n.+1]%fset.
  have G_in x : x \in G -> fibre r x.
    by move/imfsetP=> [i _ ->]; exact: f_in i.
  have le_count := @nonnegative_sum_upper R X (fibre r) (fun _ => (1:R)%:E) G G_in.
  have card_G : #|`G| = n.+1.
    rewrite /G (@card_imfset imfset_key _ _ f _ inj) -[RHS](size_enum_ord n.+1).
    apply: perm_size; apply: uniq_perm; [exact: enum_finmem_uniq | exact: enum_uniq |].
    by move=> i; rewrite enum_finmemE ?mem_enum ?inE.
  apply: lt_le_trans _ le_count.
  by rewrite finite_sum lte_fin card_G.
rewrite equal.
apply: borel_set_countable_union; first exact: countableP.
by move=> n _; exact: (@allard_almgren_3_6_sphere_count_superlevel_borel R X S a n compact_S).
Qed.

End SphereExtendedCount.
