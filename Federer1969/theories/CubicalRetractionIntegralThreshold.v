(** Federer (1969), 4.2.7(2), printed p. 404, and its proof, p. 405:
    "The denial of (2) would imply [sum_i ... > k] for L^n almost all a
    in A, and L^n integration over A would yield a strict inequality
    contradicting (1)." This file supplies the two measure-theoretic
    facts used for that deduction: subadditivity of a measure over a
    finite family (2.1.2, p. 53), and the strict form of the threshold
    estimate of 2.4.12, p. 87: if phi > t >= 0 on a measurable set S
    with 0 < mu(S) < oo, then t mu(S) < int phi dmu. The strict
    inequality follows from the threshold estimate of 2.4.12 applied
    separately to the integrals over the sets S /\ {phi > t + 1/(j+1)}
    and S without it, which add up to int phi dmu (2.4.10, p. 85). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import ExtendedRealOrderTopology ExtendedRealPartial
  CountableOrderIntervals PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralSplitting
  MeasureNonnegativeThresholdBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ThresholdIntegral.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).

(** Source for [measure_finite_union_le]: subadditivity of a measure
    over the finite family (S j) for j in s, Federer 2.1.2, p. 53;
    supporting the proof of 4.2.7(2), p. 405. *)
Lemma measure_finite_union_le (J : eqType) (s : seq J) (S : J -> set X)
    (T : set X) :
  T `<=` \bigcup_(j in [set j | j \in s]) S j ->
  (mu T <= \sum_(j <- s) mu (S j))%E.
Proof.
elim: s T=> [|j s ih] T hT.
  have -> : T = set0 by apply/seteqP; split=> x // /hT [].
  by rewrite (measure_empty hm) big_nil.
rewrite big_cons.
apply: (le_trans (measure_binary_cover hm (A := S j)
  (B := \bigcup_(i in [set i | i \in s]) S i) _)).
  move=> x /hT [i]; rewrite /= in_cons=> /orP [/eqP -> hx|hi hx].
    by left.
  by right; exists i.
by apply: leeD=> //; exact: ih.
Qed.

(** Source for [measure_threshold_strict_integral]: if phi > t >= 0 on
    a mu measurable set S with 0 < mu(S) < oo, and phi is a nonnegative
    function with int phi dmu = b, then t mu(S) < b. This is the strict
    form of the estimate of Federer 2.4.12, p. 87, used in the proof of
    4.2.7(2), p. 405. *)
Lemma measure_threshold_strict_integral (S : set X)
    (phi : partial_function X (extended_real_line R)) (t : R) b :
  measure_measurable mu S -> (0 < mu S)%E -> (mu S < +oo)%E -> 0 <= t ->
  (forall x, S x ->
    exists y, partial_function_graph phi x y /\ (t%:E < y)%E) ->
  measure_almost_everywhere mu (partial_extended_nonnegative_locus phi) ->
  is_measure_integral mu phi b -> (t%:E * mu S < b)%E.
Proof.
move=> hS hS0 hSoo ht hphi hnn hI.
pose S' (j : nat) := S `&` partial_function_preimage phi
  [set y : extended_real_line R | ((t + j.+1%:R^-1)%:E < y)%E].
have hS' j : measure_measurable mu (S' j).
  apply: (measure_measurable_intersection hm hS).
  exact: (measurable_function_open_preimage hI.1
    (order_strict_upper_ray_open _)).
have hcov : S `<=` \bigcup_(j in setT) S' j.
  move=> x hx; have [y [hy hty]] := hphi x hx.
  have [j hj] : exists j : nat, ((t + j.+1%:R^-1)%:E < y)%E.
    case: y hy hty=> [r| |] hy hty //.
      by have [j hj] := ltr_add_invr hty; exists j; rewrite lte_fin.
    by exists 0%N; exact: ltry.
  by exists j=> //; split=> //; exists y.
have [j hj] : exists j, (0 < mu (S' j))%E.
  apply: contrapT=> hn.
  have h0 j : mu (S' j) = 0%E.
    apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT leNgt.
    by apply/negP=> h; apply: hn; exists j.
  have hU := measure_null_countable_union hm (countableP setT)
    (fun j _ => h0 j).
  move: hS0; rewrite lt_neqAle=> /andP [/eqP hne _]; apply: hne.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andTb -hU.
  exact: (measure_mono hm hcov).
pose d : R := j.+1%:R^-1.
have hd : 0 < d by rewrite invr_gt0 ltr0n.
have [b1 [b2 [hI1 [hI2 hb]]]] :=
  (@measure_integral_measurable_split R X mu hm (S' j) phi b (hS' j)).1 hI.
have hnnB (B : set X) : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (ext B phi)).
  apply: (measure_almost_everywhere_mono hm _ hnn)=> x [z [hz hz0]].
  case: (pselect (B x))=> hx.
    exists z; split=> //.
    by apply/partial_function_zero_extension_graph; left.
  exists 0%E; split=> //.
  by apply/partial_function_zero_extension_graph; right.
have hb1 : ((t + d)%:E * mu (S' j) <= b1)%E.
  rewrite -(measure_lower_integral_unique
    (measure_lower_integral_specification _ _) hI1.2.2).
  apply: (nonnegative_threshold_lower_integral_bound hm (hS' j) _ _
    (hnnB _)).
    by rewrite addr_ge0 // ltW.
  move=> x hx; have [_ [y [hy hy']]] := hx.
  exists y; split; last exact: ltW.
  by apply/partial_function_zero_extension_graph; left.
have hb2 : (t%:E * mu (S `\` S' j) <= b2)%E.
  rewrite -(measure_lower_integral_unique
    (measure_lower_integral_specification _ _) hI2.2.2).
  apply: (nonnegative_threshold_lower_integral_bound hm
    (measure_measurable_difference hm hS (hS' j)) ht _ (hnnB _)).
  move=> x [hx hnx]; have [y [hy hty]] := hphi x hx.
  exists y; split; last exact: ltW.
  by apply/partial_function_zero_extension_graph; left.
have hsplit : mu S = (mu (S' j) + mu (S `\` S' j))%E.
  rewrite (hS' j S); congr (mu _ + _)%E.
  by apply/seteqP; split=> x; [case|move=> h; split=> //; case: h].
have hfin (B : set X) : B `<=` S -> exists r : R, mu B = r%:E.
  move=> hB; exists (fine (mu B)); rewrite fineK // ge0_fin_numE //.
    exact: (le_lt_trans (measure_mono hm hB) hSoo).
  exact: measure_nonnegative.
have [s1 e1] := hfin (S' j) (fun x hx => hx.1).
have [s2 e2] := hfin (S `\` S' j) (fun x hx => hx.1).
move: hb; rewrite /extended_add; case: (adde_def b1 b2)=> // -[<-].
rewrite hsplit e1 e2.
rewrite e1 in hb1 hj; rewrite e2 in hb2.
apply: (lt_le_trans _ (leeD hb1 hb2)).
rewrite -!EFinM -EFinD lte_fin.
have hds : 0 < d * s1 by rewrite mulr_gt0 // -lte_fin.
have -> : (t + d) * s1 + t * s2 = t * (s1 + s2) + d * s1.
  by rewrite mulrDl mulrDr addrAC.
by rewrite ltrDl.
Qed.

End ThresholdIntegral.
