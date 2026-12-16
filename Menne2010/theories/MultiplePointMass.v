(** Menne (2010), 2.1, pp. 373–374. The mass of a positive
    Q-point is the measure with its prescribed atom weights. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP WeightedCountingMeasure
  NonnegativeSum NonnegativeSumSupport NonnegativeSumAdd.
From Menne2010 Require Import MultiplePoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section MultiplePointMass.
Variables (R : realType) (V : choiceType) (Q : nat).

Definition menne_multiple_point_mass (A : menne_qpoint V Q) :
    set V -> \bar R :=
  weighted_counting_measure (fun y => (menne_multiplicity A y)%:R%:E).

Lemma menne_multiple_point_mass_is_measure (A : menne_qpoint V Q) :
  is_measure (menne_multiple_point_mass A).
Proof.
by apply: weighted_counting_measure_is_measure=> y; rewrite lee_fin ler0n.
Qed.

Lemma menne_multiple_point_mass_atom (A : menne_qpoint V Q) y :
  menne_multiple_point_mass A [set y] = (menne_multiplicity A y)%:R%:E.
Proof.
rewrite /menne_multiple_point_mass weighted_counting_measure_sum.
by rewrite nonnegative_sum_singleton // lee_fin ler0n.
Qed.

Local Lemma multiple_point_mass_list (a : seq V) (E : set V) :
  nonnegative_sum E (fun y => (count_mem y a)%:R%:E)
  = (\sum_(x <- a) (if `[<E x>] then 1 else 0) : \bar R).
Proof.
elim: a=> [|x a ih].
- rewrite big_nil; apply: nonnegative_sum_zero=> y _.
  by rewrite /= mulr0n.
- have decomposition y :
      ((count_mem y (x :: a))%:R%:E : \bar R)
      = (x == y)%:R%:E + (count_mem y a)%:R%:E.
    by rewrite /= natrD.
  have singleton :
      nonnegative_sum E (fun y => (x == y)%:R%:E)
      = (if `[<E x>] then 1 else 0 : \bar R).
    case: asboolP=> [hx|hx].
    + have nonneg : 0 <= ((x == x)%:R%:E : \bar R) by rewrite lee_fin ler0n.
      have zero y : E y -> y != x -> ((x == y)%:R%:E : \bar R) = 0.
        by move=> _; rewrite eq_sym=> /negPf ->; rewrite mulr0n.
      by rewrite (@nonnegative_sum_single_support R V E
        (fun y => (x == y)%:R%:E) x hx nonneg zero) eqxx.
    + apply: nonnegative_sum_zero=> y hy.
      have distinct : x != y by apply/eqP=> eq; apply: hx; rewrite eq.
      by rewrite (negPf distinct) mulr0n.
  rewrite (nonnegative_sum_ext (fun y _ => decomposition y)) nonnegative_sum_add
    ?singleton ?ih ?big_cons //.
  all: by move=> y _; rewrite lee_fin ler0n.
Qed.

Theorem menne_multiple_point_massE (a : Q.-tuple V) (E : set V) :
  menne_multiple_point_mass (menne_qpoint_of_tuple a) E
    = \sum_i (if `[<E (tnth a i)>] then 1 else 0).
Proof.
rewrite /menne_multiple_point_mass weighted_counting_measure_sum.
by rewrite multiple_point_mass_list big_tuple.
Qed.

Lemma menne_multiple_point_mass_total (A : menne_qpoint V Q) :
  menne_multiple_point_mass A setT = Q%:R%:E.
Proof.
have [a <-] := menne_qpoint_tuple_exists A.
rewrite menne_multiple_point_massE.
under eq_bigr do rewrite (asboolT I).
change (\sum_(i : 'I_Q) (1 : R)%:E = Q%:R%:E).
by rewrite sumEFin sumr_const card_ord.
Qed.

End MultiplePointMass.
