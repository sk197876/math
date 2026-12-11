(** Federer (1969), 5.2.1, p. 532. Hölder's condition uses the least
    nonnegative extended-real bound on the distance quotients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealPower ExtendedSupremumUP ExtendedSupremumSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderConstant.
Variable R : realType.
Variables X Y : metricType R.
Variables (U : set X) (f : X -> Y) (delta : R).

(** Source for [holder_quotients]: Federer 5.2.1, p. 532,
    the distance ratios for distinct points in the domain, with zero
    included for an empty or singleton domain. *)
Definition holder_quotients : set R :=
  [set 0] `|` [set q | exists x y, U x /\ U y /\ x != y /\
      q = mdist (f x) (f y) / real_power (mdist x y) delta].

(** Source for [holder_quotients_nonempty]: Federer 5.2.1, p. 532,
    the least bound must be nonnegative even on an empty domain. *)
Lemma holder_quotients_nonempty : holder_quotients !=set0.
Proof. by exists 0; left. Qed.

(** Source for [holder_constant]: Federer 5.2.1, p. 532,
    the least nonnegative extended-real Hölder constant. *)
Definition holder_constant : \bar R := ExtendedSupremum.value holder_quotients_nonempty.

(** Source for [holder_constant_specification]: Federer 5.2.1, p. 532,
    every quotient is below the least admissible bound. *)
Lemma holder_constant_specification : is_extended_supremum holder_quotients holder_constant.
Proof. exact: ExtendedSupremum.laws. Qed.

(** Source for [is_holder_bound]: Federer 5.2.1, p. 532,
    the distance estimate with a finite nonnegative bound. *)
Definition is_holder_bound (c : R) :=
  0 <= c /\ forall x y, U x -> U y ->
    mdist (f x) (f y) <= c * real_power (mdist x y) delta.

(** Source for [holder_constant_nonnegative]: Federer 5.2.1, p. 532,
    the left endpoint of the range of the admissible bound. *)
Lemma holder_constant_nonnegative : (0 <= holder_constant)%E.
Proof.
apply: (extended_supremum_nonnegative holder_constant_specification).
by exists 0; split; [left | rewrite lexx].
Qed.

(** Source for [holder_constant_least_finite]: Federer 5.2.1, p. 532,
    the least bound lies below every finite admissible constant. *)
Lemma holder_constant_least_finite c :
  is_holder_bound c -> (holder_constant <= c%:E)%E.
Proof.
move=> [hc h]; apply: (extended_supremum_least holder_constant_specification).
move=> q [->|[x [y [hx [hy [hxy ->]]]]]]; first by rewrite lee_fin.
have hp : 0 < real_power (mdist x y) delta.
  apply: real_power_strictly_positive.
  by rewrite mdist_gt0.
by rewrite lee_fin (@ler_pdivrMr R _ _ _ hp); apply: h.
Qed.

(** Source for [holder_constant_finite_bound]: Federer 5.2.1, p. 532,
    the finite upper bound on the constant is equivalent to the distance
    estimate on every pair of domain points. *)
Lemma holder_constant_finite_bound c :
  (holder_constant <= c%:E)%E -> is_holder_bound c.
Proof.
move=> h; split.
  have := le_trans holder_constant_nonnegative h.
  by rewrite lee_fin.
move=> x y hx hy; have [->|hxy] := eqVneq x y.
  rewrite mdistxx; apply: mulr_ge0; last exact: real_power_nonnegative.
  have := le_trans holder_constant_nonnegative h.
  by rewrite lee_fin.
have hp : 0 < real_power (mdist x y) delta.
  apply: real_power_strictly_positive.
  by rewrite mdist_gt0.
rewrite -(@ler_pdivrMr R _ _ _ hp) -lee_fin.
apply: le_trans h.
apply: (extended_supremum_upper holder_constant_specification).
right; by exists x, y.
Qed.

(** Source for [satisfies_holder_condition]: Federer 5.2.1, p. 532,
    the function satisfies a Hölder condition when the least bound is finite. *)
Definition satisfies_holder_condition : Prop := (holder_constant < +oo)%E.

End HolderConstant.
