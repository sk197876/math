(** OpenAI (2026), Proposition 4.3. Choice of the
    parameter for a group of lower multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  RateComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationBudget.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation F := (@aer_signed_rate R).
Local Notation X := (@aer_iterated_exp R).
Local Notation sep := (@aer_separation_scale R).

(** Source for [aer_group_budget]: blueprint eq:ct:group-budget.
    Here D denotes the sum of the tilt and curvature measures
    on the eightfold enlargement. *)
Definition aer_group_budget (m : nat) (d C r D : R) :=
  Num.max d (C*D/r^+m).
Local Notation cost := aer_group_budget.

(** Source for [aer_group_budget_bounds]: blueprint
    eq:ct:group-budget and eq:ct:group-budget-sum. Retain the
    two separate lower bounds before summing over the cover. *)
Lemma aer_group_budget_bounds m (d C r D : R) :
  0 <= d -> 0 <= C -> 0 < r -> 0 <= D ->
  [ /\ d <= cost m d C r D, C*D <= cost m d C r D*r^+m &
    cost m d C r D*r^+m <= d*r^+m + C*D ].
Proof.
move=> dp cp rp ep.
have p := exprn_gt0 m rp.
have cd := mulr_ge0 cp ep.
split.
- by rewrite /cost le_max lexx.
- by rewrite -ler_pdivrMr // /cost le_max lexx orbT.
rewrite -ler_pdivlMr // /cost ge_max mulrDl mulfK ?gt_eqF //.
have den := divr_ge0 cd (ltW p).
by apply/andP; split; lra.
Qed.

(** Source for [aer_group_budget_sum]: blueprint
    eq:ct:group-budget-sum. The bounds for the sum of the volumes
    and for the sum of the energies may have different constants. *)
Theorem aer_group_budget_sum (I : finType) m (d C B H : R) (r D : I -> R) :
  0 <= d -> 0 <= C -> (forall i, 0 < r i) -> (forall i, 0 <= D i) ->
  \sum_i (r i)^+m <= B -> \sum_i D i <= H ->
  \sum_i (cost m d C (r i) (D i)*(r i)^+m) <= d*B + C*H.
Proof.
move=> dp cp rp ep vol mass.
apply: le_trans (lerD (ler_wpM2l dp vol) (ler_wpM2l cp mass)).
rewrite !mulr_sumr -big_split /=.
apply: ler_sum=> i _.
by have [_ _ le] := aer_group_budget_bounds m dp cp (rp i) (ep i).
Qed.

(** Source for [aer_group_parameter_range]: blueprint
    eq:ct:child-parameter. The maximum in the definition
    avoids a separate case for a restriction of zero energy. *)
Lemma aer_group_parameter_range m (C r D t b : R) :
  b/2 <= t -> C*D <= E (-b/2)*r^+m -> 0 < r ->
  b/2 <= -L (cost m (E (-t)) C r D) <= t.
Proof.
move=> bt le rp.
have p : 0 < cost m (E (-t)) C r D.
  by rewrite /cost lt_max (real_exponential_positive laws).
have step : cost m (E (-t)) C r D <= E (-(b/2)).
  rewrite /cost ge_max real_exponential_order lerN2 bt /= ler_pdivrMr
    ?exprn_gt0 // -mulNr.
  exact le.
have small : E (-t) <= cost m (E (-t)) C r D by rewrite /cost le_max lexx.
rewrite -[cost _ _ _ _ _ in leRHS](real_exponential_logarithm laws p)
  real_exponential_order in small.
rewrite -[cost _ _ _ _ _ in leLHS](real_exponential_logarithm laws p)
  real_exponential_order in step.
by apply/andP; split; lra.
Qed.

(** Source for [aer_group_parameter_rate]: blueprint
    eq:ct:child-parameter, last paragraph before eq:ct:stopping-q.
    The lower threshold for the rate is independent of the group. *)
Lemma aer_group_parameter_rate Q q (t b u : R) :
  (q <= Q)%N -> X (Q*2)%N 4 <= b/2 ->
  (L t)^+3 <= F Q (b/2) -> b/2 <= u ->
  E (-F q u) <= E (-((L t)^+3)).
Proof.
move=> qQ high root bu.
have pos : X (Q*2)%N 0 <= b/2.
  by apply: le_trans high; rewrite aer_iterated_exp_order ler0n.
rewrite real_exponential_order lerN2.
apply: (le_trans root).
exact (le_trans (@aer_signed_rate_monotone R Q _ _ pos bu)
  (@aer_signed_rate_lower_count R Q q u qQ (le_trans high bu))).
Qed.

(** Source for [aer_group_uniform_rate]: blueprint eq:ct:b-choice
    and eq:ct:child-parameter. Fix any additional lower bound A
    on the logarithm before choosing the threshold. *)
Theorem aer_group_uniform_rate Q (A : R) :
  (0 < Q)%N ->
  exists t0, 1 < t0 /\ forall t, t0 <= t ->
    [ /\ A <= L t, 1 <= L t, (L t)^+201 <= sep Q t <= t,
      X (Q*2)%N 4 <= sep Q t/2 &
      forall q u, (q <= Q)%N -> sep Q t/2 <= u ->
        E (-F q u) <= E (-((L t)^+3)) ].
Proof.
move=> qp.
have [s [s1 choice]] := @aer_separation_choice R Q 1 qp ltr01.
pose v := Num.max 1 (Num.max A (2*X (Q*2)%N 4)).
exists (Num.max s (E v)); split; first by rewrite lt_max s1.
move=> t; rewrite ge_max=> /andP[st vt].
have tp := lt_trans ltr01 (lt_le_trans s1 st).
have lo : v <= L t by rewrite -real_exponential_order (real_exponential_logarithm laws tp).
rewrite /v !ge_max in lo.
have /andP[l1 /andP[la hi]] := lo.
have [low _ f _ up] := choice t st.
have hi' : X (Q*2)%N 4 <= sep Q t/2.
  have le := le_trans (ler_eXnr (ltac:(by []) : (0 < 201)%N) l1) low.
  by lra.
have top := up t (lexx t) (ltac:(by lra)).
rewrite (real_power_one_exponent (ltW tp)) in top.
split=> //; first by apply/andP.
move=> q u qu hu.
exact (@aer_group_parameter_rate Q q t (sep Q t) u qu hi' f hu).
Qed.
End SeparationBudget.
