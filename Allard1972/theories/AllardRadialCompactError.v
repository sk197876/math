(** Allard (1972), proof of 5.1(1), p. 445.
    A uniform profile error on a fixed compact set
    gives the corresponding bound for its integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import CompactSupportFunctionUP CompactSupportFunctionLattice
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity.
From Allard Require Import AllardWeakTopology AllardMeasureDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem allard_radon_compact_value_bound (R : realType) (X : topologicalType)
    (mu : set X -> \bar R) (K : set X) (f : X -> R) (e : R) :
  is_measure mu -> is_radon_measure mu -> compact K ->
  compactly_supported_continuous_functions f ->
  0 <= e -> (forall x, `|f x| <= e) -> (forall x, ~ K x -> f x = 0) ->
  `|radon_value mu f| <= e * fine (mu K).
Proof.
move=> measure_mu radon_mu compact_K compact_f nonnegative_e bound_f off_K.
have measurable_K := radon_compact_measurable measure_mu radon_mu compact_K.
have finite_K : mu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu K)).
  exact: (@radon_compact_finite R X mu radon_mu K compact_K).
have upper (g : X -> R) : compactly_supported_continuous_functions g ->
    (forall x, g x <= e) -> (forall x, ~ K x -> g x = 0) ->
    radon_value mu g <= e * fine (mu K).
  move=> compact_g bound_g off_g.
  have nonpositive_off x : ~ K x -> g x <= 0 by move=> hx; rewrite (off_g x hx).
  have f_le := @radon_value_le_measure R X mu measure_mu radon_mu g K e
    compact_g measurable_K nonnegative_e bound_g nonpositive_off.
  by move: f_le; rewrite -(fineK finite_K) -EFinM lee_fin.
have upper_f : radon_value mu f <= e * fine (mu K).
  apply: (upper f compact_f _ off_K)=> x.
  by move: (bound_f x); rewrite ler_norml=> /andP [_ h].
have lower_f : -radon_value mu f <= e * fine (mu K).
  pose g x := (-1 : R)*f x.
  have compact_g := compactly_supported_real_scale (-1 : R) compact_f.
  have value_g : radon_value mu g = -radon_value mu f.
    by rewrite /g (@radon_value_scale R X mu (-1) f measure_mu radon_mu compact_f) mulN1r.
  rewrite -value_g; apply: (upper g compact_g).
  - move=> x; rewrite /g mulN1r lerNl.
    by move: (bound_f x); rewrite ler_norml=> /andP [h _].
  - by move=> x hx; rewrite /g (off_K x hx) mulr0.
by rewrite ler_norml lerNl lower_f upper_f.
Qed.
