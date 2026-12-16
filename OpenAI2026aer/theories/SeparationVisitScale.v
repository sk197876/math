(** OpenAI (2026), Proposition 4.3. Bounds for the time of a
    contact and every larger time up to the top of the mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope SeparationMesh SeparationFloor
  SeparationReach.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationVisitScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (N T b r : R).
Local Notation a := (@aer_separation_bottom R b T).
Local Notation h := (@aer_separation_mesh R T).
Local Notation d := (E (-T)).
Local Notation rho := (r/pow T (4*N)).

(** Source for [aer_separation_visit_scale]: blueprint
    eq:ct:gaussian-cells and eq:ct:small-envelope. Use
    the smaller lower bound for the scalar comparison
    and the larger one for the descendant. *)
Lemma aer_separation_visit_scale (s : R) :
  2 <= N -> 40 <= T -> 2 <= L T -> (L T)^+201 <= b -> a <= s <= rho ->
  [ /\ 0 < s, d <= s, T*s+s <= r, 20*h s*(1+T) <= s &
    [ /\ 0 < h s, 2*h s <= r, a/T^+2 <= h s, a/T^+4 <= h s & d <= h s ] ].
Proof.
move=> n2 high x2 poly /andP[lo hi].
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have ap : 0 < a := real_exponential_positive laws _.
have sp := lt_le_trans ap lo.
have [guard [mesh room]] := @aer_separation_interior R T s N r n2 high sp hi.
have child := @aer_separation_floor_child R T b s lo.
have dp := @aer_separation_floor_exp R T b t1 x2 poly.
have ts : T*s <= r by lra.
have [hp _ _ fixed] := @aer_separation_mesh_bounds R T s r a 20
  (ltac:(by lra)) (ltac:(by lra)) sp ts (ltW ap) lo.
have ds := le_trans dp fixed.
have hs : h s <= s.
  rewrite /h /aer_separation_mesh ler_pdivrMr ?exprn_gt0 //.
  exact (ler_peMr (ltW sp) (exprn_ege1 2 t1)).
by split=> //; exact (le_trans ds hs).
Qed.

(** Source for [aer_separation_top_room]: blueprint
    eq:ct:contact-envelope. *)
Lemma aer_separation_top_room :
  1 <= N -> 1 <= T -> 0 <= r <= 1 -> rho <= 1.
Proof.
move=> n1 t1 /andP[rn r1].
have tp := lt_le_trans ltr01 t1.
have pp := real_power_strictly_positive (4*N) tp.
rewrite ler_pdivrMr // mul1r.
apply: (le_trans r1).
have lg : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
rewrite (real_power_positive_base _ tp) -[leLHS](real_exponential_zero laws) real_exponential_order.
exact (mulr_ge0 (mulr_ge0 (ler0n R 4) (le_trans ler01 n1)) lg).
Qed.
End SeparationVisitScale.
