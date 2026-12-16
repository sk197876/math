(** Menne (2012), Lemma 6.3, p. 38. Sum the local norms over the
    finite covering using the bounds on its multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealPower RealPowerSumBound RealPowerSuccessor RealPowerPositiveBaseIterate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationCoverNorm.
Variables (R : realType) (I : finType).
Variables (q s xi N A B U V W : R).
Variables (f g h : I -> R).
Local Notation pow := real_power.

Local Lemma power_sum_promote (a : R) (u : I -> R) (p : R) :
  0 < p -> p <= q -> 0 <= a -> 0 <= N -> (forall i, 0 <= u i <= a) ->
  \sum_i pow (u i) p <= N*pow a p -> \sum_i pow (u i) q <= N*pow a q.
Proof.
move=> p0 pq a0 N0 bounded covered.
case: (ltP p q)=> [pq'|qp].
2: have same : p = q by apply/eqP; rewrite eq_le pq qp.
2: by rewrite same in covered.
have gap : 0 < q-p by rewrite subr_gt0.
have expand (x : R) : 0 <= x -> pow x q = pow x p*pow x (q-p).
  move=> x0.
  case: (eqVneq x 0)=> [->|notzero].
  - have q0 := lt_trans p0 pq'.
    by rewrite !real_power_zero_base ?gt_eqF // mulr0.
  have x_pos : 0 < x by rewrite lt_def notzero x0.
  rewrite -real_power_add_exponents_positive //; congr (pow x _); ring.
have partial : \sum_i pow (u i) q <= \sum_i (pow (u i) p*pow a (q-p)).
  apply: ler_sum=> i _; have /andP[positive upper] := bounded i.
  rewrite (expand _ positive).
  exact: (@ler_wpM2l R (pow (u i) p) (real_power_nonnegative _ _) _ _
    (@real_power_monotone R _ _ _ positive upper gap)).
rewrite -mulr_suml in partial.
have bound := ler_wpM2r (real_power_nonnegative a (q-p)) covered.
by rewrite -mulrA -(expand a a0) in bound; exact: le_trans partial bound.
Qed.

Local Lemma power_add_order (p a b : R) :
  1 <= p -> 0 <= a -> 0 <= b -> pow a p+pow b p <= pow (a+b) p.
Proof.
move=> p1 a0 b0.
case: (ltP 1 p)=> [p_more|p_one].
2: have same : p = 1 by apply/eqP; rewrite eq_le p1 p_one.
2: by rewrite same !real_power_one_exponent ?addr_ge0.
have exp0 : 0 < p-1 by rewrite subr_gt0.
have expand (x : R) : 0 <= x -> pow x p = x*pow x (p-1).
  move=> x0.
  have value := @real_power_positive_successor R x (p-1) x0 exp0.
  by rewrite subrK mulrC in value.
rewrite !expand ?addr_ge0 // mulrDl.
apply: lerD; apply: ler_wpM2l=> //;
  apply: real_power_monotone=> //; [by rewrite lerDl|by rewrite lerDr].
Qed.

Theorem menne_6_3_cover_norm_bound :
  1 <= s <= q -> 1 <= xi <= q -> 1 <= N -> 0 <= A -> 0 <= B -> 0 <= U -> 0 <= V -> 0 <= W ->
  (forall i, 0 <= f i /\ 0 <= g i <= V /\ 0 <= h i <= W) ->
  (forall i, f i <= A*g i+B*h i) ->
  pow U q <= \sum_i pow (f i) q ->
  \sum_i pow (g i) s <= N*pow V s -> \sum_i pow (h i) xi <= N*pow W xi ->
  U <= 2*N*(A*V+B*W).
Proof.
move=> /andP[s1 sq] /andP[xi1 xiq] N1 A0 B0 U0 V0 W0 ranges local cover gradient lower.
have q1 := le_trans s1 sq.
have q0 := lt_le_trans ltr01 q1.
have N0 := le_trans ler01 N1.
have s0 := lt_le_trans ltr01 s1.
have xi0 := lt_le_trans ltr01 xi1.
have gradient' := power_sum_promote s0 sq V0 N0 (fun i => (ranges i).2.1) gradient.
have lower' := power_sum_promote xi0 xiq W0 N0 (fun i => (ranges i).2.2) lower.
have point i : pow (f i) q <= pow 2 q * (pow A q*pow (g i) q+pow B q*pow (h i) q).
  have [f0 [/andP[g0 _] /andP[h0 _]]] := ranges i.
  apply: le_trans (@real_power_monotone R _ _ _ f0 (local i) q0) _.
  have estimate := @real_power_sum_bound R q (A*g i) (B*h i) q0 (mulr_ge0 A0 g0) (mulr_ge0 B0 h0).
  by rewrite !real_power_product // in estimate.
have from_local : \sum_i pow (f i) q <= pow 2 q*N*(pow (A*V) q+pow (B*W) q).
  have sum : \sum_i pow (f i) q <=
      \sum_i pow 2 q*(pow A q*pow (g i) q+pow B q*pow (h i) q).
    by apply: ler_sum=> i _; exact: point.
  rewrite -mulr_sumr big_split -!mulr_sumr in sum.
  apply: le_trans sum _.
  have compare := ler_wpM2l (real_power_nonnegative 2 q)
    (lerD (ler_wpM2l (real_power_nonnegative A q) gradient')
      (ler_wpM2l (real_power_nonnegative B q) lower')).
  have regroup : pow 2 q*(pow A q*(N*pow V q)+pow B q*(N*pow W q)) =
      pow 2 q*N*(pow (A*V) q+pow (B*W) q).
    rewrite !real_power_product //; ring.
  by rewrite regroup in compare.
have N_le : N <= pow N q.
  case: (ltP 1 q)=> [q_more|q_le].
  - have exp0 : 0 < q-1 by rewrite subr_gt0.
    have power_ge1 : 1 <= pow N (q-1).
      rewrite -[leLHS](real_power_one_base (q-1)).
      exact: (@real_power_monotone R 1 N (q-1) ler01 N1 exp0).
    have value := @real_power_positive_successor R N (q-1) N0 exp0.
    rewrite subrK in value.
    by have weighted := ler_wpM2r N0 power_ge1; rewrite mul1r -value in weighted.
  have same : q = 1 by apply/eqP; rewrite eq_le q_le q1.
  by rewrite same real_power_one_exponent.
have value0 := mulr_ge0 A0 V0.
have lower0 := mulr_ge0 B0 W0.
have sum0 := addr_ge0 value0 lower0.
have two0 := @ler0n R 2.
have expo : pow U q <= pow (2*N*(A*V+B*W)) q.
  apply: le_trans (le_trans cover from_local) _.
  rewrite (@real_power_product R (2*N) (A*V+B*W) q (mulr_ge0 two0 N0) sum0)
    (@real_power_product R 2 N q two0 N0) -!mulrA.
  apply: (@ler_wpM2l R (pow 2 q) (real_power_nonnegative 2 q)).
  have total0 := addr_ge0 (real_power_nonnegative (A*V) q) (real_power_nonnegative (B*W) q).
  apply: le_trans (ler_wpM2r total0 N_le) _.
  exact: (ler_wpM2l (real_power_nonnegative N q) (power_add_order q1 value0 lower0)).
have nonnegative := mulr_ge0 (mulr_ge0 two0 N0) sum0.
by move: expo; rewrite (@real_power_order_embedding R _ _ q U0 nonnegative q0).
Qed.

End InterpolationCoverNorm.
