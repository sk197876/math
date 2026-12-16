(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    The Lipschitz function associated with the first failed scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls.

From Federer Require Import CoveringFamilyUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureTent.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variable F : set (X * R).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).

(** Source for [aer_tent_values]: blueprint ce:center, eq:ce:tent.
    Include zero so that the set is nonempty even in the absence
    of failed fits. *)
Definition aer_tent_values (y : X) :=
  [set a : R | a = 0 \/ exists x ell, F (x,ell) /\ a = ell-N (x-y)].

(** Source for [aer_tent]: blueprint ce:center, eq:ce:tent. *)
Definition aer_tent (y : X) := sup (aer_tent_values y).

(** Source for [aer_influence]: blueprint ce:center, eq:ce:influence. *)
Definition aer_influence := [set y | 0 < aer_tent y].

Variable L : R.
Hypotheses (l0 : 0 <= L) (bound : forall x ell, F (x,ell) -> ell <= L).

(** Source for [aer_tent_supremum]: blueprint ce:center, eq:ce:tent. *)
Lemma aer_tent_supremum y : has_sup (aer_tent_values y).
Proof.
split; first by exists 0; left.
exists L=> t [-> | [x [ell [fx ->]]]] => //.
have nx := inner_norm_nonnegative hB (x-y); have e := bound fx; by lra.
Qed.

(** Source for [aer_tent_bounds]: blueprint ce:center, eq:ce:tent.
    Each failed scale gives a lower bound. *)
Lemma aer_tent_bounds y :
  0 <= aer_tent y /\ forall x ell, F (x,ell) -> ell-N (x-y) <= aer_tent y.
Proof.
have [_ upper] := aer_tent_supremum y.
split; first by apply: (ub_le_sup upper); left.
by move=> x ell fx; apply: (ub_le_sup upper); right; exists x, ell.
Qed.

(** Source for [aer_tent_least]: blueprint ce:center, eq:ce:tent. *)
Lemma aer_tent_least y C :
  0 <= C -> (forall x ell, F (x,ell) -> ell-N (x-y) <= C) -> aer_tent y <= C.
Proof.
move=> cp le; apply: (ge_sup (aer_tent_supremum y).1).
by move=> a [-> | [x [ell [fx ->]]]] => //; exact: le x ell fx.
Qed.

(** Source for [aer_tent_lipschitz]: blueprint ce:center,
    following eq:ce:tent. *)
Theorem aer_tent_lipschitz y z : `|aer_tent y-aer_tent z| <= N (y-z).
Proof.
have one a b : aer_tent a <= aer_tent b+N (a-b).
  apply: aer_tent_least; first exact (addr_ge0 (aer_tent_bounds b).1 (inner_norm_nonnegative _ _)).
  move=> x ell fx; have low := (aer_tent_bounds b).2 x ell fx.
  have tri := inner_norm_triangle hB (x-a) (a-b).
  rewrite addrA subrK in tri; by lra.
have first := one y z; have second := one z y.
rewrite -opprB inner_normN in second.
rewrite ler_norml; apply/andP; split.
- by rewrite -lerN2 opprK opprB lerBlDr addrC.
by rewrite lerBlDr addrC.
Qed.

(** Source for [aer_tent_witness]: blueprint ce:weights, eq:ce:witness. *)
Theorem aer_tent_witness y :
  aer_influence y -> exists x ell, F (x,ell) /\ aer_tent y/2 < ell-N (x-y).
Proof.
move=> pos.
have half : 0 < aer_tent y/2 by rewrite divr_gt0.
have [a [eqn|[x [ell [fx eqn]]]] near] := sup_adherent half (aer_tent_supremum y).
- have bad : aer_tent y - aer_tent y/2 < 0 by rewrite -eqn; exact near.
  have h : aer_tent y - aer_tent y/2 = aer_tent y/2 by field.
  by rewrite h in bad; move: (lt_trans half bad); rewrite ltxx.
exists x, ell; split=> //.
have h : aer_tent y - aer_tent y/2 = aer_tent y/2 by field.
by rewrite -eqn -h; exact near.
Qed.

(** Source for [aer_influence_balls]: blueprint ce:center,
    following eq:ce:tent. *)
Lemma aer_influence_balls y :
  aer_influence y <-> exists x ell, F (x,ell) /\ U x ell y.
Proof.
split.
- move=> pos; have [x [ell [fx near]]] := aer_tent_witness pos.
  exists x, ell; split=> //; change (N (x-y) < ell).
  have half : 0 < aer_tent y/2 by rewrite divr_gt0.
  by lra.
move=> [x [ell [fx inB]]].
apply: (lt_le_trans _ ((aer_tent_bounds y).2 x ell fx)).
by rewrite subr_gt0; exact inB.
Qed.

(** Source for [aer_tent_near_witness]: blueprint ce:weights,
    following eq:ce:witness. The required comparison is one-sided. *)
Lemma aer_tent_near_witness (y v x : X) (ell A : R) :
  aer_tent y/2 < ell-N (x-y) -> N (v-y) <= A*ell ->
  aer_tent v <= (2+A)*ell.
Proof.
move=> near close.
have d := inner_norm_nonnegative hB (x-y).
have le := le_trans (ler_norm _) (aer_tent_lipschitz v y).
have half : aer_tent y < 2*ell by lra.
rewrite mulrDl; apply: (le_trans _ (lerD (ltW half) close)).
by move: le; rewrite lerBlDr addrC.
Qed.

(** Source for [aer_influence_open]: blueprint ce:center, eq:ce:tent.
    The region of influence is a union of open balls. *)
Lemma aer_influence_open : open aer_influence.
Proof.
move=> y hy.
have [x [ell [fx iy]]] := (aer_influence_balls y).1 hy.
have op := @metric_open_ball_open R X x ell.
apply: (filterS _ (open_nbhs_nbhs (conj op iy)))=> z iz.
by apply/(aer_influence_balls z).2; exists x, ell.
Qed.
End FailureTent.
