(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    The volume density of the region of influence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From OpenAI2026aer Require Import FailureCharge FailureTent.
From OpenAI2026aer Require Import ChargedCover SmallFailures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfluenceVolume.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variable F : set (X * R).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Variables (c L : R).
Variables (K eta : R).
Hypotheses (charge : aer_failure_charge F mu c L)
  (cp : 0 < c) (lp : 0 < L) (k1 : 1 < K) (e0 : 0 <= eta)
  (small : eta*(K+1)^+m < c)
  (initial : forall r, 0 < r <= L -> (mu (B 0%R r) <= (eta*r^+m)%:E)%E)
  (vanish : forall e, 0 < e -> exists d, 0 < d /\
    forall r, 0 < r <= d -> (mu (B 0%R r) <= (e*r^+m)%:E)%E).
Local Notation tent := (aer_tent F).
Variable vol : set X -> \bar R.
Hypotheses (mv : is_measure vol) (meas : forall x r, measure_measurable mu (B x r)).
Variable D : R.
Hypotheses (dp : 0 < D)
  (growth : forall x r, 0 < r -> (vol (B x r) <= (D*r^+m)%:E)%E).
Local Notation area r := (vol (aer_influence F `&` B 0%R r)).
Local Notation Q := (D*5^+m/(c/2^+m)).

(** Source for [aer_influence_cover]: blueprint ce:center,
    following eq:ce:smallfailure. Centre a closed ball of radius
    twice the failed scale at the covered point. It contains the
    whole original failure ball. *)
Lemma aer_influence_cover (r : R) :
  (forall x ell y, F (x,ell) -> N y <= r -> N (x-y) < ell -> 2*ell <= r) ->
  (area r <= Q%:E * mu (B 0%R (2*r)%R))%E.
Proof.
move=> smallr.
have pc := divr_gt0 cp (exprn_gt0 m (ltr0n R 2)).
apply: (@aer_charged_cover R m mu vol mm mv meas D (ltW dp) growth _ _ _ r pc).
move=> y [hy by0].
have yr : N y <= r by move: by0; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have [x [ell [fx near]]] :=
  (aer_influence_balls (ltW lp) (@aer_failure_bound R m F mu c L charge) y).1 hy.
have [ep _ low] := @charge x ell fx.
have hit : N (x-y) < ell := near.
have e2 := smallr x ell y fx yr hit.
exists (2*ell); split.
- by rewrite (mulr_gt0 (ltr0n R 2) ep) e2.
- move=> z cz; have tri := metric_triangle (0 : X) y z.
  change (mdist (0 : X) z <= 2*r).
  rewrite mulr_natl mulr2n.
  exact (le_trans tri (lerD by0 (le_trans cz e2))).
have sub : U x ell `<=` B y (2*ell).
  move=> z uz; have xy : mdist y x < ell by rewrite inner_metric_distanceE -opprB inner_normN.
  change (mdist y z <= 2*ell); rewrite mulr_natl mulr2n.
  exact (le_trans (metric_triangle y x z) (lerD (ltW xy) (ltW uz))).
rewrite exprMn mulrA divfK ?(gt_eqF (exprn_gt0 m (ltr0n R 2))) //.
exact (le_trans low (measure_mono mm sub)).
Qed.

(** Source for [aer_influence_density]: blueprint ce:center,
    eq:ce:influence. The defect on the enclosing ball has zero
    density, with no change to the original choice of eta. *)
Theorem aer_influence_density (e : R) :
  0 < e -> exists d, 0 < d /\
    forall r, 0 < r <= d -> (area r <= (e*r^+m)%:E)%E.
Proof.
move=> ep.
have two : 0 < (2:R) by rewrite ltr0n.
have pm := exprn_gt0 m two.
have qp : 0 < Q := divr_gt0 (mulr_gt0 dp (exprn_gt0 m (ltr0n R 5))) (divr_gt0 cp pm).
have [d [td scales]] := aer_small_failures mm charge cp k1 e0 small initial vanish
  (andb_true_intro (conj ler01 k1)) (divr_gt0 ltr01 two).
have [b [bp bd]] := vanish (divr_gt0 (divr_gt0 ep qp) pm).
exists (Num.min d (b/2)); split; first by rewrite lt_min td divr_gt0.
move=> r; rewrite le_min=> /andP[rp /andP[rd rb]].
have bound : 0 < 2*r <= b by rewrite (mulr_gt0 two rp) /= mulrC -ler_pdivlMr.
have near x ell y : F (x,ell) -> N y <= r -> N (x-y) < ell -> 2*ell <= r.
  move=> fx yr hit; have le : N (x-y) <= 1*ell by rewrite mul1r ltW.
  have hi := scales r (andb_true_intro (conj rp rd)) x ell y fx yr le.
  by move: (ltW hi); rewrite mul1r mulrC ler_pdivlMr // [2*ell]mulrC.
have q0 : (0 <= Q%:E)%E by rewrite lee_fin ltW.
apply: (le_trans (aer_influence_cover near) (le_trans (lee_wpmul2l q0 (bd _ bound)) _)).
rewrite -EFinM lee_fin exprMn [e/Q/2^+m*_]mulrA divfK ?(gt_eqF pm) //.
by rewrite mulrA [Q*_]mulrC divfK ?(gt_eqF qp).
Qed.

End InfluenceVolume.
