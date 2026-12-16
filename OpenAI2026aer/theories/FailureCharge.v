(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    Exclusion of first failures near the centre of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureCharge.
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

(** Source for [aer_failure_charge]: blueprint ce:center, eq:ce:charge.
    Use the original ball of a failure and retain its containment
    in the fixed chart. *)
Definition aer_failure_charge :=
  forall x ell, F (x,ell) ->
    [ /\ 0 < ell, N x+ell <= L & ((c*ell^+m)%:E <= mu (U x ell))%E ].

(** Source for [aer_failure_enclosure]: blueprint ce:center, after
    eq:ce:charge. Use the actual radius of the enclosing ball. *)
Lemma aer_failure_enclosure (x : X) (ell r : R) :
  N x+ell <= r -> U x ell `<=` B 0 r.
Proof.
move=> high y near.
have tri := inner_norm_triangle hB (0-x) (x-y).
rewrite addrA subrK !sub0r !inner_normN in tri.
change (N (0-y) <= r).
apply: (le_trans _ high).
by rewrite sub0r inner_normN; exact (le_trans tri (lerD (lexx _) (ltW near))).
Qed.

Hypothesis charge : aer_failure_charge.

(** Source for [aer_failure_distance]: blueprint ce:center, after
    eq:ce:charge. The uniform initial defect bound excludes balls
    whose centres are within K times the failed scale of the origin. *)
Lemma aer_failure_distance (K eta : R) :
  0 <= K -> 0 <= eta -> eta*(K+1)^+m < c ->
  (forall r, 0 < r <= L -> (mu (B 0%R r) <= (eta*r^+m)%:E)%E) ->
  forall x ell, F (x,ell) -> K*ell < N x.
Proof.
move=> k0 e0 small bound x ell fx.
have [ep le low] := @charge x ell fx.
have rp := ltr_wpDl (inner_norm_nonnegative hB x) ep.
have step := le_trans low (le_trans (measure_mono mm (aer_failure_enclosure (lexx _)))
  (bound _ (andb_true_intro (conj rp le)))).
rewrite lee_fin in step.
rewrite ltNge; apply/negP=> near.
have high : N x+ell <= (K+1)*ell by rewrite mulrDl mul1r lerD2r.
have smallr := lerXn2r m (ltW rp) (le_trans (ltW rp) high) high.
have wrong := le_trans step (ler_wpM2l e0 smallr).
by rewrite exprMn mulrA ler_pM2r ?exprn_gt0 // leNgt small in wrong.
Qed.

(** Source for [aer_failure_radius]: blueprint ce:center,
    before eq:ce:smallfailure. Control a failed scale whose
    enlargement meets the ball of radius r. *)
Lemma aer_failure_radius (K A r : R) (x y : X) (ell : R) :
  0 <= A -> A < K -> K*ell < N x -> N y <= r -> N (x-y) <= A*ell ->
  ell <= r/(K-A) /\ N x+ell <= (1+(A+1)/(K-A))*r.
Proof.
move=> a0 ak far yr near.
have pos : 0 < K-A by rewrite subr_gt0.
have tri := inner_norm_triangle hB (x-y) y; rewrite subrK in tri.
have small : ell <= r/(K-A) by rewrite ler_pdivlMr //; nra.
split=> //.
have total : N x+ell <= r+(A+1)*ell by lra.
apply: (le_trans total).
rewrite [in leRHS]mulrDl mul1r lerD2l [in leRHS]mulrAC -mulrA.
exact (ler_wpM2l (addr_ge0 a0 ler01) small).
Qed.

End FailureCharge.
