(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    The failed scales and the function t at a point of zero defect density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From OpenAI2026aer Require Import FailureCharge FailureTent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallFailures.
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

(** Source for [aer_failure_bound]: blueprint ce:center,
    eq:ce:charge. Each failed scale fits in the fixed chart. *)
Lemma aer_failure_bound x ell : F (x,ell) -> ell <= L.
Proof.
move=> fx; have [_ le _] := @charge x ell fx.
exact (le_trans (ler_wpDl (inner_norm_nonnegative hB x) (lexx _)) le).
Qed.

(** Source for [aer_tent_origin]: blueprint ce:center, eq:ce:influence.
    Exclude a positive contribution at the origin by the uniform
    estimate on the initial defect. *)
Theorem aer_tent_origin : tent 0 = 0.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (aer_tent_least (ltW lp) aer_failure_bound (lexx _))=> x ell fx.
  have far := aer_failure_distance mm charge (le_trans ler01 (ltW k1)) e0 small initial fx.
  have [ep _ _] := @charge x ell fx.
  rewrite subr0 subr_le0; exact (le_trans (ler_peMl (ltW ep) (ltW k1)) (ltW far)).
exact (aer_tent_bounds (ltW lp) aer_failure_bound 0).1.
Qed.

(** Source for [aer_small_failures]: blueprint ce:center,
    eq:ce:smallfailure. Use the uniform defect estimate to enclose
    a meeting ball and then apply the density limit on the enclosure. *)
Theorem aer_small_failures (A e : R) :
  0 <= A < K -> 0 < e -> exists d, 0 < d /\
  forall r, 0 < r <= d -> forall x ell y,
    F (x,ell) -> N y <= r -> N (x-y) <= A*ell -> ell < e*r.
Proof.
move=> /andP[a0 ak] ep.
pose C := 1+(A+1)/(K-A).
have pos : 0 < C by rewrite /C addr_gt0 // divr_gt0 ?subr_gt0 ?ltr_wpDl.
pose gamma := c*e^+m/2/C^+m.
have prod := mulr_gt0 cp (exprn_gt0 m ep).
have gp : 0 < gamma by rewrite /gamma !divr_gt0 ?exprn_gt0.
have [delta [dp bound]] := vanish gp.
exists (delta/C); split; first by rewrite divr_gt0.
move=> r /andP[rp rd] x ell y fx yr near.
have [xp _ low] := @charge x ell fx.
have far := aer_failure_distance mm charge (le_trans ler01 (ltW k1)) e0 small initial fx.
have [_ upper] := aer_failure_radius a0 ak far yr near.
have large : 0 < C*r <= delta.
  by rewrite mulr_gt0 //= mulrC -ler_pdivlMr.
have high := le_trans low (le_trans (measure_mono mm (aer_failure_enclosure upper))
  (bound _ large)).
have same : gamma*(C*r)^+m = (c*e^+m/2)*r^+m.
  by rewrite /gamma exprMn mulrA divfK ?(gt_eqF (exprn_gt0 m pos)).
rewrite lee_fin same in high.
rewrite ltNge; apply/negP=> rev.
have le := lerXn2r m (ltW (mulr_gt0 ep rp)) (ltW xp) rev.
have wrong := le_trans (ler_wpM2l (ltW cp) le) high.
rewrite exprMn mulrA ler_pM2r ?exprn_gt0 // in wrong.
have h : c*e^+m/2 < c*e^+m by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
by move: wrong; rewrite leNgt h.
Qed.

(** Source for [aer_tent_small]: blueprint ce:center,
    eq:ce:influence. This is the uniform form of the second limit
    in the statement. *)
Theorem aer_tent_small (e : R) :
  0 < e -> exists d, 0 < d /\
    forall r, 0 < r <= d -> forall y, N y <= r -> tent y <= e*r.
Proof.
move=> ep.
have [d [dp near]] := aer_small_failures (andb_true_intro (conj ler01 k1)) ep.
exists d; split=> // r rr y yr.
have er := mulr_gt0 ep (andP rr).1.
apply: (aer_tent_least (ltW lp) aer_failure_bound (ltW er))=> x ell fx.
case: (leP (N (x-y)) ell)=> le; last first.
  by apply: (le_trans _ (ltW er)); rewrite subr_le0 ltW.
have hit : N (x-y) <= 1*ell by rewrite mul1r.
have high := near r rr x ell y fx yr hit.
have nx := inner_norm_nonnegative hB (x-y).
by rewrite lerBlDr; exact (le_trans (ltW high) (ler_wpDr nx (lexx _))).
Qed.

End SmallFailures.
