(** OpenAI (2026), Proposition 7.3. A partition of unity at one scale *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom CoordinateProjection
  InnerNorm InnerMetric InnerNormInequalities FiniteCoordinates RealMetricBackground
  MetricClosedBalls CoveringFamilyUP TruncatedComplementDistanceUP
  TruncatedComplementDistanceSealed OpenCoverClearanceUP OpenCoverClearanceSealed
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionOverlapNeighborhood.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedCover.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation N := (inner_norm hA).
Local Notation ob := (@metric_open_ball R X).
Variable r : R.


(** Source for [aer_glued_cover]: blueprint ce:center, the
    covering in the proof of Proposition 7.3. We use successive
    dyadic radii and a uniform cover at each radius. *)
Definition aer_glued_cover : set (set X) := [set ob x (r/16) | x in setT].
Local Notation Phi := aer_glued_cover.
Local Notation U := (\bigcup_(A in Phi) A).
Local Notation h := (federer_cover_radius Phi).
Local Notation rho := (OpenCoverClearance.value Phi).

(** Source for [aer_glued_cover_open]: blueprint ce:center.
    All members are open balls. *)
Lemma aer_glued_cover_open : forall A, Phi A -> open A.
Proof. by move=> _ [x _ <-]; exact (@metric_open_ball_open R X x (r/16)). Qed.

(** Source for [aer_glued_cover_union]: blueprint ce:center.
    Use the whole plane to avoid a dependence of the derivatives
    on the distance to the boundary of the comparison graph. *)
Lemma aer_glued_cover_union : 0 < r -> U = setT.
Proof.
move=> rp; apply/seteqP; split=> // x _.
exists (ob x (r/16)); first by exists x.
by rewrite /metric_open_ball /= mdistxx divr_gt0.
Qed.

Hypotheses (mp : (0 < m)%N) (small : 0 < r <= 1).

(** Source for [aer_glued_cover_radius]: blueprint ce:center,
    derivative bounds on the partition. Apply both clearance
    inequalities of Federer (1969), 3.1.13. *)
Lemma aer_glued_cover_radius x : r/320 <= h x <= r/160.
Proof.
have /andP[rp r1] := small.
have lo : r/16 <= rho x.
  have hit : Phi (ob x (r/16)) by exists x.
  apply: le_trans _ (open_cover_clearance_upper (OpenCoverClearance.laws Phi) x hit).
  apply: (truncated_complement_distance_greatest (TruncatedComplementDistance.laws _)).
  - by lra.
  by move=> y hy; rewrite leNgt; apply/negP.
have hi : rho x <= r/8.
  apply: (open_cover_clearance_least (OpenCoverClearance.laws Phi)); first by lra.
  move=> _ [a _ <-].
  pose v := @coordinate_basis R m (Ordinal mp).
  have unit : N v = 1.
    apply: (inner_norm_value _ ler01).
    by rewrite /v euclidean_inner_basis /coordinate_basis ffunE eqxx expr1n.
  pose y := x + (r/8) *: v.
  have step : mdist x y = r/8.
    by rewrite metric_sym inner_metric_distanceE /y addrAC subrr add0r inner_normZ
      (gtr0_norm (ltac:(by rewrite divr_gt0) : 0 < r/8)) unit mulr1.
  have d z (oz : ~ ob a (r/16) z) :=
    truncated_complement_distance_lower (TruncatedComplementDistance.laws (ob a (r/16))) x oz.
  case: (pselect (ob a (r/16) x))=> ax.
  - have away : ~ ob a (r/16) y.
      rewrite /metric_open_ball /= in ax *.
      move=> ay; have tri := metric_triangle x a y.
      rewrite step (metric_sym x a) in tri; by lra.
    by rewrite -[in leRHS]step; exact (d _ away).
  by have := d _ ax; rewrite mdistxx; lra.
rewrite /federer_cover_radius; apply/andP; by split; lra.
Qed.

(** Source for [aer_glued_cover_overlap]: blueprint ce:center,
    the overlap room for adjacent scales. A centre whose bump
    contributes near x is within one eighth of the scale. *)
Theorem aer_glued_cover_overlap (S : set X) (x s : X) :
  lipschitz_radius_overlap S h 10 10 x s -> N (s-x) <= r/8.
Proof.
move=> [_ [z [hx hs]]].
have cap y := (andP (aer_glued_cover_radius y)).2.
have tri := metric_triangle s z x.
rewrite (metric_sym z x) [mdist s x]inner_metric_distanceE in tri.
change (is_true (mdist x z <= 10*h x)) in hx.
change (is_true (mdist s z <= 10*h s)) in hs.
by move: (cap x) (cap s); lra.
Qed.
End GluedCover.
