(** Federer (1969), 5.2.6, pp. 540–541. An inner
    ball absorbs every fixed compact support inside
    the original ball. A single smaller radius and
    its positive gap also control the regularizing
    kernels as their radii decrease to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra.
From Federer Require Import RealMetricBackground MetricPairDistance TopologicalProductMaps
  CompactMaximum CoveringFamilyUP MetricClosedBalls ExtendedRealReciprocalBounds
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_compact_inward_ball]: the use
    of compactly supported tests and smaller balls in
    Federer 5.2.6, pp. 540–541. Take a radius between
    the maximum distance on the compact set and rho. *)
Theorem elliptic_compact_inward_ball (R : realType) (X : metricType R)
    (b : X) (rho : R) (K : set X) :
  0 < rho -> compact K -> K `<=` metric_open_ball b rho ->
  exists r : R, 0 < r /\ r < rho /\ K `<=` metric_open_ball b r.
Proof.
move=> hR hK hSub.
case: (pselect (K !=set0))=> hNe.
- have hPair : continuous (fun x : X => (b,x)).
    apply: topological_pair_continuous; first exact: cst_continuous.
    by move=> x.
  have hCont : continuous (fun x : X => (mdist b x : R^o)).
    move=> x; exact: continuous_comp (hPair x) (@metric_pair_distance_continuous R X (b,x)).
  have [a [ha hMax]] := continuous_compact_maximum hNe hK hCont.
  have h0 := mdist_ge0 b a.
  have hL : mdist b a < rho := hSub a ha.
  exists ((mdist b a+rho)/2); split; first by lra.
  split; first by lra.
  move=> x hx; apply: le_lt_trans (hMax x hx) _; lra.
- exists (rho/2); split; first by rewrite divr_gt0 // ltr0n.
  split; first by lra.
  by move=> x hx; exfalso; apply: hNe; exists x.
Qed.

(** Source for [elliptic_positive_radii_decrease]: the
    regularization radii approaching zero in Federer
    5.2.6, p. 541, may be taken as positive natural
    reciprocals multiplied by any fixed small radius. *)
Theorem elliptic_positive_radii_decrease (R : realType) (s : R) :
  0 < s -> exists eps : nat -> R,
    (forall n, 0 < eps n <= s) /\
    (forall n m, (n <= m)%N -> eps m <= eps n) /\
    forall d : R, 0 < d -> exists n, forall m, (n <= m)%N -> eps m < d.
Proof.
move=> hs.
pose eps n := s*((n.+1%:R : R)^-1).
have hn n : 0 < (n.+1%:R : R) by rewrite ltr0n.
have hMono n m (hnm : (n <= m)%N) : eps m <= eps n.
  have hi : (m.+1%:R : R)^-1 <= (n.+1%:R : R)^-1.
    by rewrite lef_pV2 ?posrE ?hn // ler_nat.
  exact: (ler_wpM2l (ltW hs) hi).
exists eps; split.
- move=> n; apply/andP; split.
  + by rewrite /eps mulr_gt0 // invr_gt0.
  + have h := hMono 0%N n (leq0n n).
    by rewrite /eps /= invr1 mulr1 in h.
- split; first exact: hMono.
  move=> d hd.
  have hDs : 0 < d/s by rewrite divr_gt0.
  have [n hn'] := positive_reciprocal_nat_small hDs.
  exists n=> m hm; apply: le_lt_trans (hMono n m hm) _.
  by rewrite /eps mulrC -ltr_pdivlMr //.
Qed.

(** Source for [elliptic_euclidean_ball_interior]:
    the open balls in Federer 5.2.6, p. 540, satisfy the
    original norm-domain hypothesis of 3.1.1, p. 209. *)
Lemma elliptic_euclidean_ball_interior (R : realType) m
    (b : inner_metric_space (@euclidean_inner_productP R m)) r x :
  metric_open_ball b r x -> norm_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) (metric_open_ball b r) x.
Proof.
have hEq : metric_open_ball b r =
    [set y : R_n R m | inner_norm (@euclidean_inner_productP R m) (y-b)<r].
  apply: funext=> y; apply: propext.
  by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
rewrite hEq; exact: (@norm_open_ball_domain_interior R (R_n R m)
  (inner_norm (@euclidean_inner_productP R m))
  (inner_norm_real_norm (@euclidean_inner_productP R m)) b r x).
Qed.
