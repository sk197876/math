(** Federer (1969), 4.1.31, p. 390:
    every sufficiently small original ball at
    a point of an open patch
    has the same actual points on
    the two open source types. The
    radius is derived from the original
    norm-interior hypothesis, not supplied separately. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets functions reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentOpenRestrictionVariation MetricSubsetBackground
  MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_open_trace_small_ball_image]:
    the unchanged small-ball geometry underlying
    the actual orienting-field locality in
    4.1.31, p. 390, by the
    original norm topology of 1.7.1,
    p. 28. Closed-ball radii remain
    strictly positive and below the derived cap. *)
Theorem current_open_trace_small_ball_image (R : realType) n
    (W U : set (R_n R n))
    (hW : forall x,W x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) W x)
    (hWU : W `<=` U) (b : current_domain R n W) :
  exists cap : R, 0<cap /\ forall r : R,0<r->r<cap->
    @current_open_domain_inclusion R n W U hWU @`
      (@metric_closed_ball R [the metricType R of metric_subset (W : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))))] b r)=
    @metric_closed_ball R [the metricType R of metric_subset (U : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))))]
      (@current_open_domain_inclusion R n W U hWU b) r.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose inc := @current_open_domain_inclusion R n W U hWU.
have [cap [hCap hInside]] := @hW (set_val b) (set_valP b).
exists cap; split; first exact hCap.
move=> r hR hSmall; apply/seteqP; split.
- move=> z [w hw <-]; exact hw.
- move=> z hz.
  have hNorm : NX (set_val z-set_val b)<cap.
    apply: (le_lt_trans _ hSmall).
    rewrite /NX (real_seminorm_subtract hNX.1 (set_val z) (set_val b)).
    exact hz.
  have hWz : W (set_val z).
    have h := hInside (set_val z-set_val b) hNorm.
    by rewrite addrC subrK in h.
  pose w : current_domain R n W := exist _ (set_val z) (mem_set hWz).
  exists w; first exact hz.
  apply: val_inj; reflexivity.
Qed.
