(** Federer (1969), 4.3.10, pp. 447–448: the two endpoints
    of the diameter lie in the midpoint ball. Inside the
    open target, the compact midpoint ball has room for
    a common positive increase of radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology lra.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanNormClosedBalls
  MetricClosedBalls MetricOpenThickening MetricCompactNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderMidpointBalls.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M] y r).
Local Notation c a b := ((2:R)^-1 *: (a+b)).
Local Notation r a b := (N (a-b)/2).

Local Lemma slice_holder_midpoint_twice (x : M) : c x x = x.
Proof.
by rewrite -mulr2n -scaler_nat scalerA mulVf ?pnatr_eq0 // scale1r.
Qed.

(** Source for [slice_holder_midpoint_ball_endpoints]: the
    definition of c and r at the start of the proof of
    Federer 4.3.10, p. 447. *)
Lemma slice_holder_midpoint_ball_endpoints (a b : M) :
  B (c a b) (r a b) a /\ B (c a b) (r a b) b.
Proof.
have hA : c a b-a = (2:R)^-1 *: (b-a).
  rewrite -[a in _-a = _](slice_holder_midpoint_twice a) -scalerBr.
  by rewrite opprD addrACA subrr add0r.
have hB : c a b-b = (2:R)^-1 *: (a-b).
  rewrite -[b in _-b = _](slice_holder_midpoint_twice b) -scalerBr.
  by rewrite (addrC a b) opprD addrACA subrr add0r.
change (is_true (N (c a b-a) <= r a b) /\ is_true (N (c a b-b) <= r a b)).
by rewrite hA hB !(real_seminorm_scale hN.1) ger0_norm ?invr_ge0 ?ler0n //
  (real_seminorm_subtract hN.1 b a) (mulrC 2^-1) lexx.
Qed.

(** Source for [slice_holder_midpoint_ball_local]: the local
    ball control used in the compact-subset continuity argument
    of Federer 4.3.10, p. 448. *)
Lemma slice_holder_midpoint_ball_local (y a b : M) (q rho : R) :
  B y q a -> B y q b ->
  B (c a b) (r a b+rho) `<=` B y (q+q+rho).
Proof.
move=> ha hb w hw.
change (is_true (N (y-a) <= q)) in ha.
change (is_true (N (y-b) <= q)) in hb.
change (is_true (N (c a b-w) <= r a b+rho)) in hw.
change (is_true (N (y-w) <= q+q+rho)).
have hAB : N (a-b) <= q+q.
  have h := real_seminorm_triangle hN.1 (a-y) (y-b).
  rewrite addrA subrK (real_seminorm_subtract hN.1 a y) in h.
  exact: le_trans h (lerD ha hb).
have hR : r a b <= q by rewrite ler_pdivrMr ?ltr0n //; lra.
have hMid : y-c a b = (2:R)^-1 *: ((y-a)+(y-b)).
  by rewrite -[y in y-_ = _](slice_holder_midpoint_twice y) -scalerBr opprD addrACA.
have hC : N (y-c a b) <= q.
  rewrite hMid (real_seminorm_scale hN.1) ger0_norm ?invr_ge0 ?ler0n //.
  apply: le_trans (ler_wpM2l _ (le_trans (real_seminorm_triangle hN.1 _ _) (lerD ha hb))) _;
    first by rewrite invr_ge0 ler0n.
  have -> : q+q = q*2 by lra.
  by rewrite mulrC mulfK ?pnatr_eq0.
have h := real_seminorm_triangle hN.1 (y-c a b) (c a b-w).
rewrite addrA subrK in h.
have := le_trans h (lerD hC hw).
lra.
Qed.

(** Source for [slice_holder_midpoint_ball_margin]: the
    positive allowance for rho in Federer 4.3.10, p. 447.
    Apply compactness to B(c,r) and project points of the
    enlarged ball radially back to that ball. *)
Lemma slice_holder_midpoint_ball_margin (V : set M) (y : M) (q : R) :
  open V -> 0 <= q -> B y q `<=` V ->
  exists d : R, 0 < d /\ forall rho, 0 <= rho -> rho < d ->
    B y (q+rho) `<=` V.
Proof.
move=> hV hq hB.
have [d [hd hD]] := @compact_metric_open_thickening R M (B y q) V
  (@euclidean_norm_closed_ball_compact R n y q) hV hB.
exists d; split=> // rho hr hrd w hw.
change (is_true (N (y-w) <= q+rho)) in hw.
case: (leP (N (y-w)) q)=> hW; first exact: hB w hW.
have hDist : 0 < N (y-w) := le_lt_trans hq hW.
pose t := q/N (y-w).
have ht0 : 0 <= t by rewrite divr_ge0 // ltW.
have ht1 : t <= 1 by rewrite /t ler_pdivrMr ?mul1r // ltW.
pose z : M := y+t *: (w-y).
apply: hD; exists z.
- change (is_true (N (y-z) <= q)).
  have -> : y-z = t *: (y-w).
    by rewrite /z opprD addrA subrr add0r -scalerN opprB.
  by rewrite (real_seminorm_scale hN.1) ger0_norm // /t divfK ?gt_eqF.
- change (is_true (N (z-w) < d)).
  have -> : z-w = (1-t) *: (y-w).
    by rewrite /z addrAC scalerBl scale1r -(opprB y w) scalerN.
  rewrite (real_seminorm_scale hN.1) ger0_norm ?subr_ge0 // mulrBl mul1r.
  rewrite /t divfK ?gt_eqF //.
  lra.
Qed.
End SliceHolderMidpointBalls.
