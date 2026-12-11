(** Federer (1969), 5.2.2, p. 533. The compact-uniform
    derivative limit is the actual derivative of the
    pointwise scalar limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP RealMetricBackground
  NormClassOneUP NormRegularity NormDifferentialUP NormDifferentialLocal
  NormLinearDomainLaws NormOpenDomainLaws MetricClosedBalls CoveringFamilyUP
  EuclideanClosedBallCompact
  EllipticScalarGradient EllipticCompactDifferentialLimit EllipticDistributionLimitUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarLimitDifferential.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm HX).
Local Notation GX := (inner_norm_real_norm HX).
Local Notation S := (real_line_metric R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation HG := (@elliptic_scalar_gradient_productP R m).
Local Notation XT := (inner_metric_space HX).
Local Notation HT := (inner_metric_space HG).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

(** Source for [elliptic_compact_ball_inside]: supporting
    the compact neighbourhoods in Federer 5.2.2, p. 533.
    Each point of an open Euclidean domain has a smaller
    compact closed ball contained in the domain. *)
Lemma elliptic_compact_ball_inside (b : XT) :
  U b -> exists r : R, 0 < r /\
    compact (metric_closed_ball b r) /\ metric_closed_ball b r `<=` U.
Proof.
move=> hb; have [d [hd hD]] := @hU b hb.
pose r := d/2.
have hr : 0<r by rewrite /r divr_gt0 // ltr0n.
have hrd : r < d by rewrite /r; lra.
exists r; split=> //; split.
- exact: euclidean_closed_metric_ball_compact.
- move=> x hx.
  have hsmall : NX (x-b) <= r.
    by move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  have h := hD (x-b) (le_lt_trans hsmall hrd).
  by rewrite addrC subrK in h.
Qed.

(** Source for [elliptic_scalar_compact_limit_differential]:
    Federer 5.2.2, p. 533. The limit of the first
    differentials determines all increments along short
    segments inside U by 3.1.24, pp. 238–239. *)
Theorem elliptic_scalar_compact_limit_differential
    (f : nat -> XT -> S) (D : nat -> XT -> HT) (g : XT -> S) (L : XT -> HT) :
  (forall i x, U x -> has_norm_differential NX NS U (f i) x (D i x)) ->
  (forall x, U x -> (fun i => f i x) @ \oo --> g x) ->
  elliptic_compact_uniform_limit_on U D L ->
  (forall x, U x -> L @ nbhs x --> L x) ->
  norm_class GX GS U g 1%N /\
  forall x, U x -> elliptic_scalar_gradient U g x = L x.
Proof.
move=> hD hg hUniform hL.
have hActual : forall x, U x -> has_norm_differential NX NS U g x (L x).
  apply: (@elliptic_locally_uniform_differential_limit R X R^o NX NS GX GS U f D g L hD).
  - move=> x hx; exists (inner_norm HG (L x)); split.
    + exact: inner_norm_nonnegative.
    + exact: elliptic_scalar_gradient_apply_bound.
  - move=> x hx e he.
    have hN := @nbhsx_ballx R S (g x) e he.
    have [k _ hk] := hg x hx _ hN.
    exists k=> i hi.
    have hh := hk i hi.
    change (ball (g x) e (f i x)) in hh.
    rewrite real_line_ball_distance /= in hh.
    by rewrite distrC.
  - move=> b hb.
    have [r [hr [hK hKU]]] := elliptic_compact_ball_inside hb.
    pose K := @metric_closed_ball R XT b r.
    pose V := [set x : X | NX (x-b) < r].
    have hVK : V `<=` K.
      move=> x hx; rewrite /K /metric_closed_ball /= metric_sym inner_metric_distanceE.
      exact: ltW hx.
    exists V; split.
      by rewrite /V /= subrr inner_norm0.
    split; first by move=> x hx; apply: hKU; exact: hVK x hx.
    split.
      exact: (@norm_open_ball_convex R X NX GX b r).
    split.
      exact: (@norm_open_ball_domain_interior R X NX GX b r).
    move=> e he; have [k _ hk] := hUniform K hK hKU e he.
    exists k=> i hi x hx v.
    have hClose := hk i hi x (hVK x hx).
    rewrite metric_sym inner_metric_distanceE in hClose.
    apply: (le_trans (elliptic_scalar_gradient_apply_bound (D i x-L x) v)).
    exact: (ler_wpM2r (inner_norm_nonnegative HX v) (ltW hClose)).
split; last by move=> x hx; exact: (elliptic_scalar_gradient_correct (hActual x hx)).
apply: (@norm_class_firstP R X R^o NX NS GX GS U g).2.
exists L; constructor=> //.
- move=> x hx; split; first exact: hU.
  exact: (norm_differential_continuous_at GS (hActual x hx)).
- move=> x hx e he.
  have hW := @nbhsx_ballx R HT (L x) e he.
  have [d hd hClose] := proj1 (metricType_numDomainType.nbhs_mdistP (x : XT) _)
    (hL x hx _ hW).
  exists d; split=> // v _ hv w.
  have hDistance : mdist (x : XT) (x+v) < d.
    rewrite inner_metric_distanceE opprD addrA addrN add0r inner_normN.
    exact: hv.
  have h : ball (L x) e (L (x+v)) := hClose _ hDistance.
  rewrite ballEmdist /= metric_sym inner_metric_distanceE in h.
  apply: (le_trans (elliptic_scalar_gradient_apply_bound (L (x+v)-L x) w)).
  exact: (ler_wpM2r (inner_norm_nonnegative HX w) (ltW h)).
Qed.
End ScalarLimitDifferential.
