(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    An inward ball in normal coordinates on the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities.
From OpenAI2026aer Require Import RadialWeights PayingWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBall.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Variables (r u ell : R) (y : E).
Local Notation d := (u*ell).
Hypotheses (rp : 0 < r) (up : 0 < u) (ep : 0 < ell)
  (small : 4*d <= r/2) (inside : N y <= r).

(** Source for [aer_inward_ball]: blueprint ce:weights,
    eq:ce:payingweights. Contract the centre radially by a fraction
    of the radius. The same formula works at the origin. *)
Lemma aer_inward_ball :
  exists w : E, N (y-w) <= 4*d /\
    forall x, N (x-w) <= d ->
      d <= r-N x /\ forall v, N (y-v) <= d -> (r-N v)/2 <= r-N x.
Proof.
have pos := mulr_gt0 up ep.
pose t := 4*d/r.
have tp : 0 < t by rewrite /t divr_gt0 ?mulr_gt0.
have half : t <= 1/2 by rewrite /t ler_pdivrMr // mul1r [2^-1*r]mulrC.
have tr : t*r = 4*d by rewrite /t divfK ?(gt_eqF rp).
have one : 0 <= 1-t by lra.
exists ((1-t) *: y); split.
- rewrite scalerBl scale1r opprB addrCA subrr addr0 inner_normZ (gtr0_norm tp).
  by rewrite -tr; exact (ler_wpM2l (ltW tp) inside).
move=> x hx.
have triangle := inner_norm_triangle hB (x-(1-t) *: y) ((1-t) *: y).
rewrite subrK inner_normZ (ger0_norm one) in triangle.
have pe : 0 <= 1/2-t by rewrite subr_ge0.
have ge : 0 <= r-N y by rewrite subr_ge0.
have prod := mulr_ge0 pe ge.
have depth : (r-N y)/2+3*d <= r-N x by nra.
split; first by lra.
move=> v hv; have h := inner_norm_triangle hB (y-v) v.
rewrite subrK in h; by lra.
Qed.

(** Source for [aer_paying_ball]: blueprint ce:weights,
    eq:ce:payingweights. Compare with every point of the cell
    lying inside the original ball. *)
Theorem aer_paying_ball (p : nat) :
  (2 <= p)%N ->
  exists w : E, N (y-w) <= 4*d /\
    forall x, N (x-w) <= d ->
      [ /\ N x < r, u^+p.-1*(ell/r)^+p.-1 <= aer_psi p r ((N x)^+2) &
        forall v, N (y-v) <= d -> N v <= r ->
          (1/4)^+p*aer_phi p r ((N v)^+2) <= aer_phi p r ((N x)^+2) /\
          (1/4)^+p.-1*aer_psi p r ((N v)^+2) <= aer_psi p r ((N x)^+2) ].
Proof.
move=> p2; have [w [near ball]] := aer_inward_ball.
exists w; split=> // x xw.
have [margin cmp] := ball x xw.
have pos := mulr_gt0 up ep.
have xr : N x < r by lra.
have xx : 0 <= N x <= r by rewrite inner_norm_nonnegative ltW.
have bounds v (vy : N (y-v) <= d) (vr : N v <= r) :=
  aer_inward_weights rp xx (introT andP (conj (inner_norm_nonnegative hB v) vr))
    up ep (cmp v vy) margin p2.
split=> //.
- have same : N (y-y) <= d by rewrite subrr inner_norm0 ltW.
  by have [_ _ high] := bounds y same inside.
by move=> v vy vr; have [h1 h2 _] := bounds v vy vr.
Qed.

End InwardBall.
