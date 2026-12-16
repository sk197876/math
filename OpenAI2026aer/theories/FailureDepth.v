(** OpenAI (2026), Lemma 7.2. The Lipschitz bound in the chord distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth .
From Federer Require Import CubicalRetractionIntegralWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureDepth.
Variable R : realType.
Variable r : R.
Hypothesis rp : 0 < r.
Local Notation d x := (Num.max 0 (aer_inward_depth r (x^+2))).
Local Notation f x := (aer_phi 4 r (x^+2)).

(** Source for [aer_failure_depth_value]: blueprint ce:failed,
    eq:ce:limitidentities. The positive part is obtained by
    truncating the distance at the test radius. *)
Lemma aer_failure_depth_value x :
    0 <= x -> 0 <= d x <= 1 /\
    d x* r^+2 = r^+2-(Num.min x r)^+2.
Proof.
move=> xn.
have rn := ltW rp.
have nn := divr_ge0 (sqr_ge0 x) (sqr_ge0 r).
split.
- by rewrite le_max lexx /= ge_max ler01 /= /aer_inward_depth; lra.
case: (leP x r)=> le.
- have high : 0 <= aer_inward_depth r (x^+2).
    rewrite /aer_inward_depth subr_ge0 ler_pdivrMr ?exprn_gt0 // mul1r.
    exact (lerXn2r 2 xn rn le).
  by rewrite (max_r high) aer_inward_depth_identity.
have low : aer_inward_depth r (x^+2) <= 0.
  rewrite /aer_inward_depth subr_le0 ler_pdivlMr ?exprn_gt0 // mul1r.
  exact (lerXn2r 2 rn xn (ltW le)).
by rewrite (max_l low) mul0r subrr.
Qed.

(** Source for [aer_failure_depth_lipschitz]: blueprint
    eq:ce:limitsign. Keep the radius on the left. *)
Lemma aer_failure_depth_lipschitz x y :
    0 <= x -> 0 <= y -> `|f x-f y|* r <= 8* `|x-y|.
Proof.
move=> xn yn.
have [xx eqx] := aer_failure_depth_value xn.
have [yy eqy] := aer_failure_depth_value yn.
pose u := Num.min x r; pose v := Num.min y r.
have le : `|v-u| <= `|x-y|.
  rewrite /u /v; case: (leP x r)=> lr; case: (leP y r)=> hr.
  - by rewrite distrC.
  - by rewrite [ `|x-y|]distrC !ger0_norm; lra.
  - by rewrite [ `|y-r|]distrC !ger0_norm; lra.
  by rewrite subrr normr0 normr_ge0.
have sum : `|v+u| <= 2* r.
  have hi : v <= r by rewrite /v ge_min lexx orbT.
  have lo : u <= r by rewrite /u ge_min lexx orbT.
  have vn : 0 <= v by rewrite /v le_min yn (ltW rp).
  have un : 0 <= u by rewrite /u le_min xn (ltW rp).
  by rewrite (ger0_norm (addr_ge0 vn un)); lra.
have eqn : (d x-d y)* r^+2 = (v-u)*(v+u).
  by rewrite mulrBl eqx eqy /v /u; ring.
have depth : `|d x-d y|* r <= 2* `|x-y|.
  rewrite -(ler_pM2r rp) -mulrA -expr2 -[r^+2](ger0_norm (sqr_ge0 _)) -normrM
    eqn normrM (mulrC 2) -mulrA.
  exact (ler_pM (normr_ge0 _) (normr_ge0 _) le sum).
have cap := ler_wpM2r (ltW rp) (unit_power_lipschitz 4 xx yy).
rewrite -mulrA in cap.
apply: le_trans cap _.
by have h := ler_wpM2l (ler0n R 4) depth; rewrite [4*(2*_)]mulrA -natrM in h.
Qed.
End FailureDepth.
