(** Kolasiński, Lemma 10.11. Apply the inverse-function theorem
    to the projection of the model parametrisation, and take
    the degree-k Taylor polynomial of its height. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness FiniteCoordinates
  LipschitzUP MetricClosedBalls NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormFiniteLinearBound NormClassOneLocalLipschitz
  NormDiffeomorphismUP PolynomialFunctions PolynomialRepresentations.
From Santilli2019d Require Import SmoothTaylorRecognition ApproximateTaylorTruncation.
From MK2 Require Import RegraphLocalInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalGraph.
Variables (R : realType) (m l n k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Variables (J : E m -> E n) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variable Dp : E m -> Hom (E m) (E m).
Local Notation F := (fun u : E m => p (J u)).
Local Notation a := (J 0).
Local Notation x := (p a).
Local Notation M := (J @` (setT : set (E m))).

Theorem mk2_10_11_regraph_and_taylor :
  norm_class (hN m) (hN n) setT J k.+1 ->
  is_norm_class_one_field (N m) (N m) setT F Dp -> injective (Dp 0) ->
  is_metric_lipschitz_bound setT (p : X n -> X m) 1 ->
  (forall u, N m u <= N n (J u-a)) ->
  exists (rho Lambda Gamma : R) (h : E m -> E l) (Q : PolynomialFunction (E m) (E l)),
    0 < rho /\ 0 <= Lambda /\ 0 <= Gamma /\ (polynomial_degree Q <= k)%N /\
      (h x = q a /\ Q x = h x) /\
      is_metric_lipschitz_bound (metric_closed_ball (x:X m) (2*rho)) (h : X m -> X l) Lambda /\
      (forall z : X n, M z -> mdist (a:X n) z < 2*rho ->
        metric_closed_ball (x:X m) (2*rho) (p z) /\ q z = h (p z)) /\
      forall y : X m, metric_closed_ball (x:X m) rho y ->
        mdist (h y : X l) (Q y) <= Gamma*(mdist (x:X m) y)^+k.+1.
Proof.
move=> smooth_J class_F transversality p_lip noncontracting_J.
have p_bounded := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m)
  n _ (@coordinate_basisP R n) p.
have q_bounded := @norm_finite_linear_bounded R (E n) (E l) (N n) (N l) (hN n) (hN l)
  n _ (@coordinate_basisP R n) q.
have smooth_F := @norm_class_postcompose_linear R (E m) (E n) (E m) (N m) (N n) (N m)
  (hN m) (hN n) (hN m) setT J p k.+1 p_bounded smooth_J.
have [r [G [r0 inverse]]] := @mk2_regraph_local_inverse R m F Dp k.+1 class_F smooth_F transversality.
pose O := [set u : E m | N m (u-0)<r].
pose U := F @` O.
pose h y := q (J (G y)).
have O0 : O 0 by rewrite /O /mkset subrr inner_norm0.
have Ux : U x by exists (0:E m).
have Gx : G x = 0 := norm_diffeomorphism_left_inverse inverse O0.
have hx : h x = q a by rewrite /h Gx.
have smooth_h : norm_class (hN m) (hN l) U h k.+1.
  apply: (@norm_class_postcompose_linear R (E m) (E n) (E l) (N m) (N n) (N l)
    (hN m) (hN n) (hN l) U (fun y=>J (G y)) q k.+1 q_bounded).
  exact: (@norm_class_compose_on R (E m) (E m) (E n) (N m) (N m) (N n)
    (hN m) (hN m) (hN n) U setT G J k.+1 (fun _ _=>I)
    (norm_diffeomorphism_inverse_class inverse) smooth_J).
have k1 : (1 <= k.+1)%N by [].
have class_one := (norm_class_firstP (hN m) (hN l) U h).1 (norm_class_lower k1 smooth_h).
have [Lambda [d [Lambda0 [d0 [_ local_lip]]]]] := @norm_class_one_local_lipschitz R
  (E m) (E l) (N m) (N l) (hN m) (hN l) U h x Ux class_one.
have [P [degree_P Px _ approximation]] := @santilli_2_10_actual_taylor_polynomial_on R m l U h x k Ux smooth_h.
have [Q [degree_Q [Qx [A [A0 bound_Q]]]]] := @santilli_2_12_truncated_taylor_polynomial R m l P k x degree_P.
have [e [e0 bound_P]] := approximation 1 (@ltr01 R).
pose rho := Num.min r (Num.min d e)/4.
have rho0 : 0 < rho by rewrite /rho divr_gt0 ?ltr0n // !lt_min r0 d0 e0.
have /andP[rho_r /andP[rho_d rho_e]] : (2*rho < r) && ((2*rho < d) && (2*rho < e)).
  have minimum0 : 0 < Num.min r (Num.min d e) by rewrite !lt_min r0 d0 e0.
  have smaller : 2*rho < Num.min r (Num.min d e) by rewrite /rho; lra.
  by move: smaller; rewrite !lt_min.
have convert y : mdist (x:X m) y = N m (y-x).
  by rewrite metric_sym inner_metric_distanceE.
have lip : is_metric_lipschitz_bound (metric_closed_ball (x:X m) (2*rho)) (h : X m -> X l) Lambda.
  split; first exact: ltW Lambda0.
  move=> y z y_near z_near; rewrite !inner_metric_distanceE.
  apply: local_lip.
  - by rewrite -convert; exact: le_lt_trans y_near rho_d.
  by rewrite -convert; exact: le_lt_trans z_near rho_d.
exists rho, Lambda, (1+A), h, Q; split=> //; split; first exact: ltW Lambda0.
split; first exact: addr_ge0 ler01 A0.
split=> //; split; first by split=> //; rewrite Qx Px.
split=> //; split.
- move=> z [u _ <-] near.
  have near_u : O u.
    rewrite /O /mkset subr0; apply: le_lt_trans (noncontracting_J u) _.
    by rewrite -inner_metric_distanceE metric_sym; exact: lt_trans near rho_r.
  split.
  + rewrite /metric_closed_ball /mkset.
    have cmp := p_lip.2 (a:X n) (J u) I I.
    rewrite mul1r in cmp; exact: le_trans cmp (ltW near).
  by rewrite /h (norm_diffeomorphism_left_inverse inverse near_u).
- move=> y near; rewrite convert inner_metric_distanceE.
  have small : N m (y-x) < e.
    have rho_small : rho < e by lra.
    by rewrite -convert; exact: le_lt_trans near rho_small.
  have difference : h y-Q y = (h y-P y)+(P y-Q y) by rewrite addrA subrK.
  have remainder := bound_P y small.
  rewrite mul1r in remainder.
  rewrite difference mulrDl mul1r.
  exact: le_trans (inner_norm_triangle (IP l) _ _) (lerD remainder (bound_Q y)).
Qed.

End LocalGraph.
