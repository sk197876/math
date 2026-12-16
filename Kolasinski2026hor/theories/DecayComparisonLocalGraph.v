(** MK2, Lemma 9.13, eq:dc:minimal. The cutoff and original
    parametrisations give the same graph over the inner open
    ball, so their mean curvatures agree there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates NormBoundedLinearTopology NormFiniteLinearBound NormOpenDomainLaws
  EuclideanSubmanifoldUP.
From Allard Require Import AllardFiniteMeanCurvature AllardFiniteMeanCurvatureLocality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonLocalGraph.
Variables (R : realType) (n k : nat).
Local Notation E d := (R_n R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation hN d := (inner_norm_real_norm (hP d)).
Local Notation X d := (real_norm_metric_space (hN d)).
Variables (p : Hom (E n) (E k)) (w f : E k -> E n) (s : R).
Local Notation A := [set x : E k | N k x < 4*s].
Local Notation B := [set x : E k | N k x < 3*s/2].
Local Notation Sigma := (w @` A).
Local Notation M := (f @` setT).
Local Notation O := (p @^-1` B).

Theorem mk2_9_13_comparison_graph_agreement :
  0 < s -> cancel w p -> cancel f p ->
  (forall x, B x -> f x = w x) ->
  open (O : set (X n)) /\ forall z, O z -> (Sigma z <-> M z).
Proof.
move=> s0 w_section f_section agree.
have B_A : B `<=` A.
  move=> x Bx; apply: lt_trans Bx _.
  rewrite ltr_pdivrMr ?ltr0n //.
  have equal : 4*s*2 = 8*s by ring.
  by rewrite equal (ltr_pM2r s0) ltr_nat.
split.
- have bounded := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k)
    n _ (@coordinate_basisP R n) p.
  have continuous_p := @norm_bounded_linear_continuous R (E n) (E k) (N n) (N k) (hN n) (hN k) p bounded.
  apply: ((continuousP (p : X n -> X k)).1 continuous_p).
  rewrite openE=> x Bx.
  apply: (norm_domain_interior_neighbourhood (hN k) B x).1.
  have compare : N k (x-0) < 3*s/2 by rewrite subr0.
  have h := @norm_open_ball_domain_interior R (E k) (N k) (hN k) 0 (3*s/2) x compare.
  have equal : (fun y : E k => is_true (N k (y-0) < 3*s/2)) = B.
    by apply: funext=> y; rewrite subr0.
  by rewrite equal in h.
- move=> z near_z; split.
  + move=> [x _ equal].
    have at_x : B (p (w x)) by rewrite equal.
    have near_x : B x by rewrite w_section in at_x.
    exists x; first exact I.
    exact: etrans (agree x near_x) equal.
  + move=> [x _ equal].
    have at_x : B (p (f x)) by rewrite equal.
    have near_x : B x by rewrite f_section in at_x.
    exists x; first exact: B_A.
    exact: etrans (esym (agree x near_x)) equal.
Qed.

Theorem mk2_9_13_comparison_graph_curvature_local z H :
  0 < s -> cancel w p -> cancel f p ->
  (forall x, B x -> f x = w x) ->
  @is_euclidean_submanifold R n k 2 Sigma ->
  @is_euclidean_submanifold R n k 2 M ->
  M z -> B (p z) ->
  @allard_is_finite_mean_curvature R n k Sigma z H ->
  @allard_is_finite_mean_curvature R n k M z H.
Proof.
move=> s0 w_section f_section agree smooth_Sigma smooth_M Mz near_z curvature.
have [open_O local] := mk2_9_13_comparison_graph_agreement s0 w_section f_section agree.
exact: (@allard_finite_mean_curvature_local_agreement R n k Sigma M O z H
  smooth_Sigma smooth_M open_O near_z ((local z near_z).2 Mz) local curvature).
Qed.

End DecayComparisonLocalGraph.
