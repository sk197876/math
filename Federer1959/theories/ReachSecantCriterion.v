(** Federer (1959), 4.18, p. 449.
    The local normal-ray bounds and the dual-cone distance identity
    give the quadratic tangent-distance bound. The converse is 4.17. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP
  HilbertFormCompactness InnerNormTopologyAdapters InnerNormalization InnerConvex
  TangentConeUP TangentConeBasic NormalConeUP NormalConeBasic WhitneyNearestCenters.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Federer1959 Require Import NearestRaySecantBound NormalConeRealisation DualConeProjection
  ReachSecantLower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachSecantCriterion.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation lreach := (@federer1959_reach_at R n).
Local Notation Tan A a := (norm_tangent_cone N A a).
Local Notation Nor A a := (inner_normal_cone N P A a).

Lemma federer1959_reach_normal_dot_bound (A : set E) (a b v : E) (t : R) :
  closed A -> A a -> A b -> 0<t -> (t%:E<=lreach A a)%E ->
  Nor A a v ->
  P v (b-a)<=N v*(N (b-a)^+2/(2*t)).
Proof.
move=> hc ha hb ht hLocal hV.
case: (eqVneq v 0) hV=> [->|hv] hV.
  by rewrite inner_norm0 mul0r (bil0l (inner_bilinear hP)).
have hNv : 0<N v by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
pose r := t/2.
have hr : 0<r by rewrite /r divr_gt0 ?ltr0n.
have hR : (r%:E<lreach A a)%E.
  apply: lt_le_trans _ hLocal; rewrite lte_fin /r ltr_pdivrMr ?ltr0n //; lra.
pose w := inner_normalize hP v.
have hW : Nor A a w.
  move=> u hu; rewrite /w /inner_normalize (bilZl (inner_bilinear hP)).
  change ((N v)^-1*P v u<=0).
  by apply: mulr_ge0_le0; [rewrite invr_ge0 inner_norm_nonnegative|exact: hV].
have hUnit := @inner_normalize_norm R _ P hP v hv.
have hRay := @federer1959_4_8_12_normal_ray R n A a w r hc ha hr hR hW hUnit.
have hBound := @federer1959_4_8_7_nearest_secant_bound R n A (a+r*:w) a b t hc hRay hb ht hLocal.
rewrite [a+r*:w]addrC addrK (real_seminorm_scale NX.1) hUnit mulr1 (ger0_norm (ltW hr))
  (bilZl (inner_bilinear hP)) in hBound.
change (is_true (2*t*(r*P w (b-a))<=r*N (b-a)^+2)) in hBound.
have h0 : 2*t*P w (b-a)<=N (b-a)^+2.
  have he : r*(2*t*P w (b-a))<=r*N (b-a)^+2.
    by rewrite [r*_]mulrCA; exact: hBound.
  by move: he; rewrite ler_pM2l.
have hp : P v (b-a)=N v*P w (b-a).
  by rewrite -{1}(@inner_normalizeK R _ P hP v hv) (bilZl (inner_bilinear hP)).
rewrite hp; apply: (ler_wpM2l (ltW hNv)).
by rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n // mulrC.
Qed.

Theorem federer1959_4_18_reach_secant_criterion (A : set E) (t : R) :
  closed A -> 0<t ->
  ((t%:E<=reach A)%E <->
   forall a b, A a -> A b -> (D (Tan A a) (b-a)<=(N (b-a)^+2/(2*t))%:E)%E).
Proof.
move=> hc ht; split; last first.
- move=> h; have hB := @federer1959_4_17_reach_lower R n A t t hc ht ht
    (fun a b ha hb _=>h a b ha hb).
  by rewrite minxx in hB.
move=> hReach a b ha hb.
have hLocal : (t%:E<=lreach A a)%E.
  apply: le_trans hReach _.
  apply: ereal_inf_lbound; by exists a.
pose C : set E := Nor A a.
pose x := b-a.
pose k := N x^+2/(2*t).
have hk : 0<=k by rewrite /k divr_ge0 ?sqr_ge0 ?mulr_ge0 ?ler0n ?ltW.
have hC : closed C.
  exact (@inner_normal_cone_closed R _ P hP A a).
have hC0 : C 0 by move=> u hu; rewrite (bil0l (inner_bilinear hP)).
have hCv : is_inner_convex C := @inner_normal_cone_convex R _ P hP A a.
have hCS p s (hp : C p) (hs : 0<=s) : C (s*:p).
  move=> u hu; rewrite (bilZl (inner_bilinear hP)).
  change (s*P p u<=0); exact: mulr_ge0_le0 hs (hp u hu).
have hCN : C !=set0 by exists (0:E).
have [p hp] := @whitney_nearest_point_exists R n C hC hCN x.
have hpC := inner_nearest_member_law hp.
have hDot := @federer1959_reach_normal_dot_bound A a b p t hc ha hb ht hLocal hpC.
change (is_true (P p x<= N p*k)) in hDot.
have hSq : N x^+2<=N (x-p)^+2+k^+2.
  have he : N (x-p)^+2=N x^+2+N p^+2-2*P p x.
    rewrite !inner_norm_sqr (bilBl (inner_bilinear hP) x p (x-p))
      (bilBr (inner_bilinear hP) x x p) (bilBr (inner_bilinear hP) p x p)
      (inner_symmetric hP x p).
    ring.
  have hp0 := sqr_ge0 (N p-k).
  rewrite !expr2 in he hp0 *; nra.
pose r := t/2.
have hr : 0<r by rewrite /r divr_gt0 ?ltr0n.
have hR : (r%:E<lreach A a)%E.
  apply: lt_le_trans _ hLocal; rewrite lte_fin /r ltr_pdivrMr ?ltr0n //; lra.
have [_ hTan _] := federer1959_4_8_12_normal_and_tangent hc ha hr hR.
have hDual := @federer1959_4_16_dual_cone_distance R n C x hC hC0 hCv hCS.
rewrite -/C -hTan in hDual.
have hT : closed (Tan A a : set E).
  exact (@norm_tangent_cone_closed R _ N NX A a).
have hT0 : Tan A a 0.
  move=> e he; exists a,1; rewrite subrr scale1r inner_norm0 subrr inner_norm0.
  exact (conj ha (conj ltr01 (conj he he))).
have hTN : Tan A a !=set0 by exists (0:E).
have [w hw] := @whitney_nearest_point_exists R n (Tan A a) hT hTN x.
have hD1 := (@federer1959_distance_nearest R n C x p hpC).2 hp.
have hD2 := (@federer1959_distance_nearest R n (Tan A a) x w (inner_nearest_member_law hw)).2 hw.
rewrite hD1 hD2 -!EFinM -EFinD in hDual.
have hVal := EFin_inj hDual.
have hS : N (x-w)^+2<=k^+2.
  by rewrite !expr2 in hSq hVal *; lra.
rewrite -/x -/k hD2 lee_fin -(@ler_pXn2r R 2%N) ?nnegrE ?inner_norm_nonnegative //.
Qed.
End ReachSecantCriterion.
