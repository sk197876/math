(** Menne (2010), 2.2, p. 374. The affine model in an
    approximate affine approximation is unique. At a point
    where both remainders are small, use a minimum matching.
    Test each direction by a point of the common set of density
    one and use the finiteness of the possible pairings. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology
  EuclideanHomOperator HomSpaceTopology
  EuclideanLebesgueDimensions CenteredBallRelations PartialFunctionUP MeasureSetDensity
  RealMetricBackground EuclideanZeroDensityUnion TangentConeUP EuclideanFullDensityTangent
  FinitePositiveRadiusCutoff.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation
  AffineMultiplePoints AffineSheetRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateAffineUniqueness.
Variables (R : realType) (n m Q : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R n) (R_n R m)).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R X).

Local Lemma affine_pair_stability (a b : R_n R m) (F G : H) (v : R_n R n) :
  exists d : R, 0 < d /\ forall e, (0 < e < d) ->
    forall w c, 0 < c -> NX w < e -> NX (c *: w - v) < e ->
    NY (a + F w - (b + G w)) <= 2 * e * NX w ->
    a = b /\ F v = G v.
Proof.
pose L := F-G.
pose k := euclidean_operator_norm L.
have k_nonnegative : 0 <= k by exact: hom_operator_norm_nonnegative.
have bound x : NY (L x) <= k * NX x by exact: hom_operator_norm_bound.
have L_value x : L x = F x-G x by exact: (linB (hom_eval_linear x)).
have diff w : a + F w - (b + G w) = a-b + L w.
  by rewrite L_value opprD !addrA (addrAC a (F w) (-b)).
case: (eqVneq a b)=> [same|different]; last first.
  have pos : 0 < NY (a-b) by rewrite inner_norm_gt0 subr_eq0.
  exists (Num.min 1 (NY (a-b)/(k+2))); split.
  - rewrite lt_min ltr01 divr_gt0 //; lra.
  - move=> e /andP [ep]; rewrite lt_min=> /andP [e1 ed] w c _ small_w _ remainder.
    have a_b : a-b = (a-b+L w)+(-L w) by rewrite addrK.
    have tri := inner_norm_triangle (@euclidean_inner_productP R m)
      (a-b+L w) (-L w).
    rewrite inner_normN -a_b -diff in tri.
    have below : e*(k+2) < NY (a-b).
      by move: ed; rewrite ltr_pdivlMr //; lra.
    have w0 : 0 <= NX w := inner_norm_nonnegative _ _.
    have hk := bound w.
    have rem' : NY (a + F w - (b + G w)) <= 2 * NX w.
      apply: le_trans remainder _.
      have small_prod := ler_wpM2l (ler0n R 2) (ler_wpM2r w0 (ltW e1)).
      by rewrite mul1r mulrA in small_prod.
    have t_bound : NY (a-b) <= (2+k)*NX w.
      by rewrite mulrDl; exact: le_trans tri (lerD rem' hk).
    have k2 : 0 <= 2+k by lra.
    have bigger := le_trans t_bound (ler_wpM2l k2 (ltW small_w)).
    have too_big : (2+k)*e < NY (a-b).
      by rewrite [2+k]addrC mulrC.
    by exfalso; move: (lt_le_trans too_big bigger); rewrite ltxx.
case: (eqVneq (F v) (G v))=> [same_slope|different_slope].
- by exists 1=> //; rewrite ltr01.
have pos : 0 < NY (L v) by rewrite inner_norm_gt0 L_value subr_eq0.
have v0 : 0 <= NX v := inner_norm_nonnegative _ _.
pose K := (2*(NX v+1)+k).
have positive_K : 0 < K by rewrite /K; nra.
exists (Num.min 1 (NY (L v)/K)); split.
- by rewrite lt_min ltr01 divr_gt0.
- move=> e /andP [ep]; rewrite lt_min=> /andP [e1 ed] w c cp _ close remainder.
  rewrite diff same subrr add0r in remainder.
  have norm_scale : NX (c*:w) = c*NX w
    by rewrite inner_normZ ger0_norm ?ltW.
  have close_norm : c*NX w < NX v + e.
    have e_w : c*:w = (c*:w-v)+v by rewrite subrK.
    have h := inner_norm_triangle (@euclidean_inner_productP R n) (c*:w-v) v.
    have short : NX (c*:w-v)+NX v < NX v+e by rewrite [NX v+e]addrC ltrD2r.
    rewrite -e_w norm_scale in h.
    exact: le_lt_trans h short.
  have e_v : L v = L (c*:w) + (- L (c*:w-v)).
    by rewrite (linB (hom_linear L)) opprB addrC subrK.
  have tri := inner_norm_triangle (@euclidean_inner_productP R m)
    (L (c*:w)) (-L (c*:w-v)).
  have abs_c : `|c| = c by rewrite ger0_norm ?ltW.
  rewrite -e_v inner_normN (linZ (hom_linear L)) inner_normZ abs_c in tri.
  have lost := bound (c*:w-v).
  have scaled := ler_wpM2l (ltW cp) remainder.
  have scale_product : c*(2*e*NX w) = (2*e)*(c*NX w) by ring.
  rewrite scale_product in scaled.
  have twice_nonnegative : 0 <= 2*e := mulr_ge0 (ler0n R 2) (ltW ep).
  have small_scaled := le_trans scaled
    (ler_wpM2l twice_nonnegative (ltW close_norm)).
  have small_lost := le_trans lost (ler_wpM2l k_nonnegative (ltW close)).
  have small_value := le_trans tri (lerD small_scaled small_lost).
  have upper_scaled := ler_wpM2l twice_nonnegative (lerD (lexx (NX v)) (ltW e1)).
  have upper_value := le_trans small_value (lerD upper_scaled (lexx (k*e))).
  have scale_K : (2*e)*(NX v+1)+k*e = e*K by rewrite /K; ring.
  rewrite scale_K in upper_value.
  have unmet : e*K < NY (L v) by move: ed; rewrite ltr_pdivlMr.
  by exfalso; move: (lt_le_trans unmet upper_value); rewrite ltxx.
Qed.

Lemma menne_affine_model_good_density (D : set X) (f : X -> M) (a : X)
    (g : X -> M) e :
  menne_approximate_affine_model D f a g -> 0 < e ->
  partial_function_graph (measure_set_density mu V
    (~` [set x | D x /\ x != a /\
      menne_matching_distance (f x) (g (x-a)) < e*NX (x-a)])) a 0%E.
Proof.
move=> [_ h] ep.
pose W := [set q : real_line_metric R | mdist (0 : real_line_metric R) q < e].
have near : nbhs (0 : real_line_metric R) W.
  by apply: (metricType_numDomainType.nbhs_mdistP (0 : real_line_metric R) W).2;
    exists e.
have e_pre : partial_function_preimage (menne_affine_remainder_quotient D f a g) W
    = [set x | D x /\ x != a /\
      menne_matching_distance (f x) (g (x-a)) < e*NX (x-a)].
  apply/seteqP; split=> x.
  - move=> [_ [[[dx ne] <-] qW]]; split=> //; split=> //.
    have pos : 0 < NX (x-a) by rewrite inner_norm_gt0 subr_eq0.
    change (is_true
      (`|0-menne_matching_distance (f x) (g (x-a))/NX (x-a)| < e)) in qW.
    have nonnegative : 0 <= menne_matching_distance (f x) (g (x-a))/NX (x-a).
      apply: divr_ge0 (ltW pos).
      exact: menne_tuple_distance_ge0.
    by move: qW; rewrite sub0r normrN (ger0_norm nonnegative) ltr_pdivrMr.
  - move=> [dx [ne small]].
    have pos : 0 < NX (x-a) by rewrite inner_norm_gt0 subr_eq0.
    exists (menne_matching_distance (f x) (g (x-a))/NX (x-a)).
    split; first by split.
    change (`|0-menne_matching_distance (f x) (g (x-a))/NX (x-a)| < e).
    rewrite sub0r normrN ger0_norm ?ltr_pdivrMr //.
    exact: divr_ge0 (menne_tuple_distance_ge0 _ _) (ltW pos).
by rewrite -e_pre; exact: h W near.
Qed.

Theorem menne_approximate_affine_model_unique (D : set X) (f : X -> M) (a : X)
    (b c : 'I_Q -> R_n R m) (F G : 'I_Q -> H) :
  menne_approximate_affine_model D f a (menne_affine_multiple_point b F) ->
  menne_approximate_affine_model D f a (menne_affine_multiple_point c G) ->
  menne_affine_multiple_point b F =1 menne_affine_multiple_point c G.
Proof.
move=> model_F model_G v.
pose Pair := [the finType of ('I_Q * 'I_Q)%type].
pose stable (ij : Pair) e := forall w d,
  0 < d -> NX w < e -> NX (d*:w-v) < e ->
  NY (b ij.1 + F ij.1 w - (c ij.2 + G ij.2 w)) <= 2*e*NX w ->
  b ij.1 = c ij.2 /\ F ij.1 v = G ij.2 v.
have [d [dp all_stable]] := @finite_common_positive_radius_bound R Pair stable
  (fun ij => affine_pair_stability (b ij.1) (c ij.2) (F ij.1) (G ij.2) v).
pose e := d/2.
have ep : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have ed : 0 < e < d by apply/andP; split=> //; rewrite /e; lra.
pose A := [set x | D x /\ x != a /\ menne_matching_distance (f x)
  (menne_affine_multiple_point b F (x-a)) < e*NX (x-a)].
pose B := [set x | D x /\ x != a /\ menne_matching_distance (f x)
  (menne_affine_multiple_point c G (x-a)) < e*NX (x-a)].
have full := euclidean_zero_density_union
  (menne_affine_model_good_density model_F ep) (menne_affine_model_good_density model_G ep).
have tangent : norm_tangent_cone NX (A `&` B) a v.
  have h : partial_function_graph (measure_set_density mu V (~` (A `&` B))) a 0%E.
    by rewrite setCI; exact: full.
  by rewrite (euclidean_full_density_tangent h).
have [x [t [[good_F good_G] [tp [small close]]]]] := tangent e ep.
pose w := x-a.
pose b' := [tuple (b i + F i w : Y) | i < Q].
pose c' := [tuple (c i + G i w : Y) | i < Q].
have match_small : menne_tuple_distance b' c' <= 2*e*NX w.
  rewrite -menne_matching_distanceE.
  have h := menne_matching_distance_triangle
    (menne_qpoint_of_tuple b') (f x) (menne_qpoint_of_tuple c').
  rewrite [menne_matching_distance (menne_qpoint_of_tuple b') (f x)]
    menne_matching_distance_sym in h.
  have hF := good_F.2.2.
  have hG := good_G.2.2.
  change (is_true (menne_matching_distance (f x) (menne_qpoint_of_tuple b') < e*NX w))
    in hF.
  change (is_true (menne_matching_distance (f x) (menne_qpoint_of_tuple c') < e*NX w))
    in hG.
  have sum_bound := ltW (ltrD hF hG).
  have threshold : e*NX w + e*NX w = 2*e*NX w by ring.
  rewrite threshold in sum_bound.
  exact: le_trans h sum_bound.
apply/menne_qpoint_of_tuple_perm.
pose p := menne_optimal_matching b' c'.
exists p=> i; rewrite !tnth_mktuple.
have coord := menne_matching_coordinate_bound b' c' p i.
rewrite !tnth_mktuple inner_metric_distanceE -inner_norm_topologyE in coord.
have pair := all_stable e ed (i,p i) w t tp small close (le_trans coord match_small).
by rewrite pair.1 pair.2.
Qed.

Corollary menne_approximate_affine_equal_linear_parts (D : set X) (f : X -> M) (a : X)
    (b c : 'I_Q -> R_n R m) (F G : 'I_Q -> H) :
  menne_approximate_affine_model D f a (menne_affine_multiple_point b F) ->
  menne_approximate_affine_model D f a (menne_affine_multiple_point c G) ->
  menne_equal_base_linear_parts b F -> menne_equal_base_linear_parts c G.
Proof.
move=> first second linear_parts i j same.
have [p hp] := menne_affine_sheet_permutation
  (menne_approximate_affine_model_unique first second).
have [bi Fi] : b (p^-1%g i) = c i /\ F (p^-1%g i) = G i.
  by have := hp (p^-1%g i); rewrite permKV.
have [bj Fj] : b (p^-1%g j) = c j /\ F (p^-1%g j) = G j.
  by have := hp (p^-1%g j); rewrite permKV.
rewrite -Fi -Fj.
by apply: linear_parts; rewrite bi bj.
Qed.

End ApproximateAffineUniqueness.
