(** MK2, Lemma 9.13, eq:np-local.
    With the height, slope and reach bounds of the comparison
    graph, the point above the given base point bounds the
    distance. Lemma 5.4 then locates the base coordinate of
    the nearest point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  Bilinear InnerNorm InnerNormInequalities InnerMetric NormDifferentialUP OrthogonalMaps AdjointUP InnerNearestUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann.
From MK2 Require Import HeightCylinderGeometry GraphHeightComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonNearest.
Variables (R : realType) (n k : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation B t := (@euclidean_inner_product R t).
Local Notation E t := (R_n R t).
Local Notation N t := (inner_norm (IP t)).
Local Notation X := (inner_metric_space (IP n)).
Variable (f : E k -> E n) (p : Hom (E n) (E k)) (j : Hom (E k) (E n)).
Variable (T : projection_grassmann R n k) (s : R).
Local Notation M := (f @` setT).
Local Notation S := (set_val T : Hom (E n) (E n)).
Local Notation Q := (hom_of_linear (linear_id (E n))-S).
Local Notation gamma := (1/16:R).
Local Notation cylinder := (@mk2_closed_cylinder R n k T (0:X) s s).

Theorem mk2_9_13_comparison_nearest :
  is_orthogonal_map (B k) (B n) (hom_as_linear j) ->
  is_adjoint (B k) (B n) (hom_as_linear j) (hom_as_linear p) ->
  cancel f p -> S = hom_comp j p -> 0 < s ->
  (forall x, N n (f x-j x) <= s/16) ->
  (forall x y, N n ((f x-j x)-(f y-j y)) <= gamma*N k (x-y)) ->
  (forall x, exists D : Hom (E k) (E n),
    has_norm_differential (N k) (N n) setT f x D) ->
  ((16*s)%:E <= federer1959_reach M)%E ->
  forall z, cylinder z ->
    [ /\ federer1959_unp M z,
      (federer1959_distance M z <= (17*s/16)%:E)%E &
      N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
move=> is_j adjoint section plane s0 height slope differential reach_bound z in_cylinder.
pose b : X := f (p z).
have b_M : M b by exists (p z).
have p_b : p b = p z := section (p z).
have vertical : p (z-b) = 0 by rewrite (linB (hom_linear p)) p_b subrr.
have normal_z : N n (Q z) <= s.
  by move: in_cylinder.2; rewrite subr0.
have normal_b : N n (Q b) <= s/16.
  rewrite /Q (linB (hom_eval_linear _)) hom_of_linearE plane hom_compE p_b.
  exact: height.
have residual_eq : Q (z-b) = z-b.
  by rewrite /Q (linB (hom_eval_linear _)) hom_of_linearE plane hom_compE vertical
    (lin0 (hom_linear j)) subr0.
have vertical_distance : N n (z-b) <= 17*s/16.
  rewrite -residual_eq (linB (hom_linear Q)).
  have tri := inner_norm_triangle (IP n) (Q z) (-Q b).
  rewrite inner_normN in tri.
  apply: le_trans tri (le_trans (lerD normal_z normal_b) _).
  have -> : s+s/16 = 17*s/16 by field.
  exact: lexx.
have d_bound : (federer1959_distance M z <= (17*s/16)%:E)%E.
  apply: le_trans (@federer1959_distance_upper R n M z b b_M) _.
  by rewrite lee_fin.
have d_reach : (federer1959_distance M z < federer1959_reach M)%E.
  apply: le_lt_trans d_bound (lt_le_trans _ reach_bound).
  rewrite lte_fin ltr_pdivrMr ?ltr0n //.
  have -> : 16*s*16 = 256*s by ring.
  by rewrite (ltr_pM2r s0) ltr_nat.
have in_unp := federer1959_reach_unique d_reach.
pose c := federer1959_nearest_point M z.
have [nearest_c _] := federer1959_nearest_point_specification in_unp.
have gamma0 : 0 < gamma by rewrite divr_gt0 ?ltr0n.
have [near_z _ chord chain _] := @mk2_5_4_height_comparison R n k f p j gamma z b c
  is_j adjoint section gamma0 slope b_M nearest_c vertical (fun _ => differential (p c)).
have sqrt_bound : Num.sqrt (1+gamma^+2) <= (17/16:R).
  have left0 : 0 <= 1+gamma^+2 by rewrite addr_ge0 ?ler01 ?sqr_ge0.
  have right0 : 0 <= (17/16:R) by rewrite divr_ge0 ?ler0n.
  rewrite -(ler_sqr (sqrtr_ge0 _) right0) sqr_sqrtr //.
  have coeff : (17/16:R)^+2-(1+gamma^+2) = 1/8 by field.
  by rewrite -subr_ge0 coeff divr_ge0 ?ler0n.
have coefficient : gamma*(17/16)*((17/16)*s) <= s/10.
  have -> : gamma*(17/16)*((17/16)*s) = (289/4096)*s by field.
  rewrite -[s/10]mulrC (ler_pM2r s0).
  by rewrite ler_pdivrMr ?ltr0n // mulrC ler_pdivlMr ?ltr0n // -!natrM ler_nat.
have chord_small : N n (b-c) <= s/10.
  have near_bound := le_trans near_z vertical_distance.
  have same : 17*s/16 = (17/16)*s by ring.
  have scaled : gamma*Num.sqrt (1+gamma^+2)*N n (z-c) <=
      gamma*(17/16)*((17/16)*s).
    have bound := ler_pM (sqrtr_ge0 _) (inner_norm_nonnegative (IP n) _) sqrt_bound near_bound.
    have times_gamma := ler_wpM2l (ltW gamma0) bound.
    by move: times_gamma; rewrite same !(mulrA gamma).
  exact: le_trans chord (le_trans chain (le_trans scaled coefficient)).
have projector_norm x : N n (S x) = N k (p x).
  rewrite plane hom_compE.
  exact: (@orthogonal_map_norm R (E k) (E n) (B k) (B n) (IP k) (IP n) (hom_as_linear j) is_j (p x)).
have base_b : N k (p b) <= s.
  by move: in_cylinder.1; rewrite subr0 projector_norm -p_b.
have base_near : N k (p (c-b)) <= s/10.
  rewrite -projector_norm; apply: le_trans (mk2_cylinder_projection_nonexpansion T (c-b)).1 _.
  by rewrite -[c-b]opprB inner_normN.
have base_c : N k (p c) < 3*s/2.
  have -> : p c = p b+p (c-b) by rewrite (linB (hom_linear p)) addrCA subrr addr0.
  have tri := inner_norm_triangle (IP k) (p b) (p (c-b)).
  apply: le_lt_trans (le_trans tri (lerD base_b base_near)) _.
  have lhs : s+s/10 = (11/10)*s by field.
  have rhs : 3*s/2 = (3/2)*s by ring.
  rewrite lhs rhs (ltr_pM2r s0).
  have gap : (3/2:R)-11/10 = 2/5 by field.
  by rewrite -subr_gt0 gap divr_gt0 ?ltr0n.
by split.
Qed.

End DecayComparisonNearest.
