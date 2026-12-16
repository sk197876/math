(** Menne (2010), 2.2, p. 374.
    The approximate affine model of a Lipschitz map
    has metric slope at most the Lipschitz constant.
    Small remainders on a set of density one allow
    the affine slope to be estimated in every direction. *)
From mathcomp Require Import all_boot all_order all_algebra perm
  boolp classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities Hom TangentConeUP EuclideanFullDensityTangent.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints
  AffineSheetNorm AffineMatchingSlope AffineMetricSlope ApproximateAffineUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateAffineSlope.
Variables (R : realType) (n m Q : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation EX := (R_n R n).
Local Notation EY := (R_n R m).
Local Notation N := (inner_norm P).
Local Notation G := (@menne_matching_distance R Y Q).
Variables (b : 'I_Q -> EY) (F : 'I_Q -> Hom EX EY).
Local Notation A := (menne_affine_multiple_point b F).
Local Notation H := (menne_affine_seminorm F).
Local Notation direction := (menne_affine_direction_length F).

Local Lemma affine_hilbert_lipschitz c x y :
  G (menne_affine_multiple_point c F x) (menne_affine_multiple_point c F y) <= H * N (x-y).
Proof.
have /andP [_ upper] := menne_affine_metric_slope_hilbert_upper c F (0 : EX).
exact: (menne_affine_metric_slope_bound c F (0 : EX) (sqrtr_ge0 _)).1 upper x y.
Qed.

Local Lemma affine_direction_lipschitz v w : direction v <= direction w + H * N (v-w).
Proof.
pose B := menne_affine_multiple_point (fun _ : 'I_Q => (0 : EY)) F.
have distanceE x : G (B x) (B 0) = direction x.
  rewrite /B /menne_affine_multiple_point menne_matching_distanceE /menne_tuple_distance
    /menne_matching_length /menne_affine_direction_length.
  congr Num.sqrt; apply: eq_bigr=> i _.
  rewrite !tnth_mktuple !add0r inner_metric_distanceE.
  have zero j : F j 0 = 0.
    change (hom_as_linear (F j) 0 = 0); exact: linear0.
  by rewrite zero subr0.
rewrite -!distanceE.
have tri := menne_matching_distance_triangle (B v) (B w) (B 0).
by rewrite addrC; exact: le_trans tri (lerD (affine_hilbert_lipschitz _ v w) (lexx _)).
Qed.

Theorem menne_approximate_affine_slope_le_lipschitz (D : set X) (f : X -> menne_multiple_point_space Y Q)
    (a : X) (L : R) :
  0 <= L -> (forall x y : X, D x -> D y -> G (f x) (f y) <= L * N (x-y)) ->
  menne_approximate_affine_model D f a A ->
  forall z : EX, (menne_affine_metric_slope b F z <= L%:E)%E.
Proof.
move=> nonnegative_L lipschitz model.
have aD := model.1.
have nonnegative_H : 0 <= H := sqrtr_ge0 _.
have sample (v : EX) (e : R) : 0 < e -> exists (x : X) (c : R),
    [ /\ D x, 0 < c, N (x-a) < e, N (c *: (x-a)-v) < e & G (f x) (A (x-a)) < e*N (x-a) ].
  move=> positive_e.
  pose good := [set x : X | D x /\ x != a /\ G (f x) (A (x-a)) < e*N (x-a)].
  have full := menne_affine_model_good_density model positive_e.
  have tangent : norm_tangent_cone N good a v by rewrite (euclidean_full_density_tangent full).
  have [x [c [[xD [_ small_error]] [positive_c [small_x close]]]]] := tangent e positive_e.
  by exists x,c; split.
have base : f a = A 0.
  apply: menne_matching_distance_separates.
  pose difference := G (f a) (A 0).
  case: (eqVneq difference 0)=> // nonzero_diff.
  have positive_diff : 0 < difference.
    by rewrite lt0r nonzero_diff; exact: menne_tuple_distance_ge0.
  pose C := L+H+1.
  have positive_C : 0 < C by rewrite /C; lra.
  pose e := Num.min 1 (difference/(2*C)).
  have positive_e : 0 < e by rewrite /e lt_min ltr01 divr_gt0 ?mulr_gt0 ?ltr0n.
  have e_le_one : e <= 1 by rewrite /e ge_min lexx.
  have [x [c [xD positive_c small_x close small_error]]] := sample 0 e positive_e.
  pose w := x-a.
  have left := lipschitz x a xD aD.
  have right := affine_hilbert_lipschitz b w 0.
  rewrite subr0 in right.
  have tri_1 := menne_matching_distance_triangle (f a) (f x) (A 0).
  rewrite [G (f a) (f x)]menne_matching_distance_sym in tri_1.
  have tri_2 := menne_matching_distance_triangle (f x) (A w) (A 0).
  have estimate := le_trans tri_1 (lerD left (le_trans tri_2 (lerD (ltW small_error) right))).
  have w_nonnegative := inner_norm_nonnegative P w.
  have interval := ler_wpM2r w_nonnegative e_le_one.
  have upper := ler_wpM2l (ltW positive_C) (ltW small_x).
  have half : e*C <= difference/2.
    have h : e <= difference/(2*C) by rewrite /e ge_min lexx orbT.
    apply: le_trans (ler_wpM2r (ltW positive_C) h) _.
    by rewrite invfM -mulrA mulfVK ?gt_eqF.
  change (is_true (difference <= L*N w + (e*N w + H*N w))) in estimate.
  have normalized : L*N w+(1*N w+H*N w) = C*N w by rewrite /C; ring.
  have estimate_C := le_trans estimate (lerD (lexx (L*N w)) (lerD interval (lexx (H*N w)))).
  rewrite normalized in estimate_C.
  have upper_C : C*N w <= e*C by rewrite [in leRHS]mulrC.
  have half_strict : difference/2 < difference.
    rewrite ltr_pdivrMr ?ltr0n //.
    have h : difference*1 < difference*2 by rewrite (ltr_pM2l positive_diff) ltr1n.
    by rewrite mulr1 in h.
  by move: (lt_le_trans half_strict (le_trans estimate_C (le_trans upper_C half))); rewrite ltxx.
have [r [positive_r matching]] := menne_affine_matching_near b F (0 : EX).
have direction_bound v : direction v <= L * N v.
  case: (lerP (direction v) (L * N v))=> // too_large.
  pose difference := direction v-L*N v.
  have positive_diff : 0 < difference by rewrite /difference subr_gt0.
  pose C := L+N v+1+H.
  have v0 := inner_norm_nonnegative P v.
  have positive_C : 0 < C by rewrite /C; lra.
  pose e := Num.min (Num.min 1 r) (difference/C) / 2.
  have positive_e : 0 < e by rewrite /e divr_gt0 ?ltr0n // !lt_min ltr01 positive_r divr_gt0.
  have e_lt_min : e < Num.min (Num.min 1 r) (difference/C).
    have h : 0 < Num.min (Num.min 1 r) (difference/C) by rewrite !lt_min ltr01 positive_r divr_gt0.
    by rewrite /e ltr_pdivrMr ?ltr0n //; lra.
  have e_lt_min1 : e < Num.min 1 r.
    by apply: lt_le_trans e_lt_min _; rewrite ge_min lexx.
  have e_le_one : e <= 1.
    by apply: le_trans (ltW e_lt_min1) _; rewrite ge_min lexx.
  have e_lt_r : e < r.
    by apply: lt_le_trans e_lt_min1 _; rewrite ge_min lexx orbT.
  have smaller : e*C < difference.
    by rewrite -ltr_pdivlMr //; apply: lt_le_trans e_lt_min _; rewrite ge_min lexx orbT.
  have [x [c [xD positive_c small_x close small_error]]] := sample v e positive_e.
  pose w := x-a.
  have eq_w := matching w (lt_trans small_x e_lt_r).
  rewrite add0r in eq_w.
  have tri := menne_matching_distance_triangle (A w) (f x) (f a).
  rewrite base eq_w in tri.
  rewrite (menne_matching_distance_sym (A w) (f x)) in tri.
  have bound_w : direction w <= (L+e)*N w.
    have lip := lipschitz x a xD aD.
    rewrite base in lip.
    have h : direction w <= e*N w+L*N w := le_trans tri (lerD (ltW small_error) lip).
    by rewrite mulrDl addrC.
  have norm_near : N (c*:w) <= N v+e.
    have h := inner_norm_triangle P (c*:w-v) v.
    rewrite subrK in h.
    by rewrite addrC; exact: le_trans h (lerD (ltW close) (lexx (N v))).
  have scaled := ler_wpM2l (ltW positive_c) bound_w.
  have bound_scaled : direction (c*:w) <= (L+e)*N (c*:w).
    by rewrite menne_affine_direction_length_scale inner_normZ (ger0_norm (ltW positive_c))
      (mulrCA (L+e) c (N w)).
  have direction_close := affine_direction_lipschitz v (c*:w).
  rewrite -opprB inner_normN in direction_close.
  have bound_v := le_trans direction_close (lerD
    (le_trans bound_scaled (ler_wpM2l (addr_ge0 nonnegative_L (ltW positive_e)) norm_near))
    (ler_wpM2l nonnegative_H (ltW close))).
  have product := ler_wpM2l (ltW positive_e) e_le_one.
  have normal_left : (L+e)*(N v+e)+H*e = L*N v+e*(L+N v+H)+e*e by ring.
  have normal_right : L*N v+e*C = L*N v+e*(L+N v+H)+e*1 by rewrite /C; ring.
  have bound_C : direction v <= L*N v+e*C.
    apply: le_trans bound_v _.
    by rewrite normal_left normal_right lerD2l.
  have difference_bound : difference <= e*C by rewrite /difference lerBlDr addrC.
  by move: (lt_le_trans smaller difference_bound); rewrite ltxx.
move=> z; apply: (menne_affine_metric_slope_bound b F z nonnegative_L).2=> x y.
exact: le_trans (menne_affine_matching_upper b F x y) (direction_bound (x-y)).
Qed.

End ApproximateAffineSlope.
