(** MK2, proof of Lemma 9.13. Extend the comparison
    solution smoothly so the area formula can use a
    globally Lipschitz comparison chart. The extension
    agrees with the solution and its derivative on the
    base used to prove minimality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassOneUP
  NormCutoffProductClass NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormOpenDomainLaws
  CurrentMapDifferential EuclideanLocalLipschitzCompactSupport NormLocalLipschitzScalarProduct.
From MK2 Require Import AreaRegularityCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSolutionExtension.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation D := (@current_map_differential R k l).
Variables (s : R) (u : E k -> E l).
Local Notation A := [set x : E k | N k x < 32*s].

Theorem mk2_9_13_comparison_solution_extension :
  0 < s -> norm_class_all_orders (hN k) (hN l) A u ->
  exists (v : E k -> E l) (c : R),
    [ /\ norm_class_all_orders (hN k) (hN l) setT v, 0 < c,
      (forall x y, N l (v x-v y) <= c*N k (x-y)),
      (forall x, N k x <= 4*s -> v x = u x) &
      forall x, N k x <= 4*s -> D setT v x = D A u x ].
Proof.
move=> s0 smooth_u.
have r0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have [bounds [_ cutoff]] := @mk2_7_6_scaled_area_regularity_cutoff R k.
have [phi [Dp [K [smooth_phi [compact_K [K_U [off_K [_ [plateau _]]]]]]]]] :=
  cutoff (32*s) r0.
pose v x := phi x *: u x.
have K_A : K `<=` A.
  move=> x Kx; have bound := K_U x Kx.
  change (is_true (N k x < 32*s/2)) in bound.
  change (is_true (N k x < 32*s)); lra.
have closed_K := compact_closed (@metric_hausdorff R (real_norm_metric_space (hN k))) compact_K.
have smooth_v t : norm_class (hN k) (hN l) setT v t.
  exact: (norm_class_cutoff_product (smooth_u t) (smooth_phi t) closed_K K_A off_K).
have vanishes x : ~ K x -> v x = 0 by move=> outside; rewrite /v (off_K x outside) scale0r.
have local_lipschitz := @norm_class_one_locally_metric_lipschitz R (E k) (E l) (N k) (N l)
  (hN k) (hN l) setT v ((norm_class_firstP (hN k) (hN l) setT v).1 (smooth_v 1%N)).
have [c [c0 bound]] := @euclidean_local_lipschitz_compact_support_global R k (E l) (N l)
  (hN l) v K compact_K vanishes local_lipschitz.
exists v, c; split=> // x close.
- have inside : N k x <= 3*(32*s)/8 by move: close; lra.
  by rewrite /v plateau // scale1r.
- pose V := [set y : E k | N k y < 8*s].
  have Vx : V x by change (is_true (N k x < 8*s)); lra.
  have V_A : V `<=` A.
    move=> y Vy; change (is_true (N k y < 8*s)) in Vy.
    change (is_true (N k y < 32*s)); lra.
  have values y : V y -> v y = u y.
    move=> Vy; change (is_true (N k y < 8*s)) in Vy.
    have inside : N k y <= 3*(32*s)/8 by lra.
    by rewrite /v plateau // scale1r.
  have diff_u := @current_map_differential_actual R k l A u smooth_u x (V_A x Vx).
  have diff_v := @current_map_differential_actual R k l setT v smooth_v x Logic.I.
  have interior_V : norm_domain_interior (N k) V x.
    exists (8*s-N k x); split; first by rewrite subr_gt0.
    move=> h small; change (is_true (N k (x+h) < 8*s)).
    apply: le_lt_trans (inner_norm_triangle (IP k) x h) _.
    by move: small; lra.
  have left := @norm_differential_restrict R (E k) (E l) (N k) (N l) setT V v x (D setT v x)
    (fun _ _ => I) interior_V diff_v.
  have right := @norm_differential_restrict R (E k) (E l) (N k) (N l) A V u x (D A u x)
    V_A interior_V diff_u.
  have left_u := @norm_differential_domain_agreement R (E k) (E l) (N k) (N l) (hN k)
    V v u x (D setT v x) values left.
  exact: (@norm_differential_unique R (E k) (E l) (N k) (N l) (hN k) (hN l) V u x
    (D setT v x) (D A u x) left_u right).
Qed.

End DecayComparisonSolutionExtension.
