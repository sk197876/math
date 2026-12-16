(** MK2, 9.11, comparison maps in the standing data.
    Scaling the radial cutoff and extending its product with the
    comparison solution gives the smooth map on the whole base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityLinearMaps NormDifferentialUP NormHigherDifferentialUP NormCutoffProductClass
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm NormAffineDilationDifferentials
  CompactSupportFunctionUP FiniteCoordinates FiniteNormMetricCompactness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonCutoff.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (real_norm_metric_space (hN k)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Variable (s : R).
Variable (chi : E k -> R^o) (v : E k -> E l).
Local Notation D := [set x : E k | N k x < 32*s].
Local Notation K := [set x : X | N k x <= (7/4)*s].

Definition mk2_9_11_comparison_cutoff (x : E k) :=
  if N k x < 32*s then chi (s^-1 *: x) *: v x else 0.

Theorem mk2_9_11_comparison_cutoff_properties :
  0 < s ->
  norm_class_all_orders (hN k) hAbs setT chi ->
  norm_class_all_orders (hN k) (hN l) D v ->
  (forall x, N k x <= 3/2 -> chi x = 1) ->
  (forall x, 7/4 < N k x -> chi x = 0) ->
  [ /\ norm_class_all_orders (hN k) (hN l) setT mk2_9_11_comparison_cutoff,
    (forall x, N k x <= 3*s/2 -> mk2_9_11_comparison_cutoff x = v x) &
    (forall x, ~ K x -> mk2_9_11_comparison_cutoff x = 0) /\
    @real_function_support R X (fun x => N l (mk2_9_11_comparison_cutoff x))
      `<=` [set x : X | N k x < 2*s] ].
Proof.
move=> s0 smooth_chi smooth_v chi_one chi_zero.
have s_ne : s != 0 by rewrite gt_eqF.
have inv_s0 : 0 < s^-1 by rewrite invr_gt0.
pose A : Hom (E k) (E k) := s^-1 *: hom_of_linear (linear_id (E k)).
have A_apply x : A x = s^-1 *: x by rewrite /A hom_scaleE hom_of_linearE.
have A_norm x : N k (A x) = N k x/s.
  by rewrite A_apply inner_normZ (gtr0_norm inv_s0) mulrC.
have A_bounded : norm_bounded_linear (N k) (N k) A.
  by exists s^-1; split; [exact: ltW inv_s0|move=> x; rewrite A_norm mulrC].
pose u (x : E k) := chi (A x).
have smooth_u : norm_class_all_orders (hN k) hAbs setT u.
  move=> j; exact: (@norm_class_precompose_linear R (E k) (E k) R^o (N k) (N k) (fun x : R^o => `|x|)
    (hN k) (hN k) hAbs setT chi A j A_bounded (smooth_chi j)).
have u_zero x : ~ K x -> u x = 0.
  move=> outside; apply: chi_zero; rewrite A_norm ltr_pdivlMr //.
  by rewrite ltNge; apply/negP; exact: outside.
have outer : (7/4:R) < 32.
  by rewrite ltr_pdivrMr ?ltr0n // -natrM ltr_nat.
have inside : K `<=` D.
  move=> x hx; apply: le_lt_trans hx _.
  by rewrite (ltr_pM2r s0).
have agreement x : mk2_9_11_comparison_cutoff x = u x *: v x.
  rewrite /mk2_9_11_comparison_cutoff; case: ifP=> [in_D|off_D].
    by rewrite /u A_apply.
  have off_K : ~ K x by move=> hx; move/negP: off_D; apply; exact: inside x hx.
  by rewrite (u_zero x off_K) scale0r.
have closed_K : closed K.
  apply: compact_closed (@metric_hausdorff R X) _.
  exact: (@finite_norm_metric_ball_compact R (E k) (N k) (hN k)
    k (@coordinate_basis R k) (@coordinate_basisP R k) ((7/4)*s)).
have cutoff_zero x : ~ K x -> mk2_9_11_comparison_cutoff x = 0.
  by move=> off_K; rewrite agreement (u_zero x off_K) scale0r.
split.
- have eq_maps : mk2_9_11_comparison_cutoff = (fun x => u x *: v x) := funext agreement.
  rewrite eq_maps=> j.
  exact: (norm_class_cutoff_product (smooth_v j) (smooth_u j) closed_K inside u_zero).
- move=> x near_x; rewrite agreement /u (chi_one (A x)) ?scale1r // A_norm ler_pdivrMr //.
  by move: near_x; rewrite [3*s/2]mulrAC.
- split; first exact: cutoff_zero.
  have support_K : @real_function_support R X (fun x => N l (mk2_9_11_comparison_cutoff x)) `<=` K.
    apply: real_function_support_in_closed_set closed_K _=> x off_K.
    by rewrite (cutoff_zero x off_K) inner_norm0.
  apply: subset_trans support_K _=> x hx.
  apply: le_lt_trans hx _.
  by rewrite (ltr_pM2r s0) ltr_pdivrMr ?ltr0n // -natrM ltr_nat.
Qed.

Local Notation abs := (fun x : R^o => `|x|).
Local Notation Z j := (@ContinuousMultilinear.space R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation eval j := (@ContinuousMultilinear.evaluation R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation laws j := (@ContinuousMultilinear.laws R j (E k) R^o (N k) abs (hN k) hAbs).

Lemma mk2_9_13_scaled_cutoff_differential j (Dchi : E k -> Z j) c :
  0 < s ->
  (forall x, has_norm_higher_differential (N k) (fun d => eval d) (fun d => ZN d)
    setT chi j x (Dchi x)) ->
  (forall x, ZN j (Dchi x) <= c) ->
  exists Dscaled : E k -> Z j,
    (forall x, has_norm_higher_differential (N k) (fun d => eval d) (fun d => ZN d)
      setT (fun y => chi (s^-1 *: y)) j x (Dscaled x)) /\
    forall x, ZN j (Dscaled x) <= c/s^+j.
Proof.
move=> s0 differentiable bounded.
exists (fun x => (s^-1)^+j *: Dchi (s^-1 *: x)); split=> x.
- have scaled := @norm_higher_differential_affine_dilation R (E k) R^o (N k) abs (hN k) hAbs
    (fun d => Z d) (fun d => eval d) (fun d => ZN d) (fun d => laws d)
    chi s^-1 (0:E k) j Dchi differentiable x.
  have same_map : (fun y : E k => chi (s^-1 *: y+0)) = (fun y => chi (s^-1 *: y)).
    by apply: funext=> y; rewrite addr0.
  by rewrite same_map addr0 in scaled.
- rewrite (real_seminorm_scale (continuous_multilinear_norm_is_norm hAbs (laws j)).1).
  have inv_nonnegative : 0 <= s^-1 by rewrite invr_ge0 (ltW s0).
  rewrite (ger0_norm (exprn_ge0 j inv_nonnegative)) exprVn.
  have inv_power_nonnegative : 0 <= (s^+j)^-1 by rewrite invr_ge0 (exprn_ge0 j (ltW s0)).
  have scaled := ler_wpM2l inv_power_nonnegative (bounded (s^-1 *: x)).
  by rewrite [c * _]mulrC.
Qed.

End DecayComparisonCutoff.
