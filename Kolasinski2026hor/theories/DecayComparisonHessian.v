(** Kolasiński, Remark 9.11 and Lemma 9.23. The diagonal
    estimates of the modified area integrand control its Hessian
    in the operator norm required for the nonlinear comparison. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm HilbertFormCompactness HilbertDiagonalDominance RealNormUP NormDifferentialUP
  NormHigherDifferentialUP ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms WhitneyFormBridge.
From Menne2013 Require Import HessianSymmetricForms.
From MK2 Require Import Ellipticity AreaIntegrandOrigin.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonHessian.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Variables (G : H -> R^o) (E : forall j, H -> Z j) (epsilon C : R).
Local Notation dG z := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N z)).

Theorem mk2_9_23_comparison_hessian_with_slots :
  0 <= epsilon ->
  (forall j x, has_norm_higher_differential N ev ZN setT G j x (E j x)) ->
  (forall x u, (1-epsilon)*N u^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
    <= (1+epsilon)*N u^+2) ->
  (forall x y, ZN 2%N (E 2%N x-E 2%N y) <= C*N (x-y)) ->
  exists Hess : H -> S_m H R^o 2,
    (forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (E 2%N z)) /\
    (forall x, (op (Hess x-Lap)%R <= epsilon%:E)%E) /\
    (forall x y, (op (Hess x-Hess y)%R <= (C*N (x-y))%:E)%E) /\
    forall t, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential N NS setT (fun q => dG q t) z (L z)) /\
      forall z v, L z v = elliptic_form_value (Hess z) v t.
Proof.
move=> epsilon0 differentials diagonal lipschitz.
have [Hess [slots [_ [norm_difference derivatives]]]] :=
  @menne_3_6_actual_hessian_forms R H N hN G E differentials.
exists Hess; split; first exact slots.
split.
- move=> x; apply/(symmetric_operator_norm_bound _ _ _)=> t ht.
  have [u [unit_u dominance]] := @hilbert_vector_diagonal_dominates R H R^o dot IP NS hNS.1
    2 (Hess x-Lap) t ht.
  apply: le_trans dominance _.
  have diagonal_tuple : [tuple u | i < 2] = [tuple u;u].
    by apply: eq_from_tnth=> i; case: (area_hessian_slot_cases i)=> ->; rewrite tnth_mktuple.
  have components : [ffun j => tnth [tuple u | i < 2] j] = [ffun _ : 'I_2 => u].
    by apply/ffunP=> j; rewrite !ffunE tnth_mktuple.
  have reference : Lap [tuple u | i < 2] = N u^+2.
    rewrite diagonal_tuple -/(elliptic_form_value Lap u u).
    by rewrite mk2_6_5_laplacian_form_value inner_norm_sqr.
  change (is_true (`|(Hess x-Lap) [tuple u | i < 2]| <= epsilon)).
  rewrite sform_subE slots components reference ler_norml.
  have [lower upper] := andP (diagonal x u).
  have unit_square : N u^+2 <= 1.
    exact: (@exprn_ile1 R 2%N (N u) (inner_norm_nonnegative IP u) unit_u).
  have hu := @ler_wpM2l R epsilon epsilon0 _ _ unit_square.
  apply/andP; split; lra.
split.
- by move=> x y; rewrite norm_difference lee_fin.
move=> t; have [L [different value]] := derivatives t.
exists L; split=> // z v; rewrite value.
exact: (elliptic_form_symmetric_bilinear (Hess z)).2.
Qed.

Theorem mk2_9_23_comparison_hessian :
  0 <= epsilon ->
  (forall j x, has_norm_higher_differential N ev ZN setT G j x (E j x)) ->
  (forall x u, (1-epsilon)*N u^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
    <= (1+epsilon)*N u^+2) ->
  (forall x y, ZN 2%N (E 2%N x-E 2%N y) <= C*N (x-y)) ->
  exists Hess : H -> S_m H R^o 2,
    (forall x, (op (Hess x-Lap)%R <= epsilon%:E)%E) /\
    (forall x y, (op (Hess x-Hess y)%R <= (C*N (x-y))%:E)%E) /\
    forall t, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential N NS setT (fun q => dG q t) z (L z)) /\
      forall z v, L z v = elliptic_form_value (Hess z) v t.
Proof.
move=> epsilon0 differentials diagonal lipschitz.
have [Hess [_ bounds]] := mk2_9_23_comparison_hessian_with_slots epsilon0 differentials diagonal lipschitz.
by exists Hess.
Qed.

End DecayComparisonHessian.
