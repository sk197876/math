(** MK2, 9.2, radial cutoff in the standing data, eq:ds:constants.
    Rescale the smooth annular cutoff of Federer 3.1.23.
    A compact ball of radius 7/4 carries the cutoff and
    bounds both differentials in the manuscript's constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness
  Hom TensorUP RealNormUP NormMetric NormDifferentialUP NormRegularity NormRegularityLinearMaps
  NormClassHigherUP NormHigherDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  AnnularCutoffUP AnnularCutoffSealed NormCompactSupportHigherBound FiniteNormMetricCompactness
  CompactSupportFunctionUP ExtendedRealBounds ExtendedRealBoundsUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRadialCutoff.
Variables (R : realType) (d : nat).
Local Notation E := (R_n R d).
Local Notation IP := (@euclidean_inner_productP R d).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (real_norm_metric_space hN).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j E R^o N abs hN hAbs).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j E R^o N abs hN hAbs).
Local Notation ZN j := (@ContinuousMultilinear.norm R j E R^o N abs hN hAbs).
Local Notation laws j := (@ContinuousMultilinear.laws R j E R^o N abs hN hAbs).
Local Notation Dlaw chi j D := (forall x, has_norm_higher_differential N
  (fun i => ev i) (fun i => ZN i) setT chi j x (D x)).
Local Notation values j D := [set s : \bar R | exists x : E, s = (ZN j (D x))%:E].
Local Notation maximum j D := (extended_real_sup (values j D)).

Theorem mk2_9_2_radial_cutoff :
  exists (chi : E -> R^o) (D1 : E -> Z 1%N) (D2 : E -> Z 2%N) (c1 c2 : R),
    [ /\ (forall x, 0 <= chi x <= 1),
      (forall x, N x <= 3/2 -> chi x = 1),
      (forall x y, N x = N y -> chi x = chi y),
      real_function_support (chi : X -> R) `<=` [set x : X | N x < 2] &
      norm_class_all_orders hN hAbs setT chi /\
      (forall x, 7/4 < N x -> chi x = 0) /\
      [ /\ Dlaw chi 1%N D1, Dlaw chi 2%N D2,
        maximum 1%N D1 = c1%:E, maximum 2%N D2 = c2%:E &
        0 < 1+c1+c2 ] ].
Proof.
have shape : 0 < (6/7:R) < 1.
  by apply/andP; split; [rewrite divr_gt0 ?ltr0n|rewrite ltr_pdivrMr ?ltr0n // mul1r ltr_nat].
pose u := @AnnularCutoff.value R E _ IP d (@coordinate_basis R d) (@coordinate_basisP R d) (6/7) shape.
have spec := @AnnularCutoff.laws R E _ IP d (@coordinate_basis R d) (@coordinate_basisP R d) (6/7) shape.
pose A : Hom E E := (4/7) *: hom_of_linear (linear_id E).
pose chi (x : E) := u (A x).
have coefficient_pos : 0 < (4/7:R) by rewrite divr_gt0 ?ltr0n.
have coefficient := ltW coefficient_pos.
have A_apply x : A x = (4/7) *: x by rewrite /A hom_scaleE hom_of_linearE.
have norm_A x : N (A x) = (4/7)*N x.
  by rewrite A_apply inner_normZ (ger0_norm coefficient).
have bounded_A : norm_bounded_linear N N A.
  by exists (4/7); split=> // x; rewrite norm_A.
have smooth : norm_class_all_orders hN hAbs setT chi.
  move=> j; exact: (@norm_class_precompose_linear R E E R^o N N abs hN hN hAbs
    setT u A j bounded_A ((annular_cutoff_smooth spec) j)).
pose K := [set x : X | N x <= 7/4].
have compact_K : compact K :=
  @finite_norm_metric_ball_compact R E N hN d (@coordinate_basis R d) (@coordinate_basisP R d) (7/4).
have outside x : ~ K x -> chi x = 0.
  move=> off_K; apply: (annular_cutoff_outer spec); rewrite norm_A.
  have lt_x : 7/4 < N x.
    by rewrite ltNge; apply/negP; exact: off_K.
  have equal : 1 = ((4/7)*(7/4):R) by field.
  by rewrite [1 in leLHS]equal (ler_pM2l coefficient_pos) (ltW lt_x).
have derivatives j :=
  @norm_compact_support_higher_differential_bound R E R^o N abs hN hAbs
    (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => laws i) K chi j
    compact_K outside (smooth j).
have [D1 [M1 [d1 [M10 [bound1 _]]]]] := derivatives 1%N.
have [D2 [M2 [d2 [M20 [bound2 _]]]]] := derivatives 2%N.
have finite j (D : E -> Z j) M : (forall x, ZN j (D x) <= M) ->
    exists c : R, 0 <= c /\ maximum j D = c%:E.
  move=> uniform.
  have low : (0 <= maximum j D)%E.
    have at_zero : ((ZN j (D 0))%:E <= maximum j D)%E.
      by apply: extended_real_sup_upper; exists (0:E).
    apply: le_trans _ at_zero.
    rewrite lee_fin.
    exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm hAbs (laws j)).1 (D 0)).
  have upper : (maximum j D <= M%:E)%E.
    by apply: extended_real_sup_least=> _ [x ->]; rewrite lee_fin; exact: uniform.
  have fin : maximum j D \is a fin_num.
    by rewrite ge0_fin_numE //; exact: le_lt_trans upper (ltry _).
  exists (fine (maximum j D)); split; last by rewrite fineK.
  by move: low; rewrite -(fineK fin) lee_fin.
have [c1 [c10 sup1]] := @finite 1%N D1 M1 bound1.
have [c2 [c20 sup2]] := @finite 2%N D2 M2 bound2.
exists chi, D1, D2, c1, c2; split.
- by move=> x; exact: (annular_cutoff_range spec (A x)).
- move=> x near_x; apply: (annular_cutoff_inner spec); rewrite norm_A.
  have equal : (6/7:R) = (4/7)*(3/2) by field.
  by rewrite [6/7 in leRHS]equal (ler_pM2l coefficient_pos).
- by move=> x y same; apply: (annular_cutoff_radial spec); rewrite !norm_A same.
- have closed_K := compact_closed (@metric_hausdorff R X) compact_K.
  apply: subset_trans (@real_function_support_in_closed_set R X chi K closed_K outside) _.
  move=> x hx; apply: le_lt_trans hx _.
  by rewrite ltr_pdivrMr ?ltr0n // -natrM ltr_nat.
- split; first exact: smooth.
  split.
  + by move=> x hx; apply: outside=> kx; move: (lt_le_trans hx kx); rewrite ltxx.
  + split=> //; lra.
Qed.

End DecayRadialCutoff.
