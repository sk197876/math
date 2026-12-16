(** MK2, Lemma 9.13, eq:dc:reach. Adapted orthogonal coordinates
    transport the comparison graph and preserve its curvature bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularityLinearMaps
  NormLinearIsometryInverse NormDiffeomorphismUP EuclideanSubmanifoldUP TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteSecondFormIsometry.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureSecondForm HeightCurvatureBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonCurvatureIsometry.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation Tan := (norm_tangent_cone N).
Variables F G : Hom E E.
Hypotheses (GF : cancel F G) (FG : cancel G F).
Hypotheses (norm_F : forall v, N (F v) = N v) (pair_F : forall v w, P (F v) (F w) = P v w).

Lemma mk2_9_13_comparison_isometric_submanifold (A : set E) j :
  @is_euclidean_submanifold R n k j A -> @is_euclidean_submanifold R n k j (F @` A).
Proof.
move=> manifold _ [a Aa <-].
have [T [C [f [g [Z [interior chart plane]]]]]] := manifold a Aa.
pose U := G @^-1` T.
have norm_G v : N (G v) = N v by rewrite -{2}(FG v) norm_F.
have bounded_F := @norm_linear_isometry_bounded R E E N N F norm_F.
have bounded_G := @norm_linear_isometry_bounded R E E N N G norm_G.
have chart_interior : norm_domain_interior N U (F a).
  have [r [r0 ball]] := interior.
  exists r; split=> // v small.
  change (T (G (F a+v))); rewrite (linD (hom_linear G)) GF.
  by apply: ball; rewrite norm_G.
exists U, C, (fun x => f (G x)), (fun z => F (g z)), Z.
constructor; first exact: chart_interior.
- constructor.
  + exact: (norm_diffeomorphism_spaces chart).
  + exact: (@norm_class_precompose_linear R E E E N N N hN hN hN T f G j bounded_G
      (norm_diffeomorphism_forward_class chart)).
  + exact: (@norm_class_postcompose_linear R E E E N N N hN hN hN C g F j bounded_F
      (norm_diffeomorphism_inverse_class chart)).
  + exact: (fun x Ux => norm_diffeomorphism_maps chart Ux).
  + move=> y Cy; change (T (G (F (g y)))); rewrite GF.
    exact (@norm_diffeomorphism_inverse_maps R E E N N hN hN T C f g j chart y Cy).
  + move=> x Ux; change (F (g (f (G x))) = x).
    by rewrite (@norm_diffeomorphism_left_inverse R E E N N hN hN T C f g j chart (G x) Ux) FG.
  + move=> y Cy; change (f (G (F (g y))) = y).
    by rewrite GF (@norm_diffeomorphism_right_inverse R E E N N hN hN T C f g j chart y Cy).
- rewrite -plane; apply/seteqP; split.
  + move=> _ [x [[y Ay <-] Uy] <-].
    have Ty : T y by move: Uy; change (T (G (F y)) -> T y); rewrite GF.
    by exists y; [split | rewrite GF].
  + move=> _ [x [Ax Tx] <-]; exists (F x).
    * split; first by exists x.
      by change (T (G (F x))); rewrite GF.
    * by rewrite GF.
Qed.

Theorem mk2_9_13_comparison_isometric_curvature_bound (A : set E) (d : R) :
  @is_euclidean_submanifold R n k 2 A ->
  (@mk2_height_curvature_bound R n k A <= d%:E)%E ->
  (@mk2_height_curvature_bound R n k (F @` A) <= d%:E)%E.
Proof.
move=> manifold upper.
have image_manifold := mk2_9_13_comparison_isometric_submanifold manifold.
rewrite (@mk2_4_2_curvature_second_form R n k A manifold) in upper.
rewrite (@mk2_4_2_curvature_second_form R n k (F @` A) image_manifold).
apply: ge_ereal_sup=> c [->|[x [b [[a Aa <-] [form ->]]]]].
- apply: le_trans _ upper; apply: ereal_sup_ubound; by left.
- have pull := @allard_2_5_1_second_form_pullback R n F G GF FG norm_F pair_F A a b form.
  have pull_bound : (mk2_second_fundamental_form_norm (Tan A a)
      (fun v w => G (b (F v) (F w))) <= d%:E)%E.
    apply: le_trans _ upper; apply: ereal_sup_ubound; right.
    by exists a, (fun v w => G (b (F v) (F w))).
  apply: ge_ereal_sup=> u [->|[v [w [Tv [Tw [v1 [w1 ->]]]]]]].
  + apply: le_trans _ pull_bound; apply: ereal_sup_ubound; by left.
  + have Tv' : Tan A a (G v).
      apply: (@allard_2_5_1_tangent_linear_isometry R n F norm_F A a (G v)).1.
      by rewrite FG.
    have Tw' : Tan A a (G w).
      apply: (@allard_2_5_1_tangent_linear_isometry R n F norm_F A a (G w)).1.
      by rewrite FG.
    have norm_G t : N (G t) = N t by rewrite -{2}(FG t) norm_F.
    apply: le_trans _ pull_bound; apply: ereal_sup_ubound; right.
    exists (G v), (G w); split; first exact: Tv'.
    split; first exact: Tw'.
    split; first by rewrite norm_G.
    split; first by rewrite norm_G.
    by rewrite !FG norm_G.
Qed.

End ComparisonCurvatureIsometry.
