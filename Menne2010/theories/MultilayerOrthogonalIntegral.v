(** Menne (2010), proof of Lemma 3.11, p. 384. Orthogonal
    alignment carries each rectifiable summand of an integral
    varifold to its image with the same positive integer weight. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom OrthogonalMaps EuclideanRectangularAdjoint HomeomorphismUP HausdorffMeasure MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward PartialFunctionUP NonnegativeSum RectifiableSetUP RectifiableElementary
  FiniteMeasureRectifiableImages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold
  AllardRectifiableSeries AllardImageVarifold AllardImageVarifoldMaps AllardLocalVarifoldSimilarity.
From Menne2010 Require Import MultilayerOrthogonalPlanes MultilayerOrthogonalVarifold MultilayerOrthogonalTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOrthogonalIntegral.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation G := (projection_grassmann R n k).
Local Notation P S := (set_val S : Hom E E).
Variable u : {linear E -> E}.
Local Notation L := (hom_of_linear u).
Local Notation v := (hom_as_linear (euclidean_rectangular_adjoint L)).
Local Notation F := (fun x : X => (u x : X)).
Local Notation F' := (fun x : X => (v x : X)).
Local Notation FG := (@image_bundle_map R n k u (fun _ => L)).
Local Notation plane := (@projection_grassmann_image R n k L).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_hausdorff (A : set X) : H (F @` A) = H A.
Proof.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have distance x y : mdist (F x) (F y) = 1 * mdist x y.
  by rewrite mul1r !inner_metric_distanceE -linearB (orthogonal_map_norm IP IP orthogonal_u).
have equal := @allard_hausdorff_similarity R X F F' 1 k ltr01
  (homeomorphism_left_inverse homeomorphism) (homeomorphism_right_inverse homeomorphism) distance A.
by rewrite expr1n mul1e in equal.
Qed.

Lemma menne_3_11_orthogonal_preimage_image (A : set X) : F @^-1` (F @` A) = A.
Proof.
have injective_F := can_inj (homeomorphism_left_inverse (@menne_3_11_orthogonal_homeomorphism R n u orthogonal_u)).
apply/seteqP; split=> x; last exact: preimage_image.
by move=> [y Ay equal]; move/injective_F: equal=> <-.
Qed.

Lemma menne_3_11_orthogonal_image_preimage (A : set X) : F @` (F @^-1` A) = A.
Proof.
have inverse_r := homeomorphism_right_inverse (@menne_3_11_orthogonal_homeomorphism R n u orthogonal_u).
apply/seteqP; split; first exact: image_preimage_subset.
by move=> y Ay; exists (v y); rewrite /preimage /= inverse_r.
Qed.

Lemma menne_3_11_orthogonal_restricted_hausdorff (A : set X) :
  measure_restrict H (F @` A) = measure_pushforward F (measure_restrict H A).
Proof.
apply: funext=> B.
have transport := menne_3_11_orthogonal_hausdorff (F @^-1` ((F @` A) `&` B)).
by rewrite menne_3_11_orthogonal_image_preimage preimage_setI menne_3_11_orthogonal_preimage_image in transport.
Qed.

Lemma menne_3_11_orthogonal_locally_rectifiable (A : set X) :
  @is_locally_rectifiable_set R n k A -> @is_locally_rectifiable_set R n k (F @` A).
Proof.
move=> [measurable local].
split.
- move=> B.
  have transport D : H (F @^-1` D) = H D.
    by rewrite -(menne_3_11_orthogonal_hausdorff (F @^-1` D)) menne_3_11_orthogonal_image_preimage.
  have inter : F @^-1` (B `&` (F @` A)) = (F @^-1` B) `&` A.
    by rewrite preimage_setI menne_3_11_orthogonal_preimage_image.
  have diff : F @^-1` (B `\` (F @` A)) = (F @^-1` B) `\` A.
    by rewrite /setD preimage_setI -preimage_setC menne_3_11_orthogonal_preimage_image.
  rewrite -(transport B) -(transport (B `&` (F @` A))) -(transport (B `\` (F @` A))) inter diff.
  exact: (measurable (F @^-1` B)).
- move=> K compact_K.
  have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
  have inv_l : cancel u v := homeomorphism_left_inverse homeomorphism.
  have inv_r : cancel v u := homeomorphism_right_inverse homeomorphism.
  have inv_image : (F @^-1` K) = F' @` K.
    apply/seteqP; split=> x.
    + move=> close; exists (F x); first exact: close.
      exact: inv_l x.
    + move=> [y Ky <-]; change (K (u (v y))); by rewrite (inv_r y).
  have compact_pre : compact (F @^-1` K).
    rewrite inv_image; exact: (continuous_compact (continuous_subspaceT
      (homeomorphism_inverse_continuous homeomorphism)) compact_K).
  rewrite -(menne_3_11_orthogonal_image_preimage ((F @` A) `&` K))
    preimage_setI menne_3_11_orthogonal_preimage_image.
  apply: (@hausdorff_measure_rectifiable_lipschitz_image R X X k _ F _ (local _ compact_pre)).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  by move=> x y _ _; rewrite mul1r !inner_metric_distanceE -linearB (orthogonal_map_norm IP IP orthogonal_u).
Qed.

Lemma menne_3_11_orthogonal_plane_surjective (S : G) : exists T, plane T = S.
Proof.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have inverse_l : cancel u v := homeomorphism_left_inverse homeomorphism.
have inverse_r : cancel v u := homeomorphism_right_inverse homeomorphism.
have orthogonal_v := orthogonal_inverse orthogonal_u inverse_r.
pose T := @projection_grassmann_image R n k (hom_of_linear v) S.
exists T; apply: projection_grassmann_ext; apply: hom_ext=> x.
rewrite -{1}(inverse_r x) (@menne_3_11_orthogonal_image_plane R n k u orthogonal_u T).
by rewrite /T (@menne_3_11_orthogonal_image_plane R n k v orthogonal_v S) inverse_r.
Qed.

Lemma menne_3_11_orthogonal_set_varifold (A : set X) (B : set GB) :
  @set_varifold R n k (F @` A) B = @set_varifold R n k A (FG @^-1` B).
Proof.
rewrite /set_varifold -[RHS]menne_3_11_orthogonal_hausdorff; congr H.
apply/seteqP; split=> y.
- move=> [[x Ax <-] [S [tangent inside]]].
  have [T same_plane] := menne_3_11_orthogonal_plane_surjective S.
  subst S.
  exists x=> //; split=> //; exists T; split; last exact: inside.
  apply/(@menne_3_11_orthogonal_tangent_plane R n k u orthogonal_u (measure_restrict H A) x T).
  by rewrite -menne_3_11_orthogonal_restricted_hausdorff.
- move=> [x [Ax [S [tangent inside]]] <-]; split; first by exists x.
  exists (plane S); split; last exact: inside.
  by rewrite menne_3_11_orthogonal_restricted_hausdorff
    (@menne_3_11_orthogonal_tangent_plane R n k u orthogonal_u).
Qed.

Theorem menne_3_11_orthogonal_integral_varifold (V : set GB -> \bar R) :
  is_integral_varifold V -> is_integral_varifold (@image_varifold R n k u (fun _ => L) V).
Proof.
move=> [is_V [c [A [VA [positive local set_VA summation]]]]].
split; first exact: (allard_3_2_1_varifold is_V (@menne_3_11_orthogonal_immersion R n u orthogonal_u)).
have image_local i := menne_3_11_orthogonal_locally_rectifiable (local i).
exists c, (fun i => F @` A i), (fun i => set_varifold (F @` A i)); split=> //.
- by move=> i; exact: set_varifold_set_varifold.
- move=> B; rewrite (@menne_3_11_orthogonal_pushforward R n k u orthogonal_u V is_V) /measure_pushforward summation.
  congr nonnegative_sum; apply: funext=> i.
  rewrite menne_3_11_orthogonal_set_varifold.
  by rewrite (set_varifold_unique (set_VA i) (set_varifold_set_varifold (local i))).
Qed.

End MultilayerOrthogonalIntegral.
