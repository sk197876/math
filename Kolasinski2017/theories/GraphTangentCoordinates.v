(** Kolasiński (2017), Remarks 4.1 and 4.2 and Corollary 4.3,
    p. 867. Use the orthogonal coordinates of the graph and its
    derivative, including for a subset of the graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  NormDifferentialUP NormDifferentialLinear NormDifferentialArithmetic ProductInnerDifferential
  NormFiniteLinearBound NormLinearIsometryInverse FiniteNormLinearRangeClosed SectionTangentImage
  TangentConeUP TangentConeBasic ModuleQuotient SubspaceCarrier GrassmannSubspaces GrassmannHomogeneousSpace
  GrassmannDimensionInclusion.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition
  AllardGrassmannSubspaces.
From Kolasinski2017 Require Import GraphSlopeProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphTangentCoordinates.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R (n-m)).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R (n-m)).
Local Notation H := (Hom X X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation hNZ := (inner_norm_real_norm hC).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OW := (@euclidean_operator_norm R m (n-m)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).
Local Notation Tan S x := (norm_tangent_cone N S x).

Variables (p : Hom X Y) (j : Hom Y X) (k : Hom Z X).

Definition kolasinski_2017_4_1_graph (f : Y -> Z) (x : Y) : X :=
  j x+k (f x).

Definition kolasinski_2017_graph_linear (D : Hom Y Z) : Hom Y X :=
  j+hom_comp k D.

Definition kolasinski_2017_graph_coordinates (t : H) :=
  [ /\ cancel j p,
    t = hom_comp j p,
    (forall x, N (j x) = NY x),
    (forall z, N (k z) = NZ z) &
    forall z, p (k z) = 0 ].

Lemma kolasinski_2017_graph_base (t : H) (f : Y -> Z) :
  kolasinski_2017_graph_coordinates t -> cancel (kolasinski_2017_4_1_graph f) p.
Proof.
move=> [hJ _ _ _ hK] x.
by rewrite /kolasinski_2017_4_1_graph (linD (hom_linear p)) hJ hK addr0.
Qed.

Lemma kolasinski_2017_graph_has_differential (t : H) (A : set Y) (f : Y -> Z)
    (x : Y) (D : Hom Y Z) :
  kolasinski_2017_graph_coordinates t -> has_norm_differential NY NZ A f x D ->
  has_norm_differential NY N A (kolasinski_2017_4_1_graph f) x (kolasinski_2017_graph_linear D).
Proof.
move=> [_ _ hJ hK _] hD.
have hj := @norm_linear_isometry_bounded R Y X NY N j hJ.
have hk := @norm_linear_isometry_bounded R Z X NZ N k hK.
have hDj := @norm_differential_linear R Y X NY N hNY NX A x j (norm_differential_interior hD) hj.
have hDk := @norm_differential_postcompose_linear R Y Z X NY NZ N hNY hNZ NX A f x D k hk hD.
exact: (norm_differential_add NX hDj hDk).
Qed.

Lemma kolasinski_2017_graph_tangent_of_subset (s t : H) (A : set Y) (f : Y -> Z)
    (Sigma : set X) (a : X) (D : Hom Y Z) :
  proj s -> kolasinski_2017_graph_coordinates t ->
  Sigma a -> Sigma `<=` (kolasinski_2017_4_1_graph f @` A) ->
  (forall z, s z = z <-> Tan Sigma a z) ->
  has_norm_differential NY NZ A f (p a) D ->
  forall z, s z = z <-> kolasinski_2017_linear_graph t (hom_comp k (hom_comp D p)) z.
Proof.
move=> hs hCoor ha hSub hProj hD.
pose F := kolasinski_2017_4_1_graph f.
pose L := kolasinski_2017_graph_linear D.
have hF := @kolasinski_2017_graph_base t f hCoor.
have [x hx hxE] := hSub a ha.
have hAx : F (p a) = a.
  by change (F x = a) in hxE; rewrite -hxE hF.
have hB := @norm_finite_linear_bounded R X Y N NY NX hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n) p.
have hClosed := @finite_norm_linear_range_closed R Y X N NX n
  (@coordinate_basis R n) (@coordinate_basisP R n) L.
have hTan := @norm_section_tangent_image R Y X NY N hNY NX A F (p a) L p
  (kolasinski_2017_graph_has_differential hCoor hD) hB (fun y _=>hF y) hClosed.
rewrite hAx in hTan.
have hIn := @norm_tangent_mono R X N Sigma (F @` A) a hSub.
have [hJ hT hNJ hNK hK] := hCoor.
have hL : cancel L p.
  by move=> y; rewrite /L /kolasinski_2017_graph_linear hom_addE hom_compE
    (linD (hom_linear p)) hJ hK addr0.
have hLI : injective (hom_as_linear L) := can_inj hL.
pose W := GrassmannSubspace (linear_image_grassmann_pred (@coordinate_basisP R m) hLI).
pose S := orthogonal_projector_image hs.
have hP p0 : grassmann_val S p0 <-> s p0 = p0.
  rewrite orthogonal_projector_imageE; split.
  - by move=> [y hy]; rewrite -hy (orthogonal_projector_idempotent hs).
  - by move=> hp; exists p0.
have hW z : grassmann_val W z <-> range L z.
  change (linear_image_subspace (hom_as_linear L) z <-> range L z).
  rewrite linear_image_subspaceE; split.
  - by move=> [y hy]; exists y; [exact I|exact: hy].
  - by move=> [y _ hy]; exists y; exact: hy.
have hSW z : grassmann_val S z -> grassmann_val W z.
  move=> hz; apply/hW.
  rewrite -hTan.
  exact: hIn z ((hProj z).1 ((hP z).1 hz)).
have hEq := grassmann_equal_dimension_inclusion hSW.
move=> z; rewrite -(hP z) hEq (hW z).
split.
- move=> [y _ he].
  exists (j y); split.
  + by rewrite hT hom_compE hJ.
  + by rewrite !hom_compE hJ -he /L /kolasinski_2017_graph_linear hom_addE hom_compE.
- move=> [w [hw he]].
  have hWJ : j (p w) = w by rewrite -hom_compE -hT.
  exists (p w); first exact I.
  by rewrite /L /kolasinski_2017_graph_linear hom_addE !hom_compE hWJ.
Qed.

Lemma kolasinski_2017_graph_derivative_norm (t : H) (D : Hom Y Z) :
  proj t -> kolasinski_2017_graph_coordinates t ->
  ON (hom_comp k (hom_comp D p)) = OW D.
Proof.
move=> ht [hJ hT hNJ hNK hK].
pose L := hom_comp k (hom_comp D p).
have hN := @allard_projector_nonexpansion R n t (orthogonal_projector_idempotent ht)
  (orthogonal_projector_symmetric ht).
have hOW0 := hom_operator_norm_nonnegative hB hC (@coordinate_basisP R m) D.
have hON0 := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) L.
change (ON L = OW D).
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (@hom_operator_norm_least R X X _ _ hP hP n _ (@coordinate_basisP R n) L (OW D) hOW0)=> z.
  rewrite /L !hom_compE hNK.
  have hPu : NY (p z)<=N z by rewrite -hNJ -hom_compE -hT; exact: (hN z).1.
  exact: le_trans (@hom_operator_norm_bound R Y Z _ _ hB hC m _ (@coordinate_basisP R m) D (p z))
    (ler_wpM2l hOW0 hPu).
- apply: (@hom_operator_norm_least R Y Z _ _ hB hC m _ (@coordinate_basisP R m) D (ON L) hON0)=> y.
  have hL := @hom_operator_norm_bound R X X _ _ hP hP n _ (@coordinate_basisP R n) L (j y).
  by rewrite {1}/L !hom_compE hJ hNK hNJ in hL.
Qed.
End GraphTangentCoordinates.
