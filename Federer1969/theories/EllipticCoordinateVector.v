(** Federer (1969), 5.2.6, pp. 540–541. The scalar
    densities form one smooth vector-valued density.
    Their first partials are the actual entries of its
    gradient in the standard bases. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanCoordinateMetric EuclideanStiefelInnerSplitting
  EuclideanHomInnerCharts HomInnerCoordinates InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity NormRegularityOperations NormRegularityFiniteSum NormRegularityLinearMaps
  FieldCoordinateExpansion FieldCoordinateFunctional CurrentMapDifferential
  NormHigherCurveDerivativeUP EllipticScalarGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticCoordinateVector.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun t : R^o => `|t|).

(** Source for [elliptic_vector_of_scalar_fields]: the map
    with component densities g_j in Federer 5.2.6, pp. 540–541.
    Finite linear synthesis gives smoothness. Evaluation of
    the actual differential gives the displayed coordinate partials. *)
Theorem elliptic_vector_of_scalar_fields (U : set X) (g : 'I_k -> X -> R^o) :
  (forall x, U x -> norm_domain_interior NX U x) ->
  (forall j, norm_class_all_orders GX GS U (g j)) ->
  exists f : X -> Y, norm_class_all_orders GX GY U f /\
    (forall x j, f x j = g j x) /\
    forall x, U x -> forall v j,
      @current_map_differential R m k U f x v j = elliptic_scalar_gradient U (g j) x v.
Proof.
move=> hU hg.
pose f x := [ffun j => g j x].
pose L j := @scalar_coefficient_linear_map R Y (@coordinate_basis R k j).
have hL j : norm_bounded_linear NS NY (L j).
  exists (NY (@coordinate_basis R k j)); split; first exact: inner_norm_nonnegative.
  move=> t; change (NY (t *: @coordinate_basis R k j) <= NY (@coordinate_basis R k j)*`|t|).
  by rewrite inner_normZ mulrC.
have hSynth x : \sum_(j < k) L j (g j x) = f x.
  have h := @field_coordinate_expansion R k (f x).
  change ((\sum_(j < k) f x j *: @coordinate_basis R k j) = f x) in h.
  rewrite -[RHS]h.
  by apply: eq_bigr=> j _; rewrite /f ffunE.
have hClass : norm_class_all_orders GX GY U f.
  move=> j.
  have hS := @norm_class_finite_sum R X Y NX NY GX GY U [the finType of 'I_k]
    (fun i x => L i (g i x)) j hU
    (fun i => @norm_class_postcompose_linear R X R^o Y NX NS NY GX GS GY U
      (g i) (L i) j (hL i) (hg i j)).
  exact: (norm_class_domain_agreement (fun x _ => hSynth x) hS).
exists f; split=> //; split; first by move=> x j; rewrite /f ffunE.
move=> x hx v j.
pose P := @field_coordinate_functional R k j.
have hP : norm_bounded_linear NY NS P.
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1*NY y).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hDf := @current_map_differential_actual R m k U f hClass x hx.
have hCompose := norm_differential_postcompose GX hDf hP.
have he : (fun y => P (f y)) = g j.
  apply: funext=> y; change (f y j = g j y).
  by rewrite /f ffunE.
rewrite he in hCompose.
by rewrite (elliptic_scalar_gradient_correct hCompose) hom_compE.
Qed.

(** Source for [elliptic_euclidean_gradient_square]: the
    summed entries in the gradient bound of Federer 5.2.6,
    p. 540, are its squared Hilbert norm of 1.7.9, p. 35. *)
Lemma elliptic_euclidean_gradient_square (L : Hom X Y) :
  (inner_norm (@euclidean_hom_inner_productP R m k) L)^+2 =
    \sum_(i < m) \sum_(j < k) (L (@coordinate_basis R m i) j)^+2.
Proof.
rewrite inner_norm_sqr /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m) L L).
apply: eq_bigr=> i _.
rewrite /euclidean_inner_product.
by apply: eq_bigr=> j _; rewrite expr2.
Qed.
End EllipticCoordinateVector.
