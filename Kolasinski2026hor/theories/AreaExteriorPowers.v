(** MK2, Remark 7.3. On the line t L, the squared exterior norm
    of degree i has scalar factor t^(2i). The exterior power in
    degree one is L with its original Hilbert inner product. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLinearMaps EuclideanHomInnerCharts
  EuclideanExteriorGramRank EuclideanStiefelInnerSplitting
  InnerNorm InnerExterior InnerExteriorPositivity InnerExteriorLowDegrees InnerExteriorBasis
  Bilinear InnerProductUP HomInner HomInnerCoordinates ExteriorIndices FiniteExteriorPowers FiniteOrdinalBasis
  ExteriorDegreeOneNorm ExteriorGrading ExteriorMaps ExteriorPowers
  ExteriorMapNormContinuity ExteriorMapScaling SingleIndexContraction
  OrthonormalFamilies SingleCoordinateProjection TwoCoordinateSelections HomCompositionDeterminant
  ExteriorAlgebra GradedComponents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [area_exterior_gram_scale]: Federer 1.7.6, p. 33,
    and MK2 Remark 7.3. The exterior power of t L scales by t^i. *)
Lemma area_exterior_gram_scale (R : realType) m n q t
    (L : Hom (R_n R m) (R_n R n)) :
  euclidean_exterior_gram q (t *: L) = t ^+ (q + q) * euclidean_exterior_gram q L.
Proof.
have hs : hom_of_linear (exterior_power_map (hom_as_linear (t *: L)) q) =
    t ^+ q *: hom_of_linear (exterior_power_map (hom_as_linear L) q).
  apply: hom_ext=> x.
  rewrite hom_scaleE !hom_of_linearE.
  apply: exterior_power_map_scale=> v.
  by rewrite !hom_as_linearE hom_scaleE.
rewrite /euclidean_exterior_gram hs.
rewrite !(bilZl (inner_bilinear (hom_inner_productP _ _ _)))
  !(bilZr (inner_bilinear (hom_inner_productP _ _ _))).
by rewrite exprD scalerA.
Qed.

(** Source for [area_exterior_gram_first_degree]: MK2, Remark 7.3.
    Degree one contributes the quadratic Hilbert norm square of L. *)
Lemma area_exterior_gram_first_degree (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) :
  euclidean_exterior_gram 1 L = euclidean_hom_inner_product L L.
Proof.
pose h2 := euclidean_two_nonzero R.
pose e := fun i : 'I_#|{:Lambda m 1}| =>
  @finite_e_lambda R m (R_n R m) (@coordinate_basis R m) 1 (enum_val i).
pose hb := finite_ordinal_basis (@finite_e_lambda_basis R m (R_n R m)
  (@coordinate_basis R m) (@coordinate_basisP R m) h2 1).
have ho : orthonormal_family
    (@exterior_inner_form R h2 (R_n R m) (@euclidean_inner_product R m)
      (@euclidean_inner_productP R m) 1) e.
  move=> i j; rewrite /e /finite_e_lambda
    (@exterior_orthonormal_family R h2 (R_n R m) (@euclidean_inner_product R m)
      (@euclidean_inner_productP R m) m (@coordinate_basis R m)
      (@euclidean_coordinate_orthonormal_family R m) 1).
  by rewrite (inj_eq enum_val_inj).
rewrite /euclidean_exterior_gram (hom_inner_orthonormal_sum _ _ hb hb ho).
rewrite /euclidean_hom_inner_product
  (hom_inner_orthonormal_sum _ _ (@coordinate_basisP R m) (@coordinate_basisP R m)
    (@euclidean_coordinate_orthonormal_family R m)).
pose coord (i : 'I_#|{:Lambda m 1}|) := tnth (val (enum_val i : Lambda m 1)) ord0.
have hBij : bijective coord.
  have hEnum := @enum_val_bijective (Finite.clone (Lambda m 1) _).
  have hCoordinate : bijective (fun lambda : Lambda m 1 => tnth (val lambda) ord0).
    exists (@single_coordinate_selection m).
    - move=> lambda; exact: esym (singleton_selection_from_coordinate lambda).
    - move=> i; by rewrite /single_coordinate_selection /= tnth0.
  have [d hd hdt] := hEnum.
  have [c hc hct] := hCoordinate.
  exists (d \o c).
  - move=> i; by rewrite /coord /= hc hd.
  - move=> i; by rewrite /coord /= hdt hct.
rewrite [RHS](reindex coord (onW_bij _ hBij)).
apply: eq_bigr=> i _.
have he : e i = exterior_first_inclusion (R_n R m) (@coordinate_basis R m (coord i)).
  rewrite /e /finite_e_lambda.
  have ht : val (enum_val i : Lambda m 1) = [tuple coord i].
    apply: eq_from_tnth=> j; by rewrite (ord1 j) /coord tnth0.
  rewrite ht.
  rewrite exterior_first_word.
  apply: val_inj.
  change (component_val (e_lambda (@coordinate_basis R m) [tuple coord i]) =
    component_val (e_lambda (@idfun (R_n R m)) [tuple @coordinate_basis R m (coord i)])).
  by rewrite !e_lambdaE.
change (exterior_inner_form h2 (@euclidean_inner_productP R n)
  (exterior_power_map (hom_as_linear L) 1 (e i))
  (exterior_power_map (hom_as_linear L) 1 (e i)) =
  euclidean_inner_product (L (@coordinate_basis R m (coord i)))
    (L (@coordinate_basis R m (coord i)))).
by rewrite !he !exterior_map_first_inclusion exterior_inner_first.
Qed.
