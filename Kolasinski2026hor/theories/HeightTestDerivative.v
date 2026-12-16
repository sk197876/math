(** MK2, Lemma 4.7. Differentiate the squared cutoff times the
    displacement and evaluate the first term on the test plane. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP
  HomInner NormDifferentialUP NormDifferentialScalarProduct NormHigherCurveDerivativeUP
  NormMetric.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTestDerivative.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (fun t : R^o=>`|t|).
Local Notation IP := (hom_inner hP hP bP).

Lemma mk2_height_test_vector_differential (G : set X) (phi : X -> R)
    (alpha : X -> X) (x : X) (Dphi : Hom X R^o) (Da : H) :
  has_norm_differential N NR G phi x Dphi ->
  has_norm_differential N N G alpha x Da ->
  exists Dg : H,
    has_norm_differential N N G (fun y=>phi y^+2*:alpha y) x Dg /\
    forall s : H, is_orthogonal_projector hP bP m s ->
      IP Dg s = 2*phi x*Dphi (s (alpha x)) + phi x^+2*IP Da s.
Proof.
move=> hP0 hDa.
have hDf := norm_differential_scalar_product NX (@scalar_absolute_value_norm R) hP0 hP0.
pose L := (2*phi x)*:Dphi.
have hL : @scalar_vector_product_linear_term R X R^o (phi x) (phi x) Dphi Dphi = L.
  apply: hom_ext=> u.
  rewrite /scalar_vector_product_linear_term (linD (hom_eval_linear u)) hom_compE /L.
  change (Dphi u*phi x+phi x*Dphi u=(2*phi x)*Dphi u).
  nra.
rewrite hL in hDf.
change (has_norm_differential N NR G (fun y=>phi y^+2) x L) in hDf.
have hDg := norm_differential_scalar_product NX NX hDf hDa.
exists (scalar_vector_product_linear_term (phi x^+2) (alpha x) L Da); split=> // s hs.
have he : hom_comp (scalar_coefficient_linear_map (alpha x)) L = rank_one_map L (alpha x).
  by apply: hom_ext=> u; rewrite hom_compE rank_one_mapE.
rewrite /scalar_vector_product_linear_term he (bilDl (inner_bilinear (hom_inner_productP hP hP bP)))
  (bilZl (inner_bilinear (hom_inner_productP hP hP bP))) (allard_2_3_4 hs).
by rewrite /L (linZ (hom_eval_linear _)).
Qed.
End HeightTestDerivative.
