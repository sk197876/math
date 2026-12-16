(** MK2, Corollary 3.17. The induced graph metric is of class
    one and its differential is the sum of the two adjoint
    product terms in the energy equation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormRegularityBilinear NormBoundedBilinearUP NormOpenDomainLaws
  NormDifferentialLinear NormDifferentialArithmetic NormBilinearDifferentialAlgebra
  NormDifferentialBilinearProduct ProductInnerDifferential TraceCyclic
  EuclideanHomOperator HomSpaceTopology HomSpaceNormTopology FiniteCoordinates
  NormFiniteLinearBound EuclideanRectangularAdjoint NormClassHigherOperatorInverseField
  ContinuousMultilinearSealed ContinuousOperatorUP.
From MK2 Require Import ReachGraphMetric ReachGraphEnergyIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphMetricClass.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation J := (Hom W V).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation NJ := (@euclidean_operator_norm R q m).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation GJ := (@euclidean_operator_norm_is_norm R q m).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation C := (@hom_comp R V W V).
Local Notation adj := (@euclidean_rectangular_adjoint R m q).

Local Definition adjoint_hom : Hom H J :=
  hom_of_linear (GRing.Linear.clone _ _ _ _ adj _).

Local Lemma adjoint_hom_bound : norm_bounded_linear NH NJ adjoint_hom.
Proof.
have [p [b hb]] := @hom_space_finite_basis R V W m (@coordinate_basis R m) (@coordinate_basisP R m)
  q (@coordinate_basis R q) (@coordinate_basisP R q).
exact: (@norm_finite_linear_bounded R H J NH NJ GH GJ p b hb adjoint_hom).
Qed.

Local Lemma graph_metric_composition_bound (A : J) (D : H) :
  NB (C A D) <= NJ A * NH D.
Proof.
have hA : 0 <= NJ A := hom_operator_norm_nonnegative hW hV (@coordinate_basisP R q) A.
have hD : 0 <= NH D := hom_operator_norm_nonnegative hV hW (@coordinate_basisP R m) D.
apply: hom_operator_norm_least; first exact: mulr_ge0 hA hD.
move=> v; rewrite hom_compE.
apply: le_trans (hom_operator_norm_bound hW hV (@coordinate_basisP R q) A (D v)) _.
have hDv : NW (D v) <= NH D * NV v :=
  hom_operator_norm_bound hV hW (@coordinate_basisP R m) D v.
have h := ler_wpM2l hA hDv.
by rewrite mulrA in h.
Qed.

Lemma mk2_graph_metric_class (A : set V) (D : V -> H) k :
  norm_class GV GH A D k -> norm_class GV GB A (fun x=>G (D x)) k.
Proof.
move=> hD.
have hAdj := @norm_class_postcompose_linear R V H J NV NH NJ GV GH GJ A D adjoint_hom k adjoint_hom_bound hD.
have hBound : norm_bounded_bilinear NJ NH NB C.
  split; first exact: hom_comp_bilinear.
  exists 1; split; first exact: ler01.
  by move=> f g; rewrite mul1r; exact: graph_metric_composition_bound.
have hComp := @norm_class_bilinear R V J H B NV NJ NH NB GV GJ GH GB A
  (fun x=>adjoint_hom (D x)) D C k hBound hAdj hD.
have hConst := @norm_class_constant R V B NV NB GV GB A (hom_of_linear (linear_id V)) k
  (fun x hx=>(@norm_class_continuous R V H NV NH GV GH A D k hD x hx).1).
exact: norm_class_add hConst hComp.
Qed.

Lemma mk2_graph_metric_has_differential (A : set V) (D : V -> H) x (K : Hom V H) :
  has_norm_differential NV NH A D x K ->
  exists L : Hom V B, has_norm_differential NV NB A (fun y=>G (D y)) x L /\
    forall w, L w=mk2_graph_metric_derivative (D x) (K w).
Proof.
move=> hD.
have hAdj := @norm_differential_postcompose_linear R V H J NV NH NJ GV GH GJ A D x K adjoint_hom
  adjoint_hom_bound hD.
have hb : bilinear C := hom_comp_bilinear _ _ _.
have hBound f g : NB (C f g) <= 1 * (NJ f * NH g).
  by rewrite mul1r; exact: graph_metric_composition_bound.
have hComp := @norm_differential_bilinear_product R V J H B NV NJ NH NB GV GJ GH GB C hb 1 A
  (fun y=>adjoint_hom (D y)) D x (hom_comp adjoint_hom K) K ler01 hBound hAdj hD.
have hConst := @norm_differential_constant R V B NV NB GV GB A x (hom_of_linear (linear_id V))
  (norm_differential_interior hD).
have hSum := norm_differential_add GB hConst hComp.
rewrite add0r in hSum.
exists (norm_bilinear_product_linear_term hb (adjoint_hom (D x)) (D x)
  (hom_comp adjoint_hom K) K); split; first exact hSum.
by move=> w; rewrite /norm_bilinear_product_linear_term.
Qed.
End ReachGraphMetricClass.
