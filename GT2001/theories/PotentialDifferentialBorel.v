(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    Evaluation of the smooth differential on a varying radial
    direction is Borel, as used in the polar integration formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanDistributionMeasureContext EuclideanScalarCoordinateMaps
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample NormClassOneUP
  NormClassOneDirectionalField NormClassZeroTopology NormBoundedLinearTopology
  Hom FiniteCoordinates FieldCoordinateExpansion TopologicalProductMaps RealMetricBackground BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  EllipticFrozenProductMeasurable.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialDifferentialBorel.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation ex := (@coordinate_basis R n).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypothesis hD : is_norm_class_one_field NX NS setT u D.

Theorem gt_7_14_differential_evaluation_borel :
  is_borel_function (fun p : T*T => (D p.1 p.2 : M)).
Proof.
have e : (fun p : T*T => (D p.1 p.2 : M)) =
    fun p : T*T => ((\sum_(i < n) (p.2 i)*D p.1 (ex i)) : M).
  apply: funext=> p.
  have h := congr1 (hom_as_linear (D p.1)) (@field_coordinate_expansion R n p.2).
  rewrite linear_sum hom_as_linearE in h.
  rewrite -{1}h; apply: eq_bigr=> i _; by rewrite linearZ hom_as_linearE.
rewrite e.
apply: elliptic_borel_finite_scalar_sum=> i.
apply: borel_finite_real_product; apply: continuous_borel_function.
- pose coord := @euclidean_scalar_coordinate_map R n i.
  have hCoord : continuous (fun p : XT => (coord p : ST)).
    exact: (@norm_bounded_linear_continuous R X R^o NX NS GX GS coord
      (euclidean_scalar_coordinate_bounded i)).
  move=> p.
  exact: (continuous_comp (@second_projection_continuous T T p)
    (continuous_comp (@euclidean_distribution_inner_to_norm R n p.2)
      (continuous_comp (hCoord p.2) (@scalar_norm_to_line_continuous R (p.2 i))))).
have hDir := @norm_class_one_directional_continuous R X R^o NX NS GX GS setT u D (ex i) hD.
move=> p.
have hAt := @norm_class_zero_continuous_at R X R^o NX NS GX GS setT
  (fun x => D x (ex i)) p.1 hDir Logic.I.
exact: (continuous_comp (@first_projection_continuous T T p)
  (continuous_comp (@euclidean_distribution_inner_to_norm R n p.1)
    (continuous_comp hAt (@scalar_norm_to_line_continuous R (D p.1 (ex i)))))).
Qed.
End PotentialDifferentialBorel.
