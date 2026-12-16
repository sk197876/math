(** Grafakos (2014), Definition 2.2.8, p. 108, and Theorem
    2.2.14(1), p. 112. The Fourier phase is Borel jointly in the
    spatial and frequency variables, and its real kernels are symmetric. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanCoordinateTopology RealMetricBackground NormMetric HilbertFormCompactness RealNormUP LocalUniquenessExample
  NormClassOneUP NormClassOneLaws NormClassZeroTopology NormRegularity
  CircularTrigonometrySealed EllipticLegendreTrigonometry
  BorelFunctionUP BorelFunctionBasic TopologicalProductMaps BorelFiniteRealProduct
  EllipticFrozenProductMeasurable.
From Grafakos2014 Require Import FourierPhase.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section JointKernel.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation M := (real_line_metric R).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation angle := (@grafakos_fourier_angle R n).
Local Notation cos := (@grafakos_fourier_cos R n).
Local Notation sin := (@grafakos_fourier_sin R n).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation tau := (2 * @CircularTrigonometry.half_period R).

Lemma grafakos_fourier_angle_symmetric (x y : T) : angle x y = angle y x.
Proof. by rewrite /grafakos_fourier_angle euclidean_inner_symmetric. Qed.

Lemma grafakos_fourier_joint_angle_borel :
  is_borel_function (fun p : T*T => (angle p.2 p.1 : M)).
Proof.
rewrite /grafakos_fourier_angle.
apply: borel_finite_real_product; first by apply: continuous_borel_function=> p; exact: cst_continuous.
apply: elliptic_borel_finite_scalar_sum=> i.
have hCoord p : {for p, continuous (fun z : T => (z i : M))} :=
  @euclidean_coordinate_continuous R n i p.
apply: borel_finite_real_product; apply: continuous_borel_function=> p.
- exact: (continuous_comp (@first_projection_continuous T T p) (@hCoord p.1)).
exact: (continuous_comp (@second_projection_continuous T T p) (@hCoord p.2)).
Qed.

Local Lemma scalar_kernel_borel (f : R^o -> R^o) :
  norm_class_zero NS NS setT f -> @is_borel_function M M f.
Proof.
move=> hf; apply: continuous_borel_function=> x.
have hx := @norm_class_zero_continuous_at R R^o R^o NS NS GS GS setT f x hf Logic.I.
exact: (continuous_comp (@scalar_line_to_norm_continuous R x)
  (continuous_comp hx (@scalar_norm_to_line_continuous R (f x)))).
Qed.

Theorem grafakos_fourier_joint_cos_borel :
  is_borel_function (fun p : T*T => (cos p.2 p.1 : M)).
Proof.
apply: (@borel_function_composition TT M M _ C grafakos_fourier_joint_angle_borel).
apply: scalar_kernel_borel.
have [D hD] := (@norm_class_firstP R R^o R^o NS NS GS GS setT C).1
  (@circular_cosine_class_one R).
exact: norm_class_one_zero hD.
Qed.

Theorem grafakos_fourier_joint_sin_borel :
  is_borel_function (fun p : T*T => (sin p.2 p.1 : M)).
Proof.
apply: (@borel_function_composition TT M M _ S grafakos_fourier_joint_angle_borel).
apply: scalar_kernel_borel.
have [D hD] := (@norm_class_firstP R R^o R^o NS NS GS GS setT S).1
  (@circular_sine_class_one R).
exact: norm_class_one_zero hD.
Qed.
End JointKernel.
