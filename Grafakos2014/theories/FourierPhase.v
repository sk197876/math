(** Grafakos (2014), Definition 2.2.8 and Proposition 2.2.11(9).
    The real and negative imaginary kernels use the phase 2 pi x·xi. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology ring.
From Federer Require Import TensorUP Hom InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialScalar
  NormDifferentialDirectional NormHigherCurveDerivativeUP NormClassOneUP NormClassOneLaws
  NormClassOneLinear NormClassOneComposition NormClassOneRestriction
  NormOpenDomainLaws NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct CoordinateProjection CircularTrigonometrySealed CircularScalarLipschitz
  EllipticLegendreTrigonometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierPhase.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation tau := (2 * pi).

Definition grafakos_fourier_angle (xi x : X) : R := tau * dot x xi.
Definition grafakos_fourier_cos (xi x : X) : R := C (grafakos_fourier_angle xi x).
Definition grafakos_fourier_sin (xi x : X) : R := S (grafakos_fourier_angle xi x).

Local Lemma fourier_angle_linear xi : linear (grafakos_fourier_angle xi : X -> R^o).
Proof.
move=> a x y; rewrite /grafakos_fourier_angle (euclidean_inner_bilinear R m).1.
change (tau * (a * dot x xi + dot y xi) = a * (tau * dot x xi) + tau * dot y xi).
by ring.
Qed.

Local Definition fourier_angle_map xi : Hom X R^o :=
  @HomMap R X R^o (grafakos_fourier_angle xi)
    (introT (asboolP _) (fourier_angle_linear xi)).

Local Lemma fourier_angle_mapE xi x :
  fourier_angle_map xi x = grafakos_fourier_angle xi x.
Proof. by []. Qed.

Local Lemma fourier_angle_class_one xi :
  is_norm_class_one_field NX NS setT (fourier_angle_map xi) (fun _ => fourier_angle_map xi).
Proof.
apply: (@norm_class_one_linear_field R X R^o NX NS GX GS).
  by move=> x _; apply: norm_full_domain_interior.
exists (`|tau| * NX xi); split.
  exact: mulr_ge0 (normr_ge0 _) (inner_norm_nonnegative hX xi).
move=> x; rewrite fourier_angle_mapE.
change (`|tau * dot x xi| <= (`|tau| * NX xi) * NX x).
rewrite normrM -[(_ * NX xi) * NX x]mulrA [NX xi * NX x]mulrC.
exact: (@ler_wpM2l R `|tau| (normr_ge0 _) _ _ (inner_cauchy hX x xi)).
Qed.

Definition grafakos_fourier_cos_differential (xi x : X) : Hom X R^o :=
  hom_comp (@scalar_coefficient_linear_map R R^o (- grafakos_fourier_sin xi x))
    (fourier_angle_map xi).
Definition grafakos_fourier_sin_differential (xi x : X) : Hom X R^o :=
  hom_comp (@scalar_coefficient_linear_map R R^o (grafakos_fourier_cos xi x))
    (fourier_angle_map xi).

Local Lemma fourier_phase_compose_class_one (g : R^o -> R^o)
    (D : R^o -> Hom R^o R^o) xi :
  is_norm_class_one_field NS NS setT g D ->
  is_norm_class_one_field NX NS setT (fun x => g (fourier_angle_map xi x))
    (fun x => hom_comp (D (fourier_angle_map xi x)) (fourier_angle_map xi)).
Proof.
move=> hg.
apply: norm_class_one_field_open_restriction
  (norm_class_one_composite_field GX GS GS (fourier_angle_class_one xi) hg).
- by move=> x _; split.
by move=> x _; apply: norm_full_domain_interior.
Qed.

Lemma grafakos_fourier_cos_class_one xi :
  is_norm_class_one_field NX NS setT (grafakos_fourier_cos xi)
    (grafakos_fourier_cos_differential xi).
Proof.
have [D hD] := (@norm_class_firstP R R^o R^o NS NS GS GS setT C).1
  (@circular_cosine_class_one R).
have hDE t : D t = @scalar_coefficient_linear_map R R^o (- S t).
  exact: (norm_differential_unique GS GS
    (norm_class_one_differential hD (I : setT t)) (circular_cosine_full_differential t)).
have hEq : D = (fun t => @scalar_coefficient_linear_map R R^o (- S t)).
  exact: funext hDE.
rewrite hEq in hD.
exact: (fourier_phase_compose_class_one xi hD).
Qed.

Lemma grafakos_fourier_sin_class_one xi :
  is_norm_class_one_field NX NS setT (grafakos_fourier_sin xi)
    (grafakos_fourier_sin_differential xi).
Proof.
have [D hD] := (@norm_class_firstP R R^o R^o NS NS GS GS setT S).1
  (@circular_sine_class_one R).
have hDE t : D t = @scalar_coefficient_linear_map R R^o (C t).
  exact: (norm_differential_unique GS GS
    (norm_class_one_differential hD (I : setT t)) (circular_sine_full_differential t)).
have hEq : D = (fun t => @scalar_coefficient_linear_map R R^o (C t)).
  exact: funext hDE.
rewrite hEq in hD.
exact: (fourier_phase_compose_class_one xi hD).
Qed.

Lemma grafakos_fourier_cos_coordinate xi x (j : 'I_m) :
  grafakos_fourier_cos_differential xi x (@coordinate_basis R m j) =
  (- (tau * xi j)) * grafakos_fourier_sin xi x.
Proof.
rewrite /grafakos_fourier_cos_differential hom_compE /scalar_coefficient_linear_map
  fourier_angle_mapE /grafakos_fourier_angle euclidean_inner_symmetric euclidean_inner_basis.
change ((tau * xi j) * (- grafakos_fourier_sin xi x) =
  (- (tau * xi j)) * grafakos_fourier_sin xi x).
by rewrite mulrN mulNr.
Qed.

Lemma grafakos_fourier_sin_coordinate xi x (j : 'I_m) :
  grafakos_fourier_sin_differential xi x (@coordinate_basis R m j) =
  (tau * xi j) * grafakos_fourier_cos xi x.
Proof.
by rewrite /grafakos_fourier_sin_differential hom_compE /scalar_coefficient_linear_map
  fourier_angle_mapE /grafakos_fourier_angle euclidean_inner_symmetric euclidean_inner_basis.
Qed.
End FourierPhase.
