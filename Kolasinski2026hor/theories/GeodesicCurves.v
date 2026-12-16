(** MK2, Definition 3.14. A geodesic in a class-two submanifold
    has acceleration given by the second fundamental form on
    its actual velocity twice. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear ModuleQuotient GrassmannAbbreviations GrassmannSubspaces
  EuclideanInnerProduct InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormHigherCurveDerivativeUP RelativeClassUP EuclideanSubmanifoldUP SubmanifoldTangentPlane
  TangentConeUP TangentConeBasic TangentDifferentialImage.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Allard Require Import AllardFiniteSecondFundamentalFormUnique.
From MK2 Require Import RelativeIntervalCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicCurves.
Variables (R : realType) (n m : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation D := (@mk2_real_interval_derivative R E N hN).
Local Notation rel := (@norm_class_relative R X E NX N hNX hN).
Local Notation form := (@is_local_second_fundamental_form R n).

(** The actual derivative of a relative interval curve in M
    belongs to the tangent plane of M. This justifies applying
    the two tangent slots of the second fundamental form. *)
Lemma mk2_relative_interval_velocity_tangent (M : set E) (I : set X) (f : X -> E) :
  @is_euclidean_submanifold R n m 2 M -> mk2_nondegenerate_real_interval I ->
  rel I I f 2%N -> (forall z, I z -> M (f z)) ->
  forall t, I t -> Tan M (f t) (D I f t).
Proof.
move=> hM hI hf hImage t ht.
have [U [G [V [W [_ [htU [hMatch hD]]]]]]] :=
  @mk2_real_interval_class_two_derivatives R E N hN I f hI hf t ht.
have hMt := hImage t ht.
have [T hT] := @submanifold_tangent_plane R n m 2 M (f t) isT hM hMt.
pose L := @scalar_coefficient_linear_map R E (V t).
have h0 : grassmann_val T (L 0).
  rewrite (lin0 (hom_linear L)); exact: subspace_zero.
have hAdd x y : grassmann_val T (L x) -> grassmann_val T (L y) -> grassmann_val T (L (x+y)).
  rewrite (linD (hom_linear L)); exact: subspace_add.
have hScale c x : grassmann_val T (L x) -> grassmann_val T (L (c*:x)).
  rewrite (linZ (hom_linear L)); exact: subspace_scale.
pose S := @Subspace R X (fun x=>grassmann_val T (L x)) h0 hAdd hScale.
have hG : G @` (I `&` U) `<=` M.
  move=> y [x [hx hxU] <-].
  by rewrite (hMatch x hx hxU).1; exact: hImage x hx.
have hUnder x : norm_tangent_cone NX I t x -> S x.
  move=> hx; change (grassmann_val T (L x)); rewrite -hT -(hMatch t ht htU).1.
  apply: (@norm_tangent_mono R E N (G @` (I `&` U)) M (G t) hG (L x)).
  exact: (@norm_differential_tangent_image R X E NX N hNX hN U I G t L (hD t htU).1 x hx).
have hOne := (mk2_real_interval_tangent_spans hI ht) S hUnder (1:X).
change (grassmann_val T (1*:V t)) in hOne.
by rewrite scale1r in hOne; rewrite hT (hMatch t ht htU).2.1.
Qed.

(** Source for [mk2_3_14_geodesic_curve]: MK2, Definition 3.14.
    The equation is evaluated with the actual derivatives of
    Definition 3.4 on the full nondegenerate interval. The local
    second fundamental form is specified by Allard 2.5(1). *)
Definition mk2_3_14_geodesic_curve (M : set E) (I : set X) (f : X -> E) :=
  @is_euclidean_submanifold R n m 2 M /\ mk2_nondegenerate_real_interval I /\
  (forall z, I z -> M (f z)) /\ rel I I f 2%N /\
  forall t, I t -> exists b, form M (f t) b /\ D I (D I f) t=b (D I f t) (D I f t).

(** The acceleration equation of Definition 3.14 holds with
    every representative of the second fundamental form. *)
Lemma mk2_geodesic_acceleration (M : set E) (I : set X) (f : X -> E) t b :
  mk2_3_14_geodesic_curve M I f -> I t -> form M (f t) b ->
  D I (D I f) t = b (D I f t) (D I f t).
Proof.
move=> [hM [hI [hImage [hRel hGeo]]]] ht hb.
have [b0 [hb0 ->]] := hGeo t ht.
have hV := @mk2_relative_interval_velocity_tangent M I f hM hI hRel hImage t ht.
exact: (@allard_2_5_1_finite_second_fundamental_form_unique R n m M (f t) b0 b
  hM (hImage t ht) hb0 hb (D I f t) (D I f t) hV hV).
Qed.

(** A field of second fundamental forms on M gives exactly
    the equation printed in Definition 3.14. *)
Lemma mk2_geodesic_with_second_fundamental_field (M : set E) (I : set X) (f : X -> E)
    (b : E -> E -> E -> E) :
  @is_euclidean_submanifold R n m 2 M -> mk2_nondegenerate_real_interval I ->
  (forall z, I z -> M (f z)) -> rel I I f 2%N ->
  (forall z, M z -> form M z (b z)) ->
  (mk2_3_14_geodesic_curve M I f <->
    forall t, I t -> D I (D I f) t=b (f t) (D I f t) (D I f t)).
Proof.
move=> hM hI hImage hRel hb; split.
- move=> hGeo t ht; exact: mk2_geodesic_acceleration hGeo ht (hb _ (hImage t ht)).
- move=> hGeo; split=> //; split=> //; split=> //; split=> // t ht.
  by exists (b (f t)); split; [exact: hb _ (hImage t ht)|exact: hGeo t ht].
Qed.
End GeodesicCurves.
