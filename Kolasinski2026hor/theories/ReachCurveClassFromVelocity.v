(** MK2, Corollary 3.17. A curve whose actual velocity
    has class k has class k+1, in the same norm
    differentiability representation as the graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom RealNormUP NormDifferentialUP NormDifferentialScalar
  NormDifferentialLocal NormOpenDomainLaws NormHigherCurveDerivativeUP NormedCurveDerivativeUP
  NormRegularity NormClassOneUP NormRegularityLinearMaps NormClassHigherFromDerivative NormClassHigherUP NormHigherDifferentialFirst
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearNorm ContinuousMultilinearScalarLift FamilyUpdate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachCurveClassFromVelocity.
Variable R : realType.
Variable Y : lmodType R.
Variable NY : Y->R.
Hypothesis GY : is_real_norm NY.
Local Notation X := R^o.
Local Notation NX := (fun z:X=>`|z|).
Local Notation GX := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j=>@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j=>@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation NZ := (fun j=>@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j=>@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation GZ := (continuous_multilinear_norm_is_norm GY (hZ 1%N)).
Local Notation W := (fun j=>@ContinuousMultilinear.space R j X (Z 1%N) NX (NZ 1%N) GX GZ).
Local Notation ew := (fun j=>@ContinuousMultilinear.evaluation R j X (Z 1%N) NX (NZ 1%N) GX GZ).
Local Notation NW := (fun j=>@ContinuousMultilinear.norm R j X (Z 1%N) NX (NZ 1%N) GX GZ).
Local Notation hW := (fun j=>@ContinuousMultilinear.laws R j X (Z 1%N) NX (NZ 1%N) GX GZ).

Lemma mk2_curve_class_from_velocity (f v : X -> Y) k :
  norm_class GX GY setT v k ->
  (forall t, has_normed_curve_derivative NY f t (v t)) ->
  norm_class GX GY setT f k.+1.
Proof.
move=> hv hDer.
pose phi (args : {ffun 'I_1 -> X}) : X := args ord0.
have hPhi : @norm_bounded_multilinear R 1 X X NX NX phi.
  split.
  - by move=> u i a x y; rewrite /phi (ord1 i) !family_with_in.
  - exists 1; split; first exact: ler01.
    by move=> u; rewrite big_ord1 /phi mul1r.
have [L [hLE hLB]] := @continuous_multilinear_scalar_lift_exists R 1 X Y (Z 1%N)
  NX NY GY (ev 1%N) (NZ 1%N) (hZ 1%N) phi hPhi.
pose D t := @scalar_coefficient_linear_map R Y (v t).
have hD t : has_norm_differential NX NY setT f t (D t).
  apply/(@norm_differential_real_source R Y NY GY).
  split; first exact: norm_full_domain_interior.
  by change (has_normed_curve_derivative NY f t (1*:v t)); rewrite scale1r; apply: hDer.
have hf : norm_class_zero NX NY setT f.
  move=> t _; split; first exact: norm_full_domain_interior.
  move=> eps he.
  exact: (@norm_differential_continuous_at R X Y NX NY GY setT f t (D t) (hD t) eps he).
have hF := @norm_class_postcompose_linear R X Y (Z 1%N) NX NY (NZ 1%N) GX GY GZ setT v L k hLB hv.
change (norm_class_higher NX NY ev NZ setT f (1+k)%N).
apply: (@norm_class_higher_from_derivative_field R 1 k X Y NX NY GX GY
  Z ev NZ hZ W ew NW hW setT f (fun t=>L (v t)) hf _ hF).
move=> t _.
apply/(@norm_higher_differential_first R X Y NX NY GX GY Z ev NZ hZ setT f t (L (v t))).
suff -> : @continuous_multilinear_one_operator R X Y (Z 1%N) NX NY
    (ev 1%N) (NZ 1%N) (hZ 1%N) (L (v t))=D t by exact: hD.
apply: hom_ext=> h.
change (ev 1%N [ffun _:'I_1=>h] (L (v t))=h*:v t).
by rewrite hLE /phi ffunE.
Qed.
End ReachCurveClassFromVelocity.
