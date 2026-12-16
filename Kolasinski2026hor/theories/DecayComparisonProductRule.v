(** MK2, Lemma 9.13, product rule in the proof of
    eq:tilde-v-bounds. Differentiate the product first, then
    differentiate the evaluation of that derivative on a fixed vector. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormDifferentialLocal NormDifferentialArithmetic
  NormBoundedBilinearUP NormBilinearDifferentialAlgebra NormDifferentialBilinearProduct
  WhitneyExtensionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonProductRule.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation scale := (fun (t : R^o) (y : Y) => t *: y).
Local Notation bil := ((@scalar_vector_bounded_bilinear R Y NY hNY).1).
Variable A : set X.

Local Lemma mk2_9_13_scalar_vector_differential
    (chi : X -> R^o) (v : X -> Y) a (L : Hom X R^o) (M : Hom X Y) :
  has_norm_differential NX abs A chi a L ->
  has_norm_differential NX NY A v a M ->
  has_norm_differential NX NY A (fun x => chi x *: v x) a
    (norm_bilinear_product_linear_term bil (chi a) (v a) L M).
Proof.
apply: (@norm_differential_bilinear_product R X R^o Y Y NX abs NY NY
  hNX (@scalar_absolute_value_norm R) hNY hNY scale bil 1).
- exact: ler01.
- by move=> t y; rewrite mul1r (real_seminorm_scale hNY.1).
Qed.

Theorem mk2_9_13_comparison_product_rule
    (chi : X -> R^o) (v : X -> Y)
    (Dchi : X -> Hom X R^o) (Dv : X -> Hom X Y) :
  (forall a, A a -> has_norm_differential NX abs A chi a (Dchi a)) ->
  (forall a, A a -> has_norm_differential NX NY A v a (Dv a)) ->
  exists Dproduct : X -> Hom X Y,
    (forall a, A a -> has_norm_differential NX NY A (fun x => chi x *: v x) a (Dproduct a)) /\
    forall a u, Dproduct a u = Dchi a u *: v a+chi a *: Dv a u.
Proof.
move=> diff_chi diff_v.
exists (fun a => norm_bilinear_product_linear_term bil (chi a) (v a) (Dchi a) (Dv a)); split.
- by move=> a ha; exact: mk2_9_13_scalar_vector_differential (diff_chi a ha) (diff_v a ha).
- by move=> a u.
Qed.

Theorem mk2_9_13_comparison_second_product_rule
    (chi : X -> R^o) (v : X -> Y)
    (Dchi : X -> Hom X R^o) (Dv Dproduct : X -> Hom X Y)
    (D2chi : X -> X -> Hom X R^o) (D2v : X -> X -> Hom X Y) :
  (forall a, A a -> has_norm_differential NX abs A chi a (Dchi a)) ->
  (forall a, A a -> has_norm_differential NX NY A v a (Dv a)) ->
  (forall a, A a -> has_norm_differential NX NY A (fun x => chi x *: v x) a (Dproduct a)) ->
  (forall a u, A a -> has_norm_differential NX abs A (fun x => Dchi x u) a (D2chi a u)) ->
  (forall a u, A a -> has_norm_differential NX NY A (fun x => Dv x u) a (D2v a u)) ->
  exists D2product : X -> X -> Hom X Y,
    (forall a u, A a -> has_norm_differential NX NY A (fun x => Dproduct x u) a (D2product a u)) /\
    forall a u w, D2product a u w =
      D2chi a u w *: v a+Dchi a u *: Dv a w+
      (Dchi a w *: Dv a u+chi a *: D2v a u w).
Proof.
move=> diff_chi diff_v diff_product diff2_chi diff2_v.
have [F [diff_F F_value]] := mk2_9_13_comparison_product_rule diff_chi diff_v.
have eval_F a u : A a -> F a u = Dproduct a u.
  move=> ha.
  by rewrite (@norm_differential_unique R X Y NX NY hNX hNY A
    (fun x => chi x *: v x) a (F a) (Dproduct a) (diff_F a ha) (diff_product a ha)).
pose left a u := norm_bilinear_product_linear_term bil (Dchi a u) (v a) (D2chi a u) (Dv a).
pose right a u := norm_bilinear_product_linear_term bil (chi a) (Dv a u) (Dchi a) (D2v a u).
exists (fun a u => left a u+right a u); split.
- move=> a u ha.
  have left_diff := mk2_9_13_scalar_vector_differential (diff2_chi a u ha) (diff_v a ha).
  have right_diff := mk2_9_13_scalar_vector_differential (diff_chi a ha) (diff2_v a u ha).
  apply: (@norm_differential_domain_agreement R X Y NX NY hNX A _ (fun x => Dproduct x u)).
  + by move=> x hx; rewrite -(eval_F x u hx) F_value.
  + exact: (norm_differential_add hNY left_diff right_diff).
- by move=> a u w; rewrite hom_addE.
Qed.

End DecayComparisonProductRule.
