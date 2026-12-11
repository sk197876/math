(** Giusti (2003), Theorem 3.9, p. 94. The inequality for the
    difference of two approximants uses the difference of their
    actual differentials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import RealNormUP NormMetric Hom NormDifferentialUP NormDifferentialDirectional NormClassOneUP
  NormDifferentialSubtraction NormRegularity NormRegularityOperations.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevDerivativeDifference.
Variables (R : realType) (X : lmodType R) (NX : X -> R).
Hypothesis GX : is_real_norm NX.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (U : set X) (f g : X -> R^o) (F G : X -> Hom X R^o).
Local Notation C1 f F := (is_norm_class_one_field NX NS U f F).

Lemma giusti_3_9_class_one_difference :
  C1 f F -> C1 g G -> C1 (fun x => f x-g x) (fun x => F x-G x).
Proof.
move=> hf hg.
have hf0 := (@norm_class_firstP R X R^o NX NS GX GS U f).2 (ex_intro _ _ hf).
have hg0 := (@norm_class_firstP R X R^o NX NS GX GS U g).2 (ex_intro _ _ hg).
have hgN := @norm_class_scale R X R^o NX NS GX GS U g (-1) 1%N hg0.
have hDiff := @norm_class_add R X R^o NX NS GX GS U _ _ 1%N hf0 hgN.
have e : (fun x => f x+(-1:R)*:g x) = fun x => f x-g x.
  by apply: funext=> x; rewrite scaleN1r.
rewrite e in hDiff.
have [J hJ] := (@norm_class_firstP R X R^o NX NS GX GS U _).1 hDiff.
have hActual x (hx : U x) : has_norm_differential NX NS U (fun x => f x-g x) x ((F x)-(G x)).
  exact: (@norm_differential_subtract R X R^o NX NS GX GS U f g x (F x) (G x)
    (@norm_class_one_differential R X R^o NX NS U f F hf x hx)
    (@norm_class_one_differential R X R^o NX NS U g G hg x hx)).
have hEq x (hx : U x) : J x=F x-G x.
  exact: (@norm_differential_unique R X R^o NX NS GX GS U _ x _ _
    (@norm_class_one_differential R X R^o NX NS U _ J hJ x hx) (hActual x hx)).
constructor; first exact: norm_class_one_zero hJ.
- exact: hActual.
move=> x hx eps he.
have [d [hd hB]] := (@norm_class_one_continuity R X R^o NX NS U _ J hJ x hx) eps he.
exists d; split=> // y hy hyv z.
by rewrite -(hEq (x+y) hy) -(hEq x hx); exact: (hB y hy hyv z).
Qed.
End SobolevDerivativeDifference.
