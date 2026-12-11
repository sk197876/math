(** Giusti (2003), Theorem 3.7, p. 92. Compose a scalar field with
    x maps to |x|^(r+1) and identify the length of its actual gradient
    using the chain rule. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EllipticScalarGradient RealNormUP Hom NormClassOneUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormDifferentialUP NormDifferentialChain NormDifferentialLocal
  NormDifferentialDirectional NormHigherCurveDerivativeUP RealPower.
From Giusti2003 Require Import SobolevAbsolutePower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevAbsolutePowerComposition.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (u : X -> R^o) (D : X -> H) (r : R).
Hypotheses (hU : is_norm_class_one_field NX NS setT u D) (hr : 0 < r).
Local Notation f := (@giusti_3_7_absolute_power R r).
Local Notation c := (@giusti_3_7_absolute_power_coefficient R r).
Local Notation Df := (@giusti_3_7_absolute_power_linear R r).

Theorem giusti_3_7_absolute_power_composition :
  exists G : X -> H, is_norm_class_one_field NX NS setT (fun x => f (u x)) G /\
    forall x, NH (G x) = (r+1)*(real_power `|u x| r*NH (D x)).
Proof.
have hu := (@norm_class_firstP R X R^o NX NS GX GS setT u).2 (ex_intro _ D hU).
have hP := @giusti_3_7_absolute_power_class_one R r hr.
have hPow := (@norm_class_firstP R R^o R^o NS NS GS GS setT f).2 (ex_intro _ Df hP).
have hC := @norm_class_compose_on R X R^o R^o NX NS NS GX GS GS setT setT u f 1%N
  (fun _ _ => Logic.I) hu hPow.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS setT (fun x => f (u x))).1 hC.
exists G; split=> // x.
have h1 := @norm_class_one_differential R X R^o NX NS setT u D hU x Logic.I.
have h2 := @norm_class_one_differential R R^o R^o NS NS setT f Df hP (u x) Logic.I.
have h3 := norm_differential_chain GX GS GS h1 h2.
have h4 := @norm_differential_restrict R X R^o NX NS _ setT _ x _
  (fun _ _ => conj Logic.I Logic.I) (@norm_full_domain_interior R X NX x) h3.
have eG := norm_differential_unique GX GS (norm_class_one_differential hG Logic.I) h4.
have e : hom_comp (Df (u x)) (D x) = c (u x)*:D x.
  apply: hom_ext=> v.
  rewrite hom_compE hom_scaleE.
  change ((D x v)*c (u x) = c (u x)*(D x v)).
  exact: mulrC.
by rewrite eG e inner_normZ (@giusti_3_7_absolute_power_coefficient_norm R r hr); ring.
Qed.
End SobolevAbsolutePowerComposition.
