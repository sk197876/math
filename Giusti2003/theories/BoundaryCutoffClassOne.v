(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–353.
    The actual fields in the cutoff energy identity are derivatives
    of the smooth once- and twice-cutoff tangential quotients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP Hom NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormOpenDomainLaws
  NormRegularity NormRegularityBilinear DifferenceQuotientBasics NormHigherCurveDerivativeUP.
From Giusti2003 Require Import DifferenceQuotientCutoffEnergy.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCutoffClassOne.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Variable zeta : X -> R^o.
Variable J : X -> Hom X R^o.
Hypothesis hZ : is_norm_class_one_field NX NS setT zeta J.
Variable u : X -> Y.
Variable D : X -> H.
Hypothesis hU : is_norm_class_one_field NX NY setT u D.
Variables (e : X) (t : R).
Local Notation d f := (difference_quotient_dir f e t).
Local Notation q := (d u).
Local Notation P := (d D).
Local Notation Z x := (hom_comp (@scalar_coefficient_linear_map R Y (q x)) (J x)).

Local Lemma giusti_10_1_cutoff_quotient_first_class : is_norm_class_one_field NX NY setT q P.
Proof.
have hFull x (_ : setT x) := @norm_full_domain_interior R X NX x.
exact: (@difference_quotient_dir_class_one R X Y NX NY GX GY setT setT u e t D
  hU hFull (fun _ _ => Logic.I) (fun _ _ => Logic.I)).
Qed.

Lemma giusti_10_1_single_cutoff_quotient_class_one :
  is_norm_class_one_field NX NY setT (fun x => zeta x*:q x) (fun x => zeta x*:P x+Z x).
Proof.
have hQ := giusti_10_1_cutoff_quotient_first_class.
have hZc := (@norm_class_firstP R X R^o NX NS GX GS setT zeta).2 (ex_intro _ _ hZ).
have hQc := (@norm_class_firstP R X Y NX NY GX GY setT q).2 (ex_intro _ _ hQ).
have hc := @norm_class_scalar_product R X Y NX NY GX GY setT zeta q 1%N hZc hQc.
have [C hC] := (@norm_class_firstP R X Y NX NY GX GY setT _).1 hc.
have eC : C = fun x => zeta x*:P x+Z x.
  apply: funext=> x.
  apply: (@norm_differential_unique R X Y NX NY GX GY setT _ x).
  - exact: (@norm_class_one_differential R X Y NX NY setT _ C hC x Logic.I).
  exact: (@giusti_10_1_cutoff_differential R X Y NX NY GX GY setT zeta q x (J x) (P x)
    (@norm_class_one_differential R X R^o NX NS setT zeta J hZ x Logic.I)
    (@norm_class_one_differential R X Y NX NY setT q P hQ x Logic.I)).
by rewrite -eC.
Qed.

Theorem giusti_10_1_squared_cutoff_quotient_class_one :
  is_norm_class_one_field NX NY setT (fun x => (zeta x)^+2*:q x)
    (fun x => (zeta x)^+2*:P x+(2*zeta x)*:Z x).
Proof.
have hQ := giusti_10_1_cutoff_quotient_first_class.
have hZc := (@norm_class_firstP R X R^o NX NS GX GS setT zeta).2 (ex_intro _ _ hZ).
have hQc := (@norm_class_firstP R X Y NX NY GX GY setT q).2 (ex_intro _ _ hQ).
have hZ2 := @norm_class_scalar_product R X R^o NX NS GX GS setT zeta zeta 1%N hZc hZc.
have eSq : (fun x => zeta x*:zeta x) = fun x => (zeta x)^+2 : R^o.
  by apply: funext=> x; rewrite expr2.
rewrite eSq in hZ2.
have hc := @norm_class_scalar_product R X Y NX NY GX GY setT _ q 1%N hZ2 hQc.
have [C hC] := (@norm_class_firstP R X Y NX NY GX GY setT _).1 hc.
have eC : C = fun x => (zeta x)^+2*:P x+(2*zeta x)*:Z x.
  apply: funext=> x.
  apply: (@norm_differential_unique R X Y NX NY GX GY setT _ x).
  - exact: (@norm_class_one_differential R X Y NX NY setT _ C hC x Logic.I).
  exact: (@giusti_10_1_squared_cutoff_differential R X Y NX NY GX GY setT zeta q x (J x) (P x)
    (@norm_class_one_differential R X R^o NX NS setT zeta J hZ x Logic.I)
    (@norm_class_one_differential R X Y NX NY setT q P hQ x Logic.I)).
by rewrite -eC.
Qed.
End BoundaryCutoffClassOne.
