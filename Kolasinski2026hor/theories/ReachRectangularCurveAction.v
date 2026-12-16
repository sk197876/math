(** MK2, Corollary 3.17. The chain rule for the graph
    inclusion uses the rectangular derivative Df. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator HomSpaceTopology FiniteCoordinates
  NormDifferentialUP NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra
  NormDifferentialScalar NormDifferentialChain NormOpenDomainLaws NormHigherCurveDerivativeUP
  NormedCurveDerivativeUP NormRegularity NormRegularityBilinear NormBoundedBilinearUP.
From MK2 Require Import ReachGraphVelocityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachRectangularCurveAction.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation PV := (@euclidean_inner_product R m).
Local Notation PW := (@euclidean_inner_product R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ev := (fun (T:H) (v:V)=>T v).

Local Lemma rectangular_apply_bilinear : bilinear ev.
Proof.
split.
- move=> v c A D; by rewrite hom_addE hom_scaleE.
- move=> A; exact: hom_linear.
Qed.

Local Lemma rectangular_apply_bound (T:H) (v:V) :
  NW (T v)<=1*(NH T*NV v).
Proof.
rewrite mul1r.
exact: (@hom_operator_norm_bound R V W PV PW hV hW m (@coordinate_basis R m)
  (@coordinate_basisP R m) T v).
Qed.

Lemma mk2_rectangular_action_class (X : lmodType R) (NX : X->R) (GX : is_real_norm NX)
    (A : set X) (F : X->H) (v : X->V) k :
  norm_class GX GH A F k -> norm_class GX GV A v k ->
  norm_class GX GW A (fun x=>F x (v x)) k.
Proof.
move=> hF hv.
have hB : norm_bounded_bilinear NH NV NW ev.
  split; first exact rectangular_apply_bilinear.
  exists 1; split; first exact: ler01.
  exact: rectangular_apply_bound.
exact: (@norm_class_bilinear R X H V W NX NH NV NW GX GH GV GW A F v ev k hB hF hv).
Qed.

Lemma mk2_rectangular_action_curve_derivative (F : R->H) (v : R->V) t (T : H) (w : V) :
  has_normed_curve_derivative NH F t T -> has_normed_curve_derivative NV v t w ->
  has_normed_curve_derivative NW (fun s=>F s (v s)) t (T (v t)+F t w).
Proof.
move=> hF hv.
have hFD : has_norm_differential S NH setT F t (scalar_coefficient_linear_map T).
  apply/(@norm_differential_real_source R H NH GH); split.
  - exact: norm_full_domain_interior.
  - by change (has_normed_curve_derivative NH F t (1*:T)); rewrite scale1r.
have hvD := @mk2_curve_velocity_differential R m v t w hv.
have hProd := @norm_differential_bilinear_product R R^o H V W S NH NV NW GS GH GV GW
  ev rectangular_apply_bilinear 1 setT F v t (scalar_coefficient_linear_map T)
  (scalar_coefficient_linear_map w) ler01 rectangular_apply_bound hFD hvD.
have h := (proj1 (@norm_differential_real_source R W NW GW _ _ _ _) hProd).2.
change (has_normed_curve_derivative NW (fun s=>F s (v s)) t
  ((1*:T) (v t)+F t (1*:w))) in h.
by rewrite !scale1r in h.
Qed.

Lemma mk2_rectangular_field_along_curve_derivative (A : set V) (F : V->H)
    (u : R->V) (t : R) (v : V) (D : Hom V H) :
  has_normed_curve_derivative NV u t v ->
  has_norm_differential NV NH A F (u t) D ->
  has_normed_curve_derivative NH (fun s=>F (u s)) t (D v).
Proof.
move=> hu hF.
have hU := @mk2_curve_velocity_differential R m u t v hu.
have hComp := norm_differential_chain GS GV GH hU hF.
have h := (proj1 (@norm_differential_real_source R H NH GH _ _ _ _) hComp).2.
rewrite hom_compE in h.
change (has_normed_curve_derivative NH (fun s=>F (u s)) t (D (1*:v))) in h.
by rewrite scale1r in h.
Qed.
End ReachRectangularCurveAction.
