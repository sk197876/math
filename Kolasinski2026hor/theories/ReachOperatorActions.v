(** MK2, Corollary 3.17. Apply the induced metric and
    its inverse to curve-valued fields using the usual
    chain and Leibniz rules. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator HomSpaceTopology FiniteCoordinates
  NormRegularity NormRegularityBilinear NormBoundedBilinearUP NormDifferentialUP
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormDifferentialScalar
  NormDifferentialChain NormOpenDomainLaws NormHigherCurveDerivativeUP NormedCurveDerivativeUP.
From MK2 Require Import ReachGraphVelocityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachOperatorActions.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (Hom V V).
Local Notation PV := (@euclidean_inner_product R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation GN := (inner_norm_real_norm hV).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation GO := (@euclidean_operator_norm_is_norm R m m).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ev := (fun (T:B) (v:V)=>T v).

Local Lemma operator_apply_bilinear : bilinear ev.
Proof.
split.
- move=> v c A D; by rewrite hom_addE hom_scaleE.
- move=> A; exact: hom_linear.
Qed.

Local Lemma operator_apply_bound (T : B) (v : V) :
  N (T v)<=1*(ON T*N v).
Proof.
rewrite mul1r.
exact: (@hom_operator_norm_bound R V V PV PV hV hV m (@coordinate_basis R m)
  (@coordinate_basisP R m) T v).
Qed.

Lemma mk2_operator_action_class (X : lmodType R) (NX : X->R) (GX : is_real_norm NX)
    (A : set X) (F : X->B) (v : X->V) k :
  norm_class GX GO A F k -> norm_class GX GN A v k ->
  norm_class GX GN A (fun x=>F x (v x)) k.
Proof.
move=> hF hv.
have hB : norm_bounded_bilinear ON N N ev.
  split; first exact operator_apply_bilinear.
  exists 1; split; first exact: ler01.
  exact: operator_apply_bound.
exact: (@norm_class_bilinear R X B V V NX ON N N GX GO GN GN A F v ev k hB hF hv).
Qed.

Lemma mk2_operator_action_curve_derivative (F : R->B) (v : R->V) (t : R) (T : B) (w : V) :
  has_normed_curve_derivative ON F t T -> has_normed_curve_derivative N v t w ->
  has_normed_curve_derivative N (fun s=>F s (v s)) t (T (v t)+F t w).
Proof.
move=> hF hv.
have hFD : has_norm_differential S ON setT F t (scalar_coefficient_linear_map T).
  apply/(@norm_differential_real_source R B ON GO); split.
  - exact: norm_full_domain_interior.
  - by change (has_normed_curve_derivative ON F t (1*:T)); rewrite scale1r.
have hvD := @mk2_curve_velocity_differential R m v t w hv.
have hProd := @norm_differential_bilinear_product R R^o B V V S ON N N GS GO GN GN
  ev operator_apply_bilinear 1 setT F v t (scalar_coefficient_linear_map T)
  (scalar_coefficient_linear_map w) ler01 operator_apply_bound hFD hvD.
have h := (proj1 (@norm_differential_real_source R V N GN _ _ _ _) hProd).2.
change (has_normed_curve_derivative N (fun s=>F s (v s)) t
  ((1*:T) (v t)+F t (1*:w))) in h.
by rewrite !scale1r in h.
Qed.

Lemma mk2_metric_field_along_curve_derivative (A : set V) (F : V->B)
    (u : R->V) (t : R) (v : V) (D : Hom V B) :
  has_normed_curve_derivative N u t v ->
  has_norm_differential N ON A F (u t) D ->
  has_normed_curve_derivative ON (fun s=>F (u s)) t (D v).
Proof.
move=> hu hF.
have hU := @mk2_curve_velocity_differential R m u t v hu.
have hComp := norm_differential_chain GS GN GO hU hF.
have h := (proj1 (@norm_differential_real_source R B ON GO _ _ _ _) hComp).2.
rewrite hom_compE in h.
change (has_normed_curve_derivative ON (fun s=>F (u s)) t (D (1*:v))) in h.
by rewrite scale1r in h.
Qed.
End ReachOperatorActions.
