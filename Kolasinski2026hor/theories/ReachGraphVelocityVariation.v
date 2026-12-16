(** MK2, Corollary 3.17. The energy integrand uses the
    actual velocity of the varied graph path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialScalar
  NormDifferentialChain NormDifferentialArithmetic NormHigherCurveDerivativeUP
  NormLinearDomainLaws NormOpenDomainLaws NormedCurveDerivativeUP ScalarCoefficientLinearAlgebra.
From MK2 Require Import ReachGraphCharts ReachGraphMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphVelocityVariation.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).

Lemma mk2_curve_velocity_differential (u : R -> V) t v :
  has_normed_curve_derivative NV u t v ->
  has_norm_differential NS NV setT u t (scalar_coefficient_linear_map v).
Proof.
move=> hu; apply/(@norm_differential_real_source R V NV GV).
split; first exact: norm_full_domain_interior.
by change (has_normed_curve_derivative NV u t (1*:v)); rewrite scale1r.
Qed.

Lemma mk2_affine_path_velocity_differential (u eta : R -> V) (s t : R) (v w : V) :
  has_normed_curve_derivative NV u t v ->
  has_normed_curve_derivative NV eta t w ->
  has_norm_differential NS NV setT (fun x=>u x+s*:eta x) t
    (scalar_coefficient_linear_map (v+s*:w)).
Proof.
move=> hu heta.
have hEta := norm_differential_scale GS GV s (mk2_curve_velocity_differential heta).
have hPlus := norm_differential_add GV (mk2_curve_velocity_differential hu) hEta.
by rewrite -scalar_coefficient_linear_scale -scalar_coefficient_linear_add in hPlus.
Qed.

Lemma mk2_affine_path_velocity (u eta : R -> V) (s t : R) (v w : V) :
  has_normed_curve_derivative NV u t v ->
  has_normed_curve_derivative NV eta t w ->
  has_normed_curve_derivative NV (fun x=>u x+s*:eta x) t (v+s*:w).
Proof.
move=> hu heta.
have hDiff := @mk2_affine_path_velocity_differential u eta s t v w hu heta.
have h := (proj1 (@norm_differential_real_source R V NV GV _ _ _ _) hDiff).2.
change (has_normed_curve_derivative NV (fun x=>u x+s*:eta x) t (1*:(v+s*:w))) in h.
by rewrite scale1r in h.
Qed.

Lemma mk2_graph_path_variation_derivative (A : set V) (f : V -> W)
    (u eta : R -> V) (s t : R) (v w : V) (D : Hom V W) :
  has_normed_curve_derivative NV u t v ->
  has_normed_curve_derivative NV eta t w ->
  has_norm_differential NV NW A f (u t+s*:eta t) D ->
  has_normed_curve_derivative NX (fun x=>Iota f (u x+s*:eta x)) t
    (Diota D (v+s*:w)).
Proof.
move=> hu heta hF.
have hPlus := @mk2_affine_path_velocity_differential u eta s t v w hu heta.
have hGraph := mk2_graph_has_differential hF.
have hComp := norm_differential_chain GS GV GX hPlus hGraph.
have hDer := (proj1 (@norm_differential_real_source R X NX GX _ _ t _) hComp).2.
rewrite hom_compE in hDer.
change (has_normed_curve_derivative NX (fun x=>Iota f (u x+s*:eta x)) t
  (Diota D (1*:(v+s*:w)))) in hDer.
by rewrite scale1r in hDer.
Qed.

Lemma mk2_graph_speed_squared (D : Hom V W) (v : V) :
  NX (Diota D v)^+2 = @euclidean_inner_product R m v (mk2_graph_metric D v).
Proof. by rewrite mk2_graph_metric_pairing inner_norm_sqr. Qed.
End ReachGraphVelocityVariation.
