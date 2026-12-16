(** MK2, Lemma 3.9. A class-two curve on a nondegenerate compact
    interval has the actual first and second derivatives of
    Definition 3.4, including at the endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityDerivativeField
  NormRegularityLinearMaps NormHigherCurveDerivativeUP NormDifferentialScalar
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed SmoothDirectionalEvaluation TangentConeUP TangentConeBasic
  PartialFunctionUP.
From MK2 Require Import DerivativeOnSubsets DerivativeOnSubsetsRelative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCurveDerivatives.
Variable R : realType.
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).

(** The span condition in Definition 3.4 holds on the entire
    interval of Lemma 3.9. At a left or right endpoint, the
    appropriate inward unit vector supplies the span. *)
Lemma mk2_compact_interval_tangent_spans a b t : a < b ->
  (`[a,b] : set X) t -> mk2_scalar_tangent_spans `[a,b] t.
Proof.
move=> hab ht T hT.
have /andP [hat htb] : a <= t <= b := ht.
have hUnit : T (1 : X).
  case: (ltP t b)=> htb'.
  - apply: hT; apply/(@norm_tangent_two_radii R X NX `[a,b] t 1).
    move=> e d he hd; pose r := Num.min (e/2) ((b-t)/2).
    have hp : 0 < r by rewrite /r lt_min !divr_gt0 // subr_gt0.
    have hre : r <= e/2 := real_minimum_left_bound _ _.
    have hrb : r <= (b-t)/2 := real_minimum_right_bound _ _.
    exists (t+r),r^-1; split.
    + change (a <= t+r <= b); apply/andP; split; lra.
    + split; first by rewrite invr_gt0.
      have hDiff : t+r-t=r by rewrite addrAC subrr add0r.
      rewrite hDiff ger0_norm; last exact: ltW hp.
      have hScale : r^-1*:(r:X) = (1:X).
        by change (r^-1*r = 1); rewrite mulVf // gt_eqF.
      rewrite hScale subrr normr0; by split; lra.
  - have hta : a < t := lt_le_trans hab htb'.
    have hNeg : T (-1 : X).
      apply: hT; apply/(@norm_tangent_two_radii R X NX `[a,b] t (-1)).
      move=> e d he hd; pose r := Num.min (e/2) ((t-a)/2).
      have hp : 0 < r by rewrite /r lt_min !divr_gt0 // subr_gt0.
      have hre : r <= e/2 := real_minimum_left_bound _ _.
      have hra : r <= (t-a)/2 := real_minimum_right_bound _ _.
      exists (t-r),r^-1; split.
      * change (a <= t-r <= b); apply/andP; split; lra.
      * split; first by rewrite invr_gt0.
        have hDiff : t-r-t = -r by rewrite addrAC subrr add0r.
        rewrite hDiff normrN ger0_norm; last exact: ltW hp.
        have hScale : r^-1*:(- (r:X)) = (-1:X).
          by change (r^-1*(-r) = -1); rewrite mulrN mulVf // gt_eqF.
        rewrite hScale subrr normr0; by split; lra.
    by have hOpp := subspace_opp hNeg; rewrite opprK in hOpp.
move=> x; have hScale := subspace_scale x hUnit.
by change (T (x*1)) in hScale; rewrite mulr1 in hScale.
Qed.

Variables (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.

(** The printed derivative at an endpoint is the value of the
    differential of any local extension on the scalar vector one. *)
Lemma mk2_compact_curve_derivative_from_extension (a b t : R) (f g : X -> Y)
    (U : set X) (L : Hom X Y) : a < b -> (`[a,b] : set X) t -> @open RX U ->
  (forall z, (`[a,b] : set X) z -> U z -> g z=f z) ->
  has_norm_differential NX NY U g t L ->
  partial_function_graph (@mk2_derivative_on_subset R Y NY hNY `[a,b] f) t (L 1).
Proof.
move=> hab ht hU hAgree hD; apply/mk2_derivative_on_subsetP.
split; first exact: (@subset_closure RX `[a,b] t ht).
split; first exact: mk2_compact_interval_tangent_spans hab ht.
by exists U,g,L.
Qed.

Local Notation Z := (@ContinuousMultilinear.space R 1%N X Y NX NY hNX hNY).
Local Notation ZN := (@ContinuousMultilinear.norm R 1%N X Y NX NY hNX hNY).
Local Notation ev := (@ContinuousMultilinear.evaluation R 1%N X Y NX NY hNX hNY).
Local Notation hZ := (@ContinuousMultilinear.laws R 1%N X Y NX NY hNX hNY).
Local Notation hZN := (continuous_multilinear_norm_is_norm hNY hZ).

(** A class-(k+1) extension supplies its actual scalar derivative
    on the same open set, of class k. *)
Lemma mk2_open_curve_class_derivative (U : set X) (g : X -> Y) k :
  norm_class hNX hNY U g k.+1 ->
  exists v : X -> Y, norm_class hNX hNY U v k /\
    forall t, U t -> has_norm_differential NX NY U g t
      (@scalar_coefficient_linear_map R Y (v t)).
Proof.
move=> hg.
have [G [hG hActual]] := @norm_class_derivative_field R X Y NX NY hNX hNY U g k hg.
pose v t := ev [ffun _ : 'I_1 => (1 : X)] (G t).
exists v; split.
- exact: (@norm_class_postcompose_linear R X Z Y NX ZN NY hNX hZN hNY
    U G (ev [ffun _ : 'I_1 => (1:X)]) k
    (@first_derivative_directional_evaluation_bound R X Y NX NY hNX hNY (1:X)) hG).
- move=> t ht.
  pose L := @continuous_multilinear_one_operator R X Y Z NX NY ev ZN hZ (G t).
  have hL : L = @scalar_coefficient_linear_map R Y (v t).
    apply: hom_ext=> x.
    change (L x = x*:v t).
    rewrite mk2_scalar_differential_apply.
    by [].
  by rewrite -hL; exact: hActual t ht.
Qed.
End CompactCurveDerivatives.
