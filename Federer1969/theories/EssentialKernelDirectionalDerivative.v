(** Federer (1969), 5.2.7, p. 542: actual first directional
    derivatives are smooth essentially homogeneous kernels. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  NormHigherDifferentialUP NormHigherDifferentialFirst NormRegularity NormRegularityOperations
  NormRegularityDerivativeField NormRegularityLinearMaps ContinuousMultilinearUP
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound EssentialHomogeneityUP EssentialKernelDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelDirectionalDerivative.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Z := (fun j=>@ContinuousMultilinear.space R j X V N NV hN hNV).
Local Notation ev := (fun j=>@ContinuousMultilinear.evaluation R j X V N NV hN hNV).
Local Notation ZN := (fun j=>@ContinuousMultilinear.norm R j X V N NV hN hNV).
Local Notation hZ := (fun j=>@ContinuousMultilinear.laws R j X V N NV hN hNV).
Local Notation op := (@continuous_multilinear_one_operator R X V (Z 1%N) N NV
  (ev 1%N) (ZN 1%N) (hZ 1%N)).
Variables (K:X->V) (D:X->Hom X V).

(** Source for [actual_directional_derivative_class]: Federer 5.2.7,
    p. 542, repeated differentiation of either argument of the
    convolution. Evaluation of the actual first differential in a
    fixed direction preserves its class from 3.1.11, p. 221. *)
Lemma actual_directional_derivative_class (A:X->Prop) k (v:X) :
  norm_class hN hNV A K k.+1 ->
  (forall x, A x -> has_norm_differential N NV A K x (D x)) ->
  norm_class hN hNV A (fun x=>D x v) k.
Proof.
move=>hK hD.
have [F [hClass hF]] := @norm_class_derivative_field R X V N NV hN hNV A K k hK.
pose u := [ffun i:'I_1=>v].
pose E := ev 1%N u.
pose hZE := continuous_multilinear_norm_is_norm hNV (hZ 1%N).
have hBound := @continuous_multilinear_evaluation_bounded R 1%N X V (Z 1%N) N NV hN
  (ev 1%N) (ZN 1%N) (hZ 1%N) u.
have hPost := @norm_class_postcompose_linear R X (Z 1%N) V N (ZN 1%N) NV hN hZE hNV
  A F E k hBound hClass.
apply: (@norm_class_domain_agreement R X V N NV hN hNV A _ _ k _ hPost)=>x hx.
have hValue := norm_differential_unique hN hNV (hF x hx) (hD x hx).
change (op (F x) v=D x v).
by rewrite hValue.
Qed.

(** Source for [essential_kernel_first_directional_derivative]:
    Federer 5.2.7, p. 542. The first directional derivative uses the
    actual norm differential and has degree lambda-1. This form
    allows the kernel differentiation argument to be repeated. *)
Theorem essential_kernel_first_directional_derivative degree (v:X) :
  norm_class_all_orders hN hNV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  (forall x, punctured x -> has_norm_differential N NV punctured K x (D x)) ->
  norm_class_all_orders hN hNV punctured (fun x=>D x v) /\
  @is_essentially_homogeneous_kernel R X V N (degree-1) (fun x=>D x v).
Proof.
move=>hC hK hD; split.
- move=>k; exact: (@actual_directional_derivative_class punctured k v (hC k.+1) hD).
- have [_ [F [hF _]]] := hC 1%N.
  pose u := [ffun i:'I_1=>v].
  have [P [Q [hP [hQ hFormula]]]] := @essential_kernel_multi_partial_homogeneous
    R m V NV hNV degree K 1%N u F hF hK.
  exists P,Q; split; first exact hP.
  split; first exact hQ.
  move=>x hx.
  have hF' := (@norm_higher_differential_first R X V N NV hN hNV Z ev ZN hZ
    punctured K x (F x)).1 (hF x hx).
  have hValue := norm_differential_unique hN hNV hF' (hD x hx).
  have hEvaluation : ev 1%N u (F x)=D x v.
    change (op (F x) v=D x v).
    by rewrite hValue.
  by move: (hFormula x hx); rewrite hEvaluation.
Qed.
End KernelDirectionalDerivative.
