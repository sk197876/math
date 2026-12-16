(** Kolasiński, Lemma 9.19, eq:LGg and eq:decay:remainders.
    Use the averaged Hessian of 6.14, taking its first endpoint
    to be the gradient of the comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground MetricProductBackground NormDifferentialUP
  BorelFunctionUP SymmetricForms SymmetricOperatorNorm EllipticSystemForms.
From MK2 Require Import ComparisonHessianRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHessianAverageError.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation B := (S_m H R^o 2).
Local Notation onorm := (@symmetric_operator_norm R H R^o N hN.1 abs 2).
Local Notation X := (inner_metric_space IP).
Local Notation P := (metric_product X X).
Variables (DG : H -> Hom H R^o) (Hess : H -> B) (M L : R).

Theorem mk2_9_19_averaged_hessian_remainder :
  0 <= M -> 0 <= L -> (forall z, (onorm (Hess z) <= M%:E)%E) ->
  (forall z z', (onorm (Hess z-Hess z')%R <= (L*N (z-z'))%:E)%E) ->
  (forall w, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential N abs setT (fun q => DG q w) z (D z)) /\
    forall z v, D z v = elliptic_form_value (Hess z) v w) ->
  exists A : P -> B,
    (forall s t, is_borel_function (fun p : P => (elliptic_form_value (A p) s t : real_line_metric R))) /\
    (forall u v : X, (onorm (A (u,v-u)-Hess u)%R <= (L/2*N (v-u))%:E)%E) /\
    forall u v : X, forall t, DG v t-DG u t = elliptic_form_value (A (u,v-u)) t (v-u).
Proof.
move=> M0 L0 bound lips derivative.
have [A [borel_A [_ [error linearisation]]]] := @mk2_6_14_borel_hessian_remainder R m k DG Hess M L
  M0 L0 bound lips derivative.
exists A; split; first exact borel_A.
split; last exact linearisation.
move=> u v; have at_u := error u v u.
rewrite subrr inner_norm0 addr0 in at_u.
have coefficient : L*N (v-u)/2 = L/2*N (v-u) by ring.
by rewrite -coefficient.
Qed.

End DecayHessianAverageError.
