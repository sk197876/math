(** Kolasiński, Lemma 10.5, the scaled half-Hölder smallness
    of the averaged coefficient needed by Lemma 6.14. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP RealMetricBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms WhitneyFormBridge
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP RealPower.
From MK2 Require Import DecayJetCoefficientBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetSmallness.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm HP).
Local Notation hN := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Variables (Hess : H -> A) (B : X -> A) (F G : X -> H) (s Lambda C eta epsilon : R).
Local Notation segment x t := (G x+t*:(F x-G x)).

Lemma mk2_10_5_scaled_holder_of_coefficient_difference :
  0 < s -> 0 <= Lambda -> 0 <= C -> 3*(Lambda/8) <= eta -> C*eta <= epsilon ->
  forall x y, NX x <= 2*s -> NX y <= 2*s ->
    (op (B x-B y)%R <= (C*(N (F x-F y)+2*N (G x-G y)))%:E)%E ->
    N (F x-F y) <= (Lambda/(32*s))*NX (x-y) ->
    N (G x-G y) <= (Lambda/(32*s))*NX (x-y) ->
    ((real_power (2*s) (1/2))%:E * op (B x-B y)%R <=
      (epsilon*real_power (NX (x-y)) (1/2))%:E)%E.
Proof.
move=> s0 Lambda0 C0 eta_bound epsilon_bound x y x_ball y_ball op_bound F_bound G_bound.
pose d := NX (x-y).
pose a := real_power (2*s) (1/2).
pose b := real_power d (1/2).
have d_cap : 0 <= d <= 4*s.
  have pair := lerD x_ball y_ball.
  have identity : 2*s+2*s=4*s by ring.
  rewrite identity in pair.
  have h := inner_norm_triangle (@euclidean_inner_productP R m) x (-y).
  rewrite inner_normN in h.
  by rewrite inner_norm_nonnegative (le_trans h pair).
have hsF := @mk2_10_5_scaled_holder_of_lipschitz R s Lambda d (N (F x-F y)) s0 Lambda0 d_cap F_bound.
have hsG := @mk2_10_5_scaled_holder_of_lipschitz R s Lambda d (N (G x-G y)) s0 Lambda0 d_cap G_bound.
have a0 : (0 <= a%:E)%E by rewrite lee_fin; exact: real_power_nonnegative.
apply: le_trans (lee_wpmul2l a0 op_bound) _.
rewrite -EFinM lee_fin.
have combined := lerD hsF (@ler_wpM2l R 2 (ler0n R 2) _ _ hsG).
have lhs : a*(C*(N (F x-F y)+2*N (G x-G y))) =
    C*(a*N (F x-F y)+2*(a*N (G x-G y))) by ring.
have rhs : Lambda/8*b+2*(Lambda/8*b) = (3*(Lambda/8))*b by ring.
change (a*(C*(N (F x-F y)+2*N (G x-G y))) <= epsilon*b).
rewrite rhs in combined.
rewrite lhs.
apply: le_trans (@ler_wpM2l R C C0 _ _ combined) _.
have regroup : C*((3*(Lambda/8))*b) = (C*(3*(Lambda/8)))*b by ring.
rewrite regroup.
exact: (@ler_wpM2r R b (real_power_nonnegative _ _) _ _
  (le_trans (@ler_wpM2l R C C0 _ _ eta_bound) epsilon_bound)).
Qed.

Theorem mk2_10_5_averaged_hessian_scaled_holder :
  0 < s -> 0 <= Lambda -> 0 <= C -> 3*(Lambda/8) <= eta -> C*eta <= epsilon ->
  (forall z z', N z <= 1 -> N z' <= 1 -> (op (Hess z-Hess z')%R <= (C*N (z-z'))%:E)%E) ->
  (forall x u v, is_measure_subset_integral Leb I (real_total_integrand
    (fun t => elliptic_form_value (Hess (segment x t)) u v)) (elliptic_form_value (B x) u v)%:E) ->
  forall x y, NX x <= 2*s -> NX y <= 2*s ->
    N (F x) <= 1 -> N (F y) <= 1 -> N (G x) <= 1 -> N (G y) <= 1 ->
    N (F x-F y) <= (Lambda/(32*s))*NX (x-y) ->
    N (G x-G y) <= (Lambda/(32*s))*NX (x-y) ->
    ((real_power (2*s) (1/2))%:E * op (B x-B y)%R <=
      (epsilon*real_power (NX (x-y)) (1/2))%:E)%E.
Proof.
move=> s0 Lambda0 C0 eta_bound epsilon_bound hessian integral x y x_ball y_ball Fx Fy Gx Gy F_bound G_bound.
apply: (@mk2_10_5_scaled_holder_of_coefficient_difference s0 Lambda0 C0 eta_bound epsilon_bound
  x y x_ball y_ball _ F_bound G_bound).
exact: (@mk2_10_5_averaged_hessian_difference R m k X Hess B F G C
  C0 hessian integral x y Fx Fy Gx Gy).
Qed.

Theorem mk2_10_5_globally_modified_hessian_scaled_holder :
  0 < s -> 0 <= Lambda -> 0 <= C -> 3*(Lambda/8) <= eta -> C*eta <= epsilon ->
  (forall z z', (op (Hess z-Hess z')%R <= (C*N (z-z'))%:E)%E) ->
  (forall x u v, is_measure_subset_integral Leb I (real_total_integrand
    (fun t => elliptic_form_value (Hess (segment x t)) u v)) (elliptic_form_value (B x) u v)%:E) ->
  forall x y, NX x <= 2*s -> NX y <= 2*s ->
    N (F x-F y) <= (Lambda/(32*s))*NX (x-y) ->
    N (G x-G y) <= (Lambda/(32*s))*NX (x-y) ->
    ((real_power (2*s) (1/2))%:E * op (B x-B y)%R <=
      (epsilon*real_power (NX (x-y)) (1/2))%:E)%E.
Proof.
move=> s0 Lambda0 C0 eta_bound epsilon_bound hessian integral x y x_ball y_ball F_bound G_bound.
apply: (@mk2_10_5_scaled_holder_of_coefficient_difference s0 Lambda0 C0 eta_bound epsilon_bound
  x y x_ball y_ball _ F_bound G_bound).
apply: (@mk2_10_5_averaged_hessian_difference_on R m k X Hess B F G C setT C0 _ integral x y).
- by move=> z z' _ _; exact: hessian.
by move=> t _; split.
Qed.

End DecayJetSmallness.
