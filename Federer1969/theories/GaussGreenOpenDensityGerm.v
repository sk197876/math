(** Federer (1969), 4.5.6, pp. 478–479. Restricting the original
    density action to an open patch uses exactly the restriction
    of the original ambient measure. Equality on the patch
    gives equality of the current germs there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  AlternatingPairing PairingLinear ExteriorGrading CurrentSpaces
  CurrentOpenRestriction
  CurrentOpenRestrictionSupport CurrentGermLocalGroup CurrentTestOutside
  CurrentOpenDensityActionUP MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureIntegralGraphEquivalence PartialFunctionUP
  PartialZeroExtension
  SummableRealFunctionUP.

Local Open Scope ereal_scope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenOpenDensityGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n F hF j).
Local Notation Res := (@current_open_restriction R h2 n j W F hW hF (fun _ _ =>
  Logic.I)).

(** Source for [gauss_green_open_density_restriction]: the true
    Hausdorff plane action is localized to the coordinate cube in
    Federer 4.5.6, p. 479, by the zero extension of original tests. *)
Lemma gauss_green_open_density_restriction (T : C) (mu : set X -> \bar R)
    (v : X -> exterior_power X j) :
  is_measure mu -> measure_measurable mu W ->
  @is_open_current_density_action R h2 n j F hF mu v T ->
  @is_open_current_density_action R h2 n j W hW (measure_restrict mu W) v (Res
    T).
Proof.
move=> hm hMeas hT phi.
pose ext := @current_open_test_extension R h2 n j W F hW hF (fun _ _ =>
  Logic.I).
have hAction := hT (ext phi).
have e : (fun x : X => pairing (v x) (@current_test_value R h2 n F hF j (ext
  phi) x)) =
    (fun x : X => pairing (v x) (@current_test_value R h2 n W hW j phi x)).
  by apply: funext=> x; rewrite /ext current_open_test_extension_values.
rewrite e in hAction.
rewrite current_open_restriction_evaluation.
apply: (restricted_integral_zero_extension_iff hm _ _ hMeas).2.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hAction)=> x z.
case: (pselect (W x))=> hx.
- by rewrite (@partial_function_zero_extension_on X _ 0%E W _ x z hx).
rewrite (@partial_function_zero_extension_off X _ 0%E W _ x z hx)
  real_total_integrand_graph
  (@current_test_value_outside R h2 n j W hW phi x hx).
by rewrite -pairing_rightE linear0.
Qed.

(** Source for [gauss_green_open_density_germ_same]: equality on
    the actual open patch suffices for the support test in 4.5.6. *)
Lemma gauss_green_open_density_germ_same (T S : C) :
  Res T = Res S -> @current_support R h2 n F hF j (T-S) `<=` ~` W.
Proof.
move=> e x hx hw.
have ez : Res (T-S) = 0.
  rewrite linearB.
  change (Res T - Res S = 0).
  by rewrite e subrr.
have hIn : @current_support R h2 n W hW j (Res (T-S)) x.
  by rewrite current_open_restriction_support; split.
rewrite ez in hIn.
exact: (@current_zero_has_empty_support R h2 n j W hW x hIn).
Qed.
End GaussGreenOpenDensityGerm.
