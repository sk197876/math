(** Kolasiński, Lemma 9.19, equation (LGg).
    Subtract the homogeneous comparison equation, average
    the Hessian on the gradient segment, and split off its
    value at the comparison gradient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanLebesgueDimensions
  RealMetricBackground MetricProductBackground BorelFunctionUP Distributions MeasureUP MeasureRestriction
  MeasurableFunctionUP PartialFunctionBasic TotalScalarLpUP.
From MK2 Require Import EllipticOperators ComparisonHessianRemainder ComparisonCoefficientActions HessianRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreLinearisation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation W := (inner_metric_space HP).
Local Notation P := (metric_product W W).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 NS 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U : set T) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation mu := (measure_restrict Leb U).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation L_act := (@mk2_6_2_L_action R m k U hU U).
Local Notation T_act := (@mk2_6_2_T_action R m k U hU U).
Local Notation field F := (is_measure_measurable_function mu (partial_function_total (fun x : T => (F x:W)))).
Variables (dG : H -> Hom H R^o) (Hess : H -> A) (Dg Du : X -> H) (M L : R) (S : DD).

Theorem mk2_9_19_barycentre_linearisation :
  measure_measurable Leb U -> 0 <= M -> 0 <= L ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall w, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential NH NS setT (fun q => dG q w) z (D z)) /\
    forall z v, D z v = elliptic_form_value (Hess z) v w) ->
  field Dg -> field Du -> total_scalar_lp mu (1:R)%:E (fun x : T => NH (Dg x-Du x)) ->
  L_act dG Dg S -> L_act dG Du 0 ->
  exists (B : P -> A) (S_rem S_frozen : DD),
    (forall v w, is_borel_function (fun p : P => (elliptic_form_value (B p) v w : real_line_metric R))) /\
    (forall u v : W, forall w, dG v w-dG u w = elliptic_form_value (B (u,v-u)) w (v-u)) /\
    (forall x, (op (B (Du x,Dg x-Du x)-Hess (Du x))%R <= (L/2*NH (Dg x-Du x))%:E)%E) /\
    T_act (fun x => B (Du x,Dg x-Du x)-Hess (Du x)) (fun x => Dg x-Du x) S_rem /\
    T_act (fun x => Hess (Du x)) (fun x => Dg x-Du x) S_frozen /\ S=S_rem+S_frozen.
Proof.
move=> measured_U M0 L0 bound lipschitz differential measured_g measured_u lp equation_g equation_u.
have [B [borel_B [norm_B [error segment]]]] := @mk2_6_14_borel_hessian_remainder R m k dG Hess M L
  M0 L0 bound lipschitz differential.
have [S_rem [S_frozen [act_rem act_frozen]]] := @mk2_6_14_averaged_and_frozen_actions R m k U hU B Hess
  Du Dg Du M L measured_U L0 borel_B norm_B bound lipschitz measured_u measured_g measured_u lp.
exists B,S_rem,S_frozen; split=> //; split=> //; split.
- move=> x.
  have h := error (Du x : W) (Dg x : W) (Du x : W).
  rewrite subrr inner_norm0 addr0 in h.
  have e : L*NH (Dg x-Du x)/2 = (L/2)*NH (Dg x-Du x) by rewrite mulrAC.
  by rewrite e in h.
split=> //; split=> //.
have point x w : U x -> dG (Dg x) w-dG (Du x) w =
    elliptic_form_value ((B (Du x,Dg x-Du x)-Hess (Du x))+Hess (Du x)) w (Dg x-Du x).
  by move=> _; rewrite subrK; exact: segment (Du x : W) (Dg x : W) w.
have h := (@mk2_6_14_distribution_linearisation R m k U hU measured_U dG Du Dg _ _ 0 S S_rem S_frozen
  equation_u equation_g act_rem act_frozen point).1.
by rewrite subr0 in h.
Qed.

End DecayBarycentreLinearisation.
