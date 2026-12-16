(** Menne (2012), proof of Lemma 6.1. Control the change in
    the mean over the averaging subset when passing to
    L1 approximants on the convex domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAbsolute MeasureIntegralUniqueness PartialAbsolutePartsGraph PartialFunctionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarLpNormLaws
  FiniteMeasureBoundedNorm TotalLoneSummability TotalScalarPairing SummableRealFunctionUP SummableRealArithmetic
  FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationMeanLone.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (A : set X).
Local Notation nu := (measure_restrict mu A).
Local Notation L m := (total_scalar_lp m (1:R)%:E).
Local Notation N m := (finite_total_scalar_lp_norm m (1:R)%:E).
Variables (u g : X -> R) (a b mass volume : R).
Local Notation error := (fun x => u x-g x).
Local Notation centre_error := (fun x => (u x-a/mass)-(g x-b/mass)).

Theorem menne_6_1_lone_mean_stability :
  is_measure mu -> measure_measurable mu A -> 0 < mass -> 0 <= volume ->
  nu setT = mass%:E -> mu setT=volume%:E -> L mu u -> L mu g ->
  is_measure_integral nu (real_total_integrand u) a%:E ->
  is_measure_integral nu (real_total_integrand g) b%:E ->
  `|a/mass-b/mass| <= N mu error/mass /\
  L mu centre_error /\ N mu centre_error <= (1+volume/mass)*N mu error.
Proof.
move=> measure_mu measured_A mass0 volume0 area_A area_U Lu Lg u_A g_A.
have measure_nu := measure_restrict_is_measure measure_mu A.
have Le := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E u g Lu Lg.
have [Le_A restrict] := @gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx 1) A measured_A error Le.
have error_A := @real_total_integral_subtract R X nu measure_nu _ _ _ _ u_A g_A.
have absolute := @total_scalar_lone_absolute_integral R X nu measure_nu error Le_A.
have [z [Iz hz]] := @measure_integral_absolute_bound R X nu measure_nu _ _ error_A.
have same : is_measure_integral nu (real_total_integrand (fun x => `|error x|)) z.
  apply: (measure_integral_graph_equivalent _ Iz)=> x t.
  split.
  - move=> [v [hv value]].
    have hv' := (real_total_integrand_graph error x v).1 hv.
    apply/real_total_integrand_graph; by rewrite -value -hv' abse_EFin.
  move/real_total_integrand_graph=> value; exists (error x)%:E; split.
  - by apply/real_total_integrand_graph.
  by rewrite abse_EFin.
have h := measure_integral_unique same absolute.
rewrite h abse_EFin lee_fin in hz.
have centre : `|a/mass-b/mass| <= N mu error/mass.
  have inv_mass0 : 0 <= mass^-1 by rewrite invr_ge0 ltW.
  rewrite -mulrBl normrM (ger0_norm inv_mass0).
  exact: (@ler_wpM2r R mass^-1 inv_mass0 _ _ (le_trans hz restrict)).
split=> //.
pose c := b/mass-a/mass.
have integral_constant d : is_measure_integral mu (real_total_integrand (fun _ : X => d)) (d*volume)%R%:E.
  have hC := @finite_measure_constant_integral R X mu measure_mu volume d area_U.
  by apply: (measure_integral_graph_equivalent _ hC)=> x t; rewrite real_total_integrand_graph.
have Lc : L mu (fun _ : X => c).
  apply: (@summable_real_total_lone R X mu measure_mu); exists (c*volume).
  exact: integral_constant.
have centre_value : centre_error = (fun x => error x+c).
  by apply: funext=> x; rewrite /c; ring.
rewrite centre_value.
split; first exact: (@total_scalar_lp_add R X mu measure_mu (1:R)%:E _ _ Le Lc).
have bound := @function_seminorm_triangle R X (L mu) (N mu)
  (@finite_total_scalar_lp_norm_laws R X mu measure_mu (1:R)%:E) error (fun _ => c) Le Lc.
have constant_norm : N mu (fun _ : X => c) = `|c|*volume.
  apply: EFin_inj.
  exact: (measure_integral_unique (@total_scalar_lone_absolute_integral R X mu measure_mu _ Lc) (integral_constant `|c|)).
rewrite constant_norm in bound.
apply: le_trans bound _.
have target : (1+volume/mass)*N mu error = N mu error+(N mu error/mass)*volume by ring.
rewrite target lerD2l /c -[b/mass-a/mass]opprB normrN.
exact: (@ler_wpM2r R volume volume0 _ _ centre).
Qed.

End InterpolationMeanLone.
