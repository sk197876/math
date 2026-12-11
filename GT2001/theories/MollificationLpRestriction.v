(** Gilbarg and Trudinger (2001), Lemma 7.2, p. 149.
    Restriction decreases the Lebesgue norm, and zero extension
    from a measurable domain preserves it. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureLpPowerIntegral MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialNormPower PartialZeroExtension
  RestrictedFunctionMeasurability RestrictedIntegralIdentity
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarLpCharacteristic TotalScalarCutoff
  CharacteristicFunctionUP CharacteristicFunctionSealed FunctionLatticeSeminormUP
  RealPower RealPowerContinuity SummableRealFunctionUP.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LpRestriction.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Variable U : set X.
Hypothesis hU : measure_measurable mu U.
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation cut f := (total_scalar_cutoff U f).
Local Notation P f := (fun x => real_power `|f x| p).
Local Notation G := (@total_scalar_function R X).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation Int v f a := (is_measure_integral v (real_total_integrand f) a%:E).
Local Notation L v := (total_scalar_lp v p%:E).
Local Notation N v := (finite_total_scalar_lp_norm v p%:E).

Local Lemma scalar_lp_power (rho : set X -> \bar R) (hRho : is_measure rho) (f : X -> R) :
  L rho f -> Int rho (P f) (real_power (N rho f) p).
Proof.
move=> hf.
have hNorm := @finite_total_scalar_lp_norm_exact R X rho hRho p%:E f hf.
have hi := @measure_power_integral_from_finite_lp_norm R X R^o NS GS rho hRho p
  (N rho f) (G f) hp hf.2.1 (esym hNorm).
apply: (measure_integral_graph_equivalent _ hi)=> x z.
rewrite real_total_integrand_graph.
split.
- move=> [u [hu hz]]; have e : f x=u := hu; by rewrite e.
by move=> hz; exists (f x).
Qed.

Local Lemma power_cutoff (f : X -> R) : P (cut f) = cut (P f).
Proof.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hpNZ : p != 0 by rewrite gt_eqF.
apply: funext=> x; case: (pselect (U x))=> hx.
- by rewrite !total_scalar_cutoff_on.
by rewrite !total_scalar_cutoff_off ?normr0 ?real_power_zero_base.
Qed.

Lemma gt_7_2_zero_extension_lp_isometry (f : X -> R) :
  L nu f -> L mu (cut f) /\ N mu (cut f) = N nu f.
Proof.
move=> hf.
have hM := @restricted_measurable_zero_extension R X S mu hm 0 U (G f) hU hf.2.1.
have hM' : @is_measure_measurable_function R X S mu (G (cut f)).
  apply: (measurable_function_graph_equivalent _ hM)=> x z.
  rewrite partial_function_zero_extension_graph.
  change ((U x /\ f x=z \/ ~ U x /\ z=0) <-> cut f x=z).
  case: (pselect (U x))=> hx.
  - rewrite total_scalar_cutoff_on //; split; first by case=> [[]|[]].
    by move=> hz; left.
  rewrite total_scalar_cutoff_off //; split; first by case=> [[]|[_ ->]].
  by move=> hz; right; split; [exact: hx|symmetry].
have hi := (@restricted_integral_zero_extension_iff R X mu hm U _ _ hU).1
  (@scalar_lp_power nu hn f hf).
have hi' : Int mu (P (cut f)) (real_power (N nu f) p).
  rewrite power_cutoff.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  exact: (@total_scalar_cutoff_integrand_graph R X U (P f) x z).
have [hL hEq] := @gt_scalar_lp_of_power R X mu hm p (cut f) _ hp
  (real_power_nonnegative _ _) hM' hi'.
split=> //; rewrite hEq real_power_root_cancel //.
- exact: (@function_seminorm_nonnegative _ _ _ _ (finite_total_scalar_lp_norm_laws hn p%:E) _ hf).
exact: lt_le_trans ltr01 hp.
Qed.

Lemma gt_7_2_restriction_lp_bound (f : X -> R) :
  L mu f -> L nu f /\ N nu f <= N mu f.
Proof.
move=> hf.
pose chi := @CharacteristicFunction.value R X U.
have hChi := @CharacteristicFunction.laws R X U.
have hPiece := @total_scalar_lp_characteristic_piece R X mu hm p%:E U chi f hChi hU hf.
have e : (fun x => f x*chi x) = cut f.
  apply: funext=> x; rewrite /chi; case: (pselect (U x))=> hx.
  - by rewrite total_scalar_cutoff_on // (characteristic_on_set hChi hx) mulr1.
  by rewrite total_scalar_cutoff_off // (characteristic_off_set hChi hx) mulr0.
rewrite e in hPiece.
have hBound := @finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hPiece hf.
have hN : N mu (cut f) <= N mu f.
  apply: hBound=> x; case: (pselect (U x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off ?normr0 ?normr_ge0.
have hi : Int mu (cut (P f)) (real_power (N mu (cut f)) p).
  by rewrite -power_cutoff; exact: (@scalar_lp_power mu hm _ hPiece).
have hiZ : is_measure_subset_integral mu U (real_total_integrand (P f)) (real_power (N mu (cut f)) p)%:E.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  exact: iff_sym (@total_scalar_cutoff_integrand_graph R X U (P f) x z).
have hiR := (@restricted_integral_zero_extension_iff R X mu hm U _ _ hU).2 hiZ.
have hM := @measurable_function_for_restricted_measure R X S mu hm U (G f) hf.2.1.
have [hL hEq] := @gt_scalar_lp_of_power R X nu hn p f _ hp (real_power_nonnegative _ _) hM hiR.
split=> //; rewrite hEq real_power_root_cancel //.
- exact: (@function_seminorm_nonnegative _ _ _ _ (finite_total_scalar_lp_norm_laws hm p%:E) _ hPiece).
exact: lt_le_trans ltr01 hp.
Qed.
End LpRestriction.
