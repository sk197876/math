(** MK2, Corollary 4.8. A nonnegative measurable height with
    finite square integral belongs to the scalar L2 space with the
    prescribed square-root norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import RealNormUP NormMetric SummableRealFunctionUP PartialFunctionUP
  PartialNormPower MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureLpNorm MeasureLpNormFiniteness MeasureExponentDomain
  CountablyMeasurableUP SummableCountableMeasurability TotalScalarLpUP TotalScalarLpNormLaws
  TotalScalarLpFiniteSeminorm FiniteLpLowerLimitFiniteness RealPower RealPowerContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma mk2_height_square_integral_lp (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (f : X -> R) (a : R) :
  is_measure mu -> (forall x, 0<=f x) ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  is_measure_integral mu (real_total_integrand (fun x=>f x^+2)) a%:E ->
  total_scalar_lp mu (2:R)%:E f /\ finite_total_scalar_lp_norm mu (2:R)%:E f=Num.sqrt a.
Proof.
move=> hmu hf0 hf hI.
pose p := (2:R).
pose N := fun x : R^o=>`|x|.
pose hN := @scalar_absolute_value_norm R.
pose F := total_scalar_function f.
pose G := partial_norm_power N p F.
have hGraph x z : partial_function_graph G x z <-> ((f x)^+2)%:E=z.
  change ((exists y : R^o, f x=y /\ (real_power `|y| 2)%:E=z) <-> ((f x)^+2)%:E=z).
  split.
  - move=> [y [<- hz]]; by move: hz; rewrite (ger0_norm (hf0 x)) real_power_two.
  - move=> hz; exists (f x); split=> //.
    by rewrite (ger0_norm (hf0 x)) real_power_two.
have hGI : is_measure_integral mu G a%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite hGraph real_total_integrand_graph.
have hCount := @measure_summable_countably_measurable R X mu hmu G (ex_intro _ a hGI).
have eS : partial_function_nonzero_locus (0 : R^o) F =
    partial_function_nonzero_locus (0%E : _) G.
  apply/seteqP; split=> x.
  - move=> [u [hu h0]]; change (f x=u) in hu.
    exists ((f x)^+2)%:E; split; first exact/hGraph.
    move=> hz; have he := EFin_inj hz.
    apply: h0; rewrite -hu; apply/eqP.
    by rewrite -sqrf_eq0 he eqxx.
  - move=> [z [/hGraph hz h0]].
    exists (f x); split; first by [].
    move=> he; apply: h0; by rewrite -hz he expr0n.
have hP : total_scalar_lp mu p%:E f.
  split; first by rewrite lee_fin ler1n.
  split; first exact: hf.
  split.
  - change (measure_lp_norm mu N p F < +oo)%E.
    rewrite (@measure_lp_norm_finite_iff R X R^o N hN mu p F hmu (ler1n R 2) hf).
    by rewrite -(measure_lower_integral_unique hGI.2.2 (measure_lower_integral_specification mu G)) ltry.
  - constructor=> //; rewrite eS; exact: countably_measurable_function_locus hCount.
split; first exact: hP.
pose b := finite_total_scalar_lp_norm mu p%:E f.
have hb : 0<=b by apply: fine_ge0; exact: (@total_scalar_lp_norm_nonnegative R X mu hmu _ _ hP.1 hf).
have hB := @nonnegative_total_lp_power_integral R X mu hmu p f hP hf0.
have hbI : is_measure_integral mu G (b^+2)%:E.
  have he : real_power b p=b^+2 := real_power_two hb.
  fold b in hB.
  rewrite he in hB.
  apply: (measure_integral_graph_equivalent _ hB)=> x z.
  rewrite hGraph; change ((real_power (f x) 2)%:E=z <-> ((f x)^+2)%:E=z).
  by rewrite real_power_two.
have hVal := EFin_inj (measure_integral_unique hGI hbI).
by rewrite hVal sqrtr_sqr ger0_norm.
Qed.
