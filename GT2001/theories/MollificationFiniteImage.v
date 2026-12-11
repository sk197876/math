(** Gilbarg and Trudinger (2001), §7.1 and Lemma 7.2, pp. 146–149.
    A finite-image Lebesgue-space field is a finite sum of
    indicators of measurable sets of finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialNormPower MeasureUP MeasureBasic MeasureGauge
  MeasurableFunctionUP MeasurableFunctionBorel TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed TotalScalarLpUP TotalScalarLpFiniteSeminorm
  MeasureNormPowerMarkov MeasureLpNorm MeasureLpPowerIntegral MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness RealPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteImage.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation T := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation chi A := (@CharacteristicFunction.value R X A).

Theorem gt_7_1_finite_image_scalar_cells (f : X -> R) :
  1 <= p -> L f -> finite_set (f @` setT) ->
  exists (I : finType) (a : I -> R) (A : I -> set X),
    (forall i, a i != 0 /\ measure_measurable mu (A i) /\ (mu (A i) < +oo)%E) /\
    forall x, f x = \sum_i a i*chi (A i) x.
Proof.
move=> hp hf hFinite.
pose D := (f @` setT) `&` [set t : R | t != 0].
have [F hF] := finite_fsetP.1 (@finite_setIl R (f @` setT) [set t : R | t != 0] hFinite).
pose I := [the finType of (F : Type)].
pose a (i : I) := (val i : R).
pose A i := [set x : X | f x=a i].
have hD i : D (a i).
  rewrite /D hF; exact: (valP i).
have hNZ i : a i != 0 := (hD i).2.
have hn := @finite_total_scalar_lp_norm_exact R X mu hm p%:E f hf.
have hPower := @measure_power_integral_from_finite_lp_norm R X R^o abs
  (@scalar_absolute_value_norm R) mu hm p (N f) (total_scalar_function f) hp hf.2.1 (esym hn).
have hCell i : measure_measurable mu (A i) /\ (mu (A i) < +oo)%E.
  have hClosed : @closed T [set (a i : T)].
    apply: accessible_closed_set1.
    apply: hausdorff_accessible; exact: (@metric_hausdorff R T).
  have hA := @measurable_function_borel_preimage R X T mu hm (total_scalar_function f)
    hf.2.1 [set (a i : T)] (closed_borel_set hClosed).
  rewrite /total_scalar_function partial_function_total_preimage in hA.
  split; first exact: hA.
  pose r := `|a i|/2.
  have hPos : 0 < `|a i| by rewrite normr_gt0.
  have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
  have hlt : r < `|a i| by rewrite /r ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  pose S := partial_norm_superlevel abs (total_scalar_function f) r%:E.
  have hAS : A i `<=` S.
    move=> x hx; exists (f x); split; first by [].
    have ex : f x=a i := hx.
    by change (is_true ((r : R)%:E < (`|f x|)%:E)%E); rewrite lte_fin ex.
  have hp0 : 0 < p := lt_le_trans ltr01 hp.
  have hMarkov := @measure_norm_power_superlevel_bound R X R^o abs
    (@scalar_absolute_value_norm R) mu hm p r (total_scalar_function f) hp0 (ltW hr) hf.2.1.
  have hLower := measure_lower_integral_unique
    (measure_lower_integral_specification mu _) hPower.2.2.
  rewrite -/S hLower in hMarkov.
  have hS : (mu S < +oo)%E.
    rewrite lt_neqAle leey andbT; apply/eqP=> hInf.
    have hPosE : (0 < (real_power r p)%:E)%E by rewrite lte_fin; exact: real_power_strictly_positive hr.
    by move: hMarkov; rewrite hInf gt0_muley // leey_eq.
  exact: le_lt_trans (measure_mono hm hAS) hS.
exists I,a,A; split; first by move=> i; split; [exact: hNZ|exact: hCell].
move=> x; case: (eqVneq (f x) 0)=> hx.
- rewrite hx; symmetry; apply: big1=> i _.
  have hOff : ~ A i x by move=> h; have h' : f x=a i := h; move: (hNZ i); rewrite -h' hx eqxx.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A i)) hOff) mulr0.
have hIm : (f @` setT) (f x) by exists x.
have hIn : f x \in F by change ([set` F] (f x)); rewrite -hF; split=> //.
pose i : I := Sub (f x) hIn.
have hi : A i x by [].
rewrite (bigD1 i) //= (characteristic_on_set (@CharacteristicFunction.laws R X (A i)) hi) mulr1.
have hZero : (\sum_(j | j != i) a j*chi (A j) x)=0.
  apply: big1=> j hj.
  have hOff : ~ A j x.
    move=> hjCell; have ex : a j=a i := eq_trans (esym hjCell) hi.
    have e : j = i := val_inj ex.
    by move: hj; rewrite e eqxx.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A j)) hOff) mulr0.
by rewrite hZero addr0.
Qed.
End FiniteImage.
