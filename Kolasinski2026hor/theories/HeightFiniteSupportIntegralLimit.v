(** MK2, Corollary 4.8. A uniform limit of integrands on a
    common finite-measure support has the limiting signed integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormSequenceConvergence ScalarNormExtendedEmbedding
  MeasureUP MeasurableFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealNormed SummableRealArithmetic MeasureIntegralAbsolute
  PartialAbsolutePartsGraph PartialFunctionUP MeasurableGraphEquivalence MeasurableTotalLimits
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  VectorDaniellPairingMeasurability FiniteMeasureUniformIntegralZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightFiniteSupportIntegralLimit.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hmu : is_measure mu.
Local Notation NR := (fun x : R^o=>`|x|).
Local Notation hNR := (@scalar_absolute_value_norm R).
Local Notation K := (real_norm_metric_space hNR).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_height_uniform_supported_integral_zero (C : set X) (c : R)
    (f : nat -> X -> R) (g : X -> R) :
  measure_measurable mu C -> mu C = c%:E ->
  (forall i, I (f i) 0) ->
  (forall x, ~ C x -> g x=0 /\ forall i, f i x=0) ->
  (forall e, 0<e -> exists j, forall i, (j<=i)%N -> forall x, C x -> `|f i x-g x|<e) ->
  I g 0.
Proof.
move=> hC hc hI hOff hUnif.
have hGlobal e (he : 0<e) : exists j, forall i, (j<=i)%N -> forall x, `|f i x-g x|<e.
  have [j hj] := hUnif e he.
  exists j=> i hi x.
  case: (pselect (C x))=> hx; first exact: hj i hi x hx.
  have [hG hF] := hOff x hx; by rewrite hG hF subrr normr0.
have hCvg x : (fun i=>(f i x : K)) @ \oo --> (g x : K).
  apply/(@norm_sequence_convergence_epsilon R R^o NR hNR (fun i=>f i x) (g x)).
  move=> e he.
  have [j hj] := hGlobal e he; by exists j=> i hi; exact: hj i hi x.
have hMeas0 := @measurable_total_functions_almost_limit R X K mu hmu
  f g setT (fun i=>real_integrand_measurable_scalar_norm hmu (hI i).1)
  (measure_almost_everywhere_true hmu) (fun x _=>hCvg x).
have hmG : is_measure_measurable_function mu (real_total_integrand g) :=
  measurable_scalar_extended_embedding hmu hMeas0.
have [j hj] := hUnif 1 ltr01.
pose chi := @CharacteristicFunction.value R X C.
pose hChi := @CharacteristicFunction.laws R X C.
have hJ : I chi c.
  have hh := @measure_characteristic_integral R X mu hmu C chi hChi hC.
  by rewrite hc in hh.
have [a ha] := @measure_summable_absolute_value R X mu hmu (real_total_integrand (f j)) (ex_intro _ 0 (hI j)).
have hA : I (fun x=>`|f j x|) a.
  apply: (measure_integral_graph_equivalent _ ha)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> [y [hy hz]].
    have he := (real_total_integrand_graph (f j) x y).1 hy.
    by move: hz; rewrite -he abse_EFin.
  - move=> hz; exists (f j x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
have hB x : `|g x|<=`|f j x|+chi x.
  case: (pselect (C x))=> hx.
  - have hOne : chi x = 1 := characteristic_on_set hChi hx.
    rewrite hOne.
    have he := ler_normD (g x-f j x) (f j x).
    rewrite subrK in he.
    have ht := hj j (leqnn j) x hx.
    have hh : `|g x-f j x| = `|f j x-g x| by rewrite -[g x-f j x]opprB normrN.
    rewrite hh in he; lra.
  - have [hG hF] := hOff x hx.
    have hZ : chi x = 0 := characteristic_off_set hChi hx.
    by rewrite hG hF hZ normr0 addr0.
have [b [hb _]] := real_total_dominated_integral hmu hmG (real_total_integral_add hmu hA hJ) hB.
have hb0 : b=0.
  apply: (@finite_measure_uniform_integral_zero R X mu hmu C c b hC hc)=> e he.
  have [k hk] := hUnif e he.
  exists (fun x=>g x-f k x); split.
  - have hp := real_total_integral_subtract hmu hb (hI k); by rewrite subr0 in hp.
  - split.
    + move=> x hx; have hh : `|g x-f k x| = `|f k x-g x| by rewrite -[g x-f k x]opprB normrN.
      by rewrite hh; exact: ltW (hk k (leqnn k) x hx).
    + move=> x hx; have [hG hF] := hOff x hx; by rewrite hG hF subrr.
by rewrite hb0 in hb.
Qed.
End HeightFiniteSupportIntegralLimit.
