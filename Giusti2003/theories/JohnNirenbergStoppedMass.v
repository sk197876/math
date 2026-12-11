(** Giusti (2003), Lemma 2.3, p. 60.
    The total mass of the stopped cubes is bounded by the original
    integral divided by the stopping threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderTopology
  NonnegativeSum NonnegativeSumSupport NonnegativeSumScale TotalCountableNonnegativeIntegral.
From Giusti2003 Require Import CalderonZygmundCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppedMass.
Variables (R : realType) (X I : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable domain : set X.
Variable cube : I -> set X.
Variable D : set I.
Hypothesis hD : countable D.
Hypotheses (hDomain : measure_measurable mu domain)
  (hM : forall i, D i -> measure_measurable mu (cube i))
  (hSub : forall i, D i -> cube i `<=` domain)
  (hDisj : forall i j x, D i -> D j -> cube i x -> cube j x -> i = j).
Variable g : X -> R.
Hypotheses (hG : is_measure_summable mu (real_total_integrand g))
  (hg : forall x, 0 <= g x).
Local Notation J A := (giusti_calderon_zygmund_integral mu g A).
Local Notation cut A := (giusti_calderon_zygmund_cutoff g A).

Lemma giusti_2_3_disjoint_cutoff_integrals :
  (nonnegative_sum D (fun i => (J (cube i))%:E) <= (J domain)%:E)%E.
Proof.
pose G i x : extended_real_line R := (cut (cube i) x)%:E.
have hPos i x : (0 <= G i x)%E.
  rewrite /G lee_fin.
  case: (pselect (cube i x))=> hx.
  - by rewrite giusti_2_10_cutoff_on //; exact: hg.
  by rewrite giusti_2_10_cutoff_off.
have hI i : D i -> is_measure_integral mu (partial_function_total (G i)) (J (cube i))%:E.
  move=> hi.
  have hi' := @giusti_2_10_cutoff_integral R X mu hMu g hG (cube i) (@hM i hi).
  apply: (measure_integral_graph_equivalent _ hi')=> x z.
  by rewrite real_total_integrand_graph.
have hSum := @total_countable_nonnegative_integral R X I mu hMu D G _
  hD (fun i _ x => hPos i x) hI.
have hRef := @giusti_2_10_cutoff_integral R X mu hMu g hG domain hDomain.
apply: (measure_integral_monotone hMu hSum hRef).
apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
exists (nonnegative_sum D (fun i => G i x)), (cut domain x)%:E.
split; first by [].
split; first exact/real_total_integrand_graph.
case: (pselect ((\bigcup_(i in D) cube i) x))=> [[i hi hx]|hx].
- have e := @nonnegative_sum_single_support R I D (fun i => G i x) i hi (hPos i x).
  have e' : nonnegative_sum D (fun j => G j x) = G i x.
    apply: e=> j hj hji.
    rewrite /G giusti_2_10_cutoff_off // => hjx.
    by move: hji; rewrite (@hDisj j i x hj hi hjx hx) eqxx.
  by rewrite e' /G !giusti_2_10_cutoff_on //; exact: (@hSub i hi x hx).
have e : nonnegative_sum D (fun i => G i x) = 0%E.
  apply: nonnegative_sum_zero=> i hi.
  rewrite /G giusti_2_10_cutoff_off // => hXi.
  apply: hx; by exists i.
rewrite e lee_fin.
case: (pselect (domain x))=> hX.
- by rewrite giusti_2_10_cutoff_on //; exact: hg.
by rewrite giusti_2_10_cutoff_off.
Qed.

Theorem giusti_2_3_stopped_mass_bound (delta : R) :
  0 < delta ->
  (forall i, D i -> (delta%:E * mu (cube i) <= (J (cube i))%:E)%E) ->
  (nonnegative_sum D (fun i => mu (cube i)) <= (J domain/delta)%:E)%E.
Proof.
move=> hd hBound.
have hD0 : 0 <= delta^-1 by rewrite invr_ge0 ltW.
have hDE : (0 <= (delta^-1)%:E)%E by rewrite lee_fin.
have hPoint i : D i -> (mu (cube i) <= (delta^-1)%:E*(J (cube i))%:E)%E.
  move=> hi.
  have h := lee_wpmul2l hDE (@hBound i hi).
  by rewrite muleA -EFinM mulVf ?mul1e ?lt0r_neq0 in h.
apply: le_trans (@nonnegative_sum_mono R I D _ _ hPoint) _.
rewrite (@nonnegative_sum_scale R I D _ delta^-1 hD0).
- have e : ((delta^-1)%:E * (J domain)%:E)%E = (J domain/delta)%:E.
    by rewrite -EFinM mulrC.
  rewrite -e.
  exact: (lee_wpmul2l hDE giusti_2_3_disjoint_cutoff_integrals).
move=> i hi; rewrite lee_fin.
exact: (@giusti_2_10_integral_nonnegative R X mu hMu g hG hg (cube i) (@hM i hi)).
Qed.
End StoppedMass.
