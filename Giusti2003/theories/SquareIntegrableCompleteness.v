(** Giusti (2003), Theorem 10.15, pp. 368–369. The Hilbert
    completeness of the scalar L2 carrier for gradient fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  InnerNorm InnerMetric InnerNormedTopology HilbertSpaceUP MetricSequentialCompleteness
  ScalarNormMetricCompleteness MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialNormedArithmetic
  MeasureLpNorm MeasureLpNormAlmostEquality MeasureLpMembershipUP MeasureLpComplete
  MeasureLpConvergence MeasureLpAlmostEquality MeasureLpDistanceLaws
  MeasurableNormedFunctionUP MeasurableNormedBasic MeasurableNormedDifference TotalScalarLpUP
  TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquareIntegrableCompleteness.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation two := ((2:R)%:E).
Local Notation W := (@giusti_ltwo_subspace R X mu hm).
Local Notation V := (subspace_space W).
Local Notation valF := (@subspace_val R F W).
Local Notation Z := (@giusti_ltwo_null_subspace R X mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation P := (@quotient_projection R V Z).
Local Notation Ps := (@quotient_projection_surjective R V Z).
Local Notation hB := (@giusti_ltwo_quotient_inner_product R X mu hm).
Local Notation T := (inner_metric_space hB).
Local Notation N := (fun z : R^o => `|z|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation M := (real_norm_metric_space hN).
Local Notation total f := (total_scalar_function (valF f)).
Local Notation dist := (@measure_lp_distance R X R^o mu N 2).
Let h2 : (1 <= (2:R))%R. Proof. by rewrite ler1n. Qed.

Local Lemma scalar_member (f : V) : is_measure_lp_function mu 2 (total f).
Proof.
exact: (@total_scalar_lp_finite_equivalence R X mu hm 2 (valF f)).1 (subspace_valP f).
Qed.

Lemma giusti_ltwo_quotient_distanceE (f g : V) :
  dist (total f) (total g) = (mdist (P f : T) (P g : T))%:E.
Proof.
have hf := (scalar_member f).2.1.
have hg := (scalar_member g).2.1.
have hn := @measurable_normed_function_subtract R X R^o N hN mu hm (total f) (total g) hf hg.
have hEq : measure_almost_equal mu (partial_vector_subtract (total f) (total g)) (total (f-g)).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  exists (valF f x - valF g x); split.
  - apply/partial_vector_subtract_graph; by exists (valF f x), (valF g x); split=> //; split.
  change (valF (f-g) x = valF f x - valF g x).
  by rewrite linearB.
have hNorm := @measure_lp_norm_almost_equal R X R^o N hN mu hm 2
  _ _ h2 hn.1 (scalar_member (f-g)).2.1.1 hEq.
have hE := @finite_total_scalar_lp_norm_exact R X mu hm two (valF (f-g)) (subspace_valP (f-g)).
change ((finite_total_scalar_lp_norm mu two (valF (f-g)))%:E =
  measure_lp_norm mu N 2 (total (f-g))) in hE.
rewrite /measure_lp_distance hNorm -hE inner_metric_distanceE -linearB.
by rewrite (@giusti_ltwo_quotient_normE R X mu hm).
Qed.

Theorem giusti_ltwo_quotient_hilbert : is_hilbert_space hB.
Proof.
have hSequential (u : nat -> T) :
    (forall e : R, 0 < e -> exists j, forall i k,
      (j <= i)%N -> (j <= k)%N -> mdist (u i) (u k) < e) ->
    exists w : T, forall e : R, 0 < e -> exists j, forall i,
      (j <= i)%N -> mdist w (u i) < e.
  move=> hU.
  pose f j := repr (u j).
  pose g j := total (f j).
  have hLp j : is_measure_lp_function mu 2 (g j) := scalar_member (f j).
  have hCauchy : cauchy_in_lp_norm mu N 2 g.
    move=> e he.
    have [j hj] := hU e he.
    exists j=> i k hi hk; rewrite /g giusti_ltwo_quotient_distanceE /f !Ps lte_fin.
    exact: hj i k hi hk.
  have [w [hW hLimit]] := @measure_lp_complete R X R^o N hN
    (@scalar_norm_metric_complete R) mu hm 2 g h2 hLp hCauchy.
  have [v [_ [hAlmost hv]]] := @measurable_normed_total_representative R X R^o N hN mu hm w hW.2.1.
  have hV := @measure_lp_function_almost_equal R X R^o N hN mu hm 2 w
    (partial_function_total v) hW hAlmost.
  have hV2 := (@total_scalar_lp_finite_equivalence R X mu hm 2 v).2 hV.
  pose vf := @subspace_lift R F W v hV2.
  have hvf : total vf = partial_function_total v.
    by rewrite /total_scalar_function (@subspace_liftE R F W v hV2).
  exists (P vf : T)=> e he.
  have [j hj] := hLimit e he.
  exists j=> i hi.
  have hi' := hj i hi.
  have hG : is_measurable_normed_function mu (g i) := (hLp i).2.1.
  rewrite (measure_lp_distance_symmetric hm h2 hG hW.2.1)
    (@measure_lp_distance_almost_left R X R^o N hN mu hm 2 w (partial_function_total v) (g i)
      h2 hW.2.1 hv hG hAlmost) -hvf /g giusti_ltwo_quotient_distanceE /f Ps lte_fin in hi'.
  exact: hi'.
move=> A hA hC.
have [w hw] := (@metric_sequentially_complete_is_complete R T hSequential) A hA hC.
exact: (@cvgP [the pnbhsType of T] A w hw).
Qed.
End SquareIntegrableCompleteness.
