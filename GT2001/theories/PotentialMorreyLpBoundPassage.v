(** Gilbarg and Trudinger (2001), Theorems 7.6 and 7.26(ii).
    An eventual uniform bound on smooth approximants passes to
    their finite-exponent Lebesgue limit by a subsequence. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric ScalarNormMetricCompleteness LocalUniquenessExample
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureConvergenceUP MeasureConvergentSubsequence
  MeasureLpConvergence MeasureLpNormAlmostEquality MeasureLpNormUP MeasureLpNorm
  SeparableTargetNormedMeasurability MeasurableNormedFunctionUP MeasurableNormedDifference
  PartialFunctionUP PartialFunctionBasic PartialFunctionLimitUP PartialNormedArithmetic
  NormSequenceLowerLimit ExtendedRealOrderLimit RealErrorOrderLimit RealPower
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LpBoundPassage.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable t : R.
Local Notation V := R^o.
Local Notation N := (fun z : V => `|z|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space hN).
Local Notation L := (total_scalar_lp mu t%:E).
Local Notation lp := (finite_total_scalar_lp_norm mu t%:E).
Local Notation F f := (total_scalar_function f).

Lemma gt_7_26_lp_approximation_preserves_bound (v : nat -> X -> R) (f : X -> R) K :
  1 <= t -> (forall j, L (v j)) -> L f ->
  (forall e, 0 < e -> exists j, forall i, (j <= i)%N -> lp (fun x => v i x-f x) < e) ->
  (forall e, 0 < e -> exists j, forall i, (j <= i)%N -> measure_almost_everywhere mu [set x | `|v i x| <= K+e]) ->
  measure_almost_everywhere mu [set x | `|f x| <= K].
Proof.
move=> ht hv hf hLp hBounds.
have [D [hCount hDense]] := @scalar_norm_separable R.
have hMeas w : L w -> is_measurable_normed_function mu (F w).
  move=> hw.
  exact: (@separable_target_measurable_normed R X V N hN D mu hm _ hCount hDense hw.2.1).
have hConv : converges_in_measure mu N (fun i => F (v i)) (F f).
  move=> e he.
  pose q := real_power e (t/(t+1))^-1.
  have hq : 0 < q := real_power_strictly_positive _ he.
  have [j hj] := hLp q hq.
  exists j=> i hi.
  apply: (@lp_norm_small_gauge R X V N hN mu hm t e _ ht he).
  - exact: (@measurable_normed_function_subtract R X V N hN mu hm (F (v i)) (F f) (hMeas _ (hv i)) (hMeas _ hf)).1.
  pose err x := v i x-f x.
  have hErr := @total_scalar_lp_subtract R X mu hm t%:E _ _ (hv i) hf.
  have hM := (@measurable_normed_function_subtract R X V N hN mu hm (F (v i)) (F f) (hMeas _ (hv i)) (hMeas _ hf)).1.
  have hEq : measure_almost_equal mu (partial_vector_subtract (F (v i)) (F f)) (F err).
    apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
    exists (err x); split; last by [].
    apply/partial_vector_subtract_graph; by exists (v i x),(f x).
  have h := @measure_lp_norm_almost_equal R X V N hN mu hm t _ _ ht hM hErr.2.1 hEq.
  rewrite h.
  change (total_scalar_lp_norm mu t%:E err < q%:E)%E.
  rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm t%:E err hErr) lte_fin.
  exact: hj.
have [j [hj hPoint]] := @convergent_in_measure_almost_subsequence R X V N hN (@scalar_norm_metric_complete R)
  mu hm (fun i => F (v i)) (F f) (fun i => hMeas _ (hv i)) (hMeas _ hf) hConv.
have hJ i : (i <= j i)%N.
  elim: i=> // i ih.
  have h0 : (i.+1 <= (j i).+1)%N by rewrite ltnS.
  exact: leq_trans h0 (hj i).
pose eps i := ((i.+1)%:R : R)^-1.
have hE i : 0 < eps i by rewrite /eps invr_gt0 ltr0n.
have hEx i : exists n, forall k, (n <= k)%N -> measure_almost_everywhere mu [set x | `|v k x| <= K+eps i].
  exact: hBounds (eps i) (hE i).
have [lower hLower] := choice hEx.
have hF i : measure_almost_everywhere mu [set x | forall k, (lower i <= k)%N -> `|v k x| <= K+eps i].
  have hEach k : measure_almost_everywhere mu [set x | (lower i <= k)%N -> `|v k x| <= K+eps i].
    case hk: (lower i <= k)%N.
    - have hk0 : (lower i <= k)%N by rewrite hk.
      apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (hLower i k hk0))=> x hx _.
      exact: hx.
    apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _ hbad.
    by discriminate hbad.
  have hk := @measure_almost_everywhere_countable R X nat mu hm setT
    (fun k => [set x | (lower i <= k)%N -> `|v k x| <= K+eps i]) (countableP _) (fun k _ => hEach k).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hk)=> x hx k hK.
  exact: hx k Logic.I hK.
have hAll := @measure_almost_everywhere_countable R X nat mu hm setT
  (fun i => [set x | forall k, (lower i <= k)%N -> `|v k x| <= K+eps i]) (countableP _) (fun i _ => hF i).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_and hm hPoint hAll)).
move=> x [[u [z [hu [hz hU]]]] hB].
have eU i : v (j i) x=u i := hu i.
have ez : f x=z := hz.
have hLim := @norm_sequence_extended_order_limit R V N hN u z hU.
apply/ler_addgt0Pr=> e he.
pose i := Num.Def.archi_bound ((e/2)^-1).
have hHalf : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have hi : eps i < e/2.
  have hb : (e/2)^-1 < (i.+1%:R : R).
    apply: lt_le_trans (archi_boundP _) _.
    - by rewrite invr_ge0 divr_ge0 ?ltW ?ler0n.
    by rewrite ler_nat leqnSn.
  have hI : ((i.+1%:R : R) \in GRing.unit) && (0 < (i.+1%:R : R)).
    by rewrite unitfE (gt_eqF (ltr0n R i.+1)) ltr0n.
  have hE2 : (((e/2)^-1 : R) \in GRing.unit) && (0 < (e/2)^-1).
    have hPos : 0 < (e/2)^-1 by rewrite invr_gt0.
    by rewrite unitfE (gt_eqF hPos) hPos.
  by rewrite /eps -[e/2]invrK (ltr_pV2 hI hE2).
have [k hk] := @extended_finite_order_limit_error R (fun n => N (u n)) (N z) (e/2) hLim hHalf.
pose k0 := maxn k (lower i).
have hL0 := hk k0 (leq_maxl _ _).
have hB0 := hB i Logic.I (j k0) (leq_trans (leq_maxr _ _) (hJ k0)).
change (is_true (`|v (j k0) x| <= K+eps i)) in hB0.
have hClose : N z-N (u k0) < e/2.
  apply: le_lt_trans (ler_norm _) _.
  by rewrite -opprB normrN.
rewrite eU in hB0; rewrite ez.
lra.
Qed.
End LpBoundPassage.
