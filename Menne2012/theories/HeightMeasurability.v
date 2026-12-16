(** Menne (2010), proof of Lemma 3.15(6), p. 396, and
    Menne (2012), proof of Lemma 5.7(8), p. 33. Relative
    continuity of the comparison height on the full base gives
    measurability for Lebesgue measure restricted to that base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import CoveringFamilyUP RealNormUP NormMetric TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionBasic PartialFunctionPreimages TotalScalarLpUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightMeasurability.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_norm_metric_space (scalar_absolute_value_norm R)).
Variable mu : set X -> \bar R.
Variable F : set X.
Variables (g : X -> R) (L : R).

Theorem menne_height_restricted_lipschitz_measurable :
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu B) ->
  0 <= L -> (forall x y, F x -> F y -> `|g x-g y| <= L*mdist x y) ->
  @is_measure_measurable_function R X line (measure_restrict mu F) (total_scalar_function g).
Proof.
move=> measure_mu borel_mu L0 g_lip.
have measure_F := measure_restrict_is_measure measure_mu F.
have continuous_on : {within F, continuous (g : X -> line)}.
  rewrite continuous_subspace_in in_setP=> x Fx O near_O.
  have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP (g x : line) O).1 near_O.
  have L1 : 0 < L+1 by have := @ltr01 R; lra.
  have small : 0 < e/(L+1) by rewrite divr_gt0.
  change (@nbhs_subspace X F x (g @^-1` O)).
  rewrite -(@nbhs_subspace_in X F x Fx).
  change (nbhs x [set y | F y -> O (g y)]).
  apply: (metricType_numDomainType.nbhs_mdistP x _).2.
  exists (e/(L+1))=> // y near_y Fy; apply: inside.
  change (is_true (mdist (g x : line) (g y : line) < e)).
  rewrite real_norm_metric_distanceE.
  have h := g_lip x y Fx Fy.
  have h' : (L+1)*mdist x y < e.
    rewrite mulrC -ltr_pdivlMr //; exact: near_y.
  have d0 := mdist_ge0 x y.
  have enlarge : L <= L+1 by have := @ltr01 R; lra.
  have compare := ler_wpM2r d0 enlarge.
  exact: le_lt_trans h (le_lt_trans compare h').
split.
- by rewrite /total_scalar_function partial_function_total_domain; exact: measure_almost_everywhere_true.
- move=> O open_O; rewrite /total_scalar_function partial_function_total_preimage.
  have source_open : @open (subspace F) (g @^-1` O).
    exact: ((continuousP _).1 continuous_on O open_O).
  have [V open_V same] := (open_subspaceP F (g @^-1` O)).1 source_open.
  have meas_V := @measure_restrict_measurable R X mu F V (borel_mu V (open_borel_set open_V)).
  move=> B; move: (meas_V B); rewrite /measure_restrict.
  have eq1 : F `&` (B `&` (g @^-1` O)) = F `&` (B `&` V).
    apply/seteqP; split=> x [Fx [Bx inside]]; split=> //; split=> //.
    - have : ((g @^-1` O) `&` F) x by split.
      by rewrite -same=> -[Vx _].
    - have : (V `&` F) x by split.
      by rewrite same=> -[Ox _].
  have eq2 : F `&` (B `\` (g @^-1` O)) = F `&` (B `\` V).
    apply/seteqP; split=> x [Fx [Bx outside]]; split=> //; split=> // within.
    - have : (V `&` F) x by split.
      by rewrite same=> -[inside _].
    - have : ((g @^-1` O) `&` F) x by split.
      by rewrite -same=> -[inside _].
  by rewrite eq1 eq2.
Qed.

End HeightMeasurability.
