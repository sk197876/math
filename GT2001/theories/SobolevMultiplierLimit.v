(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    Products with a fixed Sobolev component converge in the original
    Lebesgue norm when their multipliers are uniformly bounded. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealNormUP NormMetric LocalUniquenessExample NormMetricScaleContinuity
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralBounds MeasureNonnegativeLowerIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionLimitUP
  PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialNormPower ExtendedRealOrderTopology
  MeasurableFunctionUP MeasureLpNormUP MeasureLpNorm MeasureLpNormFiniteness MeasureLpDominatedZero
  ExtendedRealOrderLimit RealPower RealPowerContinuity
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarArithmetic TotalScalarLpLattice TotalScalarMeasurability RealMetricBackground.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProductLimit.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation F f := (total_scalar_function f).
Local Notation M f := (is_measure_measurable_function mu (F f)).
Local Notation pow f := (partial_norm_power abs p (F f)).

Theorem gt_7_18_bounded_coefficient_product_limit
    (a : nat -> X -> R) (b f : X -> R) (B : R) :
  0 <= B -> (forall n, M (a n)) -> M b -> L f ->
  (forall n x, `|a n x| <= B) -> (forall x, `|b x| <= B) ->
  measure_almost_everywhere mu
    [set x | (fun n => (a n x : S)) @ \oo --> (b x : S)] ->
  let delta n x := (a n x-b x)*f x in
  (forall n, L (delta n)) /\ extended_order_limit (fun n => (N (delta n))%:E) 0.
Proof.
move=> hB ha hb hf hA hBnd hLim=> delta.
pose g x := (B+B)*f x.
have hg := @total_scalar_lp_scale R X mu hm p%:E (B+B) f hf.
have hM n : M (delta n).
  have hs : continuous (fun z : (real_line_metric R * real_line_metric R)%type =>
      (z.1-z.2 : real_line_metric R)).
    change (continuous (fun z : (R^o*R^o)%type => z.1-z.2)).
    by move=> z; apply: cvgB; [exact: cvg_fst | exact: cvg_snd].
  have hSub := @total_scalar_continuous_binary_operation R X mu hm (a n) b _ hs (ha n) hb.
  exact: (@measurable_total_scalar_product R X mu hm _ _ hSub hf.2.1).
have hBound n x : `|delta n x| <= `|g x|.
  rewrite /delta /g !normrM (ger0_norm (addr_ge0 hB hB)).
  have h := le_trans (ler_normB (a n x) (b x)) (lerD (hA n x) (hBnd x)).
  exact: (ler_wpM2r (normr_ge0 (f x)) h).
have hL n := @total_scalar_lp_domination R X mu hm p%:E g (delta n) hg (hM n) (hBound n).
split=> //.
have hRoot : (measure_lp_norm mu abs p (F g) < +oo)%E.
  exact: ((@total_scalar_lp_finite_equivalence R X mu hm p g).1 hg).2.2.1.
have hLower := @measure_lp_norm_finite_iff R X R^o abs GS mu p (F g) hm hp hg.2.1.
rewrite hLower in hRoot.
have [_ [v [hv _]]] := @measure_lp_norm_specification R X R^o abs GS mu p (F g) hm hp hg.2.1.
have eV := @measure_lower_integral_unique R X mu _ _ _ (measure_lower_integral_specification mu (pow g)) hv.2.2.
rewrite eV in hRoot.
have hv0 : (0 <= v)%E.
  have hNonnegative := @partial_norm_power_almost_nonnegative R X S mu hm abs p (F g)
    (measurable_function_domain hg.2.1).
  by move: (@measure_lower_integral_nonnegative R X mu hm _ hNonnegative); rewrite eV.
have hV : v \is a fin_num by rewrite (ge0_fin_numE hv0).
have hSummable : is_measure_summable mu (pow g).
  exists (fine v); by rewrite fineK.
have hDp n : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (pow (delta n))) (pow g)).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  pose h1 := real_power `|delta n x| p.
  pose h2 := real_power `|g x| p.
  exists h1%:E, h2%:E; split.
  - exists h1%:E; split.
    + by exists (delta n x); split.
    by rewrite abse_EFin (ger0_norm (real_power_nonnegative _ _)).
  split; first by exists (g x); split.
  rewrite lee_fin /h1 /h2.
  exact: (@real_power_monotone R _ _ p (normr_ge0 _) (hBound n x) (lt_le_trans ltr01 hp)).
have hConv : measure_almost_everywhere mu
    (partial_function_limit_locus (fun n => F (delta n)) (partial_function_total (fun _ : X => (0 : S)))).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hLim)=> x hx.
  have hCont : continuous (fun s : S => ((s-b x)*f x : S)).
    apply: (@metric_fixed_lipschitz_continuous R S S _ `|f x| (normr_ge0 _))=> r s.
    rewrite !real_norm_metric_distanceE.
    change (`|(r-b x)*f x-(s-b x)*f x| <= `|f x|*`|r-s|).
    have e : (r-b x)*f x-(s-b x)*f x = (r-s)*f x by ring.
    by rewrite e normrM mulrC.
  exists (fun n => (delta n x : S)), (0 : S); split; first by [].
  split; first by [].
  have eq0 : ((b x-b x)*f x : S) = 0 by rewrite subrr mul0r.
  rewrite -eq0.
  move=> O hO.
  exact (hx _ (hCont (b x : S) O hO)).
have [_ hN] := @lp_power_dominated_zero_limit R X R^o abs GS mu hm p
  (fun n => F (delta n)) (pow g) hp hM hSummable hDp hConv.
have e : (fun n => (N (delta n))%:E) = (fun n => measure_lp_norm mu abs p (F (delta n))).
  apply: funext=> n.
  exact: (@finite_total_scalar_lp_norm_exact R X mu hm p%:E (delta n) (hL n)).
by rewrite e.
Qed.
End ProductLimit.
