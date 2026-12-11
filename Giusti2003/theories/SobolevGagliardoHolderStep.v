(** Giusti (2003), Lemma 3.3, p. 91. For the passage from m factors
    to m+1, the last factor is independent of the last coordinate.
    Apply the product Hölder inequality on that coordinate, then
    Hölder on the remaining variables. The integral of the product
    of the m functions g_i is the term to which the induction
    hypothesis is applied. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import RealNormUP NormMetric RealPower ConjugateExponents LpConjugatePair
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarPairingValue TotalLpPairingBound TotalScalarLpFiniteSeminorm
  CountablyMeasurableUP ProductMeasure ExtendedRealOrderTopology PartialFunctionBasic.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import SobolevHolderProduct SobolevGagliardoProductIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevGagliardoHolderStep.
Variables (R : realType) (X T : choiceType).
Variables (mu : set X -> \bar R) (nu : set T -> \bar R).
Hypotheses (hm : is_measure mu) (hn : is_measure nu).
Local Notation rho := (product_measure hm hn).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M S r f := (@is_measure_measurable_function R S ST r (total_scalar_function f)).
Local Notation I r f a := (is_measure_integral r (real_total_integrand f) a%:E).
Variable n : nat.
Local Notation m := (n.+2).
Local Notation p := (m%:R : R).
Local Notation s := ((m.-1)%:R : R).
Local Notation q := (finite_conjugate_exponent p).
Variables (a : X -> R) (f : 'I_m -> X * T -> R) (b : 'I_m -> X -> R).
Local Notation g i := (fun x => real_power (b i x) s^-1).
Local Notation F := (fun z : X*T => a z.1*\prod_(i < m) f i z).

Theorem giusti_3_3_gagliardo_holder_induction_step (a0 c : R) (c_i : 'I_m -> R) :
  (forall x, 0 <= a x) -> M X mu a -> I mu (fun x => real_power (a x) p) a0 ->
  (forall i z, 0 <= f i z) -> (forall i x, M T nu (fun t => f i (x,t))) ->
  (forall i x, I nu (fun t => real_power (f i (x,t)) p) (b i x)) ->
  (forall i, M X mu (b i)) ->
  I mu (fun x => \prod_(i < m) g i x) c ->
  c <= \prod_(i < m) real_power (c_i i) s^-1 ->
  (forall i, 0 <= c_i i) ->
  is_countably_measure_measurable_function rho (0%E : extended_real_line R) (real_total_integrand F) ->
  exists d, I rho F d /\ 0 <= d <= real_power a0 p^-1*\prod_(i < m) real_power (c_i i) p^-1.
Proof.
move=> ha hMa hIa hf hMf hIf hMb hIg hG hC hMeas.
have hp : 1 < p by rewrite ltr1n.
have hs : 0 < s by rewrite ltr0n.
have hq := finite_conjugate_exponent_strict hp.
have hq0 : 0 < q := lt_trans ltr01 hq.
have e : p-1=s by rewrite -natr1 addrK.
have eQ : q*s=p by rewrite /finite_conjugate_exponent e divfK ?gt_eqF.
have eP : p^-1*q=s^-1.
  have hp0 := lt_trans (@ltr01 R) hp.
  have hpNZ : p != 0 by rewrite gt_eqF.
  by rewrite /finite_conjugate_exponent e mulrA (mulVf hpNZ) mul1r.
have eR : s^-1*q^-1=p^-1 by rewrite -invfM mulrC eQ.
have hb i x : 0 <= b i x.
  by move: (@total_integral_nonnegative R T nu _ _ hn (fun t => real_power_nonnegative (f i (x,t)) p) (hIf i x)); rewrite lee_fin.
pose B x := \prod_(i < m) real_power (b i x) p^-1.
have hB0 x : 0 <= B x by apply: prodr_ge0=> i _; exact: real_power_nonnegative.
have hBM : M X mu B.
  apply: (@giusti_3_2_product_measurable R X mu hm m)=> i.
  exact: (@giusti_3_2_positive_power_measurable R X mu hm (b i) p^-1
    ltac:(by rewrite invr_gt0 ltr0n) (hb i) (hMb i)).
have hBP : I mu (fun x => real_power `|B x| q) c.
  have he : (fun x => real_power `|B x| q) = fun x => \prod_(i < m) g i x.
    apply: funext=> x; rewrite (ger0_norm (hB0 x)) /B giusti_3_2_power_of_product.
    - apply: eq_bigr=> i _.
      by rewrite real_power_positive_iterate ?hb ?invr_gt0 ?ltr0n // eP.
    by move=> i; exact: real_power_nonnegative.
  by rewrite he.
have hc : 0 <= c.
  by move: (@total_integral_nonnegative R X mu _ _ hm (fun x => real_power_nonnegative `|B x| q) hBP); rewrite lee_fin.
have ha0 : 0 <= a0.
  by move: (@total_integral_nonnegative R X mu _ _ hm (fun x => real_power_nonnegative (a x) p) hIa); rewrite lee_fin.
have ea : (fun x => real_power `|a x| p) = fun x => real_power (a x) p.
  by apply: funext=> x; rewrite (ger0_norm (ha x)).
have [hLa hNa] := @gt_scalar_lp_of_power R X mu hm p a a0 (ltW hp) ha0 hMa ltac:(by rewrite ea).
have [hLB hNB] := @gt_scalar_lp_of_power R X mu hm q B c (ltW hq) hc hBM hBP.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [hOuter hOuterB] := @total_lp_pairing_specification_and_bound R X mu hm p%:E q%:E a B hPair hLa hLB.
have hF z : 0 <= F z.
  apply: (mulr_ge0 (ha z.1)).
  by apply: prodr_ge0=> i _; exact: hf.
have hVert : measure_almost_everywhere mu [set x : X | exists z : \bar R,
    is_measure_integral nu (real_total_integrand (fun t => F (x,t))) z /\ (z <= (a x*B x)%:E)%E].
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  have [d [hd /andP[_ hD]]] := @giusti_3_2_holder_product R T nu hn m.-1
    (fun i t => f i (x,t)) (fun i => b i x) (fun i t => hf i (x,t)) (fun i => hMf i x) (fun i => hIf i x).
  exists (a x*d)%:E; split.
  - exact: (@real_total_integral_scale R T nu hn _ _ (a x) hd).
  rewrite lee_fin; exact: (@ler_wpM2l R (a x) (ha x) d (B x) hD).
have [d [hD /andP[hd0 hd]]] := @giusti_3_3_nonnegative_product_integral_bound R X T mu nu hm hn F
  (fun x => a x*B x) _ hF hMeas hVert hOuter.
exists d; split=> //; apply/andP; split=> //.
apply: le_trans hd (le_trans (ler_norm _) _).
rewrite hNa hNB in hOuterB.
apply: le_trans hOuterB _.
apply: (@ler_wpM2l R _ (real_power_nonnegative a0 p^-1)).
have hLast := @real_power_monotone R c _ q^-1 hc hG ltac:(by rewrite invr_gt0).
have eLast : real_power (\prod_(i < m) real_power (c_i i) s^-1) q^-1 =
    \prod_(i < m) real_power (c_i i) p^-1.
  rewrite giusti_3_2_power_of_product; last by move=> i; exact: real_power_nonnegative.
  apply: eq_bigr=> i _.
  by rewrite real_power_positive_iterate ?hC ?invr_gt0 // eR.
by rewrite eLast in hLast.
Qed.
End SobolevGagliardoHolderStep.
