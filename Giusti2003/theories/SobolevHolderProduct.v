(** Giusti (2003), Lemma 3.2, p. 90, equation (3.12).
    Hölder on the first factor and the product of the other
    factors, followed by induction on the number of factors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower RealPowerContinuity ConjugateExponents LpConjugatePair
  MeasureUP MeasureIntegralUP MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP TotalScalarLpUP
  TotalScalarMeasurability TotalScalarLpFiniteSeminorm TotalScalarPairingValue TotalLpPairingBound RadialHolderExtensionPolar.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevHolderProduct.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R X ST mu (total_scalar_function f)).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation Norm p f := (finite_total_scalar_lp_norm mu p%:E f).

Lemma giusti_3_2_positive_power_measurable (f : X -> R) p :
  0 < p -> (forall x, 0 <= f x) -> M f -> M (fun x => real_power (f x) p).
Proof.
move=> hp hF hM.
pose clip (x : RT) : RT := Order.max x 0.
have hC : continuous clip by move=> x; apply: continuous_max; [exact: cvg_id|exact: cvg_cst].
have hC0 x : 0 <= clip x by rewrite /clip le_max lexx orbT.
have hCp := @real_power_continuous_comp R RT clip p hC hC0 hp.
have e : (fun x => real_power (clip (f x)) p) = fun x => real_power (f x) p.
  by apply: funext=> x; rewrite /clip max_l.
rewrite -e.
exact (@total_scalar_continuous_operation R X mu hm f (fun y : RT => (real_power (clip y) p : RT)) hCp hM).
Qed.

Lemma giusti_3_2_product_measurable n (f : 'I_n -> X -> R) :
  (forall i, M (f i)) -> M (fun x => \prod_(i < n) f i x).
Proof.
elim: n f=> [|n IH] f hf.
- have e : (fun x => \prod_(i < 0) f i x) = fun _ : X => (1:R) by apply: funext=> x; rewrite big_ord0.
  rewrite e; exact (@measurable_total_constant R X ST mu hm 1).
have e : (fun x => \prod_(i < n.+1) f i x) = fun x => f ord0 x*\prod_(i < n) f (lift ord0 i) x.
  by apply: funext=> x; rewrite big_ord_recl.
rewrite e.
apply: (@total_scalar_continuous_binary_operation R X mu hm _ _ (fun z => z.1*z.2)).
- change (continuous (fun z : R^o * R^o => z.1*z.2)); exact: mul_continuous.
- exact: hf.
exact: (IH (fun i => f (lift ord0 i)) (fun i => hf (lift ord0 i))).
Qed.

Lemma giusti_3_2_power_of_product n (a : 'I_n -> R) p : (forall i, 0 <= a i) ->
  real_power (\prod_(i < n) a i) p = \prod_(i < n) real_power (a i) p.
Proof.
elim: n a=> [|n IH] a hA; first by rewrite !big_ord0 real_power_one_base.
pose b i := a (lift ord0 i).
have hb i : 0 <= b i := hA (lift ord0 i).
have hProd : 0 <= \prod_(i < n) b i by apply: prodr_ge0=> i _; exact: hb.
have eTail := IH b hb.
rewrite !big_ord_recl.
change (real_power (a ord0*(\prod_(i < n) b i)) p = real_power (a ord0) p*(\prod_(i < n) real_power (b i) p)).
by rewrite (@real_power_product R _ _ p (hA ord0) hProd) eTail.
Qed.

Theorem giusti_3_2_holder_product n (f : 'I_n.+1 -> X -> R) (a : 'I_n.+1 -> R) :
  (forall i x, 0 <= f i x) -> (forall i, M (f i)) ->
  (forall i, I (fun x => real_power (f i x) (n.+1)%:R) (a i)) ->
  exists b, I (fun x => \prod_(i < n.+1) f i x) b /\ 0 <= b <= \prod_(i < n.+1) real_power (a i) ((n.+1)%:R)^-1.
Proof.
elim: n f a=> [|n IH] f a hF hM hI.
- have hf : I (f ord0) (a ord0).
    have e : (fun x => real_power (f ord0 x) 1) = f ord0.
      by apply: funext=> x; rewrite real_power_one_exponent.
    by move: (hI ord0); rewrite ?natr1 e.
  have he : (fun x => \prod_(i < 1) f i x) = f ord0 by apply: funext=> x; rewrite big_ord1.
  have ha : 0 <= a ord0.
    by move: (@total_integral_nonnegative R X mu _ _ hm (hF ord0) hf); rewrite lee_fin.
  exists (a ord0); split; first by rewrite he.
  by rewrite big_ord1 ?natr1 invr1 real_power_one_exponent ?lexx ?andbT.
pose p : R := (n.+2)%:R.
pose s : R := (n.+1)%:R.
pose q := finite_conjugate_exponent p.
have hp : 1 < p by rewrite /p ltr1n.
have hs : 0 < s by rewrite /s ltr0n.
have hq := finite_conjugate_exponent_strict hp.
have hq0 : 0 < q := lt_trans ltr01 hq.
have eQ : q*s = p.
  have e : p-1=s by rewrite /p /s -natr1 addrK.
  by rewrite /q /finite_conjugate_exponent e divfK ?gt_eqF.
have eR : s^-1*q^-1 = p^-1 by rewrite -invfM mulrC eQ.
have hA i : 0 <= a i.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => real_power_nonnegative (f i x) p) (hI i).
  by move: h; rewrite lee_fin.
pose g (i : 'I_n.+1) x := real_power (f (lift ord0 i) x) q.
have hg i x : 0 <= g i x := real_power_nonnegative _ _.
have hG i : M (g i) := @giusti_3_2_positive_power_measurable (f (lift ord0 i)) q hq0 (hF _) (hM _).
have hGint i : I (fun x => real_power (g i x) s) (a (lift ord0 i)).
  have e : (fun x => real_power (g i x) s) = fun x => real_power (f (lift ord0 i) x) p.
    by apply: funext=> x; rewrite /g real_power_positive_iterate ?hF // eQ.
  by rewrite e; exact: hI.
have [z [hz /andP[hz0 hzB]]] := IH g (fun i => a (lift ord0 i)) hg hG hGint.
pose F x := \prod_(i < n.+1) f (lift ord0 i) x.
have hF0 x : 0 <= F x by apply: prodr_ge0=> i _; exact: hF.
have hFM : M F := giusti_3_2_product_measurable (fun i => hM (lift ord0 i)).
have eTail : (fun x => real_power `|F x| q) = fun x => \prod_(i < n.+1) g i x.
  by apply: funext=> x; rewrite (ger0_norm (hF0 x)) /F giusti_3_2_power_of_product.
have [hFL hFN] := @gt_scalar_lp_of_power R X mu hm q F z (ltW hq) hz0 hFM ltac:(by rewrite eTail).
have eFirst : (fun x => real_power `|f ord0 x| p) = fun x => real_power (f ord0 x) p.
  by apply: funext=> x; rewrite (ger0_norm (hF _ _)).
have [hL0 hN0] := @gt_scalar_lp_of_power R X mu hm p (f ord0) (a ord0) (ltW hp) (hA _)
  (hM _) ltac:(by rewrite eFirst; exact: hI).
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [hPairI hBound] := @total_lp_pairing_specification_and_bound R X mu hm p%:E q%:E (f ord0) F hPair hL0 hFL.
pose b := total_scalar_pairing mu (f ord0) F.
have eAll : (fun x => \prod_(i < n.+2) f i x) = fun x => f ord0 x*F x.
  by apply: funext=> x; rewrite big_ord_recl.
have hB0 : 0 <= b.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => mulr_ge0 (hF ord0 x) (hF0 x)) hPairI.
  by move: h; rewrite lee_fin.
exists b; split; first by rewrite eAll.
apply/andP; split=> //.
rewrite big_ord_recl -/p.
apply: le_trans (ler_norm b) _.
rewrite hN0 hFN in hBound.
apply: le_trans hBound _.
apply: (@ler_wpM2l R _ (real_power_nonnegative (a ord0) p^-1)).
have hpB := @real_power_monotone R z _ q^-1 hz0 hzB ltac:(by rewrite invr_gt0).
have eProd : real_power (\prod_(i < n.+1) real_power (a (lift ord0 i)) s^-1) q^-1 =
    \prod_(i < n.+1) real_power (a (lift ord0 i)) p^-1.
  rewrite giusti_3_2_power_of_product; last by move=> i; exact: real_power_nonnegative.
  apply: eq_bigr=> i _.
  by rewrite real_power_positive_iterate ?hA ?invr_gt0 // eR.
by rewrite eProd in hpB.
Qed.
End SobolevHolderProduct.
