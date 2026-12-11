(** Giusti (2003), section 8.5 and Theorem 10.3. Pair a
    measurable weak gradient with a bounded coordinate direction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities
  RealNormUP NormMetric RealMetricBackground BorelFunctionBasic
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic TotalScalarLpUP TotalScalarMeasurability
  PartialFunctionBasic MeasurableTotalBasic DaniellSpaceEmbedding
  RealPower RealPowerNaturalHausdorff MeasureStepIntegralIdentification VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScalarPairingMoment.
Variables (R : realType) (E : choiceType) (m : nat).
Local Notation X := (R_n R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_3_scalar_pairing_measurable (p q : E -> X) :
  (forall j, M (fun x => p x j)) -> (forall j, M (fun x => q x j)) ->
  M (fun x => dot (p x) (q x)).
Proof.
move=> hp hq.
have hP j : M (fun x => p x j*q x j).
  apply: (@total_scalar_continuous_binary_operation R E mu hm _ _
    (fun z => z.1 * z.2) _ (hp j) (hq j)).
  change (continuous (fun z : R^o * R^o => z.1 * z.2)).
  move=> z; exact: cvgM cvg_fst cvg_snd.
have h := @lattice_finite_sum_member R E _ (@total_scalar_measurable_lattice R E mu hm)
  'I_m (enum 'I_m) (fun j x => p x j*q x j) (@measurable_total_constant R E ST mu hm 0)
  (fun j _ => hP j).
have eqF : (fun x => \sum_(j <- enum 'I_m) p x j*q x j) =
    (fun x => dot (p x) (q x)).
  by apply: funext=> x; rewrite /euclidean_inner_product big_enum.
by rewrite eqF in h.
Qed.

Lemma giusti_10_3_square_of_measurable (f : E -> R) :
  M f -> is_measure_measurable_function mu (real_total_integrand (fun x => (f x)^+2)).
Proof.
move=> hf.
have hC : continuous (fun z : R^o => z^+2).
  have e : (fun z : R^o => z^+2) = fun z : R^o => z*z by apply: funext=> z; rewrite expr2.
  rewrite e=> z; exact: cvgM cvg_id cvg_id.
have hmS := @total_scalar_continuous_operation R E mu hm f (fun z => z^+2) hC hf.
rewrite /real_total_integrand.
apply: (@measurable_partial_real_embedding R E mu hm).
exact: (@total_scalar_real_measurable R E mu hm _ hmS).
Qed.

Theorem giusti_10_3_scalar_pairing_ltwo (p q : E -> X) b a :
  (forall j, M (fun x => p x j)) -> (forall j, M (fun x => q x j)) ->
  (forall x, NX (q x) <= b) -> 0 <= b ->
  I (fun x => (NX (p x))^+2) a ->
  LP (fun x => dot (p x) (q x)) /\
  exists d, I (fun x => (dot (p x) (q x))^+2) d /\ 0 <= d <= b^+2*a.
Proof.
move=> hp hq hB hb ha.
pose f x := dot (p x) (q x).
have hM : M f := giusti_10_3_scalar_pairing_measurable hp hq.
have hS := giusti_10_3_square_of_measurable hM.
have hMaj := @real_total_integral_scale R E mu hm _ a (b^+2) ha.
have hDom x : `|(f x)^+2| <= b^+2*(NX (p x))^+2.
  have h := le_trans (@inner_cauchy R X dot (@euclidean_inner_productP R m) (p x) (q x))
    (@ler_wpM2l R (NX (p x)) (inner_norm_nonnegative _ _) _ _ (hB x)).
  have hp0 := inner_norm_nonnegative (@euclidean_inner_productP R m) (p x).
  have h0 := mulr_ge0 hp0 hb.
  rewrite -(ler_sqr (normr_ge0 _) h0) -normrX in h.
  rewrite [(b^+2)*_]mulrC -exprMn.
  exact: h.
have [d [hd hD]] := @real_total_dominated_integral R E mu hm _ _ _ hS hMaj hDom.
have hd0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (f x)) hd.
rewrite lee_fin in hd0.
have ePow : (fun x => real_power (Num.norm (f x)) 2) = fun x => (f x)^+2.
  by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
have hPow : I (fun x => real_power (Num.norm (f x)) 2) d by rewrite ePow.
have [hLp _] := @gt_scalar_lp_of_power R E mu hm 2 f d ltac:(by rewrite ler1n) hd0 hM hPow.
split=> //; exists d; split=> //.
by rewrite hd0 (le_trans (ler_norm _) hD).
Qed.
End BoundaryScalarPairingMoment.
