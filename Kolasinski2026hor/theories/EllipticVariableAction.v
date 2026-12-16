(** MK2, Definition 6.2(b), p. 16. Measurable coefficients with
    locally bounded entries give the signed action on D intersect U. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  EuclideanHomInnerCharts InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  FiniteCoordinates EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  NormDifferentialUP CurrentMapDifferential Distributions SmoothCompactSet
   SymmetricForms EllipticSystemForms EllipticCoordinateEnergy GradientKernelConvolution
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableTotalBasic MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalLoneSummability TotalScalarMeasurability
  PartialFunctionUP PartialFunctionBasic ScalarCountableEmbedding RealMetricBackground
  BorelFunctionBasic EssentialKernelRealCutoffMeasurable TotalScalarCutoff VectorDaniellPairingMeasurability.
From MK2 Require Import EllipticOperators EllipticActionExistence.
From MK2 Require Import EllipticActionMeasurability.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariableAction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation S := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation IT := [the finType of I].
Local Notation e := (fun i : I => euclidean_rank_one_hom (@coordinate_basis R m i.1) (@coordinate_basis R k i.2)).
Local Notation entry L i := (L (@coordinate_basis R m i.1) i.2).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Variable D : set T.
Local Notation mu := (measure_restrict Leb (D `&` U)).
Local Notation hm := (measure_restrict_is_measure hLeb (D `&` U)).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Meas f := (is_measure_measurable_function mu (partial_function_total (f : T -> W))).
Variables (A : X -> S_m H R^o 2) (Du : X -> H).
Local Notation a x i j := (elliptic_form_value (A x) (e i) (e j)).
Local Notation amp x := (\sum_(i : I) \sum_(j : I) `|a x i j|).
Local Notation len := (fun x : T => NH (Du x)).

Theorem mk2_6_2_T_exists_of_locally_bounded_coefficients :
  measure_measurable Leb (D `&` U) -> Meas Du -> total_scalar_lp mu 1%:E len ->
  (forall i j, M (fun x : T => a x i j)) ->
  (forall C : smooth_compact_set GX U, exists B : R,
    forall x i j, smooth_compact_carrier C x -> `|a x i j| <= B) ->
  exists S0 : DD, @mk2_6_2_T_action R m k U hU D A Du S0.
Proof.
move=> hD hDu hLen hA hLocal.
pose B0 x := amp x*len x.
have hAmp x : 0 <= amp x.
  apply: sumr_ge0=> i _; by apply: sumr_ge0=> j _; exact: normr_ge0.
have hAbs (f : T -> R) : M f -> M (fun x => `|f x|).
  move=> hf.
  have hC : continuous (fun z : S => (`|z| : S)).
    change (continuous (fun z : R^o => `|z|)).
    move=> z; exact: cvg_norm (cvg_id (F:=nbhs z)).
  apply: (@real_total_scalar_measurable R T mu hm).
  exact: (@measurable_total_borel_postcomposition R T S S mu hm f _
    (@total_scalar_real_measurable R T mu hm f hf) (continuous_borel_function hC)).
have hB0 : M B0.
  apply: (@mk2_6_2_scalar_product_measurable R m U D _ _ _ hLen.2.1).
  apply: (@mk2_6_2_finite_sum_measurable R m U D IT _)=> i.
  apply: (@mk2_6_2_finite_sum_measurable R m U D IT _)=> j.
  exact: hAbs (hA i j).
apply: (@mk2_6_2_T_exists R m k U hU D hD A Du B0).
- by move=> x; exact: mulr_ge0 (hAmp x) (inner_norm_nonnegative hH _).
- move=> x t.
  rewrite elliptic_coordinate_energy.
  apply: le_trans (ler_norm_sum _ _ _) _.
  have hPair i j : `|entry t i * entry (Du x) j * a x i j| <=
      (NH t*len x)*`|a x i j|.
    rewrite !normrM.
    apply: (@ler_wpM2r R `|a x i j| (normr_ge0 _)).
    have hT := @hom_entry_le_norm R m k t i.1 i.2.
    have hDD := @hom_entry_le_norm R m k (Du x) j.1 j.2.
    apply: le_trans (@ler_wpM2r R _ (normr_ge0 _) _ _ hT) _.
    exact: (@ler_wpM2l R _ (inner_norm_nonnegative hH t) _ _ hDD).
  have hSum i : `|\sum_(j : I) entry t i*entry (Du x) j*a x i j| <=
      \sum_(j : I) (NH t*len x)*`|a x i j|.
    apply: le_trans (ler_norm_sum _ _ _) _.
    by apply: ler_sum=> j _; exact: hPair.
  have hAll : (\sum_(i : I) `|\sum_(j : I) entry t i*entry (Du x) j*a x i j|) <=
      \sum_(i : I) \sum_(j : I) (NH t*len x)*`|a x i j|.
    by apply: ler_sum=> i _; exact: hSum.
  apply: le_trans hAll _.
  have eS : (\sum_(i : I) \sum_(j : I) (NH t*len x)*`|a x i j|) = (NH t*len x)*amp x.
    rewrite big_distrr; apply: eq_bigr=> i _.
    by rewrite big_distrr.
  have he : (NH t*len x)*amp x = (amp x*len x)*NH t by ring.
  by rewrite eS he.
- move=> theta.
  apply: (@mk2_6_2_negated_integrand_measurable R m U D).
  have eqF : (fun x : T => elliptic_form_value (A x) (grad theta x) (Du x)) =
      (fun x : T => \sum_(i : I) \sum_(j : I) entry (grad theta x) i*entry (Du x) j*a x i j).
    by apply: funext=> x; rewrite elliptic_coordinate_energy.
  rewrite eqF.
  have hTheta := @mk2_6_2_test_gradient_measurable_restriction R m k U hU D theta.
  apply: (@mk2_6_2_finite_sum_measurable R m U D IT _)=> i.
  apply: (@mk2_6_2_finite_sum_measurable R m U D IT _)=> j.
  apply: (@mk2_6_2_scalar_product_measurable R m U D _ _ _ (hA i j)).
  exact: (@mk2_6_2_scalar_product_measurable R m U D _ _
    (@mk2_6_2_hom_entry_measurable R m k U D (grad theta) i hTheta)
    (@mk2_6_2_hom_entry_measurable R m k U D Du j hDu)).
move=> C.
have [B hB] := hLocal C.
pose K := (smooth_compact_carrier C : set T).
pose N := Num.max 0 (\sum_(i : I) \sum_(j : I) B).
pose cut := total_scalar_cutoff K B0.
have hKM := @euclidean_smooth_compact_lebesgue_measurable R m U C.
have hMeasK := @measure_restrict_measurable R T Leb (D `&` U) K hKM.
have hMcut : is_measure_measurable_function mu (real_total_integrand cut).
  have h := @kernel_real_cutoff_measurable R T mu hm K B0 hMeasK
    (@scalar_real_integrand_measurable R T mu hm B0 hB0).
  have eqCut : (fun x => if pselect (K x) then B0 x else 0)=cut.
    apply: funext=> x; case: pselect=> hx.
    - by rewrite /cut total_scalar_cutoff_on.
    by rewrite /cut total_scalar_cutoff_off.
  by rewrite -eqCut.
have hBMax : (\sum_(i : I) \sum_(j : I) B) <= N by rewrite /N le_max lexx orbT.
have hWN x : K x -> amp x <= N.
  move=> hx; apply: le_trans _ hBMax.
  apply: ler_sum=> i _; apply: ler_sum=> j _.
  exact: hB x i j hx.
have hN0 : 0 <= N by rewrite /N le_max lexx.
have hDom x : `|cut x| <= N*len x.
  case: (pselect (K x))=> hx.
  - rewrite /cut total_scalar_cutoff_on // /B0 (ger0_norm (mulr_ge0 (hAmp x) (inner_norm_nonnegative hH _))).
    exact: (ler_wpM2r (inner_norm_nonnegative hH _) (hWN x hx)).
  by rewrite /cut total_scalar_cutoff_off // normr0 mulr_ge0 ?inner_norm_nonnegative.
have [q hQ] := @total_lone_summable_real R T mu hm len hLen.
have hScaled := @real_total_integral_scale R T mu hm len q N hQ.
have [c0 [hc0 _]] := @real_total_dominated_integral R T mu hm cut _ _ hMcut hScaled hDom.
by exists c0.
Qed.
End VariableAction.
