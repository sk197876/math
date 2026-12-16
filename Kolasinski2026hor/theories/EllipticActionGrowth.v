(** MK2, Definition 6.2(a), p. 16. The growth assumption on the
    differential supplies a local integrable bound for the action. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP CurrentMapDifferential SmoothCompactSet Distributions
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  MeasureUP MeasureBasic MeasureRestriction MeasurableFunctionUP MeasureIntegralUP
  MeasureFiniteCharacteristicIntegral MeasureIntegralGraphEquivalence CharacteristicFunctionUP CharacteristicFunctionSealed
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalLoneSummability
  TotalScalarCutoff EssentialKernelRealCutoffMeasurable VectorDaniellPairingMeasurability.
From MK2 Require Import EllipticOperators EllipticActionExistence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EllipticActionGrowth.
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
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Variable D : set T.
Local Notation mu := (measure_restrict Leb (D `&` U)).
Local Notation hm := (measure_restrict_is_measure hLeb (D `&` U)).

Theorem mk2_6_2_L_exists_of_growth (dF : H -> Hom H R^o) (Du : X -> H) (M : R) :
  measure_measurable Leb (D `&` U) -> 0 <= M ->
  (forall z t, `|dF z t| <= M * (1 + NH z) * NH t) ->
  total_scalar_lp mu 1%:E (fun x : T => NH (Du x)) ->
  (forall theta, is_measure_measurable_function mu
    (real_total_integrand (fun x : T => - dF (Du x) (grad theta x)))) ->
  exists S : DD, @mk2_6_2_L_action R m k U hU D dF Du S.
Proof.
move=> hD hM hGrowth hDu hMeas.
pose len (x : T) := NH (Du x).
pose W (x : T) := M * (1 + len x).
have [a ha] := @total_lone_summable_real R T mu hm len hDu.
apply: (@mk2_6_2_L_exists R m k U hU D hD dF Du W) => //.
  by move=> x; rewrite /W mulr_ge0 // addr_ge0 ?ler01 ?inner_norm_nonnegative.
move=> C.
pose K := (smooth_compact_carrier C : set T).
have hKM := @euclidean_smooth_compact_lebesgue_measurable R m U C.
have hk := @measure_restrict_measurable R T Leb (D `&` U) K hKM.
have hMassLt : (mu K < +oo)%E.
  have hSub : ((D `&` U) `&` K) `<=` K by move=> x [_ hx].
  have hLe := @measure_mono R T Leb hLeb ((D `&` U) `&` K) K hSub.
  exact: le_lt_trans hLe (@euclidean_smooth_compact_lebesgue_finite R m U C).
have hMassFin : mu K \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hm K)).
pose chi := @CharacteristicFunction.value R T K.
have hChi := @measure_positive_characteristic_integral R T mu hm K chi 1
  (@CharacteristicFunction.laws R T K) hk ltr01.
change (is_measure_integral mu (real_total_integrand (fun x => 1 * chi x))
  (1%:E * mu K)%E) in hChi.
rewrite mul1e (esym (fineK hMassFin)) in hChi.
have hChiE : (fun x => 1 * chi x) = chi by apply: funext=> x; rewrite mul1r.
rewrite hChiE in hChi.
pose cut := total_scalar_cutoff K len.
have hCutMeas : is_measure_measurable_function mu (real_total_integrand cut).
  have h := @kernel_real_cutoff_measurable R T mu hm K len hk ha.1.
  have he : (fun x => if pselect (K x) then len x else 0) = cut.
    apply: funext=> x; case: pselect=> hx.
    - by rewrite /cut total_scalar_cutoff_on.
    - by rewrite /cut total_scalar_cutoff_off.
  by rewrite -he.
have hDom x : `|cut x| <= len x.
  case: (pselect (K x))=> hx.
  - by rewrite /cut total_scalar_cutoff_on // ger0_norm ?inner_norm_nonnegative.
  - by rewrite /cut total_scalar_cutoff_off // normr0 inner_norm_nonnegative.
have [b [hb _]] := @real_total_dominated_integral R T mu hm cut len a hCutMeas ha hDom.
have hSum := @real_total_integral_add R T mu hm chi cut _ _ hChi hb.
have hScale := @real_total_integral_scale R T mu hm _ _ M hSum.
have hEq : (fun x => M * (chi x + cut x)) = total_scalar_cutoff K W.
  apply: funext=> x.
  case: (pselect (K x))=> hx.
  - by rewrite /chi (characteristic_on_set (@CharacteristicFunction.laws R T K) hx)
      /cut !total_scalar_cutoff_on.
  - by rewrite /chi (characteristic_off_set (@CharacteristicFunction.laws R T K) hx)
      /cut !total_scalar_cutoff_off // addr0 mulr0.
exists (M * (fine (mu K) + b)); by rewrite -hEq.
Qed.
End EllipticActionGrowth.
