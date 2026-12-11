(** Federer (1969), 4.1.29, p. 387, separability assertion:
    finite scalar-coordinate control on a finite-measure carrier
    bounds the original compact L1 field distance. The norm integral
    is the actual Omega size from 4.1.18, p. 375. The proof uses
    the original finite basis expansion and a characteristic-function
    majorant; neither an alternative coefficient norm nor a positive
    measure or nonzero-dimension hypothesis is introduced. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric LinearBasis
  FiniteDualDimension Annihilator CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableFieldIntegral
  CompactSummableFieldFinitePrefix CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureUP MeasureBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureCharacteristicIntegral
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteCoordinateIntegralControl.
Variable R : realType.
Variable X : topologicalType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation W := (@CompactSummableField.space R X V N hN mu hm).
Local Notation value := (@compact_summable_field_value R X V N hN mu hm).
Local Notation size := (@compact_summable_field_size R X V N hN mu hm).
Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : is_basis e.
Variable K : set X.
Hypothesis hK : measure_measurable mu K.
Hypothesis hFinite : mu K \is a fin_num.

(** Source for [compact_summable_finite_coordinate_control]:
    uniform finite-coordinate error on an original common carrier
    bounds its actual L1 size, supporting 4.1.29, p. 387.
    A later compact-carrier application derives hK and hFinite
    from the original Radon measure. The statement includes a
    null carrier, an empty basis and delta= 0. *)
Theorem compact_summable_finite_coordinate_control (f g : W)
    (hFOff : forall x, ~K x -> value f x= 0)
    (hGOff : forall x, ~K x -> value g x= 0)
    delta (hDelta : 0<=delta)
    (hCoordinates : forall x, K x -> forall i,
      `|dual_basis he i (value f x-value g x)|<=delta) :
  size (f-g)<=(\sum_i N (e i))*fine (mu K)*delta.
Proof.
pose S := \sum_i N (e i).
have hPoint x (hx : K x) : N (value f x-value g x)<=delta*S.
  pose w := value f x-value g x.
  have hExpansion := @basis_vector_expansion R V d e he w.
  have hTriangle := @real_seminorm_sum R V N hN.1
    [the finType of 'I_d] (fun i => dual_basis he i w*:e i).
  rewrite -hExpansion in hTriangle.
  apply: (le_trans hTriangle).
  rewrite /S mulr_sumr; apply: ler_sum=> i _.
  rewrite (real_seminorm_scale hN.1).
  exact: (@ler_wpM2r R (N (e i)) (real_seminorm_nonnegative hN.1 (e i))
    _ _ (@hCoordinates x hx i)).
pose chi := @CharacteristicFunction.value R X K.
have hChi := @CharacteristicFunction.laws R X K.
have hCharacteristic := @measure_characteristic_integral R X mu hm K chi hChi hK.
rewrite -(fineK hFinite) in hCharacteristic.
have hMajor := @real_total_integral_scale R X mu hm chi (fine (mu K))
  (delta*S) hCharacteristic.
have hIntegral := @compact_summable_field_size_integral R X V N hN mu hm (f-g).
rewrite compact_summable_field_value_subtract in hIntegral.
have hOrder : ((size (f-g))%:E<=((delta*S)*fine (mu K))%:E)%E.
  apply: (@measure_integral_monotone R X mu hm _ _ _ _ hIntegral hMajor).
  apply: (@real_total_pointwise_order_almost R X mu hm _ _)=> x.
  case: (pselect (K x))=> hx.
  - rewrite /chi (characteristic_on_set hChi hx) mulr1.
    exact: (@hPoint x hx).
  - by rewrite /chi (characteristic_off_set hChi hx)
      (@hFOff x hx) (@hGOff x hx) subrr (real_seminorm_zero hN.1) mulr0.
rewrite lee_fin in hOrder.
have hCost : (delta*S)*fine (mu K)=S*fine (mu K)*delta.
  by rewrite (mulrC delta S) mulrAC.
rewrite hCost in hOrder; exact: hOrder.
Qed.
End FiniteCoordinateIntegralControl.
