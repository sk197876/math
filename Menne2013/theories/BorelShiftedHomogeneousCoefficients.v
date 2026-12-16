(** Menne (2013), Lemma 3.6, p. 725. Use the actual averaged
    Hessian as a Borel coefficient after choosing a Borel
    representative of the original gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric MetricProductBackground RealMetricBackground
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP RegularityOmega MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP.
From Federer Require Import BorelFunctionUP.
From Menne2013 Require Import ActualShiftedGradientEquation ShiftedCoefficientMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BorelShiftedHomogeneousCoefficients.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation RT := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypothesis hD : forall j x, has_norm_higher_differential N ev ZN setT G j x (D j x).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation V := (@elliptic_form_value R H).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation U a r := [set x : T | NX (x-a) < r].
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation I W h := (is_measure_integral (measure_restrict Leb W) (real_total_integrand h) 0%E).
Variables (A0 : A) (Hess : H -> A).
Hypotheses (hA0 : forall v w, V A0 v w=dot v w)
  (hEval : forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z)).

Theorem menne_3_6_borel_shifted_homogeneous_coefficients (L M delta : R) :
  0 <= L -> 0 <= M ->
  (forall z, ZN 2%N (D 2%N z) <= M) ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z, (op (Hess z-A0)%R <= delta%:E)%E) ->
  (forall z y, (op (Hess z-Hess y)%R <= (L*N (z-y))%:E)%E) ->
  forall (a : T) r (F : T -> E), is_borel_function F ->
    (forall phi, is_elliptic_system_test (U a r) phi -> I (U a r) (fun x => DG (F x) (d (U a r) phi x))) ->
  exists C : X -> X -> A,
    (forall z v w, is_borel_function (fun x : T => (V (C z x) v w : RT))) /\
    (forall z x, (op (A0-C z x)%R <= delta%:E)%E) /\
    forall h z, 0 < h -> NX z <= h ->
      forall phi, is_elliptic_system_test (U a (r-h)) phi ->
        I (U a (r-h)) (fun x => V (C z x) (h^-1*:(F (z+x)-F x)) (d (U a (r-h)) phi x)).
Proof.
move=> hL hM hD2 hH2 hClose hLip a r F hBF hStationary.
have [B [hCont [hNear hEq]]] := @menne_3_6_actual_shifted_homogeneous_equation
  R m k G D hD A0 Hess hA0 hEval L M delta hL hM hD2 hH2 hClose hLip.
pose C z x := B (F x,F (z+x)-F x).
exists C; split.
- move=> z; exact: (@menne_3_6_shifted_coefficient_borel R m k B F z hCont hBF).
split.
- move=> z x.
  have h := hNear (F x,F (z+x)-F x); change (is_true ((op (C z x-A0)%R <= delta%:E)%E)) in h.
  apply: (@symmetric_operator_norm_bound R H R^o N hN.1 NS 2 (A0-C z x)%R delta).2.
  move=> t ht.
  have hB := (@symmetric_operator_norm_bound R H R^o N hN.1 NS 2 (C z x-A0)%R delta).1 h t ht.
  have e : (A0-C z x)%R = - (C z x-A0)%R by rewrite opprB.
  by rewrite e -[(- (C z x-A0))%R]scaleN1r sform_scaleE scaleN1r normrN.
move=> h z hh hz.
exact: (hEq a r h z F hh hz hStationary).
Qed.
End BorelShiftedHomogeneousCoefficients.
