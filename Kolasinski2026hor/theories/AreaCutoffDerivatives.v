(** MK2, Lemma 7.6. Use the actual first and second partial
    derivatives of the scaled cutoff as the Sobolev multipliers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormClassOneUP NormDifferentialUP
  NormDifferentialDirectional NormHigherDifferentialUP NormHigherDifferentialFirst
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearNorm MultilinearArguments MultilinearSuccessorArguments
  CurrentMapDifferential DifferenceQuotientBasics RegularityStatement RegularityJetPartials RegularityJetRecursion
  ScalarInnerProduct FiniteCoordinates EuclideanCoordinateMetric EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext NormClassZeroTopology NormOpenPreimage MeasureUP MeasureRestriction
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP TotalScalarLpUP.
From Menne2013 Require Import HessianSlotDifferential.
From MK2 Require Import AreaRegularityCutoff.
From MK2 Require Import AreaScalarDerivativeFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffDerivatives.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).
Local Notation e := (@coordinate_basis R m).
Local Notation hS := (scalar_inner_productP R).
Local Notation P := (regularity_partial hS setT).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation L r := [set x : T | NX x < r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Meas W f := (is_measure_measurable_function (mu W) (total_scalar_function f)).

Local Lemma scalar_smooth_measurable (W : set T) (f : X -> R^o) :
  norm_class GX GS setT f 0%N -> Meas W f.
Proof.
move=> hF; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true (hm W).
move=> A hA.
rewrite /total_scalar_function partial_function_total_preimage.
have hO := @norm_class_zero_open_preimage R X R^o NX NS GX GS setT A f
  (norm_class_continuous hF) hA.
apply: (@measure_restrict_measurable R T Leb W).
apply: (@euclidean_distribution_measure_open R m [set x : X | A (f x)]).
have ee : [set x : XT | setT x /\ A (f x)]=[set x : XT | A (f x)].
  apply/seteqP; split=> x.
  - by move=> [_ h].
  by move=> h; split.
by rewrite -ee.
Qed.

Theorem mk2_7_6_cutoff_derivatives :
  exists A1 A2 : R, 0 < A1 /\ 0 < A2 /\
  forall r : R, 0 < r -> exists (phi : X -> R^o) (Dphi : X -> Hom X R^o)
    (D2 : 'I_m -> X -> Hom X R^o) (K : set XT),
    norm_class_all_orders GX GS setT phi /\ compact K /\ K `<=` [set x : XT | NX x < r/2] /\
    (forall x, ~ K x -> phi x=0) /\ (forall x, 0 <= phi x <= 1) /\
    (forall x, NX x <= 3*r/8 -> phi x = 1) /\
    is_norm_class_one_field NX NS setT phi Dphi /\
    (forall i, norm_class_all_orders GX GS setT (fun x => Dphi x (e i)) /\
      is_norm_class_one_field NX NS setT (fun x => Dphi x (e i)) (D2 i)) /\
    (forall i x, `|Dphi x (e i)| <= A1/r) /\
    (forall i j x, `|D2 i x (e j)| <= A2/(r^+2)) /\
    forall W : set T,
      Meas W phi /\ (forall i, Meas W (fun x => Dphi x (e i))) /\
      forall i j, Meas W (fun x => D2 i x (e j)).
Proof.
have [A [hA hCut]] := @mk2_7_6_scaled_area_regularity_cutoff R m.
exists (A 1%N),(A 2%N); split; first exact (hA 1%N).
split; first exact (hA 2%N).
move=> r hr.
have [phi [J [K [hClass [hK [hSub [hOff [hBounds [hOne hJ]]]]]]]]] := hCut r hr.
pose Dphi x := continuous_multilinear_one_operator (hZ 1%N) (J 1%N x).
have hD x : has_norm_differential NX NS setT phi x (Dphi x).
  exact ((@norm_higher_differential_first R X R^o NX NS GX GS Z ev ZN hZ setT phi x (J 1%N x)).1
    (hJ 1%N x).1).
have hField : is_norm_class_one_field NX NS setT phi Dphi.
  have [F hF] := (@norm_class_firstP R X R^o NX NS GX GS setT phi).1 (hClass 1%N).
  have ee : F=Dphi.
    apply: funext=> x.
    exact (norm_differential_unique GX GS (norm_class_one_differential hF (a := x) Logic.I) (hD x)).
  by rewrite -ee.
have hClass1 i : norm_class_all_orders GX GS setT (fun x => Dphi x (e i)).
  move=> j; exact: (@mk2_7_6_scalar_derivative_evaluation R m setT phi Dphi (e i) j
    (hClass j.+1) (fun x _ => hD x)).
have hExists i : exists F, is_norm_class_one_field NX NS setT (fun x => Dphi x (e i)) F.
  exact ((@norm_class_firstP R X R^o NX NS GX GS setT _).1 (hClass1 i 1%N)).
have [D2 hD2] := choice hExists.
have hBound1 i x : `|Dphi x (e i)| <= (A 1%N)/r.
  have h := multilinear_operator_bound (continuous_multilinear_norm_laws (hZ 1%N) (J 1%N x))
    [ffun _ : 'I_1 => e i].
  rewrite big_ord1 ffunE euclidean_coordinate_unit_norm mulr1 in h.
  have hN : ZN 1%N (J 1%N x) <= (A 1%N)/r by move: (hJ 1%N x).2; rewrite expr1.
  exact (le_trans h hN).
have hBound2 i j x : `|D2 i x (e j)| <= (A 2%N)/(r^+2).
  have [F [hF hSlot]] := @menne_3_6_hessian_slot_differential R X NX GX phi J (fun q z => (hJ q z).1) (e i) x.
  have he := norm_differential_unique GX GS (norm_class_one_differential (hD2 i) (a := x) Logic.I) hF.
  rewrite he hSlot.
  pose slot := multilinear_successor_arguments [ffun _ : 'I_1 => e i] (e j).
  have h := multilinear_operator_bound (continuous_multilinear_norm_laws (hZ 2%N) (J 2%N x)) slot.
  have hProd : (\prod_(l < 2) NX (slot l)) = 1.
    rewrite /slot /multilinear_successor_arguments multilinear_arguments_cast_product.
    by rewrite multilinear_arguments_product !big_ord1 !ffunE !euclidean_coordinate_unit_norm mul1r.
  rewrite hProd mulr1 in h.
  exact (le_trans h (hJ 2%N x).2).
exists phi,Dphi,D2,K; split; first exact hClass.
split; first exact hK.
split; first exact hSub.
split; first exact hOff.
split; first exact hBounds.
split; first exact hOne.
split; first exact hField.
split; first by move=> i; split; [exact: hClass1|exact: hD2].
split; first exact hBound1.
split; first exact hBound2.
move=> W; split; first exact: scalar_smooth_measurable (hClass 0%N).
split; first by move=> i; exact: scalar_smooth_measurable (hClass1 i 0%N).
move=> i j; apply: scalar_smooth_measurable.
exact: (@mk2_7_6_scalar_derivative_evaluation R m setT _ (D2 i) (e j) 0%N
  (hClass1 i 1%N) (fun x hx => norm_class_one_differential (hD2 i) hx)).
Qed.
End CutoffDerivatives.
