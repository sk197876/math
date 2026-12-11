(** Gilbarg and Trudinger (2001), section 7.5, (7.22), pp. 153–154.
    Assemble first-order Sobolev families of the field and the
    compact approximating tests with the same coordinate selection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  Distributions SymmetricMultiIndices SymmetricMonomialTuples Hom FiniteCoordinates
  DistributionIteratedDerivative MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarPairing MeasureHolderScalar MeasureLpNormUP MeasureIntegralGraphEquivalence ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevSpaces SobolevLocalIntegrability
  SobolevCompactTestLp SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevCoordinateMultiindices SobolevCoordinateFamilies.
From GT2001 Require Import
  SobolevFamilyComplete.
From Federer Require Import ExtendedRealOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevFirstOrderCoordinateTrace.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation ex := (@coordinate_basis R n).
Local Notation DT := (@distribution_test_space R X R^o NX _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX _ GX GS U hU).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation Weak a f v := (has_weak_derivative hU a f v).
Local Notation oi := (@gt_one_coordinate_multiindex n).

Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).

Definition gt_7_22_index_coordinate (a : symmetric_indices n 1) : 'I_n :=
  proj1_sig (@cid ('I_n) _ (gt_7_22_single_coordinate_index a)).

Lemma gt_7_22_index_coordinateE (a : symmetric_indices n 1) :
  a = oi (gt_7_22_index_coordinate a).
Proof. exact: (proj2_sig (@cid ('I_n) _ (gt_7_22_single_coordinate_index a))). Qed.

Definition gt_7_22_first_order_coordinate_family (u : X -> R) (v : 'I_n -> X -> R) :
    @sobolev_derivatives R n 1 :=
  fun i a => match val i as j return symmetric_indices n j -> X -> R with
             | 1%N => fun a0 => v (gt_7_22_index_coordinate a0)
             | _ => fun _ => u
             end a.
Local Notation D := gt_7_22_first_order_coordinate_family.

Lemma gt_7_22_first_order_coordinate_familyW (p mass : R) (u : X -> R) (v : 'I_n -> X -> R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> L p u ->
  (forall j, Weak (oi j) u (v j) /\ L p (v j)) ->
  is_sobolev_derivative_family hU p u (D u v).
Proof.
move=> hp hMass hFin hu hv; split=> //.
move=> [[|[|i]] hi] a //=.
- split=> //.
  exact: (@gt_7_22_order_zero_of_lp R n U hU hUM p mass u a hp hMass hFin hu).
have e0 := gt_7_22_index_coordinateE a.
rewrite {1}e0.
exact: (hv (gt_7_22_index_coordinate a)).
Qed.

Theorem gt_7_22_zero_trace_from_coordinate_approximations
    (p mass : R) (u : X -> R) (v : 'I_n -> X -> R)
    (phi : nat -> DT) (w : nat -> 'I_n -> X -> R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> L p u ->
  (forall j, Weak (oi j) u (v j) /\ L p (v j)) ->
  (forall i j, Weak (oi j) (tv (phi i)) (w i j) /\ L p (w i j)) ->
  Lim (fun i => N p (fun x => tv (phi i) x-u x)) ->
  (forall j, Lim (fun i => N p (fun x => w i j x-v j x))) ->
  @in_zero_trace_sobolev_space R n U hU 1%N p u.
Proof.
move=> hp hMass hFin hu hv hw hVal hGrad.
have hF i : is_sobolev_derivative_family hU p (tv (phi i)) (D (tv (phi i)) (w i)).
  apply: (@gt_7_22_first_order_coordinate_familyW p mass _ _ hp hMass hFin _ (hw i)).
  exact: (@gt_7_24_smooth_test_lp R n U hU (phi i) p (ltW hp)).
have hE := @gt_7_22_first_order_coordinate_familyW p mass u v hp hMass hFin hu hv.
have hAll (d : 'I_2) (a : symmetric_indices n d) :
    Lim (fun i => N p (fun x => (@gt_7_22_first_order_coordinate_family (tv (phi i)) (w i) d a) x-
      (@gt_7_22_first_order_coordinate_family u v d a) x)).
  move: a.
  by case: d=> [[|[|d]] hd] a //=; first [exact: hVal | exact: hGrad].
exact (@gt_7_5_zero_trace_of_component_approximation R n U hU p hp 1%N phi
  (fun i => D (tv (phi i)) (w i)) u (D u v) hF hE hAll).
Qed.
End SobolevFirstOrderCoordinateTrace.
