(** MK2, Corollary 3.17. The Lipschitz representatives
    of the scalar momentum components assemble to the
    actual vector momentum with the same weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm EuclideanCoordinateMetric EuclideanCoordinateTopology HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric RealMetricBackground SegmentAverage
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP
  RealCurveDerivativeUP NormedCurveDerivativeUP.
From MK2 Require Import ReachMomentumRepresentative ReachVectorVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachMomentumVector.
Variables (R : realType) (m : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation hN := (inner_norm_real_norm hV).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hm I).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation Meas f := (@is_measure_measurable_function R U [the topologicalType of S]
  mu (total_scalar_function f)).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).

Theorem mk2_vector_momentum_lipschitz_representative (P H : U -> V) (M : R) :
  0<=M ->
  (forall i, Meas (fun t=>P t i)) -> (forall i, Meas (fun t=>H t i)) ->
  (forall i, AE [set t | `|P t i|<=M]) -> (forall i, AE [set t | `|H t i|<=M]) ->
  (forall i (phi dPhi : U->R) (C : R), 0<=C ->
    (forall s t, `|phi s-phi t|<=C*`|s-t|) ->
    phi 0=0 -> phi 1=0 -> (forall t, phi (segment_clamp t)=phi t) -> Meas dPhi ->
    AE [set t | has_real_curve_derivative phi t (dPhi t)] ->
    Integral (fun t=>P t i*dPhi t+H t i*phi t) 0) ->
  exists (F : U -> V) (L : R), 0<=L /\
    (forall s t, N (F s-F t)<=L*`|s-t|) /\
    (forall t, F (segment_clamp t)=F t) /\
    AE [set t | P t=F t] /\
    AE [set t | has_normed_curve_derivative N F t (H t)].
Proof.
move=> hM hP hH hPBound hHBound hWeak.
have hExists i := @mk2_momentum_has_lipschitz_representative R (fun t=>P t i) (fun t=>H t i)
  M hM (hP i) (hH i) (hPBound i) (hHBound i) (hWeak i).
have [F hF] := choice hExists.
pose G (t : U) : V := [ffun i => F i t].
pose L := \sum_(i : 'I_m) M.
have hL : 0<=L by apply: sumr_ge0=> i _; exact hM.
exists G,L; split=> //.
split.
- move=> s t.
  rewrite -(euclidean_coordinate_expansion (G s-G t)).
  apply: le_trans (real_seminorm_sum hN.1 _) _.
  rewrite /L mulr_suml.
  apply: ler_sum=> i _.
  rewrite (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1 /G !ffunE.
  exact: (hF i).1.
- split.
  + move=> t; apply/ffunP=> i.
    by rewrite /G !ffunE (hF i).2.1.
  have hCount : countable (setT : set 'I_m) :=
    finite_set_countable (@finite_finset [the finType of 'I_m] setT).
  have hPAll := @measure_almost_everywhere_countable R U 'I_m nu hn setT
    (fun i=>[set t | P t i=F i t]) hCount (fun i _=>(hF i).2.2.1).
  have hDAll := @measure_almost_everywhere_countable R U 'I_m nu hn setT
    (fun i=>[set t | has_real_curve_derivative (F i) t (H t i)]) hCount (fun i _=>(hF i).2.2.2).
  split.
  + apply: (measure_almost_everywhere_mono hn _ hPAll)=> t ht.
    change (P t=G t); apply/ffunP=> i.
    by rewrite /G ffunE; exact: ht i Logic.I.
  + apply: (measure_almost_everywhere_mono hn _ hDAll)=> t ht.
    apply: mk2_coordinate_derivatives_to_vector=> i.
    have hEq : (fun x=>G x i)=F i by apply: funext=> x; rewrite /G ffunE.
    by rewrite hEq; exact: ht i Logic.I.
Qed.
End ReachMomentumVector.
