(** Federer (1969), 4.1.29, p. 387, separability assertion:
    on each original compact carrier, the actual compact L1 fields
    whose values are continuous have one countable L1-dense family.
    Scalar coordinates use the existing sealed compact-function space;
    representatives are selected inside the original field class.
    The original L1 distance is bounded through its literal norm
    integral, without identifying pointwise-different null fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric LinearBasis
  FiniteDualDimension Annihilator NormDifferentialUP NormFiniteLinearBound
  CompactSummableFieldSealed CompactSummableFieldLaws
  CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  CompactMetricSubset CompactMetricSeparability MetricSubsetBackground
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity
  CompactContinuousCoordinateRestriction CompactCoordinateCountableApproximation
  CompactSummableFiniteCoordinateControl.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCarrierApproximation.
Variable R : realType.
Variable X : metricType R.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : is_basis e.
Local Notation W := (@CompactSummableField.space R X V N hN mu hm).
Local Notation value := (@compact_summable_field_value R X V N hN mu hm).
Local Notation size := (@compact_summable_field_size R X V N hN mu hm).
Variable K : set X.
Hypothesis hK : @compact X K.
Local Notation KY := [the metricType R of metric_subset K].
Local Notation CF := (compact_function_space R KY).
Local Notation ev := (@compact_function_evaluate R KY).
Local Notation hCF := (@compact_function_space_specification R KY).

(** Source for [compact_summable_compact_coordinate_approximation]:
    countable approximation of the original continuous Omega fields
    on each compact carrier, supporting 4.1.29, p. 387.
    Compactness derives both finite Radon measure and the countable
    scalar coordinate descriptions. The family contains actual
    continuous fields vanishing off the same K. Empty K and a
    zero-dimensional coefficient space require no selected point. *)
Theorem compact_summable_compact_coordinate_approximation :
  let Q : set W := [set f |
    continuous (value f : X -> real_norm_metric_space hN) /\
    forall x, ~K x -> value f x= 0] in
  exists A : set W, countable A /\ A `<=` Q /\
    forall f, Q f -> forall epsilon : R, 0<epsilon ->
      exists g, A g /\ size (f-g)<epsilon.
Proof.
move=> Q.
have hWhole : @compact KY setT := @compact_metric_subset_whole R X K hK.
have [B hB] := @compact_metric_countable_open_base R KY hWhole.
have hLinear (i : 'I_d) : norm_bounded_linear N
    (fun t : R^o => `|t|) (dual_basis he i).
  exact: (@norm_finite_linear_bounded R V R^o N (fun t : R^o => `|t|)
    hN (@scalar_absolute_value_norm R) d e he (dual_basis he i)).
have hRepresentative (f : W) (i : 'I_d) : exists u : CF,
    Q f -> forall z : KY, ev u z=dual_basis he i (value f (val z)).
  case: (pselect (Q f))=> [hf|hNot].
  - have [u hValue] := @compact_continuous_coordinate_restriction R X V N hN
      K hK (dual_basis he i) (@hLinear i) (value f) hf.1.
    by exists u.
  - exists 0=> hf; exact: False_ind _ (hNot hf).
pose coordinate (f : W) (i : 'I_d) :=
  projT1 (cid (@hRepresentative f i)).
have hValues (f : W) (i : 'I_d) (hf : Q f) (z : KY) :
    ev (coordinate f i) z=dual_basis he i (value f (val z)).
  exact: (projT2 (cid (@hRepresentative f i)) hf z).
have hMeasurable : measure_measurable mu K := @radon_compact_measurable R X
  mu hm hr K hK.
have hFinite : mu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm K)).
  exact: (@radon_compact_finite R X mu hr K hK).
pose S := \sum_i N (e i).
have hS : 0<=S.
  apply: sumr_ge0=> i _; exact: (real_seminorm_nonnegative hN.1 (e i)).
have hMeasure : 0<=fine (mu K).
  have h := @measure_nonnegative R X mu hm K.
  by rewrite -(fineK hFinite) lee_fin in h.
have hConstant : 0<=S*fine (mu K) := mulr_ge0 hS hMeasure.
have hControl (f g : W) (hf : Q f) (hg : Q g) delta (hDelta : 0<=delta)
    (hCoordinates : forall i, compact_function_norm ev
      (coordinate f i-coordinate g i)<=delta) :
    size (f-g)<=(S*fine (mu K))*delta.
  have hPoint x (hx : K x) i :
      `|dual_basis he i (value f x-value g x)|<=delta.
    pose z : KY := @exist X (fun x => x \in K) x (mem_set hx).
    have hScalar : dual_basis he i (value f x-value g x)=
        ev (coordinate f i-coordinate g i) z.
      rewrite (compact_function_evaluation_subtract hCF)
        (@hValues f i hf z) (@hValues g i hg z).
      exact: linearB.
    have hBound := @compact_function_evaluation_bound R KY CF ev hCF
      (coordinate f i-coordinate g i) z.
    rewrite -hScalar in hBound.
    exact: (le_trans hBound (@hCoordinates i)).
  exact: (@compact_summable_finite_coordinate_control R X V N hN mu hm d e he
    K hMeasurable hFinite f g hf.2 hg.2 delta hDelta hPoint).
exact: (@compact_coordinate_countable_approximation R W size Q KY CF ev hCF B
  hWhole hB d coordinate (S*fine (mu K)) hConstant hControl).
Qed.
End CompactCarrierApproximation.
