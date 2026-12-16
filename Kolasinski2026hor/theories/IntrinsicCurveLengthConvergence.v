(** MK2, Remark 3.7. A common interval Lipschitz bound and almost
    everywhere convergence of the actual velocities give convergence
    of the length integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology ExtendedRealOrderLimit RealErrorOrderLimit NormMetricContinuity
  LipschitzUP LipschitzIntervalRetraction LipschitzCurveAbsoluteContinuity
  StieltjesSubstitution NormedCurveDerivativeUP NormedCurveLocalAgreement
  NormedDerivativeBounds EuclideanCurveDifferentiability
  RiemannianCurveCost RiemannianCurveIntervalAgreement
  LebesgueScalarMeasure IntervalBumpFunctions BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureBoundedConvergence
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialDominatedConvergence
  PartialExtendedOrderLoci PartialAbsolutePartsGraph.
From MK2 Require Import IntervalDerivative DerivativeOnSubsets IntrinsicCurveLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicCurveLengthConvergence.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (lebesgue_scalar_is_measure R).

(** Source for [mk2_intrinsic_speed_interior_graph]: MK2 3.4 and
    3.6. An ordinary velocity at an interior point determines
    the partial speed in the actual interval integral. *)
Lemma mk2_intrinsic_speed_interior_graph (C : RM -> EM) a b t v :
  (a < t < b)%R -> has_normed_curve_derivative N C t v ->
  partial_function_graph (mk2_intrinsic_curve_speed C a b) t (N v)%:E.
Proof.
move=> ht hv; exists v; split; last reflexivity.
exact ((@mk2_interval_derivative R E N hN C a b t v ht).2 hv).
Qed.

(** Source for [mk2_interval_derivative_lipschitz_bound]: the
    pointwise derivative bound for use in MK2 3.7 follows from
    Federer 2.9.22 and locality on the compact interval. *)
Lemma mk2_interval_derivative_lipschitz_bound (C : RM -> EM) a b K t v :
  (a < t < b)%R ->
  @is_metric_lipschitz_bound R [the metricType R of RM] [the metricType R of EM]
    `[a,b] C K -> has_normed_curve_derivative N C t v -> (N v <= K)%R.
Proof.
move=> ht hL hv.
have hab : (a <= b)%R.
  by move/andP: ht=> [h1 h2]; exact: ltW (lt_trans h1 h2).
pose D := fun x : RM => C (segment_retraction a b x).
have hEq x (hx : (a <= x <= b)%R) : C x = D x.
  exact: esym (metric_curve_retraction_agreement C hx).
have hD := @metric_curve_retraction_lipschitz R [the metricType R of EM] C a b K hab hL.
have hDeriv := (@normed_curve_derivative_interval_agreement R E N C D a b t v ht hEq).1 hv.
apply: (@normed_curve_derivative_lipschitz_bound R E N hN D K t v _ hDeriv).
by move=> x y; exact (hD.2 x y I I).
Qed.

(** Source for [mk2_intrinsic_curve_lengths_converge]: the length
    approximation in MK2 3.7, using Federer's bounded convergence
    theorem 2.4.9 on the original compact parameter interval. *)
Theorem mk2_intrinsic_curve_lengths_converge (M : set EM) x y (C : RM -> EM)
    (Q : nat -> RM -> EM) (W : nat -> RM -> EM) a b L K :
  (a < b)%R -> is_riemannian_admissible_curve M x y C a b ->
  @is_metric_lipschitz_bound R [the metricType R of RM] [the metricType R of EM] setT C L ->
  (forall j, is_riemannian_admissible_curve M x y (Q j) a b) ->
  (forall j, @is_metric_lipschitz_bound R [the metricType R of RM]
    [the metricType R of EM] `[a,b] (Q j) K) ->
  (forall j t, (a < t < b)%R -> has_normed_curve_derivative N (Q j) t (W j t)) ->
  measure_almost_everywhere_on mu `[a,b] [set t | forall v,
    has_normed_curve_derivative N C t v -> forall eta : R, (0 < eta)%R ->
    exists p : nat, forall j, (p <= j)%N -> (N (W j t-v) < eta)%R] ->
  extended_order_limit (fun j => mk2_intrinsic_curve_length (Q j) a b)
    (mk2_intrinsic_curve_length C a b).
Proof.
move=> hab hC hCLip hQ hQLip hDerivative hLimit.
pose Iab : set RM := `[a,b].
pose Iextend := partial_function_zero_extension (0 : extended_real_line R) Iab.
pose f := fun j => Iextend (mk2_intrinsic_curve_speed (Q j) a b).
pose g := Iextend (mk2_intrinsic_curve_speed C a b).
pose d := Iextend (partial_function_total (fun _ : RM => (K%:E : extended_real_line R))).
have hK : (0 <= K)%R := (hQLip 0%N).1.
have hMeas : measure_measurable mu Iab.
  exact (@borel_regular_borel_measurable R [the topologicalType of RM] mu hmu
    (lebesgue_scalar_borel_regular R) Iab (closed_borel_set (@segment_closed_real R a b))).
have hd := @measure_nonnegative_constant_subset_integral R [the choiceType of RM] mu Iab
  K%:E hmu hMeas (ltac:(by rewrite lee_fin)).
rewrite /Iab lebesgue_scalar_segment ?ltW // -EFinM in hd.
have hDom : is_measure_summable mu d by exists (K*(b-a))%R.
have hFi j : is_measure_integral mu (f j) (mk2_intrinsic_curve_length (Q j) a b) :=
  (mk2_intrinsic_curve_length_integral (hQ j)).1.
have hGi : is_measure_integral mu g (mk2_intrinsic_curve_length C a b) :=
  (mk2_intrinsic_curve_length_integral hC).1.
have hEnds := scalar_two_endpoints_conull a b.
have hInterior t : Iab t -> t <> a -> t <> b -> (a < t < b)%R.
  move=> ht hta htb.
  have /andP [hat htb'] : (a <= t <= b)%R by move: ht; rewrite /Iab /mkset in_itv.
  apply/andP; split; rewrite lt_neqAle; apply/andP; split=> //;
    apply/eqP=> hBad; [exact: hta (esym hBad) | exact: htb hBad].
have hDomination j : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (f j)) d).
  apply: (measure_almost_everywhere_mono hmu _ hEnds)=> t [hta htb].
  case: (pselect (Iab t))=> ht.
  - have hInt := hInterior t ht hta htb.
    have hV := hDerivative j t hInt.
    have hSpeed := mk2_intrinsic_speed_interior_graph hInt hV.
    exists (N (W j t))%:E,K%:E; split.
    + exists (N (W j t))%:E; split.
      * apply/partial_function_zero_extension_graph; left; by split.
      * by rewrite abse_EFin ger0_norm // inner_norm_nonnegative.
    + split.
      * apply/partial_function_zero_extension_graph; left; by split.
      * rewrite lee_fin; exact: mk2_interval_derivative_lipschitz_bound hInt (hQLip j) hV.
  - exists 0,0; split.
    + exists 0; split; last by rewrite abse0.
      apply/partial_function_zero_extension_graph; right; by split.
    + split; last exact: lexx.
      apply/partial_function_zero_extension_graph; right; by split.
have hAlmostDerivative := euclidean_absolute_continuous_derivative_almost
  (metric_lipschitz_curve_locally_absolute_continuous hCLip).
have hConv := (measure_almost_everywhere_on_implication _ _ _).1 hLimit.
have hConvergence : measure_almost_everywhere mu (partial_extended_convergence_locus f g).
  apply: (measure_almost_everywhere_mono hmu _
    (measure_almost_everywhere_and hmu hEnds
      (measure_almost_everywhere_and hmu hAlmostDerivative hConv))).
  move=> t [[hta htb] [[v hv] hAt]].
  case: (pselect (Iab t))=> ht.
  - have hInt := hInterior t ht hta htb.
    exists (fun j => (N (W j t))%:E),(N v)%:E; split.
    + move=> j; apply/partial_function_zero_extension_graph; left; split=> //.
      exact: mk2_intrinsic_speed_interior_graph hInt (hDerivative j t hInt).
    + split.
      * apply/partial_function_zero_extension_graph; left; split=> //.
        exact: mk2_intrinsic_speed_interior_graph hInt hv.
      * apply: real_error_extended_order_limit=> eta hEta.
        have [p hp] := hAt ht v hv eta hEta.
        exists p=> j hj; exact: le_lt_trans (real_norm_change_bound hN _ _) (hp j hj).
  - exists (fun _ => 0),0; split.
    + move=> j; apply/partial_function_zero_extension_graph; right; by split.
    + split.
      * apply/partial_function_zero_extension_graph; right; by split.
      * split=> z hz; by exists 0%N.
have [l [err [len [hl [hLen [_ [_ hFinal]]]]]]] := @measure_bounded_convergence R
  [the choiceType of RM] mu hmu f g d hDom (fun j => (hFi j).1) hGi.1 hDomination hConvergence.
have hF : (fun j => (l j)%:E) = (fun j => mk2_intrinsic_curve_length (Q j) a b).
  apply: funext=> j; exact: measure_integral_unique (hl j) (hFi j).
have hG : len%:E = mk2_intrinsic_curve_length C a b := measure_integral_unique hLen hGi.
by rewrite hF hG in hFinal.
Qed.
End IntrinsicCurveLengthConvergence.
