(** Federer (1969), 4.3.9 (2), pp. 445–446: the coarse weight
    uses the actual time velocity, comass, and spatial
    operator norm. A finite mass and compact source support
    suffice for both printed weighted integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity NormDifferentialUP RealMetricBackground
  NormRegularity NormClassZeroTopology NormCompactFunctionBound NormFiniteLinearBound
  NormBoundedLinearTopology FiniteDualDimension InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockLinearMaps
  EuclideanOneNormDifferential EuclideanBlockNorms EuclideanHomOperator HomSpaceTopology
  EuclideanSliceJacobianRepresentative RealDilationSlack AlternatingForms CurrentCoefficientNorms
  CurrentDomain CurrentMapDifferential CurrentMapDifferentialNormContinuity
  CurrentCartesianDomainMapsSealed CurrentCartesianDomainMapsLaws
  CurrentHomotopyUP CurrentHomotopyDomain MapSliceTopAction SliceTimeProducts
  MeasureUP MeasureBasic RadonMeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureAbsoluteSummability FiniteMeasureBoundedNorm
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic PartialAbsolutePartsGraph PartialExtendedOrderLoci
  BaireBorel BorelFunctionUP BorelFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  MeasurableIdentityCriterion MeasurableRealEmbedding ScalarRemainderMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_time_finite_ae_integral]: integrability of
    both weights in Federer 4.3.9 (2), p. 445, by a constant
    majorant over the finite product variation. Supporting
    comparison of 2.4.4(8), p. 82, and 2.4.9, p. 85. *)
Lemma slice_time_finite_ae_integral (R : realType) (D : choiceType)
    (mu : set D -> \bar R) (hm : is_measure mu) (m M : R) (g : D -> R) :
  mu setT = m%:E ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  measure_almost_everywhere mu [set z | `|g z| <= M] ->
  is_measure_summable mu (real_total_integrand g).
Proof.
move=> hMass hMeas hBound.
have hConst : is_measure_summable mu (real_total_integrand (fun _ : D => M)).
  exists (M * m).
  have hRaw := @finite_measure_constant_integral R D mu hm m M hMass.
  apply: (@measure_integral_graph_equivalent R D mu _ _ _ _ hRaw)=> x y.
  exact: iff_sym (real_total_integrand_graph (fun _ : D => M) x y).
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand g))
    (real_total_integrand (fun _ : D => M))).
  apply: (measure_almost_everywhere_mono hm _ hBound)=> z hz.
  exists (`|g z|)%:E,M%:E; split.
  - exists (g z)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  by split; [apply/real_total_integrand_graph|rewrite lee_fin].
exact: (measure_dominated_summable hm hMeas hConst hDom).1.
Qed.

Section SliceTimeCoarseWeight.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation NOp := (@euclidean_operator_norm R N.+1 n).
Local Notation hNOp := (@euclidean_operator_norm_is_norm R N.+1 n).
Local Notation Ops := (@euclidean_operator_norm R N n).
Local Notation hOps := (@euclidean_operator_norm_is_norm R N n).
Local Notation A := (@current_homotopy_time_domain R setT).
Variable U : set X.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation CT := (current_domain R N.+1 V).
Local Notation UT := (current_domain R N U).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation qU z := (@CartesianCurrentDomain.split R 1 N A U z).2.
Local Notation v := (@euclidean_first_injection_map R 1 N (@euclidean_one_embed R 1)).
Local Notation E := (@euclidean_last_injection_map R 1 N).
Local Notation CN := (@current_form_comass R h2 n n).
Local Notation hCN := (@current_form_comass_real_norm R h2 n n).
Local Notation Form := (A_m Y R^o n).
Local Notation FormM := (real_norm_metric_space hCN).
Variable h : Z -> Y.
Local Notation Dh z := (@current_map_differential R N.+1 n V h z).

(** Source for [slice_time_coarse_weight]: the final pointwise
    bound of Federer 4.3.9 (2), p. 446. *)
Definition slice_time_coarse_weight (phi : Y -> Form) (z : Z) :=
  Nrm n (Dh z v) * CN (phi (h z)) * (Ops (hom_comp (Dh z) E))^+j.

(** Source for [slice_time_coarse_weight_nonnegative]: the
    weight in Federer 4.3.9 (2), p. 445, is a product of
    nonnegative norms. *)
Lemma slice_time_coarse_weight_nonnegative phi z :
  0 <= slice_time_coarse_weight phi z.
Proof.
rewrite /slice_time_coarse_weight.
have hSpace : 0 <= Ops (hom_comp (Dh z) E).
  exact: real_seminorm_nonnegative hOps.1 _.
have hTime := inner_norm_nonnegative (@euclidean_inner_productP R n) (Dh z v).
have hForm := real_seminorm_nonnegative hCN.1 (phi (h z)).
exact: mulr_ge0 (mulr_ge0 hTime hForm) (exprn_ge0 j hSpace).
Qed.

Hypothesis hh : norm_class_all_orders (hNrm N.+1) (hNrm n) V h.

(** Source for [slice_time_coarse_weight_compact_bound]: a finite
    majorant for the coarse weight of Federer 4.3.9 (2), p. 445,
    comes from the actual differential on the compact source.
    Continuity of the differential is the class-one condition
    of 3.1.1, pp. 210–211. *)
Lemma slice_time_coarse_weight_compact_bound (K : set Z) :
  @compact (M N.+1) K -> K `<=` V ->
  forall phi, is_map_slice_bounded_baire_form h2 phi ->
  exists B : R, 0 <= B /\ forall z, K z -> slice_time_coarse_weight phi z <= B.
Proof.
move=> hK hKV phi [hPhi [B [hB hPhiBound]]].
have hClass := @current_class_one_differential_continuous R N.+1 n V h (hh 1%N).
have [C [hC hD]] := @norm_class_zero_compact_bounded R Z (Hom Z Y)
  (Nrm N.+1) NOp (hNrm N.+1) hNOp V K _ hK hKV hClass.
have hV0 : 0 <= Nrm N.+1 v := inner_norm_nonnegative (@euclidean_inner_productP R N.+1) v.
exists (C * Nrm N.+1 v * B * C^+j); split.
  exact: mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW hC) hV0) hB) (exprn_ge0 j (ltW hC)).
move=> z hz.
have hDb : NOp (Dh z) <= C := @hD z hz.
have hOperator w : Nrm n (Dh z w) <= C * Nrm N.+1 w.
  have hBound : Nrm n (Dh z w) <= NOp (Dh z) * Nrm N.+1 w.
    exact: hom_operator_norm_bound.
  apply: (le_trans hBound).
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact: hDb.
have hVel := hOperator v.
have hSpace : Ops (hom_comp (Dh z) E) <= C.
  apply: hom_operator_norm_least; first exact: ltW hC.
  move=> w; change (Nrm n (Dh z (E w)) <= C * Nrm N w).
  have hIncl : Nrm N.+1 (E w) = Nrm N w.
    exact: (@euclidean_last_injection_norm R 1 N w).
  by move: (hOperator (E w)); rewrite hIncl.
have h0 := real_seminorm_nonnegative hOps.1 (hom_comp (Dh z) E).
have hVel0 := inner_norm_nonnegative (@euclidean_inner_productP R n) (Dh z v).
have hPhi0 := real_seminorm_nonnegative hCN.1 (phi (h z)).
have hFirst := ler_pM hVel0 hPhi0 hVel (hPhiBound (h z)).
have hPower := lerXn2r j h0 (ltW hC) hSpace.
rewrite /slice_time_coarse_weight.
exact: (ler_pM (mulr_ge0 hVel0 hPhi0) (exprn_ge0 j h0) hFirst hPower).
Qed.

(** Source for [slice_time_coarse_weight_measurable]: the
    coarse weight of Federer 4.3.9 (2), pp. 445–446, is
    measurable because the two differential factors are
    continuous and the form is Baire (2.2.15, p. 70). *)
Lemma slice_time_coarse_weight_measurable (mu : set CT -> \bar R) (hm : is_measure mu)
    (hr : is_radon_measure mu) phi (hPhi : is_map_slice_bounded_baire_form h2 phi) :
  is_measure_measurable_function mu (partial_function_total
    (fun z : CT => (slice_time_coarse_weight phi (set_val z) : real_line_metric R))).
Proof.
have hIdentity := (@measurable_identity_iff_open_sets R CT mu hm).2 (radon_open_measurable hr).
have hD := @norm_class_zero_restriction_continuous R Z (Hom Z Y)
  (Nrm N.+1) NOp (hNrm N.+1) hNOp V (@current_map_differential R N.+1 n V h)
  (@current_class_one_differential_continuous R N.+1 n V h (hh 1%N)).
pose eval := @HomMap R (Hom Z Y) Y (fun L => L v) (introT (asboolP _) (hom_eval_linear v)).
have hEv : norm_bounded_linear NOp (Nrm n) eval.
  exists (Nrm N.+1 v); split; first exact: inner_norm_nonnegative.
  move=> L; change (Nrm n (L v) <= Nrm N.+1 v * NOp L).
  by rewrite mulrC; exact: hom_operator_norm_bound.
have hEval := @norm_bounded_linear_continuous R (Hom Z Y) Y
  NOp (Nrm n) hNOp (hNrm n) eval hEv.
have hVelocity : continuous (fun z : CT => (Nrm n (Dh (set_val z) v) : real_line_metric R)).
  move=> z; exact: (continuous_comp (hD z) (continuous_comp (hEval _)
    (@real_norm_metric_norm_continuous R Y (Nrm n) (hNrm n) _))).
have hSpatial : continuous (fun z : CT => ((Ops (hom_comp (Dh (set_val z)) E))^+j : real_line_metric R)).
  move=> z; exact: (continuous_comp (hD z)
    (continuous_comp (@euclidean_hom_precompose_continuous R N.+1 n N E _)
      (continuous_comp (@real_norm_metric_norm_continuous R (Hom X Y) Ops hOps _)
        (@real_integral_power_continuous R j _)))).
have hMap := @norm_class_zero_restriction_continuous R Z Y (Nrm N.+1) (Nrm n)
  (hNrm N.+1) (hNrm n) V h (norm_class_continuous (hh 0%N)).
have hPhiNorm : @is_borel_function CT (real_line_metric R)
    (fun z : CT => (CN (phi (h (set_val z))) : real_line_metric R)).
  have hForm := baire_function_borel hPhi.1.
  have hNorm := continuous_borel_function (@real_norm_metric_norm_continuous R Form CN hCN).
  exact: (borel_function_composition (continuous_borel_function hMap)
    (borel_function_composition hForm hNorm)).
have hV := measurable_total_borel_postcomposition hm hIdentity (continuous_borel_function hVelocity).
have hF := measurable_total_borel_postcomposition hm hIdentity hPhiNorm.
have hS := measurable_total_borel_postcomposition hm hIdentity (continuous_borel_function hSpatial).
exact: (measurable_total_real_multiply hm (measurable_total_real_multiply hm hV hF) hS).
Qed.
End SliceTimeCoarseWeight.
