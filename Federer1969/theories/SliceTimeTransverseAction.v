(** Federer (1969), 4.3.9 (2), p. 446: the projected test integral
    uses the original time product variation and the transverse
    contraction of the spatial density. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity RealMetricBackground
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ScalarCoefficients
  EuclideanOneCoordinate EuclideanBlockLinearMaps ExteriorGrading ExteriorPowers
  ExteriorHomogeneousProducts ExteriorMaps AlternatingForms AlternatingDual AlternatingPairing AlternatingProduct
  CurrentSpaces CurrentDomain CurrentMapDifferential
  CurrentCartesianDomain CurrentCartesianDomainMapsSealed CurrentCartesianVectorProduct
  CurrentCartesianOriginalDensity CurrentDegreeTransport CurrentHomotopyTimeDensity CurrentHomotopyTimeSegment
  CurrentCartesianZeroSwapSlice CurrentHomotopyUP CurrentHomotopyDomain
  CurrentIntegrationCriterion NormalisedCurrentSealed FlatCurrentsUP LipschitzUP
  CurrentMassSealed CurrentCoefficientNorms NormOpenDomainLaws PairingLinear
  CurrentMeasurableProductCoefficients DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP
  MeasurableFunctionUP MeasurableAlmostModification PartialFunctionBasic
  MapSliceCurrent MapSliceTopAction SliceTimeProducts SliceTimeDensity SliceTimePairing
  SliceTimeProjectedAction SliceTimeBaireContraction SliceTimeDegreeTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_time_product_degree_reindex]: equal natural
    degree identifications preserve the time product of multivectors
    in the calculation of Federer 4.3.9 (2), p. 446. Supporting lemma. *)
Local Lemma slice_time_product_degree_reindex (R : realType) N i j
    (e : i = j) (e' : i.+1 = j.+1) (u : exterior_power (R_n R 1) 1)
    (xi : exterior_power (R_n R N) i) :
  exterior_reindex e' (@current_cartesian_vector_product R 1 N 1 i u xi) =
    @current_cartesian_vector_product R 1 N 1 j u (exterior_reindex e xi).
Proof. by case: j / e in e' *; rewrite (Prop_irrelevance e' erefl). Qed.

Section SliceTimeTransverseAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p m : nat.
Hypothesis e : m = (j+p)%N.
Local Notation n := (j.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA :=
  (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y (Nrm n) y).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation CZ d := (@current_space R h2 N.+1 V hV d).
Local Notation FlatZ d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation CT := (current_domain R N.+1 V).
Local Notation DX d := (@current_test_space R h2 N U hU d).
Local Notation tvX d := (@current_test_value R h2 N U hU d).
Local Notation valX d := (@current_value R h2 N U hU d).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation splitz := (@CartesianCurrentDomain.split R 1 N A U).
Local Notation time_vector :=
  (exterior_first_inclusion (R_n R 1) (@euclidean_one_embed R 1)).
Variable h : Z -> Y.
Hypothesis hL : @is_locally_metric_lipschitz R (M N.+1) (M n) V h.
Hypothesis hh : norm_class_all_orders (hNrm N.+1) (hNrm n) V h.
Variable T : C m.
Hypothesis hT : @is_integration_representable_current R h2 N m U hU T.
Local Notation P0 := (slice_time_product T).
Local Notation eP := (slice_time_product_slice_degree e).
Local Notation P := (@current_degree_transport R h2 N.+1 V hV m.+1 (p+n) eP P0).
Hypothesis hPF : FlatZ (p+n) P.
Hypothesis hRep : @is_integration_representable_current R h2 N.+1 (p+n) V hV P.
Hypothesis hFin : (@CurrentMass.value R h2 N.+1 (p+n) V hV P < +oo)%E.
Local Notation mu := (@NormalisedCurrent.measure R h2 N.+1 (p+n) V hV P hRep).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 N.+1 (p+n) V hV P hRep).
Local Notation xiT := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).
Local Notation Dh z := (@current_map_differential R N.+1 n V h z).
Let hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N.+1 (p+n) V hV P hRep)).

(** Source for [slice_time_transverse_coefficient]: the integrand
    on the last line of the pointwise calculation of Federer
    4.3.9 (2), p. 446, as a multivector acting on the spatial test. *)
Definition slice_time_transverse_coefficient (phi : Y -> A_m Y R^o n) (z : CT) :=
  (-1:R)^+j *: @current_density_form_contraction R h2 N j p
    (exterior_reindex e (xiT (splitz z).2))
    (@slice_time_transverse_pullback R N j (Dh (set_val z)) (phi (h (set_val z)))).

Local Lemma slice_time_transverse_product_density_reindex :
  measure_almost_everywhere mu
    [set z : CT | exterior_reindex (addnC p n) (xi z) =
      @current_cartesian_vector_product R 1 N 1 (j+p) time_vector
        (exterior_reindex e (xiT (splitz z).2))].
Proof.
pose Time := @current_homotopy_time_segment R setT (slice_time_full_interval R) h2.
pose hTime := @current_homotopy_time_representable R h2 setT (slice_time_full_interval R).
have hP0 := @current_cartesian_original_representable R h2 1 N 1 m A U hA hU Time T hTime hT.
have hTransport := @slice_time_normalised_transport R h2 N.+1 V hV m.+1 (p+n)
  eP P0 hP0 hRep.
have hDensity := @slice_time_product_density_agreement R h2 N m U hU T hT hP0.
rewrite -hTransport.1 in hDensity.
apply: (measure_almost_everywhere_mono hm _ hDensity)=> z hz.
change (exterior_reindex (addnC p n) (xi z) =
  @current_cartesian_vector_product R 1 N 1 (j+p) time_vector
    (exterior_reindex e (xiT (splitz z).2))).
rewrite (hTransport.2 z) hz slice_time_exterior_transport_compose.
have -> : etrans eP (addnC p n) = congr1 succn e by exact: Prop_irrelevance.
exact: (@slice_time_product_degree_reindex R N m (j+p) e
  (congr1 succn e) time_vector (xiT (splitz z).2)).
Qed.

(** Source for [slice_time_transverse_mass_measurable]: the
    measurable first weight in Federer 4.3.9 (2), pp. 445–446.
    Its equality with the exterior projection of the product
    density uses 4.1.8, p. 361, and the proof on p. 446. *)
Lemma slice_time_transverse_mass_measurable (phi : Y -> A_m Y R^o n)
    (hPhi : is_map_slice_bounded_baire_form h2 phi) :
  is_measure_measurable_function mu (partial_function_total
    (fun z : CT => (@current_vector_mass R h2 N p (slice_time_transverse_coefficient phi z)
      : real_line_metric R))).
Proof.
have hRaw := @slice_time_baire_projection_mass_measurable R h2 N.+1 n p V hV h hh
  P hRep N (hom_as_linear q) phi hPhi.
apply: (@measurable_function_almost_equal R CT (real_line_metric R) mu hm _ _ hRaw).
apply: (measure_almost_everywhere_mono hm _ slice_time_transverse_product_density_reindex)=> z hz.
pose raw := @current_density_form_contraction R h2 N.+1 n p
  (exterior_reindex (addnC p n) (xi z))
  (A_m_dual (hom_as_linear (Dh (set_val z))) (phi (h (set_val z)))).
have hEq : exterior_power_map (hom_as_linear q) p raw =
    slice_time_transverse_coefficient phi z.
  rewrite /raw hz.
  exact: slice_time_projected_contraction_coefficient.
exists (@current_vector_mass R h2 N p (slice_time_transverse_coefficient phi z)).
split; last by [].
change (@current_vector_mass R h2 N p (exterior_power_map (hom_as_linear q) p raw) =
  @current_vector_mass R h2 N p (slice_time_transverse_coefficient phi z)).
by rewrite hEq.
Qed.

(** Source for [slice_time_transverse_test_action]: the
    displayed double integral in Federer 4.3.9 (2), p. 446,
    expressed as an integral against the time-product variation. *)
Lemma slice_time_transverse_test_action (phi : Y -> A_m Y R^o n)
    (hPhi : is_map_slice_bounded_baire_form h2 phi)
    (hSF : FlatZ p
      (@map_slice_form_contraction R h2 N.+1 n p V hV h hL P hPF phi))
    (psi : DX p) :
  is_measure_integral mu (real_total_integrand (fun z : CT =>
    pairing (slice_time_transverse_coefficient phi z)
      (tvX p psi (q (set_val z)))))
    (valX p (slice_time_projected_current hSF) psi)%:E.
Proof.
have hOriginal := @slice_time_projected_test_action R h2 N n p U hU
  h hL hh P hPF hRep hFin phi hPhi hSF psi.
apply: (@measure_integral_almost_equal R CT mu hm _ _ _ hOriginal).
apply: (measure_almost_everywhere_mono hm _ slice_time_transverse_product_density_reindex)=> z hz.
pose phiZ := phi (h (set_val z)).
pose psiZ := tvX p psi (q (set_val z)).
pose psiH := form_wedge h2 (scalar_bilinear R)
  (A_m_dual (hom_as_linear (Dh (set_val z))) phiZ)
  (A_m_dual (hom_as_linear q) psiZ).
have hPair : pairing (xi z) (form_reindex (esym (addnC p n)) psiH) =
    pairing (slice_time_transverse_coefficient phi z) psiZ.
  rewrite -(current_pairing_degree_reindex (addnC p n)) hz.
  rewrite /psiH slice_time_projected_pairing /slice_time_transverse_coefficient.
  by rewrite -[in RHS]pairing_leftE linearZ pairing_leftE
    current_density_form_contraction_pairing.
exists (pairing (slice_time_transverse_coefficient phi z) psiZ)%:E.
split; last exact/real_total_integrand_graph.
apply/real_total_integrand_graph.
change ((pairing (xi z) (form_reindex (esym (addnC p n)) psiH))%:E =
  (pairing (slice_time_transverse_coefficient phi z) psiZ)%:E).
by rewrite hPair.
Qed.
End SliceTimeTransverseAction.
