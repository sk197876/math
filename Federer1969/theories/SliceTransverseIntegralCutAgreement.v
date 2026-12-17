(** Federer (1969), 4.3.11, p. 449. Replace a band
    characteristic by a continuous plateau near the
    fibre. The difference of their slices is zero by
    the support and linearity of 4.3.1, pp. 435–437. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormOpenTopology NormClassOneUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingForms AlternatingPairing PairingLinear CurrentSpaces CurrentDomain CurrentPointEvaluation
  CurrentSupportGeometry CurrentTestSupportValueZero CurrentSupportLocalTest CurrentSupportLinearUnion CurrentSupportExtensionality
  CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentDegreeTransportSupport
  CurrentIntegrationCriterion CurrentSlicesUP CurrentMeasurableRestriction
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentRadonSupport RealMetricBackground LipschitzUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralAlmostEquality MeasureIntegralUniqueness RealSubsetCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed SummableRealFunctionUP
  FlatCurrentsUP FlatCurrentUnion MapSliceDefinition MapSliceSliceLaws SlicePropertiesFlat
  SliceTransverseWeight SliceTransverseWeightAlgebra SliceTransverseIntegralCutBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BandAgreement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N d : nat.
Local Notation X := (R_n R N).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X (NX N) x).
Local Notation UT := (current_domain R N U).
Local Notation C m := (@current_space R h2 N U hU m).
Local Notation D m := (@current_test_space R h2 N U hU m).
Local Notation tv m := (@current_test_value R h2 N U hU m).
Local Notation cv m := (@current_value R h2 N U hU m).
Local Notation spt m := (@current_support R h2 N U hU m).
Local Notation st := (@current_test_support R h2 N d U hU).
Local Notation F m := (@is_flat_current R h2 N m U hU).
Local Notation Rep := (@is_integration_representable_current R h2 N d U hU).
Variable (T : C d) (hT : Rep T).
Variable (u theta : X->R) (a b : R) (W : set (XT N)).
Hypotheses (hu : continuous (fun x : XT N => (u x : real_line_metric R)))
  (hTheta : norm_class_zero (NX N) (fun t:R^o=>`|t|) U theta)
  (hW : @open (XT N) W)
  (hEq : forall x, W x -> spt d T x -> theta x=(if (a<u x) && (u x<=b) then 1 else 0)).
Local Notation mu := (@NormalisedCurrent.measure R h2 N d U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 N d U hU T hT).
Local Notation P := (@slice_transverse_weight R h2 N d U hU T hT theta hTheta).
Local Notation Q := (@slice_transverse_band_cut R h2 N u hu d T hT a b).
Local Notation Lo r := (@current_slice_closed_sublevel R N U u r).
Local Notation B := (Lo b `\` Lo a).
Local Notation chi := (@CharacteristicFunction.value R UT B).
Local Notation hChi := (@CharacteristicFunction.laws R UT B).

(** Source for [band_agree_near_support]: supporting step for the support law
    in Federer 4.3.1, p. 437, applied to the weighted slice on the prescribed
    fibre of 4.3.11, p. 449. *)
Local Lemma band_agree_near_support (psi : D d) : st psi `<=` W -> cv d P psi=cv d Q psi.
Proof.
move=> hPsi.
pose k (x : UT) := pairing (eta x) (tv d psi (set_val x)).
have hC : is_measure_subset_integral mu B (real_total_integrand k) (cv d Q psi)%:E.
  rewrite /slice_transverse_band_cut; exact: current_measurable_restriction_action.
have hI := (@real_subset_characteristic_integral R UT mu B chi k (cv d Q psi)%:E hChi).1 hC.
have hJ := @slice_transverse_weight_integral R h2 N d U hU T hT theta hTheta psi.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU T hT)).
have hI' : is_measure_integral mu (real_total_integrand (fun x=>theta (set_val x)*k x)) (cv d Q psi)%:E.
  apply: (@measure_integral_almost_equal R UT mu hm _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _
    (@current_radon_outside_support_null R h2 N d U hU T hT))=> x hx.
  have e : chi x*k x=theta (set_val x)*k x.
    case: (pselect (W (set_val x)))=> hWx.
      rewrite (@hEq (set_val x) hWx hx).
      case: (pselect (B x))=> [[hb ha]|hOff].
      - have hlt : a<u (set_val x) by rewrite ltNge; exact/negP.
        by rewrite (characteristic_on_set hChi (conj hb ha)) hlt hb.
      have hfalse : ~~ ((a<u (set_val x)) && (u (set_val x)<=b)).
        apply/negP=> /andP [ha hb]; apply: hOff; split; first exact hb.
        by move=> hu0; move: ha; rewrite ltNge hu0.
      by rewrite (characteristic_off_set hChi hOff) (negPf hfalse).
    have ePsi := @current_test_value_outside_support_bound R h2 N d U hU psi W hPsi (set_val x) hWx.
    by rewrite /k ePsi (bil0r (@pairing_bilinear R X R^o d)) !mulr0.
  exists (chi x*k x)%:E; split; rewrite real_total_integrand_graph //.
  by rewrite e.
exact: (EFin_inj (measure_integral_unique hJ hI')).
Qed.

(** Source for [band_weight_difference_support]: supporting step for the
    support law in Federer 4.3.1, p. 437, applied to the weighted slice on the
    prescribed fibre of 4.3.11, p. 449. *)
Local Lemma band_weight_difference_support : spt d (P-Q) `<=` (spt d T `\` W).
Proof.
move=> x hx.
have hX : spt d (((-1:R)*:Q)+P) x by rewrite scaleN1r addrC.
split.
- have [hQ|hP] := @current_support_linear_union R h2 N d U hU (-1) Q P x hX.
  + move: hQ; rewrite /slice_transverse_band_cut; exact: current_measurable_restriction_support_subset.
  exact: (@slice_transverse_weight_support R h2 N d U hU T hT theta hTheta x hP).
move=> hxW.
have [psi [hPsi hNe]] := @current_support_local_nonzero_test R h2 N d U hU (P-Q) x W hx hW hxW.
apply: hNe.
have hSub := linB (hom_linear (@current_point_evaluation R h2 N d U hU psi)) P Q.
by rewrite !current_point_evaluation_values (@band_agree_near_support psi hPsi) subrr in hSub.
Qed.

Variables n k : nat.
Variable e : d=(k+n)%N.
Local Notation tr := (@current_degree_transport R h2 N U hU d (k+n) e).
Variable f : X -> R_n R n.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable z : XT n.
Local Notation At S hS Z := (@is_map_slice_at R h2 N n k U hU f hf S hS z Z).

(** Source for [slice_transverse_band_slice_agreement]: the
    weighted and unweighted band slices agree by the
    original slice support theorem, Federer 4.3.1,
    p. 437, applied to their difference. *)
Theorem slice_transverse_band_slice_agreement
    (hP : F (k+n)%N (tr P)) (hQ : F (k+n)%N (tr Q)) (S Z : C k) :
  (forall x, f x=z -> spt d T x -> W x) ->
  At (tr P) hP S -> At (tr Q) hQ Z -> S=Z.
Proof.
move=> hCover hS hZ.
pose E := (-1:R)*:(tr Q)+tr P.
pose hE := @flat_current_linear_combination R h2 N (k+n) U hU (-1) (tr Q) (tr P) hQ hP.
have eTr a0 b0 (e0 : a0=b0) (P0 Q0 : C a0) :
    @current_degree_transport R h2 N U hU a0 b0 e0 (P0-Q0)=
    (-1:R)*:(@current_degree_transport R h2 N U hU a0 b0 e0 Q0)+
    @current_degree_transport R h2 N U hU a0 b0 e0 P0.
  by case: b0 / e0; rewrite !current_degree_transport_identity scaleN1r addrC.
have hAt := @slice_at_linear R h2 N n U hU f hf k (-1) (tr Q) (tr P) E hQ hP hE z Z S
  (erefl E) hZ hS.
have hEmpty : spt k ((-1:R)*:Z+S) `<=` set0.
  move=> x hx.
  have [hFx hE0] := @federer_4_3_1_slice_support R h2 N n U hU f hf k E hE z _ hAt x hx.
  rewrite /E -(@eTr d (k+n) e P Q) current_degree_transport_support in hE0.
  have [hST hNo] := band_weight_difference_support hE0.
  exact: (hNo (@hCover x hFx hST)).
have hZero := (@current_empty_support_iff_zero R h2 N k U hU _).1 hEmpty.
by apply/eqP; rewrite -subr_eq0 [S-Z]addrC -scaleN1r hZero.
Qed.
End BandAgreement.
