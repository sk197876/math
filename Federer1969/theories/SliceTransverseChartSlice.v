(** Federer (1969), 4.3.11, p. 449: combine the prescribed
    coordinate mean with the actual chart image. The compact
    index is localized inside the chart by 4.1.12, p. 368.
    Apply 4.3.2(7), p. 438, and the continuous pullback of
    4.1.14, p. 372, before computing the fibre action by
    4.1.25, p. 383. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric ExteriorGrading FiniteExteriorPowers ExteriorMaps FiniteCoordinates
  AlternatingPairing EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue EuclideanDistributionMeasureContext HausdorffMeasure
  CurrentSpaces CurrentPointEvaluation CurrentMassSealed CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentOpenAmbientVariationSealed
  CurrentTotalDensityMassBound CurrentFiniteMassRepresentation CurrentSummableDensityLocal CurrentDensityAction
  CurrentCoefficientNorms EuclideanTopCurrentMass ExteriorHomogeneousProducts
  CurrentZeroDegreeExteriorLaws FlatCurrentsUP FlatCurrentFinite
  SmoothCompactSet CurrentFlatCompactMonotone CurrentFlatCompactIndexNeighbourhood CurrentFlatOpenRestriction
  CurrentLipschitzCompactImage CurrentOpenRestriction CurrentFlatLipschitzPushforwardSealed
  LipschitzUP LipschitzBasic LipschitzConstantConstruction MapSliceDefinition MapSliceSliceLaws
  BorelFunctionUP RealMetricBackground MeasureIntegralUP SummableRealFunctionUP
  MeasureDensity RegularMeasureUP BorelRegularMeasureUP NonnegativeDensitySetUpperBound RealFiniteDensityIntegral
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralGraphEquivalence PartialFunctionBasic
  PartialFunctionUP ExtendedRealOrderTopology PartialFunctionExtensionality
  SliceTransverseCoordinate SliceTransverseCoordinatePush SliceTransverseBallCaps
  SliceTransverseVerticalTransport SliceTransverseCompactDensityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k N : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation X a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : X a=>True).
Local Notation hU a := (fun (x:X a) (_:True)=>@norm_full_domain_interior R (X a) (NX a) x).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation cv a q := (@current_value R h2 a (U a) (hU a) q).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation spt a q := (@current_support R h2 a (U a) (hU a) q).
Local Notation Flat a q := (@is_flat_current R h2 a q (U a) (hU a)).
Local Notation Kset a := (smooth_compact_set (hNX a) (U a)).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Variable (W : set (X m)) (K : Kset m).
Hypotheses (hW : forall x, W x -> norm_domain_interior (NX m) W x)
  (hKW : smooth_compact_carrier K `<=` W).
Local Notation hWU := (fun (x:X m) (_:W x)=>Logic.I).
Variable (f : X N->X n) (Psi : X m->X N) (J : X m->Hom (X m) (X N)).
Hypotheses (hf : @is_locally_metric_lipschitz R (XT N) (XT n) (U N) f)
  (hp : @is_locally_metric_lipschitz R (XT m) (XT n) (U m) p)
  (hPLip : @is_metric_lipschitz R (XT m) (XT n) (U m) p)
  (hLip : @is_metric_lipschitz R (XT m) (XT N) (U m) Psi)
  (hPsi : is_norm_class_one_field (NX m) (NX N) (U m) Psi J)
  (hAgree : forall x, W x -> p x=f (Psi x)).
Local Notation hImage := (fun (_ : X m) (_:True)=>Logic.I).
Local Notation hLocal := (@metric_lipschitz_is_local R (XT m) (XT N) (U m) Psi hLip).
Local Notation Push q := (@CurrentFlatLipschitzPushforward.value R h2 m N q
  (U m) (U N) (hU m) (hU N) Psi hImage hLocal).
Local Notation hPush q T hT := (@CurrentFlatLipschitzPushforward.laws R h2 m N q
  (U m) (U N) (hU m) (hU N) Psi hImage hLocal T hT).1.
Variables (theta beta : X m->R) (B : set (X m)) (b c : R) (z : X n).
Local Notation w := (fun x=>theta x*beta x).
Local Notation rho := (fun v=>w (join (z,v))).
Local Notation xi := (fun x=>w x*:exterior_reindex (addnC n k) (top m)).
Hypotheses (hPositive : (0<m)%N) (hb : 0<=b) (hc : 0<=c)
  (hTheta : is_borel_function (fun x : IT m=>(theta x:real_line_metric R)))
  (hBeta : continuous (fun x : IT m=>(beta x:real_line_metric R)))
  (hThetaBound : forall x, `|theta x|<=b) (hBetaBound : forall x,`|beta x|<=c)
  (hOff : forall x, ~smooth_compact_carrier K x -> beta x=0)
  (hConst : forall x, ~B x -> beta x!=0 -> exists O : set (IT m),
    open O /\ O x /\ forall y, O y -> theta y=theta x)
  (hNull : Leb k [set v | B (join (z,v))]=0%E).
Variable T : C m d.
Hypothesis hT : @is_current_rectifiable_source R h2 m d (U m) (hU m) xi T.
Local Notation VN := (@current_vector_mass R h2 m d).

(** Source for [slice_transverse_chart_slice]: the exact slice
    at the designated level of the compact chart piece in
    Federer 4.3.11, p. 449, with its coordinate fibre integral. *)
Theorem slice_transverse_chart_slice :
  exists (hT0 : Flat m d T) (S : C N k),
    Flat N k S /\
    @is_map_slice_at R h2 N n k (U N) (hU N) f hf (Push d T hT0) (hPush d T hT0) z S /\
    forall psi : Dt N k, is_measure_integral (Leb k) (real_total_integrand
      (fun v=>rho v*pairing
        (exterior_power_map (hom_as_linear (hom_comp (J (join (z,v))) j)) k (top k))
        (tv N k psi (Psi (join (z,v)))))) (cv N k S psi)%:E.
Proof.
have [hT0 [P [hP [hTK [hPK [hAt hAction]]]]]] := @slice_transverse_coordinate R h2 n k K theta beta B b c z
  hPositive hb hc hTheta hBeta hThetaBound hBetaBound hOff hConst hNull hp T hT.
have [hXi _] := @slice_transverse_coordinate_fields R h2 n k K theta beta B b c z
  hPositive hb hc hTheta hBeta hThetaBound hBetaBound hOff hConst hNull.
have eH : @hausdorff_measure R (IT m) d = Leb m.
  rewrite (addnC k n); by apply: funext=> A; exact: (euclidean_hausdorff_spherical_lebesgue A).1.
have hMeas0 := current_rectifiable_field_measurable hXi.
have [M0 hM0] := current_rectifiable_field_summable hXi.
rewrite eH in hMeas0 hM0.
have hLebAction : @is_current_density_action R h2 m d (Leb m) xi T.
  move=> psi; have h := hT psi; by rewrite eH in h.
have hTM : (@CurrentMass.value R h2 m d (U m) (hU m) T< +oo)%E.
  exact: (le_lt_trans (@current_total_density_mass_bound R h2 m d (U m) (hU m) (Leb m)
    (euclidean_lebesgue_is_measure R m) xi T M0%:E hM0 hLebAction) (ltry M0)).
pose hTR := @current_finite_mass_representation R h2 m d (U m) (hU m) T hTM.
have hSp := @current_support_compact_bound R h2 m d (U m) (hU m) K T hTK.
have hLebF := @current_summable_density_locally_integrable R h2 m d (Leb m)
  (euclidean_lebesgue_is_measure R m) (@euclidean_distribution_measure_open R m) xi _ hMeas0 hM0.
have hV := @slice_transverse_compact_density_variation R h2 m d xi T hTR hLebF hLebAction hSp
  (ex_intro _ M0 hM0).
pose C0 := b*c+1.
have hC0 : 0<C0 := ltr_wpDl (mulr_ge0 hb hc) ltr01.
have hDom A : (@CurrentOpenAmbientVariation.value R h2 m d (U m) (hU m) T hTR A<=C0%:E*Leb m A)%E.
  rewrite hV.
  have hD := real_finite_density_total_laws (measure_with_density_laws (Leb m)
    (real_total_integrand (fun x=>VN (xi x)))).
  apply: (@nonnegative_density_set_upper_bound R (XT m) (Leb m) _ (euclidean_lebesgue_is_measure R m)
    (fun x=>(VN (xi x))%:E) A C0
    (borel_regular_is_regular (euclidean_lebesgue_is_measure R m) (@euclidean_lebesgue_borel_regular R m))
    hD hC0)=> x _.
  rewrite lee_fin /xi -(linZ (exterior_reindex_linear (addnC n k)))
    (@current_vector_mass_reindex R h2 m m d (addnC n k))
    (real_seminorm_scale (@current_vector_mass_real_norm R h2 m m).1)
    (@euclidean_top_current_vector_mass_one R h2 m) mulr1 normrM.
  have hSmall : b*c<=C0 by rewrite /C0 lerDl.
  exact: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) (hThetaBound x) (hBetaBound x)) hSmall).
have [K0 hT0K] := hT0.
have [K1 [hK1W hT1K]] := @flat_current_compact_index_neighbourhood R h2 m d (U m) W (hU m) hW K0 T hT0K
  (subset_trans hTK hKW).
pose L0 := smooth_compact_union K1 K.
have hL0W : smooth_compact_carrier L0 `<=` W.
  by move=> x [hx|hx]; [exact: hK1W x hx|exact: hKW x hx].
have hK1L : smooth_compact_carrier K1 `<=` smooth_compact_carrier L0 by move=> x hx; left.
have hKL : smooth_compact_carrier K `<=` smooth_compact_carrier L0 by move=> x hx; right.
have hTL := @flat_current_compact_monotone R h2 m d (U m) (hU m) K1 L0 hK1L T hT1K.
pose hTF := (ex_intro _ L0 hTL : Flat m d T).
have hAt0 := @map_slice_at_proof_independent R h2 m n (U m) (hU m) p hp k T hT0 hTF z P hAt.
pose L1 := @current_compact_index_in_open R m (U m) W L0 hL0W.
have hL1 := @flat_current_open_restriction R h2 m d (U m) W (hU m) hW hWU L0 hL0W T hTL.
have hLipL : @is_metric_lipschitz R (XT m) (XT n) (smooth_compact_carrier L0) p.
  have [v [hv hvB]] := hPLip.
  exists v; split; first exact: hv.
  exact: (@metric_lipschitz_bound_restrict R (XT m) (XT n) (U m) (smooth_compact_carrier L0)
    p v (fun _ _=>Logic.I) hvB).
have [L hLeast] := @least_metric_lipschitz_constant_exists R (XT m) (XT n) (smooth_compact_carrier L0) p hLipL.
have [ha [hMP hQ]] := @slice_transverse_coordinate_ball_caps R h2 n k L0 T hTL hTM hTR hp
  L C0 z hLeast (ltW hC0) (fun A _=>hDom A) P hAt0.
have hAtP := @slice_transverse_coordinate_push R h2 m N n k W (U N) hW (hU N) p Psi f hp hImage hLocal
  (ex_intro _ J hPsi) hf hAgree L1 T P hTF hP (subset_trans hTK hKL) (subset_trans hPK hKL)
  hL1 z _ 1 ha ltr01 hMP (fun r hr _=>(@hQ r hr).1) (fun r hr _=>(@hQ r hr).2) hAt0.
exists hTF,(Push k P hP); split; first exact: (hPush k P hP).
split; first exact: hAtP.
have [Kf [hMeas [hSum hOffF]]] := @slice_transverse_coordinate_fibre_data R h2 n k K theta beta B b c z
  hPositive hb hc hTheta hBeta hThetaBound hBetaBound hOff hConst hNull.
move=> psi.
exact: (@slice_transverse_vertical_transport R h2 n k N rho z Kf hMeas hSum hOffF
  Psi J hLip hPsi P hP hAction psi).
Qed.
End ChartSlice.
