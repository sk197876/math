(** Federer (1969), 4.1.28, p. 385:
    one unsigned compact characteristic chart in
    positive degree has the literal original
    integer tangent-density representation. Use the
    actual full-fibre area density of 4.1.25,
    then trim its carrier into the actual support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient ExtendedRealOrderTopology
  Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace AlternatingPairing CurrentCoefficientNorms CurrentSpaces CurrentOpenRestriction
  CurrentSupportGeometry SmoothCompactSet LipschitzUP LipschitzBasic
  CompactSummableMultivectors CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CurrentLipschitzLebesgueActionDensity CurrentFlatLipschitzPushforwardSealed
  CurrentAreaNormalisedImageSealed CurrentAreaFibreDensitySealed
  CurrentAreaFibreDensitySummable CurrentLipschitzHausdorffAction CurrentLipschitzAreaGeometry
  CurrentIntegerSourceAreaDensity UnsignedCurrentChartUP UnsignedChartAmbientOmega
  UnsignedCharacteristicAreaCarrier PartialCurrentCarrierAction IntegerAreaDensitySupportCarrier
  RectifiableCurrentCharacterisationUP RectifiableSetUP HausdorffMeasure
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP
  MeasureApproximateTangentUP MeasureIntegralUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  PartialFunctionExtensionUP PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [unsigned_chart_integer_tangent_density]: the
    one-chart integer multiplicity step used in
    (3) implies (4) of 4.1.28,
    p. 385. Carrier, summability, representation,
    positive integer length and the actual tangent
    of H^m restricted to B are all
    derived from the original chart. *)
Theorem unsigned_chart_integer_tangent_density
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (Q : @current_space R h2 n U hU m) :
  (0<m)%N -> @is_unsigned_current_chart R h2 n m U hU Q ->
  @is_integer_tangent_density_current R h2 n m U hU Q.
Proof.
move=> hM hChart.
have hCompact := @unsigned_current_chart_compact_support R h2 n m U hU Q hChart.
have [A [hA [xi [f [hLip [hRaw [hImage hValue]]]]]]] :=
  @unsigned_current_chart_ambient_omega R h2 n m U hU Q hChart.
pose X := R_n R m.
pose Y := R_n R n.
pose V := exterior_power Y m.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose NY := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R n).
pose FullX := fun _ : X => True.
pose FullY := fun _ : Y => True.
pose hX := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose hY := fun (y : Y) (_ : True) => norm_full_domain_interior NY y.
pose H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose raw := @compact_summable_multivector_ambient_value R h2 m m FullX hX xi.
pose K := @compact_summable_multivector_ambient_support R h2 m m FullX hX xi.
pose W := f @` K.
have [_ [hW [hRectW hWU]]] := @unsigned_characteristic_area_carrier
  R h2 m n A xi hRaw f hLip U hImage.
pose Source := @compact_summable_multivector_current R h2 m m FullX hX xi.
pose hFlat := @current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX xi.
pose Image := @CurrentFlatLipschitzPushforward.value R h2 m n m FullX FullY hX hY f
  (fun _ _ => Logic.I) (@metric_lipschitz_is_local R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f hLip) Source hFlat.
pose u := @CurrentAreaNormalisedImage.value R m n f raw.
pose eta := @CurrentAreaFibreDensity.value R h2 X n m f u.
pose w := @PartialFunctionExtension.value Y V eta 0%R.
have hExtension := @PartialFunctionExtension.laws Y V eta 0%R.
have hEtaLp := @current_area_fibre_density_lone R h2 m n xi f hLip.
have hAreaAction := @current_lipschitz_hausdorff_action R h2 m n xi f hLip w hExtension.
have hGeometry := @current_lipschitz_area_geometry R h2 m n xi f hLip.
have hOff : measure_almost_everywhere H [set y | exists v : V,
    partial_function_graph eta y v /\ (~W y -> v=0)].
  apply: (measure_almost_everywhere_mono hH _ hGeometry)=> y [v [hV [_ [hZero _]]]].
  exists v; by split.
have [hCarrierLp hCarrierAction] := @partial_current_carrier_action R h2 n m H hH W hW
  eta w U hU Image hEtaLp hExtension hOff hAreaAction.
have hAction : forall phi : @current_test_space R h2 n U hU m,
    is_measure_integral (measure_restrict H W)
      (partial_function_source_postcompose eta (fun y v =>
        ((pairing v (@current_test_value R h2 n U hU m phi y))%:E : extended_real_line R)))
      (@current_value R h2 n U hU m Q phi)%:E.
  move=> phi; have h := hCarrierAction phi.
  by rewrite hValue in h.
have hSourceInteger := @unsigned_characteristic_source_integer R h2 m A xi hRaw.
have hInteger := @current_integer_source_area_density R h2 m n xi f hLip hSourceInteger.
have hGood : measure_almost_everywhere_on H W [set y | exists v : V,
    partial_function_graph eta y v /\ simple v /\
    (v!=0 -> exists q : nat, (0<q)%N /\
      exterior_norm h2 (@euclidean_inner_productP R n) v=q%:R /\
      measure_approximate_tangent_cone hNY (measure_restrict H W) m y=
        [set z | FedererSimple.T v z])].
  apply: (measure_almost_everywhere_on_implication H W _).2.
  apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH hGeometry hInteger))
    => y [[v [hV [hSimple [_ hAt]]]] [v0 [hV0 hIntegerAt]]] _.
  have hSame : v0=v := partial_function_single_valued hV0 hV.
  rewrite hSame in hIntegerAt.
  exists v; split; first exact: hV.
  split; first exact: hSimple hM.
  move=> hNonzero; have [q [hQ hNorm]] := hIntegerAt hNonzero.
  exists q; split; first exact: hQ.
  split; first exact: hNorm.
  exact: (hAt hNonzero).1.
exact: (@integer_area_density_support_carrier R h2 n m U hU Q hCompact
  W hW hRectW hWU eta hCarrierLp hAction hGood).
Qed.
