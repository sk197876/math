(** Federer (1969), 4.3.11, p. 448: the integral flat replacement
    in 4.3.9(3), pp. 445–446, with the printed ordinary integral
    on the left and the two time integrals on the right. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentDegreeTransport CurrentDegreeTransportIdentity
  NormalCurrentsUP NormalCurrentBoundary NormalCurrentFiniteMass FlatCurrentsUP
  CurrentSupportGeometry CurrentFiniteMassRepresentation CurrentDomain
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions RectifiableCurrentApproximationUP
  LipschitzUP LipschitzBasic LipschitzConstantSealed OpenLocalLipschitzCompact
  EuclideanLebesgueDimensions EuclideanLebesgueRegularity LebesgueScalarMeasure RealMetricBackground
  EuclideanBlockLinearMaps InnerOwnNormTopology
  MeasureUP MeasureBasic MeasureDerivationContext BorelRegularMeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureNonnegativeIntegral
  MeasureIntegralUniqueness MeasureIntegralBounds MeasureSubsetIntegral TopologicalBorel
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  ExtendedRealOrderTopology MeasurableFunctionUP MeasurableZeroExtension SummableRealFunctionUP
  CurrentHomotopyUP CurrentAffineHomotopySealed
  MapSliceDefinition MapSliceContinuity SlicePropertiesFlat SliceTimeDegreeTransport
  SliceTimeProducts SliceTimeAffineMeasure SliceTimeProductMeasures
  SliceIntegralGauge SliceIntegralTimeGauge SliceIntegralGaugeMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralTimeIntegral.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation d := (k+j)%N.
Local Notation m := (d.+1).
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation CT := (current_domain R N.+1 V).
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation FlatX d := (@is_flat_current R h2 N d U hU).
Local Notation SptX d := (@current_support R h2 N U hU d).
Local Notation Bx d := (@current_boundary R h2 N d U hU).
Local Notation TrX a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation I := ([set t : real_line_metric R | t \in `[(0:R),1]]).
Variable K : smooth_compact_set (hNrm N) U.
Variable T : CX m.
Hypothesis hTI : @is_integral_current_supported_in R h2 N U hU m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
Local Notation BT := (Bx d T).
Let hBTNormal := @normal_current_boundary R h2 N U hU d T hTN.1.
Let hBTSupport : SptX d BT `<=` smooth_compact_carrier K.
Proof. by move=> x hx; apply: hTN.2; exact: (@current_boundary_support_subset R h2 N d U hU T x hx). Qed.
Let hBTK : @is_flat_current_supported_in R h2 N d U hU K BT :=
  @map_slice_normal_flat R h2 N U hU d K BT (conj hBTNormal hBTSupport).
Let hTK : @is_flat_current_supported_in R h2 N m U hU K T :=
  @map_slice_normal_flat R h2 N U hU m K T hTN.
Let hTFin := (@normal_current_is_flat_finite_mass R h2 N m U hU T hTN.1).2.
Let hBTFin := (@normal_current_is_flat_finite_mass R h2 N d U hU BT hBTNormal).2.
Local Notation TBook := (TrX m (k+n) eBook T).
Let hTkBook := @slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T hTK.
Let hTFBook : FlatX (k+n) TBook := ex_intro _ K hTkBook.
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Variables f g : X -> Y.
Hypotheses (hF : @is_locally_metric_lipschitz R (M N) (M n) U f)
  (hG : @is_locally_metric_lipschitz R (M N) (M n) U g).
Let hFBound := @norm_open_local_lipschitz_compact R X Y (Nrm N) (Nrm n) (hNrm N) (hNrm n)
  U f (smooth_compact_carrier K) hU hF (smooth_compact_is_compact K) (smooth_compact_in_domain K).
Let hGBound := @norm_open_local_lipschitz_compact R X Y (Nrm N) (Nrm n) (hNrm N) (hNrm n)
  U g (smooth_compact_carrier K) hU hG (smooth_compact_is_compact K) (smooth_compact_in_domain K).
Local Notation LF := (LipschitzConstant.value hFBound).
Local Notation LG := (LipschitzConstant.value hGBound).
Local Notation L := (Num.max LF LG).
Let hLF := (LipschitzConstant.laws hFBound).
Let hLG := (LipschitzConstant.laws hGBound).
Let hL0 : 0 <= L.
Proof. apply: le_trans (least_metric_lipschitz_bound hLF).1 _; by rewrite le_max lexx. Qed.
Local Notation h := (@CurrentAffineHomotopy.value R N n f g).
Local Notation ST u hu y := (@map_slice R h2 N n k U hU u hu TBook hTFBook y).
Local Notation Diff y := (ST g hG y - ST f hF y).
Local Notation MuT := (@slice_time_affine_measure R h2 N n m j U hU T hTFin f g L).
Local Notation MuB := (@slice_time_affine_measure R h2 N n d j U hU BT hBTFin f g L).

(** Source for [federer_4_3_11_integral_homotopy_iterated]: the
    integral flat replacement in 4.3.11, p. 448. The ordinary
    integral uses its nonnegative measurable integrand by 2.4.4(2),
    p. 82, and the time factors use 2.6.2(3), pp. 115–117. *)
Theorem federer_4_3_11_integral_homotopy_iterated (B : set (M n)) (hB : borel_set B) :
  let w := real_total_integrand (fun z : CT =>
    if pselect (B (h (set_val z))) then Nrm n (g (q (set_val z))-f (q (set_val z))) * L^+j else 0) in
  exists a b c : R,
    is_measure_subset_integral Leb B (partial_function_total (fun y : M n => Gauge (Diff y))) a%:E /\
    is_measure_subset_integral L1 I (@slice_time_iterated_scalar_integrand R h2 N m U hU T
      (@current_finite_mass_representation R h2 N m U hU T hTFin) w) b%:E /\
    is_measure_subset_integral L1 I (@slice_time_iterated_scalar_integrand R h2 N d U hU BT
      (@current_finite_mass_representation R h2 N d U hU BT hBTFin) w) c%:E /\
    a <= b+c.
Proof.
move=> w.
have hUpper := @federer_4_3_11_integral_homotopy R h2 N j k U hU K T hTI f g hF hG B hB.
have hRect m0 m1 (e0 : m0=m1) (S : CX m0) :
  @is_rectifiable_current_supported_in R h2 N m0 U hU K S ->
  @is_rectifiable_current_supported_in R h2 N m1 U hU K (TrX m0 m1 e0 S).
  by case: m1 / e0; rewrite current_degree_transport_identity.
have hBook := @hRect m (k+n) eBook T (integral_current_is_rectifiable_supported hTI).
have hMeas := @slice_integral_gauge_difference_measurable R h2 N n k U hU K f g hF hG
  LF LG hLF hLG TBook hTFBook hBook.
have hBI := (@inner_own_norm_borel_iff R Y _ (@euclidean_inner_productP R n) B).2 hB.
have hLebB := @borel_regular_borel_measurable R
  [the topologicalType of inner_metric_space (@euclidean_inner_productP R n)]
  Leb hLeb (euclidean_lebesgue_borel_regular R n) B hBI.
pose u := partial_function_zero_extension (0 : extended_real_line R) B
  (partial_function_total (fun y : M n => Gauge (Diff y))).
have hMeasU := @measurable_zero_extension R (M n) (extended_real_line R) Leb hLeb 0%E B _ hLebB hMeas.
have hU0 : measure_almost_everywhere Leb (partial_extended_nonnegative_locus u).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> y _.
  case: (pselect (B y))=> hBy.
  - exists (Gauge (Diff y)); split.
    + by rewrite /u partial_function_zero_extension_on.
    exact: (@slice_integral_gauge_nonnegative R h2 N k U hU K _).
  exists 0%E; split; last exact: lexx.
  by rewrite /u partial_function_zero_extension_off.
have [hInt h0] := @nonnegative_measurable_function_integral R (M n) Leb hLeb u hMeasU hU0.
have hVal := @measure_upper_integral_unique R (M n) Leb u _ _
  (measure_upper_integral_specification Leb u) hInt.2.1.
have hMT := @slice_time_affine_measure_derivation R h2 N n m j U hU K T hTK hTFin f g hF hG L hL0.
have hMB := @slice_time_affine_measure_derivation R h2 N n d j U hU K BT hBTK hBTFin f g hF hG L hL0.
have hTfin := le_lt_trans (measure_mono (derivation_measure_law hMT) (subsetT B))
  (@slice_time_affine_measure_finite R h2 N n m j U hU K T hTK hTFin f g hF hG L hL0).
have hBfin := le_lt_trans (measure_mono (derivation_measure_law hMB) (subsetT B))
  (@slice_time_affine_measure_finite R h2 N n d j U hU K BT hBTK hBTFin f g hF hG L hL0).
have hTnum : MuT B \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative (derivation_measure_law hMT) _)).
have hBnum : MuB B \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative (derivation_measure_law hMB) _)).
have hBound : (measure_lower_integral Leb u <= MuT B + MuB B)%E.
  by rewrite -hVal; exact: hUpper.
have hFin : (measure_lower_integral Leb u < +oo)%E := le_lt_trans hBound (lte_add_pinfty hTfin hBfin).
have hNum : measure_lower_integral Leb u \is a fin_num by rewrite (ge0_fin_numE h0).
exists (fine (measure_lower_integral Leb u)), (fine (MuT B)), (fine (MuB B)).
rewrite !fineK //; split; first exact: hInt.
split; first exact: (@slice_time_affine_measure_fubini R h2 N n m j U hU T hTFin f g hF hG L hL0 B hB).
split; first exact: (@slice_time_affine_measure_fubini R h2 N n d j U hU BT hBTFin f g hF hG L hL0 B hB).
by rewrite -lee_fin EFinD !fineK.
Qed.
End SliceIntegralTimeIntegral.
