(** Federer (1969), 4.3.11, p. 448: replace the ordinary flat norm
    in the affine comparison of 4.3.9(3), pp. 445–446, by the integral
    flat gauge. The residual and filling use exactly the two terms
    of the original sliced homotopy. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormRegularity
  ExtendedRealOrderTopology
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  CurrentDomain CurrentSpaces CurrentCartesianDomain CurrentCartesianPointInclusion
  CurrentHomotopyUP CurrentHomotopyDomain CurrentCompactTimeCylinder CurrentFlatTimeCylinder
  CurrentAffineHomotopySealed CurrentAffineHomotopyUP CurrentAffineHomotopyLocalLipschitz
  CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentBoundary CurrentBoundarySupport NormalCurrentsUP
  NormalCurrentBoundary IntegralCurrentUnionInclusions CurrentMassSealed CurrentMassBasic CurrentFiniteMassRepresentation
  CurrentFlatNorm CurrentFlatDualSeminormBasic FlatCurrentSpaces CurrentSliceFlatLength
  FlatCurrentsUP FlatCurrentFinite FlatCurrentBoundary FlatCurrentUnion LinearSubspaceRepresentationUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary
  LipschitzUP LipschitzConstant LipschitzConstantSealed OpenLocalLipschitzCompact
  SmoothCompactSet
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDerivationContext
  BorelRegularMeasureUP TopologicalBorel MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness MeasureNonnegativeFiniteIntegral MeasureUpperIntegralNonnegative
  MeasureIntegralBounds MeasurableAlmostModification MeasurableTotalBasic
  MeasurableFunctionUP MeasurableZeroExtension
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci SummableRealFunctionUP
  MapSliceDefinition MapSliceContinuity SlicePropertiesFlat LebesgueScalarMeasure RealMetricBackground
  SliceTimeProducts SliceTimeFormula SliceTimeDegreeTransport SliceTimeAffineMeasure
  SliceTimeAffineSliceMass SliceTimeEndpointBounds SliceTimeEndpointNorm SliceTimeProductMeasures
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentApproximationUP RectifiableCurrentBasic RectifiableCurrentNegate
  RectifiableCurrentPushforward CurrentLipschitzCompactImage
  IntegralFlatSizeUP IntegralFlatSizeSealed
  SliceIntegralGauge SliceIntegralTimeProduct SliceIntegralExactSlices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceIntegralTimeGauge.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation d := (k+j)%N.
Local Notation m := (d.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CT := (current_domain R N.+1 V).
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation CZ d := (@current_space R h2 N.+1 V hV d).
Local Notation FlatX d := (@is_flat_current R h2 N d U hU).
Local Notation FlatZ d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation MX d := (@CurrentMass.value R h2 N d U hU).
Local Notation SptX d := (@current_support R h2 N U hU d).
Local Notation SptZ d := (@current_support R h2 N.+1 V hV d).
Local Notation Bx d := (@current_boundary R h2 N d U hU).
Local Notation Bz d := (@current_boundary R h2 N.+1 d V hV).
Local Notation TrX a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation TrZ a b e := (@current_degree_transport R h2 N.+1 V hV a b e).
Local Notation eBook := (esym (addnS k j)).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation hq := (@slice_time_projection_image R N U).
Local Notation hqL := (@slice_time_projection_local R N U hU).
Local Notation Project d S hS := (@slice_time_projected_current R h2 N U hU d S hS).
Local Notation Total d S := (@slice_time_total_projection R h2 N d U hU S).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_integral_time_product_transport]: equal natural
    degrees preserve the original product in Federer 4.1.8,
    p. 360, used in both terms of 4.3.9 (1), p. 445. *)
Local Lemma slice_integral_time_product_transport a b (e0 : a=b) (T0 : CX a) :
  TrZ a.+1 b.+1 (congr1 succn e0) (slice_time_product T0) =
    slice_time_product (TrX a b e0 T0).
Proof. by case: b / e0; rewrite !current_degree_transport_identity. Qed.
(** Source for [slice_integral_time_edge_transport]: supporting step for the
    time-product identity in Federer 4.3.9(1), p. 445, with the integral flat
    size of 4.3.11, p. 448. *)
Local Lemma slice_integral_time_edge_transport a b (e0 : a.+1=b) (T0 : CX a.+1) :
  TrZ a.+1 b e0 (slice_time_product (Bx a T0)) =
    slice_time_boundary_product (TrX a.+1 b e0 T0).
Proof. by case: b / e0; rewrite !current_degree_transport_identity. Qed.

Variable K : smooth_compact_set (hNrm N) U.
Variable T : CX m.
Hypothesis hTI : @is_integral_current_supported_in R h2 N U hU m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
Local Notation BT := (Bx d T).
Let hBTNormal := @normal_current_boundary R h2 N U hU d T hTN.1.
Let hBTSupport : SptX d BT `<=` smooth_compact_carrier K.
Proof.
by move=> x hx; apply: hTN.2; exact: (@current_boundary_support_subset R h2 N d U hU T x hx).
Qed.
Let hBTK : @is_flat_current_supported_in R h2 N d U hU K BT :=
  @map_slice_normal_flat R h2 N U hU d K BT (conj hBTNormal hBTSupport).
Let hTK : @is_flat_current_supported_in R h2 N m U hU K T :=
  @map_slice_normal_flat R h2 N U hU m K T hTN.
Let hTF : FlatX m T := ex_intro _ K hTK.
Let hBTF : FlatX d BT := ex_intro _ K hBTK.
Let hTFin := (@normal_current_is_flat_finite_mass R h2 N m U hU T hTN.1).2.
Let hBTFin := (@normal_current_is_flat_finite_mass R h2 N d U hU BT hBTNormal).2.
Local Notation TBook := (TrX m (k+n) eBook T).
Let hTkBook := @slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T hTK.
Let hTFBook : FlatX (k+n) TBook := ex_intro _ K hTkBook.
Local Notation KC := (@current_compact_time_cylinder R N setT U (slice_time_full_interval R) K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation RectZ p := (@is_rectifiable_current_supported_in R h2 N.+1 p V hV KC).
Local Notation RectX p := (@is_rectifiable_current_supported_in R h2 N p U hU K).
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
Proof.
have hLe : LF <= L by rewrite le_max lexx.
exact: le_trans (least_metric_lipschitz_bound hLF).1 hLe.
Qed.
Let hLKf : @is_metric_lipschitz_bound R (M N) (M n) (smooth_compact_carrier K) f L.
Proof.
split; first exact: hL0.
move=> x y hx hy.
apply: (le_trans ((least_metric_lipschitz_bound hLF).2 x y hx hy)).
by apply: ler_wpM2r; [exact: mdist_ge0|rewrite le_max lexx].
Qed.
Let hLKg : @is_metric_lipschitz_bound R (M N) (M n) (smooth_compact_carrier K) g L.
Proof.
split; first exact: hL0.
move=> x y hx hy.
apply: (le_trans ((least_metric_lipschitz_bound hLG).2 x y hx hy)).
by apply: ler_wpM2r; [exact: mdist_ge0|rewrite le_max lexx orbT].
Qed.
Local Notation h := (@CurrentAffineHomotopy.value R N n f g).
Let hL := @current_affine_homotopy_locally_lipschitz R N n f g setT
  (slice_time_full_interval R) U hU hF hG.
Local Notation ST u hu y := (@map_slice R h2 N n k U hU u hu TBook hTFBook y).
Local Notation Diff y := (ST g hG y - ST f hF y).
Local Notation W0 := (slice_time_product T).
Local Notation E0 := (slice_time_product BT).
Local Notation eT := (etrans (congr1 succn (addnC k j)) (esym (addnS j k))).
Local Notation eW := (slice_time_product_slice_degree eT).
Local Notation eE := (slice_time_product_slice_degree (addnC k j)).
Local Notation W := (TrZ m.+1 (k.+1+n) eW W0).
Local Notation E := (TrZ m (k+n) eE E0).
Let hWF := @slice_time_flat_transport R h2 N.+1 V hV m.+1 (k.+1+n) eW W0
  (@slice_time_product_flat R h2 N U hU m T hTF).
Let hEF := @slice_time_flat_transport R h2 N.+1 V hV m (k+n) eE E0
  (@slice_time_product_flat R h2 N U hU d BT hBTF).
Local Notation WS y := (@map_slice R h2 N.+1 n k.+1 V hV h hL W hWF y).
Local Notation ES y := (@map_slice R h2 N.+1 n k V hV h hL E hEF y).
Local Notation MuT := (@slice_time_affine_measure R h2 N n m j U hU T hTFin f g L).
Local Notation MuB := (@slice_time_affine_measure R h2 N n d j U hU BT hBTFin f g L).

(** Source for [slice_integral_time_slices]: the two original products
    in 4.3.9(1), p. 445, have same-index rectifiable slices. Use the
    mass closure of 4.1.24, pp. 380–382, and 4.3.2(2), pp. 438–439. *)
Local Lemma slice_integral_time_slices :
  measure_almost_everywhere Leb [set y : M n |
    RectZ k.+1 (WS y) /\ RectZ k (ES y)].
Proof.
have hTr a b (e0 : a=b) (Q : CZ a) : RectZ a Q -> RectZ b (TrZ a b e0 Q).
  by case: b / e0; rewrite current_degree_transport_identity.
have hTR := @integral_current_is_rectifiable_supported R h2 N U hU K m T hTI.
have hBR := @integral_current_is_rectifiable_supported R h2 N U hU K d BT
  (@integral_current_boundary_supported R h2 N U hU K d T hTI).
have hWR := hTr m.+1 _ eW W0
  (@slice_integral_time_product_supported R h2 setT (slice_time_full_interval R)
    N m U hU K T hTR).
have hER := hTr m _ eE E0
  (@slice_integral_time_product_supported R h2 setT (slice_time_full_interval R)
    N d U hU K BT hBR).
have hLKC := @norm_open_local_lipschitz_compact R Z Y (Nrm N.+1) (Nrm n)
  (hNrm N.+1) (hNrm n) V h (smooth_compact_carrier KC) hV hL
  (smooth_compact_is_compact KC) (smooth_compact_in_domain KC).
have hW := @slice_rectifiable_exact_index R h2 N.+1 n k.+1 V hV h hL KC _
  (LipschitzConstant.laws hLKC) W hWF hWR.
have hE := @slice_rectifiable_exact_index R h2 N.+1 n k V hV h hL KC _
  (LipschitzConstant.laws hLKC) E hEF hER.
by apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hW hE))
  => y [[_ hw] [_ he]].
Qed.

(** Source for [slice_integral_time_endpoint_bound]: the residual and
    filling of 4.3.9(1), p. 445, are the two rectifiable terms in the
    infimum of 4.1.24, p. 382, as specified by 4.3.11, p. 448. *)
Local Lemma slice_integral_time_endpoint_bound :
  measure_almost_everywhere Leb [set y : M n |
    (Gauge (Diff y) <= MX k (Total k (ES y)) + MX k.+1 (Total k.+1 (WS y)))%E].
Proof.
pose hWhole := @slice_time_product_flat R h2 N U hU (k+n) TBook hTFBook.
pose hEdge := @slice_time_boundary_product_flat R h2 N U hU (k+n) TBook hTFBook.
have hMain := @federer_4_3_9_1 R h2 N n U hU h hL k K TBook hTkBook hTFBook.
have eW' : eW = congr1 succn eBook := Prop_irrelevance _ _.
have eE' : eE = eBook := Prop_irrelevance _ _.
have hWeq : W = slice_time_product TBook by rewrite eW' slice_integral_time_product_transport.
have hEeq : E = slice_time_boundary_product TBook by rewrite eE' slice_integral_time_edge_transport.
have hSh k0 (S T0 : CZ (k0+n)) (hS : FlatZ (k0+n) S) (hT0 : FlatZ (k0+n) T0) y :
    S = T0 -> @map_slice R h2 N.+1 n k0 V hV h hL S hS y =
      @map_slice R h2 N.+1 n k0 V hV h hL T0 hT0 y.
  by move=> he; subst T0; rewrite (Prop_irrelevance hS hT0).
pose ht (t : R) x := h (@current_cartesian_point_inclusion R 1 N (@euclidean_one_embed R t) x).
have hStart : ht 0 = f.
  by apply: funext=> x; exact: (current_affine_homotopy_start (CurrentAffineHomotopy.laws f g)).
have hEnd : ht 1 = g.
  by apply: funext=> x; exact: (current_affine_homotopy_end (CurrentAffineHomotopy.laws f g)).
have hSt (u w : X -> Y)
    (hu : @is_locally_metric_lipschitz R (M N) (M n) U u)
    (hw : @is_locally_metric_lipschitz R (M N) (M n) U w) y :
  u = w -> ST u hu y = ST w hw y.
  by move=> he; subst w; rewrite (Prop_irrelevance hu hw).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hMain slice_integral_time_slices)).
move=> y [[hSum hY] [hWr hEr]].
have hWy := rectifiable_current_flat_supported hWr.
have hEy := rectifiable_current_flat_supported hEr.
have hW' := hSh k.+1 _ _ hWF hWhole y hWeq.
have hE' := hSh k _ _ hEF hEdge y hEeq.
move: hSum hY; rewrite -hW' -hE'=> hSum hY.
rewrite (hSt _ _ _ hG y hEnd) (hSt _ _ _ hF y hStart) in hY.
have hWg : FlatZ k.+1 (WS y) := ex_intro _ KC hWy.
have hEg : FlatZ k (ES y) := ex_intro _ KC hEy.
have hBWg : FlatZ k (Bz k (WS y)) :=
  ex_intro _ KC (@flat_current_boundary_supported R h2 N.+1 k V hV KC (WS y) hWy).
have hLW := @current_flat_lipschitz_pushforward_boundary R h2 N.+1 N k V U hV hU
  q hq hqL (WS y) hWg hBWg.
have hLin := @current_flat_lipschitz_pushforward_linear R h2 N.+1 N k V U hV hU
  q hq hqL ((-1:R)^+n) (Bz k (WS y)) (ES y) hBWg hEg.
have hLinEq : (-1:R)^+n *: Bz k (WS y) + ES y = ES y + (-1:R)^+n *: Bz k (WS y)
  by rewrite addrC.
pose hLinProof := @flat_current_linear_combination R h2 N.+1 k V hV
  ((-1:R)^+n) _ _ hBWg hEg.
have hReorder := @current_flat_lipschitz_pushforward_congruence R h2 N.+1 N k V U hV hU
  q hq hqL _ _ hLinProof hSum hLinEq.
rewrite /slice_time_projected_current -hReorder hLin [in RHS]addrC -hLW in hY.
have hTotalE : Total k (ES y) = Project k (ES y) hEg.
  rewrite /slice_time_total_projection; case: pselect=> [hE|hE].
  - by rewrite (Prop_irrelevance hE hEg).
  - by exfalso; exact: hE hEg.
have hTotalW : Total k.+1 (WS y) = Project k.+1 (WS y) hWg.
  rewrite /slice_time_total_projection; case: pselect=> [hW|hW].
  - by rewrite (Prop_irrelevance hW hWg).
  - by exfalso; exact: hW hWg.
pose JK := @current_lipschitz_compact_image R N.+1 N V U hV q hq hqL KC.
have hJK : smooth_compact_carrier JK `<=` smooth_compact_carrier K.
  rewrite /JK current_lipschitz_compact_image_carrier.
  by move=> x [z hz <-]; exact: hz.2.
have hER : RectX k (Project k (ES y) hEg).
  apply: (@rectifiable_current_compact_monotone R h2 N U hU JK K hJK k).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 N.+1 N k V U hV hU
    q hq hqL KC (ES y) hEg hEr).
have hWR : RectX k.+1 (Project k.+1 (WS y) hWg).
  apply: (@rectifiable_current_compact_monotone R h2 N U hU JK K hJK k.+1).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 N.+1 N k.+1 V U hV hU
    q hq hqL KC (WS y) hWg hWr).
pose Wp := Project k.+1 (WS y) hWg.
pose Ep := Project k (ES y) hEg.
have hSigned i : RectX k.+1 ((-1:R)^+i *: Wp).
  elim: i=> [|i hi]; first by rewrite expr0 scale1r.
  by rewrite exprS -scalerA scaleN1r; exact: rectifiable_current_negate.
have hCost i : MX k.+1 ((-1:R)^+i *: Wp) = MX k.+1 Wp.
  elim: i=> [|i hi]; first by rewrite expr0 scale1r.
  by rewrite exprS -scalerA scaleN1r current_mass_negate hi.
have hEq : Diff y = Ep + Bx k ((-1:R)^+n *: Wp).
  by rewrite (linZ (hom_linear (Bx k))) /Ep /Wp; exact: hY.
have hD : @is_integral_flat_current_supported_in R h2 N U hU k K (Diff y).
  exists Ep, ((-1:R)^+n *: Wp).
  exact: (conj hER (conj (hSigned n) hEq)).
have hSpec := @IntegralFlatSize.laws R h2 N k U hU K (Diff y) hD.
have hSmall := integral_flat_size_lower hSpec hER (hSigned n) hEq.
change (is_true (Gauge (Diff y) <= MX k (Total k (ES y)) + MX k.+1 (Total k.+1 (WS y)))%E).
rewrite (slice_integral_gauge_value hD) hTotalE hTotalW.
by rewrite hCost in hSmall.
Qed.

(** Source for [federer_4_3_11_integral_homotopy]: the integral-flat
    replacement in 4.3.11, p. 448, of the affine estimate of 4.3.9(3),
    pp. 445–446. The two masses, with their characteristic weights,
    dominate the upper integral as in 2.4.3(2),(6), pp. 81–82. *)
Theorem federer_4_3_11_integral_homotopy (B : set (M n)) (hB : borel_set B) :
  (measure_subset_upper_integral Leb B
    (partial_function_total (fun y : M n => Gauge (Diff y))) <= MuT B + MuB B)%E.
Proof.
have hMT := @slice_time_affine_measure_derivation R h2 N n m j U hU
  K T hTK hTFin f g hF hG L hL0.
have hMB := @slice_time_affine_measure_derivation R h2 N n d j U hU
  K BT hBTK hBTFin f g hF hG L hL0.
have hTAll := @slice_time_affine_measure_finite R h2 N n m j U hU
  K T hTK hTFin f g hF hG L hL0.
have hBAll := @slice_time_affine_measure_finite R h2 N n d j U hU
  K BT hBTK hBTFin f g hF hG L hL0.
have hTfinite := le_lt_trans (measure_mono (derivation_measure_law hMT) (subsetT B)) hTAll.
have hBfinite := le_lt_trans (measure_mono (derivation_measure_law hMB) (subsetT B)) hBAll.
have hWT := @slice_time_affine_slice_mass_upper R h2 N j k.+1 m eT
  U hU K T hTK hTFin f g hF hG L hLKf hLKg B hB.
have hWB := @slice_time_affine_slice_mass_upper R h2 N j k d (addnC k j)
  U hU K BT hBTK hBTFin f g hF hG L hLKf hLKg B hB.
have hUpper := @slice_time_subset_upper_add_bound R (M n) Leb hLeb B
  (fun y => Gauge (Diff y)) (fun y => MX k (Total k (ES y)))
  (fun y => MX k.+1 (Total k.+1 (WS y))) _ _
  (fun y => current_mass_nonnegative _) (fun y => current_mass_nonnegative _)
  hBfinite hTfinite slice_integral_time_endpoint_bound hWB hWT.
by rewrite addeC in hUpper.
Qed.
End SliceIntegralTimeGauge.
