(** Federer (1969), 4.3.16, pp. 455–456. A compact
    integral-flat germ can be cut inside an open neighbourhood
    of a prescribed compact set. The good scalar level is
    chosen by 4.3.6, p. 443, and the support is local by
    4.3.1, p. 437, and the scalar formula of 4.3.4, p. 441. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology
  NormRegularity NormRegularityOperations LipschitzUP NormLocalLipschitzScalarProduct
  NormOpenDomainLaws NormClassZeroTopology ScalarNormExtendedEmbedding RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanLebesgueDimensions EuclideanNoncenteredVitali EuclideanClosedBallGrowth
  RectifiableFibreImageConverse
  InnerNorm HilbertFormCompactness FiniteCoordinates CompactSupportFunctionUP
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed
  AlternatingForms AlternatingZero AlternatingProduct ScalarCoefficients ZeroFormScalarProduct
  SmoothTestEvaluation SmoothTestSpaces SmoothFunctionSupport CurrentTestFormProductLeftSupport
  CurrentDomain CurrentDomainRadonSigmaFinite CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentSupportGeometry
  CurrentSupportAgreement CurrentSupportLinearUnion CurrentSupportNegate CurrentScalarCompactFunction
  CurrentBoundary CurrentBoundarySupport CurrentTestExteriorDerivative CurrentTestExteriorPlateau
  SmoothCurrentExteriorDerivative CurrentContraction CurrentContractionSupport
  CurrentTestFormProduct CurrentScalarBoundaryContraction CurrentDegreeTransport
  CurrentIntegrationCriterion CurrentRepresentableSmoothProducts CurrentRepresentableDegreeTransport
  CurrentRepresentableLinear CurrentFiniteMassRepresentation CurrentMassBasic
  CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole CurrentRestrictionAlmostSets CurrentSlicesUP
  CurrentSliceCutoff CurrentSliceCutoffIntegral
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  RectifiableCurrentBasic IntegralCurrentClassesUP IntegralCurrentMonotone
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups TopologicalGroupUP
  AdmissibleDeformationRectifiableIndex NormalCurrentsUP FlatCurrentsUP FlatCurrentSpaces
  MapSliceDefinition MapSliceLocalFlat MapSliceSliceLaws SliceScalarTheorem SliceScalarRelative
  SliceScalarBallTrapezoid SliceIntegralClasses MeasureUP MeasureAlmostUP MeasureAlmostBasic
  CoveringFamilyUP MetricClosedBalls ExtendedRealDecreasingLimit ExtendedIncreasingLimitSupremum
  EuclideanCoordinateHyperplaneNull NormMetricScaleContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntegralFlatCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Abs := (@scalar_absolute_value_norm R).
Local Notation emb := (@euclidean_one_embed R).
Local Notation proj := (@euclidean_one_project R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation DT p := (@current_test_space R h2 n U hU p).
Local Notation E p := (@current_smooth_space R h2 n U hU p).
Local Notation val p := (@current_value R h2 n U hU p).
Local Notation sv p := (@current_smooth_value R h2 n U hU p).
Local Notation tv p := (@current_test_value R h2 n U hU p).
Local Notation inc p := (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU p)).
Local Notation spt p := (@current_support R h2 n U hU p).
Local Notation tspt p := (@current_test_support R h2 n p U hU).
Local Notation bd := (@current_boundary R h2 n m U hU).
Local Notation td p := (@current_test_exterior_derivative R h2 n p U hU).
Local Notation d0 := (@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation Rep p := (@is_integration_representable_current R h2 n p U hU).
Local Notation Rect p := (@is_rectifiable_current R h2 n U hU p).
Local Notation Flat p := (@is_flat_current R h2 n p U hU).
Local Notation Normal p := (@is_normal_current R h2 n U hU p).
Local Notation Index := (smooth_compact_set hNX U).
Local Notation Chain := (@is_integral_flat_current R h2 n U hU m).
Local Notation Kset := smooth_compact_carrier.
Local Notation mu p T hT := (@NormalisedCurrent.measure R h2 n p U hU T hT).
Local Notation Act p := (@current_contraction R h2 n 0 p U hU).
Local Notation Prod p := (@current_test_form_product R h2 n 0 p U hU).
Local Notation Tr a b e := (@current_degree_transport R h2 n U hU a b e).
Local Notation Res p T hT A hA := (@current_measurable_restriction R h2 n p U hU T hT A hA).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
Local Notation Hplus u hu p T hT r :=
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu p T hT r).
Local Notation Hminus u hu p T hT r :=
  (@current_slice_strict_sublevel_measurable R h2 n U hU u hu p T hT r).
Local Notation Rplus u hu p T hT r :=
  (Res p T%R hT (@current_slice_strict_superlevel R n U u r) (Hplus u hu p T%R hT r)).
Local Notation Rminus u hu p T hT r :=
  (Res p T%R hT (@current_slice_strict_sublevel R n U u r) (Hminus u hu p T%R hT r)).

Local Lemma integral_flat_cut_value_sub p (T S : C p) (phi : DT p) :
  val p (T-S) phi = val p T phi - val p S phi.
Proof.
rewrite -!(@current_point_evaluation_values R h2 n p U hU _ phi).
exact: linearB.
Qed.

Local Lemma integral_flat_cut_value_add p (T S : C p) (phi : DT p) :
  val p (T+S) phi = val p T phi + val p S phi.
Proof.
rewrite -!(@current_point_evaluation_values R h2 n p U hU _ phi).
exact: linearD.
Qed.

(** Cutoffs on arbitrary open regions in the domain, by
    Federer 4.1.1, pp. 344–345, and 4.1.12, p. 368. *)
Local Lemma integral_flat_cutoff_data (J : Index) (W : set XT) :
  open W -> Kset J `<=` W -> W `<=` U ->
  exists (u : X -> R) (K : Index) (O : set XT),
    norm_class_all_orders hNX Abs setT u /\
    Kset K `<=` W /\ (forall x, ~ Kset K x -> u x = 0) /\
    open O /\ Kset J `<=` O /\ O `<=` W /\
    (forall x, O x -> u x = 1).
Proof.
move=> hW hJW hWU.
have hWi x (hx : W x) : norm_domain_interior NX W x :=
  (@norm_domain_interior_neighbourhood R X NX hNX W x).2 (open_nbhs_nbhs (conj hW hx)).
pose J' := @Build_smooth_compact_set R X NX hNX W (Kset J) hJW
  (smooth_compact_is_compact J).
pose u := @SmoothCompactCutoff.value R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W J' hWi.
have h := @SmoothCompactCutoff.laws R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W J' hWi.
pose support := @real_function_support R XT u.
have hSW : support `<=` W := smooth_cutoff_support_in_domain h.
pose K := @Build_smooth_compact_set R X NX hNX U support
  (subset_trans hSW hWU) (smooth_cutoff_compact h).
have [O [hO [hJO hOne]]] := smooth_cutoff_neighbourhood_plateau h.
exists u, K, (O `&` W); split; first exact: smooth_cutoff_class h.
split; first exact hSW.
split; first exact: (@real_function_zero_off_support R XT u).
split; first exact: openI hO hW.
split; first by move=> x hx; split; [exact: hJO x hx|exact: hJW x hx].
by split; [move=> x [_ hx]|move=> x [hx _]; exact: hOne x hx].
Qed.

Local Lemma integral_flat_cutoff_test (J : Index) (W : set XT) :
  open W -> Kset J `<=` W -> W `<=` U ->
  exists (beta : DT 0) (O : set XT),
    tspt 0 beta `<=` W /\ open O /\ Kset J `<=` O /\ O `<=` W /\
    (forall x, O x -> tv 0 beta x = @zero_form R X R^o 1).
Proof.
move=> hW hJW hWU.
have [u [K [O [hSmooth [hKW [hOff [hO [hJO [hOW hOne]]]]]]]]] :=
  integral_flat_cutoff_data hW hJW hWU.
have hLocal k : norm_class hNX Abs U (fun x => (u x : R^o)) k.
  exact: (@norm_class_open_restriction R X R^o NX (fun a : R^o => `|a|) hNX Abs
    setT U u k (fun _ _ => Logic.I) hU (hSmooth k)).
have [beta [hValue hS]] := @current_scalar_compact_function_exists R h2 n U hU K u hLocal hOff.
exists beta, O; split; first exact: subset_trans hS hKW.
split=> //; split=> //; split=> // x hx.
by rewrite (hValue x (hWU x (hOW x hx))) (hOne x hx).
Qed.

(** The scalar target of 4.3.1, p. 437, with the unit
    coordinate of 4.1.6, p. 351. The continuous differential
    of 3.1.1, p. 210, and the first-order Taylor formula of
    3.1.11, pp. 220–221, give the local Lipschitz bound. *)
Local Lemma integral_flat_cut_map (u : X -> R) :
  norm_class_all_orders hNX Abs setT u ->
  continuous (u : XT -> real_line_metric R) /\
  @is_locally_metric_lipschitz R XT YT U (fun x => emb (u x)).
Proof.
move=> hSmooth.
have hCont : continuous (u : XT -> real_norm_metric_space Abs).
  move=> x; exact: (@norm_class_zero_continuous_at R X R^o NX
    (fun s : R^o => `|s|) hNX Abs setT u x
    (norm_class_continuous (hSmooth 0%N)) Logic.I).
split.
- move=> x.
  exact: (continuous_comp (hCont x) (@scalar_norm_real_identity_continuous R (u x))).
have hLip := @norm_class_one_locally_metric_lipschitz R X R^o NX
  (fun s : R^o => `|s|) hNX Abs setT u
  ((norm_class_firstP hNX Abs setT u).1 (hSmooth 1%N)).
move=> x hx.
have [V [hV [L [hL [hL0 hBounds]]]]] := hLip x Logic.I.
exists V; split=> //; exists L; split=> //; split=> //.
move=> y z [_ hy] [_ hz].
have hD : mdist (emb (u y) : YT) (emb (u z) : YT) =
    mdist (u y : real_norm_metric_space Abs) (u z : real_norm_metric_space Abs).
  rewrite !real_norm_metric_distanceE euclidean_one_norm_coordinate.
  by rewrite /euclidean_one_embed !ffunE.
rewrite hD.
exact: hBounds y z (conj Logic.I hy) (conj Logic.I hz).
Qed.

(** The degree identifications used in the scalar slice
    formula of 4.3.1, p. 435, preserve the original scalar
    contraction, by the test action of 4.1.7, p. 356. *)
Local Lemma integral_flat_cut_scalar_transport a b (e : a=b) (T : C a) (alpha : E 0) :
  Tr a b e (Act a alpha T) = Act b alpha (Tr a b e T).
Proof. by case: b / e. Qed.

Section IntegralFlatCutLevels.
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Local Notation Lplus r := (@current_slice_strict_superlevel R n U u r).
Local Notation Lminus r := (@current_slice_strict_sublevel R n U u r).
Local Notation Lle r := (@current_slice_closed_sublevel R n U u r).
Local Notation Level r := (@current_slice_level R n U u r).
Local Notation Hp p T hT r := (@current_slice_strict_superlevel_measurable R h2 n U hU u hu p T hT r).
Local Notation Hm p T hT r := (@current_slice_strict_sublevel_measurable R h2 n U hU u hu p T hT r).
Local Notation Hl p T hT r := (@current_slice_closed_sublevel_measurable R h2 n U hU u hu p T hT r).
Local Notation Rp p T hT r := (Res p T%R hT (Lplus r) (Hp p T%R hT r)).
Local Notation Rm p T hT r := (Res p T%R hT (Lminus r) (Hm p T%R hT r)).
Local Notation Rle p T hT r := (Res p T%R hT (Lle r) (Hl p T%R hT r)).

(** The support bounds for the same superlevel and sublevel
    cuts in Federer 4.2.1, p. 395, by 4.1.7, p. 356. *)
Local Lemma integral_flat_cut_closed_level_support p (T : C p) (hT : Rep p T) r :
  spt p (Rp p T hT r) `<=` [set x : XT | r <= u x] /\
  spt p (Rle p T hT r) `<=` [set x : XT | u x <= r].
Proof.
split=> x hx.
- case: (leP r (u x))=> // hlt; exfalso; apply: hx.2.
  exists [set y : XT | u y < r]; split; last exact hlt.
  split.
  + exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R r)).
  move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz hUpper.
  have hLower : u (set_val z) < r := hPhi _ hz.
  by have := lt_trans hUpper hLower; rewrite ltxx.
case: (leP (u x) r)=> // hlt; exfalso; apply: hx.2.
exists [set y : XT | r < u y]; split; last exact hlt.
split.
- exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
move=> phi hPhi.
apply: current_measurable_restriction_test_outside=> z hz hLower.
have hUpper : r < u (set_val z) := hPhi _ hz.
by have := lt_le_trans hUpper hLower; rewrite ltxx.
Qed.

Local Lemma integral_flat_cut_partition p (T : C p) (hT : Rep p T) r :
  T = Rp p T hT r + Rle p T hT r.
Proof.
apply: (@current_measurable_restriction_complement_pair R h2 n p U hU T hT
  (Lplus r) (Lle r) (Hp p T hT r) (Hl p T hT r)).
move=> z.
change ((r < u (set_val z))%R <-> ~(u (set_val z) <= r)%R).
split.
- move=> hlt hle; by have := lt_le_trans hlt hle; rewrite ltxx.
by rewrite ltNge=> /negP.
Qed.

Local Lemma integral_flat_cut_null_partition p (T : C p) (hT : Rep p T) r :
  mu p T hT (Level r) = 0%E -> T = Rp p T hT r + Rm p T hT r.
Proof.
move=> h0.
have hPart := @integral_flat_cut_partition p T hT r.
rewrite {1}hPart.
congr (_ + _).
apply: (@current_measurable_restriction_almost_sets R h2 n p U hU T hT
  (Lle r) (Lminus r) (Hl p T hT r) (Hm p T hT r)).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n p U hU T hT)).
apply: (measure_null_subset hm _ h0)=> z hz.
case: (ltgtP (u (set_val z)) r)=> h; last exact h.
- exfalso; apply: hz; split; [by move=> _|by move=> _; exact: ltW h].
exfalso; apply: hz; split.
- move=> h'; by have := lt_le_trans h h'; rewrite ltxx.
move=> h'; by have := lt_trans h h'; rewrite ltxx.
Qed.

End IntegralFlatCutLevels.

(** Two compactly represented currents that agree up to a
    sign on tests in an open set have the same relation
    there after restriction to a strict superlevel.
    Apply the smooth cutoffs of 4.2.1, pp. 395–396, to the
    same test and use the support law of 4.1.7, p. 356. *)
Local Lemma integral_flat_cut_restrict_germ (u : X -> R)
    (hu : continuous (u : XT -> real_line_metric R)) p (T S : C p) (hT : Rep p T) (hS : Rep p S)
    (psi : DT p) (V : set X) r (negative : bool) :
  tspt p psi `<=` V ->
  (forall phi : DT p, tspt p phi `<=` V ->
    val p T phi = if negative then -val p S phi else val p S phi) ->
  val p (Rplus u hu p T hT r) psi =
    if negative then -val p (Rplus u hu p S hS r) psi else val p (Rplus u hu p S hS r) psi.
Proof.
move=> hPsi hAgree.
have [f [hf [hBound [_ hConv]]]] :=
  @current_slice_superlevel_approximants_exists R n U hU u hu r.
have [g [hg hLT]] := current_slice_smooth_coefficient_restriction_limit
  (Hplus u hu p T hT r) hf hBound hConv.
have [g' [hg' hLS]] := current_slice_smooth_coefficient_restriction_limit
  (Hplus u hu p S hS r) hf hBound hConv.
have hProduct i : Prod p (g i) psi = Prod p (g' i) psi.
  apply: (smooth_test_values_extensional (@current_smooth_space_laws R h2 n U hU p))=> x hx.
  change (tv p (Prod p (g i) psi) x = tv p (Prod p (g' i) psi) x).
  by rewrite !(@current_test_form_product_values R h2 n 0 p U hU _ psi x hx)
    (hg i x hx) (hg' i x hx).
have hSeq i : val p (Act p (g i) T) psi =
  if negative then -val p (Act p (g' i) S) psi else val p (Act p (g' i) S) psi.
  rewrite !current_contraction_evaluation hProduct.
  apply: hAgree.
  exact: (subset_trans (@current_test_form_product_support_subset R h2 n 0 p U hU (g' i) psi) hPsi).
have hLTpsi := hLT psi; have hLSpsi := hLS psi.
clear hAgree.
case: negative hSeq hLTpsi => hSeq hLTpsi /=.
- have hSeqE i : ((val p (Act p (g i) T) psi)%:E = -(val p (Act p (g' i) S) psi)%:E)%E.
    by rewrite hSeq EFinN.
  rewrite (funext hSeqE) in hLTpsi.
  apply: EFin_inj; rewrite EFinN.
  exact: (extended_order_limit_unique hLTpsi (extended_order_limit_negate hLSpsi)).
have hSeqE i := congr1 (fun t : R => t%:E) (hSeq i).
rewrite (funext hSeqE) in hLTpsi.
exact: EFin_inj (extended_order_limit_unique hLTpsi hLSpsi).
Qed.


(** On an open region where A + boundary B vanishes, a scalar
    cutoff of B is normal. The boundary calculation uses
    Federer 4.1.7, p. 356, and the same cutoff argument as
    4.2.27, p. 432. The plateau preserves the local actions
    of B and of minus A on the corresponding degrees. *)
Local Lemma integral_flat_cut_normal_patch (A : C m) (B : C m.+1)
    (hA : Rep m A) (hB : Rep m.+1 B) (K J : Index) (V : set XT) :
  spt m.+1 B `<=` Kset K ->
  open V -> Kset J `<=` V -> V `<=` U ->
  (forall phi : DT m, tspt m phi `<=` V -> val m (A+bd B) phi = 0) ->
  exists (alpha : DT 0) (O : set XT)
    (hN : Normal m.+1 (Act m.+1 (inc 0 alpha) B)),
    Kset J `<=` O /\
    (forall x, O x -> tv 0 alpha x = @zero_form R X R^o 1) /\
    (forall phi : DT m.+1, tspt m.+1 phi `<=` O ->
      val m.+1 (Act m.+1 (inc 0 alpha) B) phi = val m.+1 B phi) /\
    (forall phi : DT m, tspt m phi `<=` O ->
      val m (bd (Act m.+1 (inc 0 alpha) B)) phi = -val m A phi).
Proof.
move=> hBK hV hJV hVU hD.
have [alpha [O [hAlpha [hO [hJO [hOV hOne]]]]]] := integral_flat_cutoff_test hV hJV hVU.
pose a := inc 0 alpha.
pose B' := Tr m.+1 (1+m)%N (esym (addSn 0 m)) B.
pose N := Act m.+1 a B.
pose P := @current_contraction R h2 n 1 m U hU (d0 a) B'.
have hDa : Act m a (A+bd B) = 0.
  apply: (@current_values_extensional R h2 n m U hU)=> psi.
  rewrite current_contraction_evaluation linear0 hom_zeroE.
  apply: hD.
  exact: (subset_trans (@current_test_form_product_left_support R h2 n 0 m U hU alpha psi) hAlpha).
have hBd : bd B = (A+bd B)-A by rewrite [(A+bd B)]addrC addrK.
have hBdN : bd N = -(Act m a A)-P.
  rewrite /N (@current_scalar_boundary_contraction R h2 n m U hU B a).
  by rewrite {1}hBd linearB /= hDa sub0r.
have hRepN : Rep m.+1 N := @current_contraction_represented R h2 n 0 m.+1 U hU a B hB.
have hRepA := @current_contraction_represented R h2 n 0 m U hU a A hA.
have hRepB' := @represented_current_degree_transport R h2 n U hU m.+1 (1+m)%N
  (esym (addSn 0 m)) B hB.
have hRepP := @current_contraction_represented R h2 n 1 m U hU (d0 a) B' hRepB'.
have hRepBd : Rep m (bd N).
  rewrite hBdN.
  have h := represented_current_difference
    (represented_current_difference (@represented_current_zero R h2 n m U hU) hRepA) hRepP.
  by rewrite sub0r in h.
have hSptN : compact [set x : XT | spt m.+1 N x].
  apply: (@current_support_compact_bound R h2 n m.+1 U hU K N).
  exact: (subset_trans (@current_contraction_support_subset R h2 n 0 m.+1 U hU a B) hBK).
have hN : Normal m.+1 N := conj (conj hRepN hRepBd) hSptN.
exists alpha, O, hN; split; first exact hJO.
split; first exact hOne.
split.
- move=> phi hPhi.
  rewrite current_contraction_evaluation.
  by rewrite (@map_slice_cutoff_test_fix R h2 n U hU m.+1 alpha O phi hOne hPhi).
move=> phi hPhi.
have hZero x : O x -> sv 1 (d0 a) x = 0.
  move=> hx.
  have hZ := @current_test_exterior_plateau_zero R h2 n U hU alpha O
    (@zero_form R X R^o 1) hO (subset_trans hOV hVU) hOne x hx.
  change (sv 1 (inc 1 (td 0 alpha)) x = 0) in hZ.
  by rewrite current_test_exterior_derivative_inclusion in hZ.
have hP0 : val m P phi = 0.
  rewrite /P current_contraction_evaluation.
  apply: (@current_slice_cutoff_pointwise_zero_test R h2 n U hU (1+m)%N B')=> x hx.
  rewrite (@current_test_form_product_values R h2 n 1 m U hU (d0 a) phi x hx).
  case: (pselect (O x))=> hOx.
  - rewrite (hZero x hOx).
    exact: (bil0l (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1 m)).
  have hV0 := @map_slice_test_value_outside R h2 n U hU m phi x hx
    (fun h => hOx (hPhi x h)).
  rewrite hV0.
  exact: (bil0r (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1 m)).
change (val m (bd N) phi = -val m A phi).
rewrite hBdN integral_flat_cut_value_sub current_value_negate hP0 subr0 current_contraction_evaluation.
by rewrite (@map_slice_cutoff_test_fix R h2 n U hU m alpha O phi hOne hPhi).
Qed.

(** The scalar coordinate action keeps a strict sublevel as
    the reflected strict superlevel, as in the two
    half-interval calculations in Federer 4.3.4, p. 441. *)
Local Lemma integral_flat_cut_restrict_germ_below (u : X -> R)
    (hu : continuous (u : XT -> real_line_metric R)) p (T S : C p)
    (hT : Rep p T) (hS : Rep p S) (psi : DT p) (V : set X) r (negative : bool) :
  tspt p psi `<=` V ->
  (forall phi : DT p, tspt p phi `<=` V ->
    val p T phi = if negative then -val p S phi else val p S phi) ->
  val p (Rminus u hu p T hT r) psi =
    if negative then -val p (Rminus u hu p S hS r) psi else val p (Rminus u hu p S hS r) psi.
Proof.
move=> hPsi hAgree.
have hOpp : continuous (fun s : real_line_metric R => (-s : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1 ler01)=> a b.
  have e : (-(a:R))-(-b) = -((a:R)-b) by rewrite opprB opprK addrC.
  by rewrite !real_line_metric_distanceE mul1r e normrN.
pose v x := -u x.
have hv : continuous (v : XT -> real_line_metric R).
  move=> x; exact: (continuous_comp (hu x) (hOpp (u x))).
have e : @current_slice_strict_superlevel R n U v (-r) = @current_slice_strict_sublevel R n U u r.
  apply/seteqP; split=> z.
  - change ((-r < -u (set_val z))%R -> (u (set_val z) < r)%R).
    by rewrite ltrN2.
  change ((u (set_val z) < r)%R -> (-r < -u (set_val z))%R).
  by rewrite ltrN2.
pose hVT := @current_slice_strict_superlevel_measurable R h2 n U hU v hv p T hT (-r).
pose hVS := @current_slice_strict_superlevel_measurable R h2 n U hU v hv p S hS (-r).
have eT := @current_measurable_restriction_set_congruence R h2 n p U hU
  T hT _ _ hVT (Hminus u hu p T hT r) e.
have eS := @current_measurable_restriction_set_congruence R h2 n p U hU
  S hS _ _ hVS (Hminus u hu p S hS r) e.
rewrite -eT -eS.
exact: (@integral_flat_cut_restrict_germ v hv p T S hT hS
  psi V (-r) negative hPsi hAgree).
Qed.


(** The finite measure on each compact domain has at most
    countably many nonzero level masses, by Federer 2.1.6(2),
    p. 59, as in 4.2.1, p. 395. The one-coordinate hyperplane
    is Lebesgue null by 2.6.5, pp. 119–120. *)
Local Lemma integral_flat_cut_null_levels (u : X -> R)
    (hu : continuous (u : XT -> real_line_metric R)) p (T : C p) (hT : Rep p T) :
  measure_almost_everywhere Leb
    [set y : Y | mu p T hT (@current_slice_level R n U u (proj y)) = 0%E].
Proof.
pose E0 := [set r : R | (0 < mu p T hT (@current_slice_level R n U u r))%E].
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n p U hU T hT).
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have hE : countable E0 :=
  @measure_countably_measurable_disjoint_fibres_countable R UT (mu p T hT) hm
    (fun z => u (set_val z)) (@current_slice_level_measurable R h2 n U hU u hu p T hT)
    (@current_domain_radon_countably_measurable R n U hU (mu p T hT) hm hr).
have hPoint r : Leb [set emb r] = 0%E.
  apply: (measure_null_subset hLeb _ (@euclidean_coordinate_hyperplane_null R 1 ord0 r)).
  move=> y ->.
  exact: (@euclidean_one_embedK R r).
have hNull := @measure_null_countable_union R Y R Leb hLeb E0
  (fun r => [set emb r]) hE (fun r _ => hPoint r).
apply: (measure_null_subset hLeb _ hNull)=> y hy.
exists (proj y); last exact: esym (@euclidean_one_projectK R y).
rewrite /E0 /= lt_neqAle eq_sym (measure_nonnegative hm) andbT.
exact/eqP.
Qed.

Section IntegralFlatCutAssembly.
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Local Notation F := (fun x : X => emb (u x)).
Hypothesis hF : @is_locally_metric_lipschitz R XT YT U F.
Local Notation Level r := (@current_slice_level R n U u r).
Local Notation At T hT y Z := (@is_map_slice_at R h2 n 1 m U hU F hF T hT y Z).
Local Notation AL T hT y Z := (@is_map_slice_local_at R h2 n 1 m U hU F hF T hT y Z).
Local Notation reindex := (esym (addn1 m)).
Local Notation Bt B := (Tr m.+1 (m+1)%N reindex B).

Local Lemma integral_flat_cut_at_congruence (T S : C (m+1)%N)
    (hT : Flat (m+1)%N T) (hS : Flat (m+1)%N S) y (Z : C m) :
  T = S -> At T hT y Z -> At S hS y Z.
Proof.
move=> e; subst S; move=> hZ.
exact: (map_slice_at_proof_independent hS hZ).
Qed.

(** Compute the slice on a test supported in the open
    vanishing region of A + boundary B. The local scalar
    contraction of 4.3.1, p. 437, transfers the test to a
    normal current. The two one-sided actions of 4.3.4,
    p. 441, agree by the complementary restrictions and
    the null fibres of A and B. *)
Local Lemma integral_flat_cut_off_support_action (A : C m) (B : C m.+1)
    (hA : Rep m A) (hB : Rep m.+1 B) (hBt : Flat (m+1)%N (Bt B))
    (K : Index) r (Z : C m) (V : set XT) (phi : DT m) :
  spt m.+1 B `<=` Kset K ->
  mu m A hA (Level r) = 0%E -> mu m.+1 B hB (Level r) = 0%E ->
  At (Bt B) hBt (emb r) Z ->
  open V -> V `<=` U -> tspt m phi `<=` V ->
  (forall psi : DT m, tspt m psi `<=` V -> val m (A+bd B) psi = 0) ->
  val m (Rplus u hu m A hA r + bd (Rplus u hu m.+1 B hB r) + Z) phi = 0.
Proof.
move=> hBK h0A h0B hBAt hV hVU hPhi hD.
have hKphi : compact [set x : XT | tspt m phi x] :=
  smooth_test_support_compact (@current_smooth_space_laws R h2 n U hU m) phi.
pose J := @Build_smooth_compact_set R X NX hNX U (tspt m phi)
  (subset_trans hPhi hVU) hKphi.
have [alpha [O [hN [hJO [hOne [hBgerm hAbgerm]]]]]] :=
  @integral_flat_cut_normal_patch A B hA hB K J V hBK hV hPhi hVU hD.
pose a := inc 0 alpha.
pose N := Act m.+1 a B.
pose KN := @slice_scalar_support_index R h2 n m U hU N hN.
pose hNF := @slice_scalar_original_flat R h2 n m U hU N hN KN (fun _ hx => hx).
pose hBL := @map_slice_flat_locally_flat R h2 n U hU (m+1)%N (Bt B) hBt.
have hBLoc := (@federer_4_3_1_slice_locally_flat_agreement R h2 n 1 m U hU
  F hF (Bt B) hBt hBL (emb r) Z hBAt).1.
have hContractAt := hBLoc alpha.
have eTransport : Act (m+1)%N a (Bt B) = Bt N :=
  esym (@integral_flat_cut_scalar_transport m.+1 (m+1)%N reindex B a).
have hNAt : At (Bt N) hNF (emb r) (Act m a Z) :=
  @integral_flat_cut_at_congruence _ _ (hBL alpha) hNF (emb r) (Act m a Z) eTransport hContractAt.
have [S [hSAt [hSMean _]]] := @federer_4_3_4 R h2 n m U hU N hN F hF.
pose S0 := @flat_current_inclusion R h2 n m U hU KN (S r).
have eZ : Act m a Z = S0 := map_slice_at_unique hNAt (hSAt r).
have eTest : val m Z phi = val m (Act m a Z) phi.
  rewrite current_contraction_evaluation.
  by rewrite (@map_slice_cutoff_test_fix R h2 n U hU m alpha O phi hOne hJO).
have huF x (_ : spt m.+1 N x) : u x = proj (F x) by rewrite euclidean_one_embedK.
have hPlus := @slice_scalar_relative_plus_equality R h2 n m U hU F hF
  N hN.1.1 hN.1.2 u hu huF r.
have hMinus := @slice_scalar_relative_minus_equality R h2 n m U hU F hF
  N hN.1.1 hN.1.2 u hu huF r.
pose Plus := @current_slice_plus R h2 n m U hU u hu N hN.1.1 hN.1.2 r.
pose Minus := @current_slice_minus R h2 n m U hU u hu N hN.1.1 hN.1.2 r.
have hMean : S0 = (2:R)^-1 *: (Plus + Minus).
  by rewrite /S0 /Plus /Minus hPlus hMinus; exact: hSMean r.
have hDphi : tspt m.+1 (td m phi) `<=` O :=
  subset_trans (@current_test_exterior_support_subset R h2 n m U hU phi) hJO.
have ePlus :
    val m Plus phi = -val m (Rplus u hu m A hA r) phi
      - val m.+1 (Rplus u hu m.+1 B hB r) (td m phi).
  have eN := @integral_flat_cut_restrict_germ u hu m.+1 N B hN.1.1 hB
    (td m phi) O r false hDphi hBgerm.
  have eB := @integral_flat_cut_restrict_germ u hu m (bd N) A hN.1.2 hA
    phi O r true hJO hAbgerm.
  rewrite /Plus /current_slice_plus integral_flat_cut_value_sub current_boundary_evaluation.
  by rewrite eN eB.
have eMinus :
    val m Minus phi = val m.+1 (Rminus u hu m.+1 B hB r) (td m phi)
      + val m (Rminus u hu m A hA r) phi.
  have eN := @integral_flat_cut_restrict_germ_below u hu m.+1 N B hN.1.1 hB
    (td m phi) O r false hDphi hBgerm.
  have eB := @integral_flat_cut_restrict_germ_below u hu m (bd N) A hN.1.2 hA
    phi O r true hJO hAbgerm.
  rewrite /Minus /current_slice_minus integral_flat_cut_value_sub current_boundary_evaluation.
  by rewrite eN eB opprK.
have eA := @integral_flat_cut_null_partition u hu m A hA r h0A.
have eB := @integral_flat_cut_null_partition u hu m.+1 B hB r h0B.
have hTotal := hD phi hPhi.
rewrite eA eB integral_flat_cut_value_add current_boundary_evaluation
  !integral_flat_cut_value_add in hTotal.
have eSame : val m Minus phi = val m Plus phi by rewrite eMinus ePlus; lra.
have eSlice : val m Z phi = val m Plus phi.
  rewrite eTest eZ hMean current_value_scale integral_flat_cut_value_add eSame.
  have hTwo : (2:R) != 0 := h2.
  by rewrite mulrDr -mulrDl -mulr2n -(mulr_natr ((2:R)^-1) 2) (mulVf hTwo) mul1r.
by rewrite !integral_flat_cut_value_add current_boundary_evaluation eSlice ePlus; lra.
Qed.

End IntegralFlatCutAssembly.


Local Lemma integral_flat_cut_support_add p (T S : C p) :
  spt p (T+S) `<=` spt p T `|` spt p S.
Proof.
have h := @current_support_linear_union R h2 n p U hU 1 T S.
by rewrite scale1r in h.
Qed.

Local Lemma integral_flat_cut_rectifiable_transport a b (e : a=b) (T : C a) :
  Rect a T -> Rect b (Tr a b e T).
Proof. by case: b / e. Qed.

(** Source for [current_integral_flat_compact_cut]: the
    compact restriction supporting the local topology and
    proper images in Federer 4.3.16, pp. 455–456. With a
    scalar cutoff u and a good level r, use
    A|{u>r} + boundary(B|{u>r}) + <B,u,r>. *)
Theorem current_integral_flat_compact_cut (D : C m) (J : Index) (W : set XT) :
  Chain D -> open W -> Kset J `<=` W -> W `<=` U ->
  exists E0 : C m, Chain E0 /\ spt m E0 `<=` spt m D `&` W /\
    spt m (D-E0) `<=` ~` (Kset J).
Proof.
move=> [K [A [B [hAK [hBK eD]]]]] hW hJW hWU.
have hAR : Rect m A by exists K.
have hBR : Rect m.+1 B by exists K.
have hA : Rep m A := current_finite_mass_representation (rectifiable_current_finite_mass hAK).
have hB : Rep m.+1 B := current_finite_mass_representation (rectifiable_current_finite_mass hBK).
have hBbound : spt m.+1 B `<=` Kset K := rectifiable_current_support hBK.
have [u [L [O [hSmooth [hLW [hOff [hO [hJO [hOW hOne]]]]]]]]] :=
  integral_flat_cutoff_data hW hJW hWU.
have [hu hF] := integral_flat_cut_map hSmooth.
pose F := fun x : X => emb (u x).
pose ti := esym (addn1 m).
pose B' := Tr m.+1 (m+1)%N ti B.
have hBR' : Rect (m+1)%N B' :=
  @integral_flat_cut_rectifiable_transport m.+1 (m+1)%N ti B hBR.
have hBF' : Flat (m+1)%N B' := (rectifiable_current_is_flat_finite_mass hBR').1.
have [_ hRct _] := @federer_4_3_6 R h2 n 1 U hU F hF m B' hBF'.
have hGoodRect := hRct hBR'.
have hExists := @map_slice_exists_almost R h2 n 1 m U hU F hF B' hBF'.
have hLevelsA := @integral_flat_cut_null_levels u hu m A hA.
have hLevelsB := @integral_flat_cut_null_levels u hu m.+1 B hB.
have hGood := measure_almost_everywhere_and hLeb
  (measure_almost_everywhere_and hLeb hGoodRect hExists)
  (measure_almost_everywhere_and hLeb hLevelsA hLevelsB).
have hQuarter : (0 < (4:R)^-1)%R by rewrite invr_gt0 ltr0n.
have hPos := @euclidean_closed_ball_positive R 1 (emb ((2:R)^-1)) ((4:R)^-1) hQuarter.
have [y [hy [[hRectSlice hAt] [hAMass hBMass]]]] :=
  @positive_measure_almost_point R Y Leb hLeb _ _ hPos hGood.
pose r := proj y.
have ey : emb r = y := @euclidean_one_projectK R y.
have hr : (0 < r < 1)%R.
  have hDist : ((`|r-(2:R)^-1|) <= (4:R)^-1)%R.
    move: hy; rewrite euclidean_metric_closed_ballE.
    change (NY (y - emb ((2:R)^-1)) <= (4:R)^-1 ->
      `|r-(2:R)^-1| <= (4:R)^-1).
    by rewrite euclidean_one_norm_coordinate /r /euclidean_one_project /euclidean_one_embed !ffunE.
  have hLo : - (r-(2:R)^-1) <= `|r-(2:R)^-1|.
    have h := ler_norm (- (r-(2:R)^-1)).
    by rewrite normrN in h.
  have hLower := le_trans hLo hDist.
  have hUpper := le_trans (ler_norm (r-(2:R)^-1)) hDist.
  have hHalf : (2:R)^-1 = 1/2 by rewrite mul1r.
  have hFourth : (4:R)^-1 = 1/4 by rewrite mul1r.
  move: hLower hUpper; rewrite hHalf hFourth=> hLower hUpper.
  by apply/andP; split; lra.
pose Z := @map_slice R h2 n 1 m U hU F hF B' hBF' y.
have hZ : Rect m Z := hRectSlice.
have hZAt : @is_map_slice_at R h2 n 1 m U hU F hF B' hBF' (emb r) Z :=
  @eq_ind_r Y y (fun t => @is_map_slice_at R h2 n 1 m U hU F hF B' hBF' t Z)
    hAt (emb r) ey.
have hZlevel x : spt m Z x -> u x = r.
  move=> hx.
  have [he _] := @federer_4_3_1_slice_support R h2 n 1 U hU F hF m
    B' hBF' (emb r) Z hZAt x hx.
  change (emb (u x) = emb r) in he.
  by have h := congr1 proj he; rewrite !euclidean_one_embedK in h.
pose Ap := Rplus u hu m A hA r.
pose Bp := Rplus u hu m.+1 B hB r.
pose E0 := Ap+bd Bp+Z.
have hLevelOpen : open [set x : XT | r < u x] :=
  ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
have hAp : Rect m Ap := @rectifiable_current_open_restriction R h2 n U hU m
  A hA [set x : XT | r < u x] hLevelOpen (Hplus u hu m A hA r) hAR.
have hBp : Rect m.+1 Bp := @rectifiable_current_open_restriction R h2 n U hU m.+1
  B hB [set x : XT | r < u x] hLevelOpen (Hplus u hu m.+1 B hB r) hBR.
have hRect : Rect m (Ap+Z) := @subgroup_mul (C m)
  (fun T S : C m => T+S) (fun T : C m => -T) 0 (Rect m)
  (@rectifiable_current_union_subgroup R h2 n m U hU) Ap Z hAp hZ.
have hE : Chain E0.
  have [K1 hK1] := hRect; have [K2 hK2] := hBp.
  exists (smooth_compact_union K1 K2), (Ap+Z), Bp; split.
  - exact: (@rectifiable_current_compact_monotone R h2 n U hU K1
      (smooth_compact_union K1 K2) (fun x hx=>or_introl hx) m (Ap+Z) hK1).
  split.
  - exact: (@rectifiable_current_compact_monotone R h2 n U hU K2
      (smooth_compact_union K1 K2) (fun x hx=>or_intror hx) m.+1 Bp hK2).
  by rewrite /E0 addrAC.
have hEpos : spt m E0 `<=` [set x : XT | r <= u x].
  move=> x hx.
  case: (@integral_flat_cut_support_add m (Ap+bd Bp) Z x hx)=> hx'.
  - case: (@integral_flat_cut_support_add m Ap (bd Bp) x hx')=> hR.
    + exact: ((@integral_flat_cut_closed_level_support u hu m A hA r).1 x hR).
    exact: ((@integral_flat_cut_closed_level_support u hu m.+1 B hB r).1 x
      (@current_boundary_support_subset R h2 n m U hU Bp x hR)).
  change (is_true (r <= u x)).
  by rewrite (hZlevel x hx') lexx.
have hEW : spt m E0 `<=` W.
  move=> x hx; apply: contrapT=> hNotW.
  have hZero : u x = 0 := hOff x (fun h => hNotW (hLW x h)).
  have hPosx : (r <= u x)%R := hEpos x hx.
  by move: hPosx; rewrite hZero leNgt (andP hr).1.
have hED : spt m E0 `<=` spt m D.
  move=> x hx; apply: contrapT=> hNoD; apply: hx.2.
  have hDiff : ~spt m (D-0) x by rewrite subr0.
  have [V [hV [hxV [hVU hDAgree]]]] :=
    @current_agreement_near_point R h2 n m U hU D 0 x hx.1 hDiff.
  exists V; split; last exact hxV.
  split; first exact hV.
  move=> phi hPhi.
  apply: (@integral_flat_cut_off_support_action u hu hF A B hA hB hBF' K r Z V phi
    hBbound hAMass hBMass hZAt hV hVU hPhi).
  move=> psi hPsi.
  by rewrite -eD (hDAgree psi hPsi) linear0 hom_zeroE.
have hAway : spt m (D-E0) `<=` ~` (Kset J).
  pose Al := Res m A hA (@current_slice_closed_sublevel R n U u r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m A hA r).
  pose Bl := Res m.+1 B hB (@current_slice_closed_sublevel R n U u r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m.+1 B hB r).
  have eA : A = Ap+Al := @integral_flat_cut_partition u hu m A hA r.
  have eB : B = Bp+Bl := @integral_flat_cut_partition u hu m.+1 B hB r.
  have e : D-E0 = Al+bd Bl-Z.
    have hSum : D = (Ap+bd Bp)+(Al+bd Bl).
      by rewrite eD {1}eA {1}eB linearD addrACA.
    rewrite hSum /E0 opprD addrA.
    by rewrite [((Ap+bd Bp)+(Al+bd Bl)) + (-(Ap+bd Bp))]addrAC subrr add0r.
  move=> x; rewrite e=> hx hxJ.
  have hEq := hOne x (hJO x hxJ).
  have hn : (r < 1)%R := (andP hr).2.
  have hLow : (u x <= r)%R.
    have hAdd := @integral_flat_cut_support_add m (Al+bd Bl) (-Z) x hx.
    case: hAdd=> hz.
    + case: (@integral_flat_cut_support_add m Al (bd Bl) x hz)=> hCut.
      * exact: ((@integral_flat_cut_closed_level_support u hu m A hA r).2 x hCut).
      exact: ((@integral_flat_cut_closed_level_support u hu m.+1 B hB r).2 x
        (@current_boundary_support_subset R h2 n m U hU Bl x hCut)).
    move: hz; rewrite current_support_negate=> hz.
    by rewrite (hZlevel x hz) lexx.
  by move: hLow; rewrite hEq leNgt hn.
exists E0; split=> //; split=> // x hx.
exact: (conj (hED x hx) (hEW x hx)).
Qed.

End CurrentIntegralFlatCut.
