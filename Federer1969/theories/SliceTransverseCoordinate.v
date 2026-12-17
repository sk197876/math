(** Federer (1969), 4.3.11, p. 449, the projection case. The signed
    locally constant top coefficient is multiplied by the continuous
    compact weight. Each actual transverse slice is the vertical
    current of that weighted coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP
  NormOpenDomainLaws HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm FiniteCoordinates ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps FiniteExteriorPowers
  AlternatingForms AlternatingPairing PairingLinear RealFunctionalNormUP ContinuousRealFunctional CurrentDualNorm CurrentCoefficientNorms
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBlockNormTopology EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext TopologicalProductMaps RealMetricBackground
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct CurrentSpaces CurrentDensityUP CurrentPointEvaluation
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat SmoothCompactSet FlatCurrentsUP
  CurrentRectifiableSourceSupport CurrentRectifiableSourceExistence
  CurrentOpenRestriction CurrentFlatSupportNeighbourhoodRestriction
  CurrentApproximationOpenRestriction
  LipschitzUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic
  LipschitzBasic PartialFunctionBasic RealTotalMeasurabilityProjection MapSliceDefinition
  MapSliceSliceLaws MapSliceTestDense SliceTransverseOpenSlice
  CurrentLipschitzLebesgueActionTestBound SliceTransverseCoordinateField
  SliceTransverseCoordinateDomination SliceTransverseVerticalCurrent SliceTransverseCoordinateMeans.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation I a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation N a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hN a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation M a := (real_norm_metric_space (hN a)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x : E a) (_:True)=>norm_full_domain_interior (N a) x).
Local Notation X := (E m).
Local Notation Y := (E n).
Local Notation Z := (E k).
Local Notation D := (@current_test_space R h2 m (Full m) (hFull m) k).
Local Notation ev := (@current_value R h2 m (Full m) (hFull m) k).
Local Notation tv := (@current_test_value R h2 m (Full m) (hFull m) k).
Local Notation C a := (@full_current_space R h2 m a).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation hLeb a := (euclidean_lebesgue_is_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation split := (@euclidean_block_split R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k (top k)).
Variable K : smooth_compact_set (hN m) (Full m).
Variables (theta alpha : X->R) (B : set X) (b c : R) (z : Y).
Local Notation w := (fun x : X=>theta x*alpha x).
Local Notation rho := (fun v : Z=>w (join (z,v))).
Local Notation xi := (fun x : X=>w x*:exterior_reindex (addnC n k) (top m)).
Hypotheses (hPositive : (0<m)%N) (hb : 0<=b) (hc : 0<=c)
  (hTheta : is_borel_function (fun x : I m=>(theta x:real_line_metric R)))
  (hAlpha : continuous (fun x : I m=>(alpha x:real_line_metric R)))
  (hThetaBound : forall x, `|theta x| <= b) (hAlphaBound : forall x, `|alpha x| <= c)
  (hOff : forall x, ~smooth_compact_carrier K x -> alpha x=0).
Hypothesis hLocal : forall x, ~B x -> alpha x!=0 -> exists O : set (I m),
  open O /\ O x /\ forall y, O y -> theta y = theta x.
Hypothesis hNull : Leb k [set v | B (join (z,v))] = 0%E.
Hypothesis hp : @is_locally_metric_lipschitz R (M m) (M n) (Full m) p.

(** Source for [slice_transverse_coordinate_compact]: supporting step for the
    suitable coordinate systems of Federer 4.3.11, p. 449, supplied by the
    class-one coordinate theorem in 3.1.18, pp. 229–230. *)
Local Lemma slice_transverse_coordinate_compact : @compact (I m) (smooth_compact_carrier K).
Proof.
have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
  (smooth_compact_is_compact K).
have e : ((fun v : M m=>(v:I m)) @` smooth_compact_carrier K)=smooth_compact_carrier K.
  by apply/seteqP; split=> v; [move=> [u hu <-]|move=> hv; exists v].
by rewrite e in h.
Qed.

(** Source for [slice_transverse_coordinate_fields]: supporting step for the
    suitable coordinate systems of Federer 4.3.11, p. 449, supplied by the
    class-one coordinate theorem in 3.1.18, pp. 229–230. *)
Lemma slice_transverse_coordinate_fields :
  @is_current_rectifiable_field R h2 m d (Full m) K xi /\
  is_measure_summable (Leb k) (real_total_integrand rho).
Proof.
have hKI := slice_transverse_coordinate_compact.
have [H0 [hw [hS _]]] := @slice_transverse_coordinate_domination R n k theta alpha
  (smooth_compact_carrier K) B b c z hKI hb hc hTheta hAlpha hThetaBound hAlphaBound hOff hLocal hNull.
split; last exact: hS z.
have hwB : is_borel_function (fun x : I m=>(w x:real_line_metric R)) :=
  borel_finite_real_product hTheta (continuous_borel_function hAlpha).
have hAbs := @summable_real_absolute R (I m) (Leb m) (hLeb m) w hw.
have hwOff x : ~smooth_compact_carrier K x -> w x=0 by move=> hx; rewrite hOff // mulr0.
exact: (@slice_transverse_reindexed_top_scalar_field R h2 m (Full m) K w
  hPositive hwB hAbs hwOff d (addnC n k)).
Qed.

(** Source for [slice_transverse_coordinate_current_exists]: the
    weighted coordinate density in Federer 4.3.11, p. 449,
    interpreted using the original rectifiable density current
    of 4.1.30, p. 387. *)
Theorem slice_transverse_coordinate_current_exists :
  exists T : C d, @is_current_rectifiable_source R h2 m d (Full m) (hFull m) xi T.
Proof.
exact: (@current_rectifiable_source_exists R h2 m d (Full m) (hFull m) K xi
  slice_transverse_coordinate_fields.1).
Qed.

(** Source for [slice_transverse_coordinate_fibre_data]: the
    weighted coordinate density of Federer 4.3.11, p. 449,
    is summable on the prescribed fibre. Its compact carrier
    is the last-coordinate image of the weight's carrier. *)
Theorem slice_transverse_coordinate_fibre_data :
  exists J : smooth_compact_set (hN k) (Full k),
    is_measure_measurable_function (Leb k)
      (partial_function_total (fun v : M k=>(rho v:real_line_metric R))) /\
    is_measure_summable (Leb k) (real_total_integrand rho) /\
    forall v, ~smooth_compact_carrier J v -> rho v=0.
Proof.
have hK := smooth_compact_is_compact K.
have [_ hRhoSum] := slice_transverse_coordinate_fields.
have [a hA] := hRhoSum.
have hRhoMeas := @real_total_measurability_projection R (M k) (Leb k) (hLeb k) rho
  hA.1.
pose W := (fun x : M m=>(split x).2 : M k) @` smooth_compact_carrier K.
have hW : @compact (M k) W.
  apply: (continuous_compact _ hK); apply: continuous_subspaceT.
  move=> x; exact: (continuous_comp (@euclidean_block_split_norm_continuous R n k x)
    (@second_projection_continuous (M n) (M k) (split x))).
pose J := @Build_smooth_compact_set R Z (N k) (hN k) (Full k) W (subsetT W) hW.
exists J; split=> //; split=> // v hv.
have hNot : ~smooth_compact_carrier K (join (z,v)).
  move=> hvK; apply: hv; exists (join (z,v)); first exact: hvK.
  by rewrite euclidean_block_joinK.
by rewrite hOff // mulr0.
Qed.

Variable T : C d.
Hypothesis hT : @is_current_rectifiable_source R h2 m d (Full m) (hFull m) xi T.

(** Source for [slice_transverse_coordinate]: the coordinate case
    printed at the end of Federer 4.3.11, p. 449. The coefficient is
    the value of the weighted signed top density on the prescribed
    fibre, read with the ordering of the last coordinate block. *)
Theorem slice_transverse_coordinate :
  exists (hFlat : @is_flat_current R h2 m d (Full m) (hFull m) T) (S : C k),
    @is_flat_current R h2 m k (Full m) (hFull m) S /\
    @current_support R h2 m (Full m) (hFull m) d T `<=` smooth_compact_carrier K /\
    @current_support R h2 m (Full m) (hFull m) k S `<=` smooth_compact_carrier K /\
    @is_map_slice_at R h2 m n k (Full m) (hFull m) p hp T hFlat z S /\
    forall psi : D, is_measure_integral (Leb k) (real_total_integrand
      (fun v => rho v * pairing vertical (tv psi (join (z,v))))) (ev S psi)%:E.
Proof.
have hK := smooth_compact_is_compact K.
have hKI := slice_transverse_coordinate_compact.
have [hXi _] := slice_transverse_coordinate_fields.
have [J [hRhoMeas [hRhoSum hRhoOff]]] := slice_transverse_coordinate_fibre_data.
have [S [hSF hSP]] := @slice_transverse_vertical_current R h2 n k rho z J hRhoMeas hRhoSum hRhoOff.
pose hFlat := @current_rectifiable_simple_density_flat R h2 m d (Full m) (hFull m) K xi T hXi hT.
suff hAt : @is_map_slice_at R h2 m n k (Full m) (hFull m) p hp T hFlat z S.
  have hTS := @current_rectifiable_source_support R h2 m d (Full m) (hFull m) K xi T hXi hT.
  have hSS := @federer_4_3_1_slice_support R h2 m n (Full m) (hFull m) p hp k T hFlat z S hAt.
  exists hFlat,S; split=> //; split=> //; split; last by split.
  by move=> x hx; exact: hTS x (hSS x hx).2.
apply: (@slice_transverse_coordinate_means R h2 n k (Full m) (hFull m) K w hXi T hT hp z S).
move=> psi.
pose q x := pairing vertical (tv psi x).
pose AN := @current_form_comass R h2 m k.
pose AN0 := @current_form_comass_real_norm R h2 m k.
pose vM := @current_vector_mass R h2 m k vertical.
have hV0 : 0<=vM := real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 m k).1 vertical.
have hQ : continuous (fun x : I m => (q x:real_line_metric R)).
  have ho : continuous (fun a : real_norm_metric_space AN0 => (pairing vertical a:real_line_metric R)).
    have -> : (fun a : real_norm_metric_space AN0 => (pairing vertical a:real_line_metric R))=
      (fun a : real_norm_metric_space AN0 => (pairing_right vertical a:real_line_metric R)).
      by apply: funext=> a; rewrite pairing_rightE.
    apply: (@bounded_real_functional_continuous R (A_m (E m) R^o k) AN AN0 (pairing_right vertical) vM hV0).
    exact: (real_functional_norm_bound (@current_mass_pairing_norm R h2 m k vertical)).
  have hTv := @map_slice_test_value_continuous R h2 m (Full m) (hFull m) k psi.
  move=> x; exact: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)
    (continuous_comp (@hTv x) (@ho (tv psi x)))).
have [e [he hBound]] := @current_lipschitz_lebesgue_action_test_bound R h2 m k psi.
have hSmall x : `|q x| <= vM * e.
  have hB := real_functional_norm_bound (@current_mass_pairing_norm R h2 m k vertical) (tv psi x).
  rewrite pairing_rightE in hB.
  exact: (le_trans hB (@ler_wpM2l R vM hV0 (AN (tv psi x)) e (@hBound x))).
pose beta x := alpha x*q x.
have hBeta : continuous (fun x : I m=>(beta x:real_line_metric R)).
  move=> x; apply: (@continuousM R [the topologicalType of I m] alpha q x).
  - exact: (@hAlpha x).
  exact: (@hQ x).
have hBetaBound x : `|beta x|<=c*(vM*e).
  rewrite normrM; exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hAlphaBound x) (hSmall x).
have hBetaOff x : ~smooth_compact_carrier K x -> beta x=0 by move=> hx; rewrite /beta hOff // mul0r.
have hBetaLocal x : ~B x -> beta x!=0 -> exists O : set (I m),
    open O /\ O x /\ forall y, O y -> theta y = theta x.
  move=> hx; rewrite /beta mulf_eq0 negb_or=> /andP [ha _].
  exact: (@hLocal x hx ha).
have [H [hJoint [hSections [hH [hB hP]]]]] := @slice_transverse_coordinate_domination R n k theta beta
  (smooth_compact_carrier K) B b (c*(vM*e)) z hKI hb (mulr_ge0 hc (mulr_ge0 hV0 (ltW he)))
  hTheta hBeta hThetaBound hBetaBound hBetaOff hBetaLocal hNull.
have eF : (fun x : X=>w x*pairing vertical (tv psi x)) = (fun x=>theta x*beta x).
  by apply: funext=> x; rewrite /beta /q mulrA.
have eY (y:Y) (v:Z) : w (join (y,v))*pairing vertical (tv psi (join (y,v)))=
    theta (join (y,v))*beta (join (y,v)).
  exact: (congr1 (fun F:X->R=>F (join (y,v))) eF).
exists H.
split; first by rewrite eF.
split.
- move=> y; exact: (eq_ind_r (fun F:Z->R=>is_measure_summable (Leb k) (real_total_integrand F))
    (@hSections y) (funext (@eY y))).
split; first exact: hH.
split.
- move=> y; apply: (@measure_almost_everywhere_mono R Z (Leb k) (hLeb k) _ _ _ (@hB y)).
  move=> v hv; change (is_true (`|w (join (y,v))*pairing vertical (tv psi (join (y,v)))|<=H v)).
  by rewrite (@eY y v).
split; last exact: hSP psi.
apply: (@measure_almost_everywhere_mono R Z (Leb k) (hLeb k) _ _ _ hP)=> v hv e0 he0.
have [r [hr hR]] := hv e0 he0.
exists r; split=> // y hy.
by move: (@hR y hy); rewrite -(@eY y v) -(@eY z v).
Qed.

Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior (N m) U x)
  (hKU : smooth_compact_carrier K `<=` U).
Local Notation hUF := (fun (x : X) (_ : U x)=>Logic.I).
Local Notation Res a := (@current_open_restriction R h2 m a U (Full m) hU (hFull m) hUF).
Local Notation hPU := (@metric_local_lipschitz_domain_restriction R (M m) (M n) (Full m) U p hUF hp).
Local Notation CW a := (@current_space R h2 m U hU a).
Local Notation DW := (@current_test_space R h2 m U hU k).
Local Notation tw := (@current_test_value R h2 m U hU k).
Local Notation evW := (@current_value R h2 m U hU k).
Local Notation Ext := (@current_open_test_extension R h2 m k U (Full m) hU (hFull m) hUF).

(** Source for [slice_transverse_coordinate_in_open]: the compact
    restriction of the projection calculation to the chart domain
    in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_coordinate_in_open :
  exists (hT0 : @is_flat_current R h2 m d U hU (Res d T)) (S0 : CW k),
    @is_flat_current R h2 m k U hU S0 /\
    @is_map_slice_at R h2 m n k U hU p hPU (Res d T) hT0 z S0 /\
    forall psi : DW, is_measure_integral (Leb k) (real_total_integrand
      (fun v => rho v * pairing vertical (tw psi (join (z,v))))) (evW S0 psi)%:E.
Proof.
have [hTF [S [hSF [hTK [hSK [hAt hAction]]]]]] := slice_transverse_coordinate.
have hTU : @current_support R h2 m (Full m) (hFull m) d T `<=` U by move=> x hx; exact: hKU x (hTK x hx).
have hSU : @current_support R h2 m (Full m) (hFull m) k S `<=` U by move=> x hx; exact: hKU x (hSK x hx).
have hT0 := (@flat_current_support_neighbourhood_restriction R h2 m d (Full m) U
  (hFull m) hU hUF T hTF hTU).1.
have hS0 := (@flat_current_support_neighbourhood_restriction R h2 m k (Full m) U
  (hFull m) hU hUF S hSF hSU).1.
exists hT0, (Res k S); split=> //; split.
- exact: (@slice_transverse_open_slice R h2 m n k (Full m) U (hFull m) hU hUF p hp
    T hTF hT0 hTU z S hAt).
move=> psi.
have h := hAction (Ext psi).
rewrite current_open_restriction_evaluation.
have eTest : (fun v : Z => rho v * pairing vertical (tv (Ext psi) (join (z,v)))) =
    (fun v : Z => rho v * pairing vertical (tw psi (join (z,v)))).
  by apply: funext=> v; rewrite current_open_test_extension_values.
by rewrite -eTest.
Qed.
End CoordinateSlice.
