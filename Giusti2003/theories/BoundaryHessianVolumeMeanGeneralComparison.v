(** Giusti (2003), section 10.2, equation (10.39). Remove
    the constant part of the signed load by a normal quadratic.
    The oscillation is unchanged by the constant Hessian of
    that quadratic. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  EuclideanRankOneInner EuclideanStiefelInnerSplitting InnerProductRestriction
  SymmetricOperatorNorm RealMetricBackground BorelFunctionUP BorelFunctionBasic NormRegularityOperations
  HomCompositionDeterminant FiniteNormMetricPolish RadialHolderExtensionPolar LatticeL1ApproximationLaws
  EllipticTestExtension EllipticFiniteTestIntegrals ClassOneWeakHarmonic MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import BoundaryNormalQuadratic.
From Federer Require Import FiniteMeasureBoundedNorm MeasurableTotalBasic SummableRealArithmetic
  NormHigherCurveDerivativeUP EuclideanCoordinateTopology.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction
  DirichletGradientAssembly BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryHalfCubeVolumeHessian BoundaryDirichletZeroExtension
  BoundaryMatchingTraceSubtraction BoundaryInhomogeneousHessianGeneralComparison
  BoundaryNormalQuadraticEquation BoundaryNormalQuadraticWeakHessian BoundaryFlatTraceSubtraction
  BoundaryNormalAffineTests BoundaryGradientMeanComparison BoundaryTraceDifferenceMoment
  BoundaryWeakComparisonSubtraction BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianVolumeMeanGeneralComparison.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation e := (@coordinate_basis R m).
Local Notation W0 r := (r/2).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable M0 : R.
Hypotheses (hM0 : 0 < M0) (hA : (op A <= M0%:E)%E).


Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation col Z i x := (@giusti_10_61_assemble_gradient R m k (fun l j => Z i l j x)).
Local Notation Full G x := (\sum_(i < m) (NH (G i x))^+2).
Local Notation weak r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).
Local Notation entry F l j := (fun x => F x (e l) j).


Hypotheses (hEta : 0 < eta) (hEta1 : eta < 1).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation p := (m.+2).
Local Notation hp := ((2:R)^+p).
Local Notation sub F L := (fun x : X => F x-L).
Local Notation MP s := (s*(2*s)^+n).
Local Notation cen F avg := (fun i => sub (F i) (@giusti_10_61_assemble_gradient R m k (avg i))).
Local Notation mean s F avg := (forall i l j, I (Q s) (entry (F i) l j) (avg i l j*MP s)).
Local Notation normal := (@giusti_10_25_normal_affine_gradient R n k).



Local Notation qgrad b := (@giusti_10_9_normal_gradient R n k b).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation coord V i j := (V (e i) j).

Local Lemma giusti_10_39_column_subtraction (V Z : H) i j :
  coord (V-Z) i j = coord V i j-coord Z i j.
Proof.
have h := congr1 (fun z : Y => z j) (@hom_addE R X Y (V-Z) Z (e i)).
by rewrite subrK ffunE in h; rewrite h addrK.
Qed.

Local Lemma giusti_10_39_shifted_mean_column t (F : X -> H) (L : H) avg w :
  mu (Q t) setT = (MP t)%:E ->
  (forall i j, I (Q t) (entry (sub F L) i j) (avg i j*MP t)) ->
  I (Q t) (sq (sub (sub F L) (build avg))) w ->
  let avg0 i j := avg i j+coord L i j in
  (forall i j, I (Q t) (entry F i j) (avg0 i j*MP t)) /\
  I (Q t) (sq (sub F (build avg0))) w.
Proof.
move=> hmT hMean hOsc avg0; split.
- move=> i j.
  have hC := @finite_measure_constant_integral R E (mu (Q t)) (hm (Q t)) (MP t) (coord L i j) hmT.
  have hC0 : I (Q t) (fun _ => coord L i j) (coord L i j*MP t).
    by apply: (measure_integral_graph_equivalent _ hC)=> x z; rewrite real_total_integrand_graph.
  have h := @real_total_integral_add R E (mu (Q t)) (hm (Q t)) _ _ _ _ (hMean i j) hC0.
  rewrite -mulrDl in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph giusti_10_39_column_subtraction subrK.
have e0 : build avg0 = build avg+L.
  have hE i : build avg0 (e i) = (build avg+L) (e i).
    apply/ffunP=> j.
    by rewrite hom_addE ffunE !giusti_10_61_assembled_gradientE.
  apply: hom_ext=> x.
  have hSum (P : H) : P x = \sum_i x i *: P (e i).
    rewrite -{1}(euclidean_coordinate_expansion x) linear_sum.
    by apply: eq_bigr=> i _; rewrite linearZ.
  rewrite (hSum (build avg0)) (hSum (build avg+L)).
  by apply: eq_bigr=> i _; rewrite hE.
apply: (measure_integral_graph_equivalent _ hOsc)=> x z.
by rewrite !real_total_integrand_graph e0 opprD addrA addrAC.
Qed.

Theorem giusti_10_39_half_cube_inhomogeneous_hessian_general_comparison :
  exists C : R, 0 <= C /\ forall r t : R, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) (gavg : Y) g0 (b : 'I_m -> R),
    Trace u F -> MY (Q r) (fun x => g x-gavg) g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => dotY (g x) (phi x)) s) ->
    (forall i l j, weak r i (entry F l j) (entry (G i) l j)) ->
    (forall i, MH (Q r) (G i) (b i)) ->
    forall (L : 'I_m -> H) (d0 : 'I_m -> R),
      (forall i, I (Q r) (sq (sub (G i) (L i))) (d0 i)) ->
      exists avg d, mean t G avg /\ I (Q t) (fun x => Full (cen G avg) x) d /\
      d <= C*((t/r)^+p*(\sum_i d0 i)+g0).
Proof.
have [C [hC hOsc]] := @giusti_10_39_half_cube_general_comparison_with_volume_moment R n k A c hc hRank M0 hM0 hA eta hEta hEta1.
exists C; split=> // r t hr ht htr u g F G gavg g0 b hTrace hg hEq hD2 hb L d0 hd0.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [a0 [_ [hA0 _]]] := @giusti_10_9_normal_quadratic_load R n k A c M0 (-gavg) hA hStrong.
have [v [hV [hReg hVeq]]] := @giusti_10_39_normal_quadratic_weak_load R n k A a0 gavg hA0 r hr.
have hV2 := @giusti_10_39_normal_quadratic_weak_hessian R n k a0 v r hr hV (fun x hx => (hReg x hx).2).
pose V := D v.
pose W i := qgrad a0 (e i).
pose u0 x := u x-v x.
pose Fw x := F x-V x.
pose G0 i := sub (G i) (W i).
pose L0 i := L i-W i.
have hT := @giusti_10_39_flat_trace_subtraction R n k u v F V hTrace hV.
have hWeak phi : is_elliptic_system_test (Q r) phi -> exists s : R,
    I half (fun x => a (Fw x) (D phi x)) s /\ I half (fun x => dotY (g x-gavg) (phi x)) s.
  move=> hPhi.
  have [s [hs hS]] := hEq phi hPhi.
  have [q [hq hQ]] := hVeq phi hPhi.
  exists (s-q); split.
  - have h := @real_total_integral_subtract R E (mu half) (hm half) _ _ _ _ hs hq.
    by apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite !real_total_integrand_graph /Fw (bilBl (elliptic_form_symmetric_bilinear A).1).
  have h := @real_total_integral_subtract R E (mu half) (hm half) _ _ _ _ hS hQ.
  by apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite !real_total_integrand_graph (bilBl (inner_bilinear hY)).
have hD0 i l j : weak r i (entry Fw l j) (entry (G0 i) l j).
  have h := @giusti_10_32_subtract_weak_derivatives R m (Q r) (Qi r) 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ (hD2 i l j) (hV2 i l j).
  have e0 (P Q0 : X -> H) : entry (fun x => P x-Q0 x) l j = fun x => entry P l j x-entry Q0 l j x.
    by apply: funext=> x; rewrite giusti_10_39_column_subtraction.
  by rewrite /Fw /G0 !e0.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n r hr.
have hmR : mu (Q r) setT=(MP r)%:E by rewrite /measure_restrict setIT hVol.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hBG i : exists d, MH (Q r) (G0 i) d.
  have hMarker := @measurable_total_constant R E HT (mu (Q r)) (hm (Q r)) (W i).
  have hI0 := @finite_measure_constant_integral R E (mu (Q r)) (hm (Q r)) (MP r) ((NH (W i))^+2) hmR.
  have hI1 : I (Q r) (fun x => (NH (W i))^+2) (((NH (W i))^+2)*(MP r)).
    by apply: (measure_integral_graph_equivalent _ hI0)=> x z; rewrite real_total_integrand_graph.
  have [d [hd _]] := @giusti_10_25_field_difference_moment R E H _ hH (mu (Q r)) (hm (Q r)) hSep
    (G i) (fun _ => W i) (b i) _ (hb i) (conj hMarker hI1).
  by exists d.
have [b0 hb0] := choice hBG.
have hI0 i : I (Q r) (sq (sub (G0 i) (L0 i))) (d0 i).
  apply: (measure_integral_graph_equivalent _ (hd0 i))=> x z.
  by rewrite !real_total_integrand_graph /G0 /L0 opprB addrA subrK.
have [avg [d [hMean [hI hCap]]]] := @hOsc r t hr ht htr u0 (fun x => g x-gavg) Fw G0 g0 b0 hT hg hWeak hD0 hb0
  L0 d0 hI0.
pose avg0 i l j := avg i l j+coord (W i) l j.
have hUMt := (@giusti_10_7_half_cube_volume R n t ht).2.
have hmT : mu (Q t) setT=(MP t)%:E by rewrite /measure_restrict setIT hUMt.
have hKC i : M (Q t) HT (sub (G0 i) (build (avg i))).
  have hSub := @giusti_10_7_half_cube_nested R n t r htr.
  have hMeas := (@giusti_10_7_half_cube_volume R n t ht).1.
  have [hM _] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
    (Q r) (Q t) hSub hMeas (G0 i) (b0 i) (hb0 i).1 (hb0 i).2.
  exact: (@giusti_10_39_shifted_column_measurable R E m k (mu (Q t)) (hm (Q t)) (G0 i) (build (avg i)) hM).
have [d1 [hD1 hd1]] := @giusti_10_39_hessian_column_moments R E m k (mu (Q t)) (hm (Q t))
  (cen G0 avg) d hKC hI.
have hOut i := @giusti_10_39_shifted_mean_column t (G i) (W i) (avg i) (d1 i) hmT (hMean i) (hD1 i).
exists avg0,d; split; first by move=> i; exact: (hOut i).1.
split; last exact: hCap.
rewrite -hd1.
exact: (@elliptic_finite_test_integrals_sum R E (mu (Q t)) (hm (Q t)) 'I_m _ _ (fun i => (hOut i).2)).
Qed.
End BoundaryHessianVolumeMeanGeneralComparison.
