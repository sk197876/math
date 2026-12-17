(** Federer (1969), 4.3.14, p. 453. Apply the integral of slices
    in 4.3.2(1), p. 438, on the compact support of a radial test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  NormRegularity NormDifferentialLocal NormDifferentialDirectional
  InnerNorm HilbertFormCompactness EuclideanRadialDifferential EuclideanLebesgueDimensions
  AlternatingForms AlternatingDual AlternatingZero AlternatingProduct ScalarCoefficients ExteriorHomogeneousProducts
  CurrentSpaces CurrentDegreeTransport CurrentSupportGeometry CurrentSupportAgreement
  CurrentScalarCutoffs CurrentConstantFields CurrentScalarFormProduct CurrentTestFormProduct
  CurrentContraction CurrentMapDifferential FlatCurrentsUP SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactSet SmoothCompactImage SmoothFormPullbackUP SmoothFormPullbackSealed
  MapSliceBallForm MapSliceLocalFlat MapSliceSmoothLimit SlicePropertiesIntegral SliceIteratedTopTests
  SubgraphLocalHeightSliceIntegral SliceLocalFibreSupport SliceScalarLocalTestAgreement
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP LipschitzUP CurrentConeRadialCovector CurrentConeRadialSmooth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSliceIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hN d)).
Local Notation U d := (@setT (X d)).
Local Notation hU d := (fun (x : X d) (_ : True) => norm_full_domain_interior (N d) x).
Local Notation C d p := (@current_space R h2 d (U d) (hU d) p).
Local Notation DT d p := (@current_test_space R h2 d (U d) (hU d) p).
Local Notation ST d p := (@current_smooth_space R h2 d (U d) (hU d) p).
Local Notation TS d p := (@current_test_support R h2 d p (U d) (hU d)).
Local Notation tv d p := (@current_test_value R h2 d (U d) (hU d) p).
Local Notation ev d p := (@current_smooth_value R h2 d (U d) (hU d) p).
Local Notation cv d p := (@current_value R h2 d (U d) (hU d) p).
Local Notation hE d p := (@current_smooth_space_laws R h2 d (U d) (hU d) p).
Local Notation inc d p := (smooth_test_inclusion (hE d p)).
Local Notation TC d p q e := (@current_test_degree_transport R h2 d (U d) (hU d) p q e).
Local Notation m := (k+1)%N.
Local Notation d := (1+k)%N.
Local Notation f := (@euclidean_radial_norm R n).
Local Notation fLip := (@current_cone_radial_lipschitz R n).
Local Notation im := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Rad := (@current_cone_radial_covector R n).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation Coeff := (@slice_iterated_top_form_coefficient R 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation L T := (@is_locally_flat_current R h2 n m (U n) (hU n) T).
Local Notation Sh g hg T hT y := (@map_slice_local R h2 n 1 k (U n) (hU n) g hg T hT y).
Local Notation At g hg T hT y Z := (@is_map_slice_local_at R h2 n 1 k (U n) (hU n) g hg T hT y Z).

(** Federer (1969), 4.3.14, p. 453, uses [C⌞Df] inside
    4.3.2(1), p. 438. The displayed action here holds on any
    compact test away from zero. The test coefficient is exactly
    [Df ∧ psi], with the change of degree index only. *)
Lemma current_cone_radial_slice_integral (T : C n m) (hT : L T) (psi : DT n k) :
  ~ TS n k psi 0 ->
  exists chi : DT n m,
    (forall x, tv n m chi x = form_reindex (addnC 1 k)
      (form_wedge h2 (scalar_bilinear R) (Rad x) (tv n k psi x))) /\
    is_measure_integral Leb (real_total_integrand (fun y => cv n k (Sh f fLip T hT y) psi))
      (cv n m T chi)%:E.
Proof.
move=> hOff.
pose B := TS n k psi.
have hB : @compact (XT n) B := smooth_test_support_compact (hE n k) psi.
have hNonzero x : B x -> x != 0.
  move=> hx; apply/eqP=> e; apply: hOff; by rewrite -e.
have [G [W [hG [hW [hBW [hWP hAgree]]]]]] :=
  @current_cone_radial_smooth_replacement R n B hB hNonzero.
have hWInt x (hx : W x) : norm_domain_interior (N n) W x.
  apply: (@norm_domain_interior_neighbourhood R (X n) (N n) (hN n) W x).2.
  by move: hW; rewrite openE=> h; exact: h x hx.
pose gLip := @map_slice_smooth_local_lipschitz R n 1 (U n) G hG.
pose K := @Build_smooth_compact_set R (X n) (N n) (hN n) (U n) B (fun _ _ => Logic.I) hB.
pose J := @smooth_compact_image R (X n) (X 1) (N n) (N 1) (hN n) (hN 1)
  (U n) (U 1) G im (norm_class_continuous (hG 0%N)) K.
have [gamma [A [_ [hJA [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 1 (U 1) (hU 1) J.
pose omega := TC 1 (1+0)%N 1 (addn0 1) (@current_test_form_product R h2 1 1 0
  (U 1) (hU 1) (@current_constant_form R h2 1 (U 1) (hU 1) 1 Omega) gamma).
have hOmega y : smooth_compact_carrier J y -> tv 1 1 omega y = Omega.
  move=> hy; rewrite /omega current_test_degree_transport_values.
  rewrite (@current_test_form_product_values R h2 1 1 0 (U 1) (hU 1)
    (@current_constant_form R h2 1 (U 1) (hU 1) 1 Omega) gamma y Logic.I).
  by rewrite current_constant_form_values // (hOne y (hJA y hy))
    current_form_wedge_zero_scalar scale1r.
pose Pb := @SmoothFormPullback.operator R h2 n 1 1 (U n) (U 1) (hU n) (hU 1) G im hG.
pose Aform := Pb (inc 1 1 omega).
pose Bform := @current_test_form_product R h2 n 1 k (U n) (hU n) Aform psi.
pose chi := TC n d m (addnC 1 k) Bform.
have hCoeff x : tv n m chi x = form_reindex (addnC 1 k)
    (form_wedge h2 (scalar_bilinear R) (Rad x) (tv n k psi x)).
  rewrite /chi current_test_degree_transport_values /Bform
    (@current_test_form_product_values R h2 n 1 k (U n) (hU n) Aform psi x Logic.I).
  case: (pselect (B x))=> hx.
  - have hWx := hBW x hx.
    have hF := @euclidean_radial_differential R n x (hWP x hWx).
    have hD1 := @norm_differential_restrict R (X n) (X 1) (N n) (N 1) (U n) W f x
      (euclidean_radial_gradient x) (fun _ _ => Logic.I) (hWInt x hWx) hF.
    have hD2 := @norm_differential_domain_agreement R (X n) (X 1) (N n) (N 1) (hN n)
      W f G x (euclidean_radial_gradient x) hAgree hD1.
    pose DG := @current_map_differential R n 1 (U n) G x.
    have hDG := @current_map_differential_actual R n 1 (U n) G hG x Logic.I.
    have hD3 := @norm_differential_restrict R (X n) (X 1) (N n) (N 1) (U n) W G x
      DG (fun _ _ => Logic.I) (hWInt x hWx) hDG.
    have eD : DG = euclidean_radial_gradient x := norm_differential_unique (hN n) (hN 1) hD3 hD2.
    have hPull := @smooth_form_pullback_values R n 1 1 (U n) (U 1) (ST 1 1) (ST n 1)
      (ev 1 1) (ev n 1) G Pb (@SmoothFormPullback.laws R h2 n 1 1 (U n) (U 1)
        (hU n) (hU 1) G im hG) (inc 1 1 omega) x DG Logic.I hDG.
    have hJx : smooth_compact_carrier J (G x) by exists x.
    change (ev n 1 Aform x = A_m_dual (hom_as_linear DG) (tv 1 1 omega (G x))) in hPull.
    by rewrite hPull eD (hOmega _ hJx) current_cone_radial_volume_pullback.
  have hz := @map_slice_test_value_outside R h2 n (U n) (hU n) k psi x Logic.I hx.
  by rewrite hz !(bil0r (@form_wedge_bilinear R h2 (X n) R^o _ (scalar_bilinear R) 1 k)).
pose Phi y := Coeff (tv 1 1 omega y).
have [hPhi hVol] := @slice_iterated_top_test_scalar R h2 1 omega.
have hI := @subgraph_local_slice_smooth_test_integral R h2 n 1 k (U n) (hU n)
  G gLip hG T hT psi Phi omega hPhi hVol.
rewrite current_contraction_evaluation current_degree_transport_evaluation in hI.
have eCast : esym (addnC k 1) = addnC 1 k := Prop_irrelevance _ _.
rewrite eCast -/Bform -/chi in hI.
exists chi; split; first exact hCoeff.
have hS g (hg : @is_locally_metric_lipschitz R (XT n) (XT 1) (U n) g) :
    measure_almost_everywhere Leb [set y | At g hg T hT y (Sh g hg T hT y)].
  apply: (measure_almost_everywhere_mono hLeb _
    (@federer_4_3_1_slice_locally_flat R h2 n 1 k (U n) (hU n) g hg T hT))=> y hy.
  exact: hy.1.
apply: (measure_integral_almost_equal hLeb hI).
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb
  (hS G gLip) (hS f fLip)))=> y [hyG hyf].
have hEvals := @slice_scalar_local_test_map_agreement R h2 n k f G fLip gLip T hT psi W hWInt
  y (Sh f fLip T hT y) (Sh G gLip T hT y) hBW hAgree hyf hyG.
have hP : Phi y * cv n k (Sh G gLip T hT y) psi = cv n k (Sh f fLip T hT y) psi.
  rewrite hEvals; case: (pselect (smooth_compact_carrier J y))=> hy.
  - by rewrite /Phi (hOmega y hy) (current_cone_volume_one h2).1 mul1r.
  have hz : cv n k (Sh G gLip T hT y) psi = 0.
    apply: current_test_disjoint_support_zero=> x hx hpsi.
    have [hGx _] := @slice_local_fibre_support R h2 n 1 k G gLip T hT y
      (Sh G gLip T hT y) hyG x hx.
    apply: hy; by exists x.
  by rewrite hz mulr0.
exists (cv n k (Sh f fLip T hT y) psi)%:E; split; apply/real_total_integrand_graph;
  by rewrite ?hP.
Qed.
End CurrentConeRadialSliceIntegral.
