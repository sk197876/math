(** Federer (1969), 4.5.9 (10), pp. 483 and 489. The signed projected
    boundary identity gives the reverse inequality for the mixed
    variations. The compact scalar cutoff witnesses both actions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm
  NormDifferentialUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  AlternatingForms AlternatingPairing AlternatingProduct AlternatingZero
  ScalarCoefficients
  AlternatingDual ExteriorGrading ExteriorHomogeneousProducts
  OneCovectorInterior CurrentPositiveInteriorPairing CurrentScalarFormProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentConstantFields
  CurrentTestFormProduct CurrentDegreeTransport CurrentIntegrationCriterion
  CurrentContraction CurrentCoefficientNorms CurrentZeroCovectorMaps
  SmoothTestEvaluation
  DistributionVariationDomain MultivectorDualSealed MapSliceBallForm
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  MeasureIntegralUP MeasurePushforward SummableRealFunctionUP
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RadonMeasureUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopStatement NormalTopFunctional NormalTopBoundaryValue
  NormalTopDensityFamily NormalTopPullbackField NormalTopCutoff
  NormalTopCylinderLimit SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphMixedContractionAction SubgraphCutoffScalarProjection
  SubgraphSmoothingBoundaryContractions SubgraphProjectedActionVariation
  SubgraphBoundaryProjectedAction SubgraphNormalTopInputs SubgraphProjectedRadon
  SubgraphSmoothingBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarFormTests.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Hypothesis h : forall x : Z, setT x -> norm_domain_interior N setT x.
Local Notation D j := (@current_test_space R h2 n setT h j).
Local Notation tv j := (@current_test_value R h2 n setT h j).

(** Source for [subgraph_mixed_scalar_test]: the original compact
    product of a constant form and a scalar test as in Federer
    4.1.7, p. 355, used for the comparison of 4.5.9(10), p. 489. *)
Local Definition subgraph_mixed_scalar_test j (a : A_m Z R^o j)
    (psi : D 0) : D j :=
  @current_test_degree_transport R h2 n setT h (j + 0) j (addn0 j)
    (@current_test_form_product R h2 n j 0 setT h
      (@current_constant_form R h2 n setT h j a) psi).

(** Source for [subgraph_mixed_scalar_test_value]: the zero-degree
    factor multiplies the constant form, Federer 4.1.7, p. 355,
    as used in the mixed comparison of 4.5.9(10), p. 489. *)
Local Lemma subgraph_mixed_scalar_test_value j (a : A_m Z R^o j)
    (psi : D 0) x :
  tv j (subgraph_mixed_scalar_test a psi) x = zero_form_value (tv 0 psi x) *: a.
Proof.
rewrite /subgraph_mixed_scalar_test current_test_degree_transport_values
  current_test_form_product_values // current_constant_form_values //.
rewrite -{1}(zero_form_valueK (tv 0 psi x)).
exact: current_form_wedge_zero_scalar.
Qed.
End ScalarFormTests.

Section SubgraphMixedVariationEquality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation EX := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1)))).
Local Notation CB j := (@current_space R h2 n setT hV j).
Local Notation CX j := (@current_space R h2 (n + 1) setT hU j).
Local Notation DB j := (@current_test_space R h2 n setT hV j).
Local Notation DX j := (@current_test_space R h2 (n + 1) setT hU j).
Local Notation tvB j := (@current_test_value R h2 n setT hV j).
Local Notation tvX j := (@current_test_value R h2 (n + 1) setT hU j).
Local Notation cvB j := (@current_value R h2 n setT hV j).
Local Notation cvX j := (@current_value R h2 (n + 1) setT hU j).
Local Notation hE j := (@current_smooth_space_laws R h2 (n + 1) setT hU j).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation s := ((-1 : R) ^+ d).
Local Notation peta := (@normal_top_pullback_dual R n d).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation image := (@normal_top_image R n).
Local Notation var m := (@normal_top_variation R h2 n m).
Local Notation den m := (@normal_top_density R h2 n m).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation cB eta := (@current_constant_form R h2 n setT hV d eta).
Local Notation cX eta := (@current_constant_form R h2 (n + 1) setT hU n
  (@subgraph_mixed_covector R h2 d eta)).
Local Notation castB Q := (@current_degree_transport R h2 n setT hV
  d (d + 0) (esym (addn0 d)) Q).
Local Notation castX Q := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) Q).
Local Notation Bc T eta := (@current_contraction R h2 n d 0 setT hV
  (cB eta) (castB (bd T))).
Local Notation Qm f eta := (@current_contraction R h2 (n + 1) n 0 setT hU
  (cX eta) (castX (S f))).
Local Notation Qv f := (@normal_top_last_current R h2 d (S f)).
Local Notation bs j a psi := (@subgraph_mixed_scalar_test R h2 n hV j a psi).
Local Notation xs j a psi :=
  (@subgraph_mixed_scalar_test R h2 (n + 1) hU j a psi).
Local Notation scalar psi y := (zero_form_value (tvB 0 psi y)).
Local Notation top := (@map_slice_volume_form R h2 n).
Local Notation top_test psi := (bs n top psi).
Local Notation theta phi j := (@subgraph_projection_scalar_test R h2 n phi j).
Local Notation beta j x := (@normal_top_cutoff R j.+1 (Y (set_val x))).
Local Notation mf psi x := (zf (scalar psi (p (set_val x)))).
Local Notation repB j :=
  (@is_integration_representable_current R h2 n j setT hV).
Local Notation repX j := (@is_integration_representable_current R h2
  (n + 1) j setT hU).
Local Notation varB j Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n j setT hV Q hQ).
Local Notation varX j Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) j setT hU Q hQ).

(** Source for [subgraph_mixed_top_test_coefficient]: the scalar
    test is the coefficient of its product with the unit volume form,
    by the dual basis law (1.4.3, p. 19) used in Federer 4.5.9, p. 489. *)
Local Lemma subgraph_mixed_top_test_coefficient (psi : DB 0) y :
  @normal_top_coefficient R h2 n (top_test psi) y = scalar psi y.
Proof.
rewrite /normal_top_coefficient.
change (@MultivectorDual.evaluation R Z n (@normal_top_unit_vector R n)
  (tvB n (top_test psi) y) = scalar psi y).
rewrite subgraph_mixed_scalar_test_value.
pose L := @MultivectorDual.evaluation R Z n (@normal_top_unit_vector R n).
change (L (scalar psi y *: top) = scalar psi y).
rewrite (linZ (hom_linear L)).
change (scalar psi y * L top = scalar psi y).
have hOne : L top = 1 := @normal_top_volume_unit R h2 d.
by rewrite hOne mulr1.
Qed.

(** Source for [subgraph_mixed_test_contraction_action]: the action
    of the mixed contraction on a compact scalar test is the signed
    action of the vertical contraction on the product test, as used
    in Federer 4.5.9(10), p. 489. *)
Local Lemma subgraph_mixed_test_contraction_action (f : Z -> R)
    (eta : A_m Z R^o d) (psi : DX 0) :
  cvX 0 (Qm f eta) psi = cvX d (Qv f) (xs d (s *: peta eta) psi).
Proof.
rewrite /normal_top_last_current !current_contraction_evaluation
  current_degree_reverse_evaluation.
congr (cvX n (S f) _).
apply: (smooth_test_values_extensional (hE n)) => y _.
pose a := zero_form_value (tvX 0 psi y).
change (tvX n (xs n (@subgraph_mixed_covector R h2 d eta) psi) y =
  tvX (1 + d) (@current_test_form_product R h2 (n + 1) 1 d setT hU alpha
    (xs d (s *: peta eta) psi)) y).
rewrite (@current_test_form_product_values R h2 (n + 1) 1 d setT hU alpha
  (xs d (s *: peta eta) psi) y Logic.I) normal_top_last_form_value
  !subgraph_mixed_scalar_test_value.
apply: pairing_ext => z.
have hw := @form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 1 d.
have hp := @pairing_bilinear R X R^o n.
rewrite scalerA (bilZr hw) !(bilZr hp).
change (a * pairing z (@subgraph_mixed_covector R h2 d eta) =
  (a * s) * pairing z (form_wedge h2 (scalar_bilinear R) last (peta eta))).
rewrite subgraph_mixed_covector_pairing -mulrA; congr (a * (s * _)).
rewrite -A_m_dual_pairing.
exact: current_positive_interior_pairing.
Qed.

(** Source for [subgraph_mixed_cutoff_field]: the compact cutoff
    product has the signed pulled-back boundary field, as needed to
    pass to the integral in Federer 4.5.9(10), p. 489. *)
Local Lemma subgraph_mixed_cutoff_field (psi : DB 0) (eta : A_m Z R^o d)
    j (x : UT) :
  tvX d (xs d (s *: peta eta) (theta (top_test psi) j)) (set_val x) =
    (s * beta j x) *: field (bs d eta psi) x.
Proof.
rewrite subgraph_mixed_scalar_test_value subgraph_projection_scalar_test_value.
have sc (r : R) : zero_form_value (zf r) = r :=
  @current_scalar_zero_form_inverse R (n + 1) r.
rewrite sc subgraph_mixed_top_test_coefficient.
rewrite /normal_top_pullback_field.
change ((beta j x * scalar psi (p (set_val x))) *: (s *: peta eta) =
  (s * beta j x) *: (peta (tvB d (bs d eta psi) (p (set_val x))))).
rewrite subgraph_mixed_scalar_test_value (linZ (hom_linear peta)) !scalerA.
congr (_ *: _); ring.
Qed.

(** Source for [subgraph_mixed_projected_action]: the mixed signed
    scalar projected action follows from (7) of Federer 4.5.9, p. 489.
    The two compact cutoff actions agree at every index. *)
Local Lemma subgraph_mixed_projected_action (f : Z -> R) (T : CB n)
    (eta : A_m Z R^o d) (psi : DB 0) :
  @subgraph_current_hypotheses R h2 n T f ->
  forall hM : repX 0 (Qm f eta), is_radon_measure (image (var 0 (Qm f eta))) ->
  forall hVf : repX d (Qv f), is_radon_measure (image (var d (Qv f))) ->
  is_measure_integral (var 0 (Qm f eta))
    (real_total_integrand (fun x : UT => ed 0 (den 0 (Qm f eta) x) (mf psi x)))
    (s * (-cvB 0 (Bc T eta) psi))%:E.
Proof.
move=> hHyp hM hrM hVf hrV.
pose w := bs d eta psi.
have h7 := @federer_4_5_9_7 R h2 d f T hHyp w.
have eB : cvB d (bd T) w = cvB 0 (Bc T eta) psi.
  by rewrite current_contraction_evaluation current_degree_reverse_evaluation.
rewrite eB in h7.
have [a [ha hA]] := @subgraph_scalar_projection_cutoff_limit R h2 n
  (top_test psi) (Qm f eta) hM hrM.
have [b [_ hb]] := @normal_top_pullback_field_bounded R h2 d w.
pose chi j := xs d (s *: peta eta) (theta (top_test psi) j).
have hValues j x := @subgraph_mixed_cutoff_field psi eta j x.
have hRange j (x : UT) : `|s * beta j x| <= 1.
  have /andP [h0 h1] := @normal_top_cutoff_range R j.+1 (Y (set_val x)).
  by rewrite normrM normrX normrN1 expr1n mul1r (ger0_norm h0).
have hEventual (x : UT) : exists N, forall j, (N <= j)%N -> s * beta j x = s.
  have [N hN] := @normal_top_cutoff_eventually R (Y (set_val x)).
  exists N => j hj; by rewrite (hN j.+1 (leqW hj)) mulr1.
have hL := @normal_top_cutoff_limit R h2 n d (Qv f) hVf hrV (field w)
  (@normal_top_pullback_support R h2 n d w) b
  (@normal_top_pullback_support_compact R h2 n d w)
  (@normal_top_pullback_field_continuous R h2 n d w) hb
  (@normal_top_pullback_field_zero R h2 n d w) chi (fun j x => s * beta j x)
  1 s (-cvB 0 (Bc T eta) psi) ler01 hValues hRange hEventual h7.
have eL : (fun j => (cvX 0 (Qm f eta) (theta (top_test psi) j))%:E) =
    (fun j => (cvX d (Qv f) (chi j))%:E).
  by apply: funext => j; rewrite subgraph_mixed_test_contraction_action.
rewrite eL in hA.
have e := extended_order_limit_unique hA hL.
rewrite e in ha.
have eField :
    (fun x : UT => ed 0 (den 0 (Qm f eta) x) (zf
      (@normal_top_coefficient R h2 n (top_test psi) (p (set_val x))))) =
    (fun x : UT => ed 0 (den 0 (Qm f eta) x) (mf psi x)).
  by apply: funext => x; rewrite subgraph_mixed_top_test_coefficient.
by rewrite eField in ha.
Qed.

(** Source for [federer_4_5_9_10_mixed]: the mixed projected
    variation identity of Federer 4.5.9(10), p. 483, using (7)
    and the smoothing upper bound (p. 489). The lower covector is
    arbitrary, in particular any omitted-coordinate product. *)
Theorem federer_4_5_9_10_mixed (f : Z -> R) (T : CB n) (eta : A_m Z R^o d) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (hB : repB 0 (Bc T eta)) (hM : repX 0 (Qm f eta)),
    measure_pushforward p (varX 0 (Qm f eta) hM) = varB 0 (Bc T eta) hB.
Proof.
move=> hHyp.
have [hB [hM hDom]] := @subgraph_smoothing_mixed_projected_bound
  R h2 d f T eta hHyp.
have [hBt [hVf _]] := @subgraph_smoothing_vertical_projected_bound
  R h2 d f T hHyp.
have [_ [_ hrV _]] := @subgraph_normal_top_inputs R h2 d f T hHyp.
rewrite normal_top_last_variation_current in hrV.
have hrM : is_radon_measure (image (var 0 (Qm f eta))).
  apply: (@subgraph_normal_top_variation_image_radon R h2 n 0 (Qm f eta) hM
    (varB 0 (Bc T eta) hB)
    (@current_open_ambient_variation_measure R h2 n 0 setT hV (Bc T eta) hB)
    (@subgraph_base_variation_radon R h2 n 0 (Bc T eta) hB)) => B.
  by rewrite (@subgraph_normal_top_variation_image_ambient R h2 n 0
    (Qm f eta) hM); exact: hDom.
have hComass (psi : DB 0) (x : UT) :
    @current_form_comass R h2 (n + 1) 0 (mf psi x) <=
    @current_form_comass R h2 n 0 (tvB 0 psi (p (set_val x))).
  by rewrite !current_zero_form_coefficient_norm
    current_scalar_zero_form_inverse.
have hAct (psi : DB 0) : exists a : R,
    is_measure_integral (var 0 (Qm f eta))
      (real_total_integrand (fun x : UT =>
        ed 0 (den 0 (Qm f eta) x) (mf psi x))) a%:E /\
    `|cvB 0 (Bc T eta) psi| <= `|a|.
  exists (s * (-cvB 0 (Bc T eta) psi)); split.
    exact: subgraph_mixed_projected_action hHyp hM hrM hVf hrV.
  by rewrite normrM normrX normrN1 expr1n mul1r normrN.
have hRev := @subgraph_projected_action_variation R h2 n 0 0
  (Qm f eta) hM (Bc T eta) hB hrM (fun psi x => mf psi x) hComass hAct.
exists hB, hM; apply: funext => B.
apply/le_anti/andP; split; [exact: hDom | exact: hRev].
Qed.

End SubgraphMixedVariationEquality.
