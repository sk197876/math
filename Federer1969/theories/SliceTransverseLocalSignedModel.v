(** Federer (1969), 4.3.11, p. 449: identify the unsigned
    and signed multiplicity of the original chart away
    from the boundary. The original source coefficient is
    constant there by 4.1.31(2), pp. 389–390. Apply the
    image action of 4.1.25, p. 383, and signed area
    of 3.2.5, p. 244. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws NormDifferentialDirectional HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric ExteriorGrading FiniteExteriorPowers ExteriorMaps AlternatingForms
  ExteriorMapNormContinuity AlternatingPairing EuclideanTopScalarCoordinate EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity
  EuclideanCartesianLinear EuclideanLinearJacobian EuclideanLinearMaps InnerUnitNormalization ExteriorNorm
  CurrentSpaces CurrentPointEvaluation FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzLebesgueAction CurrentLipschitzLebesgueActionDensity CurrentLipschitzLebesgueActionIntegrand
  CompactSummableMultivectors CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  LipschitzUP LipschitzBasic EuclideanLebesgueDimensions HausdorffMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality RealSubsetIntegralGraph SummableRealFunctionUP PartialFunctionBasic MeasureSubsetIntegral
  RealMetricBackground SliceTransverseChartArea.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalSignedModel.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m N : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (IT N) m).
Variables (F : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hF : @is_metric_lipschitz R (XT m) (XT N) (U m) F)
  (hFInner : @is_metric_lipschitz R (IT m) (IT N) (U m) F)
  (hD : is_norm_class_one_field (NX m) (NX N) (U m) F J).
Local Notation hImage := (fun (_ : E m) (_:True)=>Logic.I).
Local Notation hLocal := (@metric_lipschitz_is_local R (XT m) (XT N) (U m) F hF).
Variables (A : set (IT m)) (P : E N->E m).
Hypotheses (hA : measure_measurable Leb A)
  (hP : forall u,A u -> P (F u)=u).
Variable xi : @compact_summable_multivector_space R h2 m m (U m) (hU m).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi).
Local Notation T := (@compact_summable_multivector_current R h2 m m (U m) (hU m) xi).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 m N m
  (U m) (U N) (hU m) (hU N) F hImage hLocal T
  (@current_lipschitz_lebesgue_action_density_flat R h2 m m (U m) (hU m) xi)).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation r := (fun u=>@euclidean_top_scalar_coordinate R h2 m (raw u)).
Variable c : R.
Hypotheses (hJ : forall u,A u -> injective (J u))
  (hConst : measure_almost_everywhere_on Leb A [set u | r u=c]).
Local Notation test := (@current_test_space R h2 N (U N) (hU N) m).
Local Notation tv := (@current_test_value R h2 N (U N) (hU N) m).
Local Notation cv := (@current_value R h2 N (U N) (hU N) m).
Local Notation orient u := (euclidean_differential_orientation (J u)).
Local Notation word u := (euclidean_differential_top_word (J u)).
Local Notation jac u := (euclidean_linear_jacobian m (J u)).
Local Notation eta := (fun x=>c*:orient (P x)).

(** Source for [slice_transverse_local_signed_model]: the
    literal signed constant chart model on each neighbourhood
    excluding boundary points in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_local_signed_model (psi : test) :
  measure_almost_everywhere Leb [set u | A u \/ r u=0 \/ tv psi (F u)=0] ->
  is_measure_subset_integral H (F @` A) (real_total_integrand
    (fun x=>pairing (eta x) (tv psi x))) (cv Push psi)%:E.
Proof.
move=> hOff.
have hI0 := @current_lipschitz_lebesgue_action R h2 m N m xi F hF psi.
pose g u := r u*pairing (word u) (tv psi (F u)).
have hG : is_measure_integral Leb (real_total_integrand g) (cv Push psi)%:E.
  apply: (measure_integral_graph_equivalent _ hI0)=> u t.
  rewrite current_lipschitz_lebesgue_action_integrand_graph real_total_integrand_graph.
  have hDu := @norm_class_one_differential R (E m) (E N) (NX m) (NX N) (U m) F J hD u Logic.I.
  have eU : pairing (exterior_power_map (hom_as_linear (J u)) m (raw u)) (tv psi (F u))=g u.
    by rewrite {1}(@euclidean_top_scalar_reconstruction R h2 m (raw u))
      linearZ (bilZl (@pairing_bilinear R (E N) R^o m)) exterior_power_map_e_lambda.
  split.
  - move=> [B [hB hBVal]].
    have eB := @norm_differential_unique R (E m) (E N) (NX m) (NX N) (hNX m) (hNX N)
      (U m) F u B (J u) hB hDu.
    by rewrite eB eU in hBVal.
  move=> h; exists (J u); by rewrite eU; split.
pose q (x : IT N) : real_line_metric R := pairing (eta x) (tv psi x).
pose a u := q (F u)*jac u.
pose a0 u := if pselect (A u) then a u else 0.
have hQE u : A u -> a u=c*pairing (word u) (tv psi (F u)).
  move=> hu.
  have hJ0 := lt0r_neq0 ((euclidean_linear_jacobian_top_positive (J u)).2 (@hJ u hu)).
  have eOri : orient u=(jac u)^-1*:word u.
    rewrite /euclidean_differential_orientation /inner_unit_normalization.
    change ((@exterior_norm R (euclidean_two_nonzero R) (E N)
      (@euclidean_inner_product R N) (@euclidean_inner_productP R N) m (word u))^-1*:word u =
      (jac u)^-1*:word u).
    by rewrite -euclidean_linear_jacobian_top_word.
  rewrite /a /q (@hP u hu) eOri !(bilZl (@pairing_bilinear R (E N) R^o m)).
  change ((c*((jac u)^-1*pairing (word u) (tv psi (F u))))*jac u =
    c*pairing (word u) (tv psi (F u))).
  have e : c*((jac u)^-1*pairing (word u) (tv psi (F u)))*jac u =
      c*pairing (word u) (tv psi (F u))*((jac u)^-1*jac u) by ring.
  by rewrite e mulVf // mulr1.
have hI : is_measure_integral Leb (real_total_integrand a0) (cv Push psi)%:E.
  apply: (@measure_integral_almost_equal R (E m) Leb hLeb _ _ _ hG).
  have hCA := (measure_almost_everywhere_on_implication Leb _ _).1 hConst.
  apply: (@measure_almost_everywhere_mono R (E m) Leb hLeb _ _ _
    (measure_almost_everywhere_and hLeb hOff hCA))=> u [hO hC].
  exists (g u)%:E; split; first by rewrite real_total_integrand_graph.
  rewrite real_total_integrand_graph /a0.
  case: pselect=> hu.
  - by rewrite (@hQE u hu) /g (hC hu).
  case: hO=> [hA0|[hZ|hZ]]; first exact: False_rect _ (hu hA0).
  - by rewrite /g hZ mul0r.
  by rewrite /g hZ (lin0 ((@pairing_bilinear R (E N) R^o m).2 (word u))) mulr0.
apply: (@slice_transverse_chart_area R m N F A J hFInner hA
  (fun u v hu hv e=>ltac:(by rewrite -(@hP u hu) -(@hP v hv) e)) (fun u _=>norm_class_one_differential hD Logic.I)
  q (cv Push psi)%:E).1.
apply: (@real_subset_integral_total R (IT m) Leb A a a0 (cv Push psi)%:E _ _).2 hI;
  by move=> u hu; rewrite /a0; case: pselect.
Qed.
End LocalSignedModel.
