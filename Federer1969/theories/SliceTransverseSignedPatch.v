(** Federer (1969), 4.3.11, p. 449: the signed coordinate
    coefficient determines both the original pointwise
    multiplicity and the sign of the original orientation.
    Compare local representations using the oriented
    integration of 4.1.31, pp. 389–391. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm ExteriorGrading
  AlternatingPairing EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationBasic
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentExistence SubmanifoldOrientationCurrentRepresentation
  SubmanifoldBorel CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentEvaluation CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentOpenRestriction CurrentOpenRestrictionVariation HausdorffMeasure HausdorffClosedCoverAgreement InnerOwnNormTopology
  MetricDensities BorelRegularMeasureUP MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness OpenSubtypeTraceMeasure OpenSubspaceMeasure
  SubspaceBorelRegularMeasure OpenSubspaceSupportedIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionUP SliceTransverseOriginalDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedPatch.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Hypothesis hM : (0<m)%N.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (real_norm_metric_space (@current_vector_mass_real_norm R h2 N m)).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation hH := (@hausdorff_measure_is_measure R XT m).
Variables (U W : set XT).
Hypotheses (hU : forall x,U x -> norm_domain_interior NX U x)
  (hW : forall x,W x -> norm_domain_interior NX W x) (hWU : forall x,W x -> U x)
  (hOpen : open W).
Local Notation C U hU := (@current_space R h2 N U hU m).
Local Notation G U hU T hT := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation Rep U hU := (@is_integration_representable_current R h2 N m U hU).
Variable (T : C U hU) (hT : Rep U hU T).
Local Notation S := (@current_open_restriction R h2 N m W U hW hU hWU T).
Local Notation D := (@current_test_space R h2 N W hW m).
Local Notation cv := (@current_value R h2 N W hW m).
Local Notation tv := (@current_test_value R h2 N W hW m).
Variable B : set XT.
Local Notation BT := (set_type B).
Local Notation tau := (@open_subspace_measure R XT B H).
Variables (eta0 : X->V) (c : R).
Local Notation eta := (fun b : BT=>eta0 (set_val b)).
Hypotheses (hBW : B `<=` W) (hB : @is_euclidean_submanifold R N m 1%N B)
  (hEta : @is_submanifold_orienting_field R h2 N m B eta)
  (hFinite : (H B< +oo)%E) (hc : c!=0).
Hypothesis hAction : forall psi : D,
  is_measure_subset_integral H B (real_total_integrand (fun x=>c*pairing (eta0 x) (tv psi x))) (cv S psi)%:E.
Variable b : BT.
Local Notation x := (set_val b).
Local Notation bW := (@open_subtype_inclusion XT B W hBW b).
Local Notation bU := (@current_open_domain_inclusion R N W U hWU bW).
Local Notation H0 := (measure_restrict H B).
Local Notation sign := (if c<0 then -1 else 1).
Local Notation etaS := (fun q : BT=>(sign*:eta q:V)).

(** Source for [slice_transverse_signed_patch]: the original
    mass density is the absolute signed coefficient, and
    the actual orientation has its sign, as in the
    fibre coefficient of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_signed_patch :
  partial_function_graph (@metric_density R XT m H0) x 1%E ->
  partial_function_graph (@metric_density R XT m (G U hU T hT)) x (`|c|)%:E /\
  partial_function_graph (@CurrentOrientation.value R h2 N m U hU T hT) bU (etaS b).
Proof.
move=> hMd.
have hEtaS : @is_submanifold_orienting_field R h2 N m B etaS.
  change (@is_submanifold_orienting_field R h2 N m B (fun q : BT=>(if c<0 then -1 else 1)*:eta q)).
  case: ifP=> hSign.
  - have e : (fun q:BT=>(-1:R)*:eta q) = (fun q:BT=> -eta q).
      by apply: funext=> q; rewrite scaleN1r.
    rewrite e; exact: (@submanifold_orienting_field_opposite R h2 N m B eta hM hEta).
  have e : (fun q:BT=>(1:R)*:eta q)=eta by apply: funext=> q; rewrite scale1r.
  by rewrite e.
have hFin (K : set XT) (_ : compact K) (_ : K `<=` W) : (H (B `&` K)< +oo)%E.
  have hBK : B `&` K `<=` B by move=> y hy; exact: hy.1.
  exact: (le_lt_trans (@measure_mono R XT H hH _ _ hBK) hFinite).
have [P hP] := @submanifold_orientation_current_exists R h2 N m W hW B etaS hBW hB hFin hEtaS.
have [g [_ [_ [_ [_ hP0]]]]] := @submanifold_orientation_current_representation R h2 N m W hW B
  etaS hBW hB hFin hEtaS P hP.
pose hPR : Rep W hW P := ex_intro _ _ (ex_intro _ _ hP0).
have hH0 := @subspace_image_measure_laws R XT B H hH.
have hMB : measure_measurable H B.
  apply: (@borel_regular_borel_measurable R XT H hH (@hausdorff_measure_borel_regular R XT m)).
  exact: ((@inner_own_norm_borel_iff R X (@euclidean_inner_product R N)
    (@euclidean_inner_productP R N) B).1
    (@euclidean_submanifold_borel R N m 1 B hB)).
have eP : S=`|c|*:P.
  apply: (@current_values_extensional R h2 N m W hW)=> psi.
  rewrite current_value_scale.
  pose f x := if pselect (B x) then c*pairing (eta0 x) (tv psi x) else 0.
  have hOff u : ~B u -> f u=0 by move=> hu; rewrite /f; case: pselect.
  have hIntegral : is_measure_integral H (real_total_integrand f) (cv S psi)%:E.
    apply: (@real_subset_integral_total R XT H B _ f _ _ hOff).1 (hAction psi).
    by move=> u hu; rewrite /f; case: pselect.
  have hSub := @open_subspace_supported_total_integral R XT B H hH hMB f (cv S psi)%:E hOff hIntegral.
  have hScale := @real_total_integral_scale R BT tau hH0
    (fun q : BT=>pairing (etaS q) (tv psi (set_val q))) (cv P psi) `|c| (hP psi).
  have eSign : `|c|*sign=c.
    case hSign : (c<0).
    - have hNeg : c<0 by rewrite hSign.
      by rewrite (ltr0_norm hNeg) mulrN1 opprK.
    have hc0 : 0<=c by rewrite leNgt hSign.
    by rewrite (ger0_norm hc0) mulr1.
  have e : (fun q : BT=>f (set_val q))=
      (fun q : BT=>`|c|*pairing (etaS q) (tv psi (set_val q))).
    apply: funext=> q; rewrite /f; case: pselect=> hq; last exact: False_rect _ (hq (set_valP q)).
    by rewrite (bilZl (@pairing_bilinear R X R^o m)) mulrA eSign.
  rewrite e in hSub.
  exact: (EFin_inj (measure_integral_unique hSub hScale)).
have hC0 : 0<`|c| by rewrite normr_gt0.
exact: (@slice_transverse_original_density R h2 N m U W hU hW hWU hOpen T hT B etaS P hPR
  hBW hB hEtaS hP hFinite b `|c| hC0 eP hMd).
Qed.
End SignedPatch.
