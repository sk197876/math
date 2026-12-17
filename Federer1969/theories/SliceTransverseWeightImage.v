(** Federer (1969), 4.3.11, p. 449: the scalar coefficient
    commutes with the image by the class-one chart. Use the
    continuous-form action of 4.1.14, p. 372, and the degree
    zero contraction of 4.1.7, pp. 355–356. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormClassZeroComposition NormClassZeroScalarProduct HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm AlternatingForms AlternatingDual SmoothCompactSet SmoothTestSpaces
  SmoothTestEvaluation CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentEvaluation
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentMassSealed NormalisedCurrentSealed
  CurrentSupportGeometry CurrentLipschitzCompactImage CompactRepresentedCurrentMass CurrentFiniteMassRepresentation
  CurrentOriginalBallFormula CurrentLoneOriginalAgreement
  CurrentClassOnePullbackApproximation CurrentFlatLipschitzClassOneAction CurrentMapDifferential
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardSealed
  FlatCurrentsUP FlatCurrentFinite LipschitzUP PartialFunctionBasic SliceTransverseWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n N m : nat.
Local Notation E a := (R_n R a).
Local Notation B a := (A_m (E a) R^o m).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation NF a := (@current_form_comass R h2 a m).
Local Notation hNF a := (@current_form_comass_real_norm R h2 a m).
Variables (U : set (E n)) (V : set (E N)).
Hypotheses (hU : forall x, U x -> norm_domain_interior (NX n) U x)
  (hV : forall x, V x -> norm_domain_interior (NX N) V x).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation CV := (@current_space R h2 N V hV m).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation RepV := (@is_integration_representable_current R h2 N m V hV).
Local Notation F := (@is_flat_current R h2 n m U hU).
Local Notation D := (@current_test_space R h2 N V hV m).
Local Notation tv := (@current_test_value R h2 N V hV m).
Local Notation cv := (@current_value R h2 N V hV m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation sptV := (@current_support R h2 N V hV m).
Variable G : E n->E N.
Hypotheses (hGImage : forall x, U x -> V (G x))
  (hG : @is_locally_metric_lipschitz R (XT n) (XT N) U G)
  (hClass : norm_class_one (NX n) (NX N) U G).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n N m U V hU hV G hGImage hG).
Local Notation dG := (@current_map_differential R n N U G).
Local Notation pull phi := (fun x=>A_m_dual (hom_as_linear (dG x)) (phi (G x))).
Local Notation Lone a W hW T hT := (@current_representation_lone_integral R h2 a m W hW T
  (@NormalisedCurrent.measure R h2 a m W hW T hT)
  (@NormalisedCurrent.auxiliary_density R h2 a m W hW T hT)
  (@NormalisedCurrent.laws R h2 a m W hW T hT)).
Local Notation Total a W phi := (partial_function_total
  (fun x : current_domain R a W=>(phi (set_val x):real_norm_metric_space (hNF a)))).
Variable K : smooth_compact_set (hNX n) U.
Variables (T : C) (hT : Rep T).
Hypothesis hTK : @is_flat_current_supported_in R h2 n m U hU K T.
Let hTF : F T := ex_intro _ K hTK.
Local Notation Q := (Push T hTF).
Variables (alpha : E N->R) (hAlpha : norm_class_zero (NX N) (fun t:R^o=>`|t|) V alpha).
Local Notation beta := (fun x=>alpha (G x)).
Hypothesis hBeta : norm_class_zero (NX n) (fun t:R^o=>`|t|) U beta.
Local Notation S := (@slice_transverse_weight R h2 n m U hU T hT beta hBeta).
Let hSK := @slice_transverse_weight_flat R h2 n m U hU T hT beta hBeta K hTK.
Let hSF : F S := ex_intro _ K hSK.

(** Source for [slice_transverse_weight_image]: move the scalar
    function through the image by the chart in Federer 4.3.11,
    p. 449, with the original measurable contraction on both sides. *)
Theorem slice_transverse_weight_image (hQ : RepV Q) :
  Push S hSF=@slice_transverse_weight R h2 N m V hV Q hQ alpha hAlpha.
Proof.
pose J := @current_lipschitz_compact_image R n N U V hU G hGImage hG K.
pose W := @slice_transverse_weight R h2 N m V hV Q hQ alpha hAlpha.
have hTS := @flat_current_supported_support R h2 n m U hU K T hTK.
have hSS := @flat_current_supported_support R h2 n m U hU K S hSK.
have hQJ : sptV Q `<=` smooth_compact_carrier J.
  move=> y hy; have [x hx ex] := @current_flat_lipschitz_pushforward_support R h2 n N m U V
    hU hV G hGImage hG T hTF y hy.
  by exists x; first exact: (@hTS x hx).
have hS := @slice_transverse_weight_representation R h2 n m U hU T hT beta hBeta.
have hW := @slice_transverse_weight_representation R h2 N m V hV Q hQ alpha hAlpha.
have hFiniteT := @compact_represented_current_finite_mass R h2 n m U hU T hT
  (@current_support_compact_bound R h2 n m U hU K T hTS).
have hFiniteS := @compact_represented_current_finite_mass R h2 n m U hU S hS
  (@current_support_compact_bound R h2 n m U hU K S hSS).
have [_ hAT] := @current_flat_lipschitz_class_one_continuous_action R h2 n N m U V hU hV
  G hGImage hG hClass T hTF hFiniteT.
have [hFiniteGS hAS] := @current_flat_lipschitz_class_one_continuous_action R h2 n N m U V hU hV
  G hGImage hG hClass S hSF hFiniteS.
pose hGS := @current_finite_mass_representation R h2 N m V hV (Push S hSF) hFiniteGS.
apply: (@current_values_extensional R h2 N m V hV)=> psi.
have hPhi : norm_class_zero (NX N) (NF N) V (tv psi).
  exact: (norm_class_continuous (@smooth_test_value_smooth R (E N) (B N) (NX N) (NF N) (hNX N) (hNF N) V
    (@current_smooth_space R h2 N V hV m) (@current_smooth_value R h2 N V hV m)
    (@current_smooth_space_laws R h2 N V hV m) psi 0%N)).
pose phi y := alpha y*:tv psi y.
have hPhi' := @norm_class_zero_scalar_product R (E N) (B N) (NX N) (NF N) (hNF N) V alpha (tv psi) hAlpha hPhi.
have hPull := @current_class_one_continuous_pullback R h2 n N m U V G hClass hGImage (tv psi) hPhi.
have eW := @slice_transverse_weight_test R h2 N m V hV Q hQ alpha hAlpha J hW (tv psi) hQJ hPhi.
have eS := @slice_transverse_weight_test R h2 n m U hU T hT beta hBeta K hS (pull (tv psi)) hTS hPull.
have eP : pull phi = (fun x=>beta x*:pull (tv psi) x).
  apply: funext=> x; by rewrite /phi linearZ.
have eL (P : CV) (hP : RepV P) : Lone N V hV P hP (Total N V (tv psi))=cv P psi.
  exact: (@current_lone_extension_original R h2 N m V hV P
    (@NormalisedCurrent.measure R h2 N m V hV P hP)
    (@NormalisedCurrent.auxiliary_density R h2 N m V hV P hP)
    (@NormalisedCurrent.laws R h2 N m V hV P hP) psi).
have eAT := (hAT hT hQ phi hPhi').2.2.
change (Lone N V hV Q hQ (Total N V phi)=Lone n U hU T hT (Total n U (pull phi))) in eAT.
have eAS := (hAS hS hGS (tv psi) hPhi).2.2.
change (Lone N V hV (Push S hSF) hGS (Total N V (tv psi))=
    Lone n U hU S hS (Total n U (pull (tv psi)))) in eAS.
have eValue := congr1 (fun p=>Lone n U hU T hT (Total n U p)) eP.
exact: (etrans (esym (eL (Push S hSF) hGS))
  (etrans eAS (etrans eS (etrans (esym eValue) (etrans (esym eAT) (etrans (esym eW) (eL W hW))))))).
Qed.
End WeightImage.
