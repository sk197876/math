(** Federer (1969), 4.1.30, p. 388:
    the actual image of the original
    compact Hausdorff-density current under a locally
    Lipschitz map has the printed action
    integral. The global plateau and ambient
    source current are derived inside the
    proof, leaving every original hypothesis unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CurrentSpaces SmoothCompactSet
  LipschitzUP LipschitzBasic FlatCurrentsUP CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzProofIndependence
  MeasureUP MeasureIntegralUP HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSourceBasic CurrentRectifiableSimpleDensityFlat
  CurrentRectifiableImageGlobalReduction CurrentRectifiableGlobalImageAction
  CurrentRectifiablePairedIntegrands CurrentRectifiablePairedMapAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableLipschitzImageAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hX:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X m.
Variable T:@current_space R h2 n U hU m.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hT:@is_current_rectifiable_source R h2 n m U hU xi T.
Variable G:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U G.
Local Notation hFlatT:=(@current_rectifiable_simple_density_flat R h2 n m
  U hU K xi T hXi hT).
Local Notation Q:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U FullY hU hY G (fun _ _=>Logic.I) hLocal T hFlatT).

(** Source for [current_rectifiable_lipschitz_image_action]: the
    complete first displayed current action in
    4.1.30, p. 388. It retains
    arbitrary original U, the original locally
    Lipschitz G, every actual compact target
    test and the genuine partial approximate
    exterior image, including critical and zero-dimensional cases. *)
Theorem current_rectifiable_lipschitz_image_action
    (phi:@current_test_space R h2 nu FullY hY m):
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@current_rectifiable_action_integrand R n nu m
      (current_rectifiable_field_locus xi) G xi
      (@current_test_value R h2 nu FullY hY m phi))
    (@current_value R h2 nu FullY hY m Q phi)%:E.
Proof.
have[F [hF [S [hSFlat [hSAction [hSSupport [hImage [N [hN [hKN [hNU hAgree]]]]]]]]]]]:=
  @current_rectifiable_image_global_reduction R h2 n nu m U hU K xi T hXi hT G hLocal.
pose KFull:=@current_compact_index_in_open R n U FullX K (fun _ _=>Logic.I).
have hXiFull:@is_current_rectifiable_field R h2 n m FullX KFull xi.
  exact:(@current_rectifiable_field_compact_reindex R h2 n m U FullX K KFull xi
    (erefl _) hXi).
have hGlobal:=@current_rectifiable_global_image_action R h2 n nu m
  KFull xi F S hXiFull hSAction hF phi.
pose hSourceFlat:=@current_rectifiable_simple_density_flat R h2 n m
  FullX hX KFull xi S hXiFull hSAction.
pose hFLocal:=metric_lipschitz_is_local hF.
pose hFGlobalLocal:=@metric_lipschitz_is_local R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) setT F hF.
have hProof:=@current_flat_lipschitz_pushforward_data_independent
  R h2 n nu m FullX FullY hX hY F (fun _ _=>Logic.I) (fun _ _=>Logic.I)
    hFGlobalLocal hFLocal S hSourceFlat hSFlat.
have hAgreement:forall x,current_rectifiable_field_locus xi x->F x=G x.
  move=>x hWX;apply:hAgree;apply:hKN.
  exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hWX).
have hIntegrand:=@current_rectifiable_action_integrand_maps_equal R n nu m
  (current_rectifiable_field_locus xi) F G xi
    (@current_test_value R h2 nu FullY hY m phi) hAgreement.
rewrite hImage -hProof -hIntegrand;exact:hGlobal.
Qed.
End RectifiableLipschitzImageAction.
