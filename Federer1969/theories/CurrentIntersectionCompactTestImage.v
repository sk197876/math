(** Federer (1969), 4.3.1, pp. 435–437. After applying a
    compact test to a locally flat current, the top-degree
    image has the signed smooth pullback action used in
    4.3.20, p. 461. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingProduct AlternatingZero ScalarCoefficients
  ExteriorHomogeneousProducts ComassWedgeSymmetry
  SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet CurrentSpaces CurrentDegreeTransport
  CurrentContraction CurrentContractionCompactSupport CurrentSupportGeometry CurrentTestFormProduct CurrentTestValueLaws
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  CurrentCompactMapProper CurrentPushforwardCutoff CurrentScalarCutoffs SmoothFormPullbackSealed
  FlatCurrentsUP MapSliceLocalFlat MapSliceSmoothLimit MapSliceSmoothContraction SliceLocalTestLimits
  CurrentEuclideanLinearSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionCompactTestImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables M n d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range := (fun (_ : X M) (_ : True) => (Logic.I : True)).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation DT i a := (@current_test_space R h2 i (U i) (hU i) a).
Local Notation TV i a := (@current_test_value R h2 i (U i) (hU i) a).
Local Notation Ev i a := (@current_value R h2 i (U i) (hU i) a).
Local Notation hE i a := (@current_smooth_space_laws R h2 i (U i) (hU i) a).
Local Notation inc i a := (smooth_test_inclusion (hE i a)).
Local Notation Test a b phi := (@current_test_form_product R h2 M a b (U M) (hU M) phi).
Local Notation TT a b e := (@current_test_degree_transport R h2 M (U M) (hU M) a b e).
Variable f : Hom (X M) (X n).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation Pull := (@SmoothFormPullback.operator R h2 M n n (U M) (U n) (hU M) (hU n) f Range hf).
Variable T : C M (d+n)%N.
Hypothesis hT : @is_locally_flat_current R h2 M (d+n)%N (U M) (hU M) T.
Variable rho : DT M d.
Local Notation P := (@current_contraction R h2 M d n (U M) (hU M) (inc M d rho) T).
Local Notation hP := (@slice_local_test_contraction_flat R h2 M n d (U M) (hU M) T hT rho).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 M n n (U M) (U n)
  (hU M) (hU n) f Range hfLip P hP).

(** Source for [current_intersection_compact_test_image]: the
    smooth form formula of Federer 4.3.1, p. 435, for one
    compact test of a local slice. The original cutoff of
    4.1.7, p. 359, makes its pullback compact on that test. *)
Theorem current_intersection_compact_test_image (theta : DT n n) :
  Ev n n Q theta = (-1:R)^+(n*d)%N * Ev M (d+n)%N T
    (TT (n+d)%N (d+n)%N (addnC n d) (Test n d (Pull (inc n n theta)) rho)).
Proof.
pose hComp := @current_contraction_by_test_compact R h2 M d n (U M) (hU M) rho T.
pose hp := @current_compact_map_proper R h2 M n n (U M) (U n) (hU M) P f Range
  (norm_class_continuous (hf 0%N)) hComp.
pose hLoc := @map_slice_flat_locally_flat R h2 M (U M) (hU M) n P hP.
rewrite -(@current_lipschitz_pushforward_compact R h2 M n n (U M) (U n) (hU M) (hU n)
  f Range hfLip P hLoc hp hP) (@current_lipschitz_pushforward_smooth R h2 M n n
    (U M) (U n) (hU M) (hU n) f Range hfLip hf P hLoc hp).
have [K hK] := smooth_test_support_bound (hE M d) rho.
have hPK := @current_contraction_support_compact_bound R h2 M d n (U M) (hU M)
  K (inc M d rho) T hK.
have [gamma [W [hW [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 M (U M) (hU M) K.
have hPlateau x : @current_support R h2 M (U M) (hU M) n P x ->
    @current_test_support R h2 n n (U n) (hU n) theta (f x) ->
    @interior (real_norm_metric_space (hN M))
      [set w | TV M 0%N gamma w = @zero_form R (X M) R^o 1] x.
  move=> hx _.
  rewrite /interior.
  have hNear : nbhs (x : real_norm_metric_space (hN M)) W.
    move: hW; rewrite openE=> hW; exact: (hW x (hKW x (hPK x hx))).
  by apply: filterS hNear=> w hw; exact: hOne w hw.
rewrite (@current_pushforward_original_cutoff_formula R h2 M n n (U M) (U n)
  (hU M) (hU n) P f Range hf hp theta gamma hPlateau) current_contraction_evaluation.
pose alpha := @current_pushforward_cutoff_test R h2 M n n (U M) (U n) (hU M) (hU n)
  f Range hf theta gamma.
pose sig := TT (n+d)%N (d+n)%N (addnC n d) (Test n d (Pull (inc n n theta)) rho).
pose s := (-1:R)^+(n*d)%N.
have eTest : Test d n (inc M d rho) alpha = s*:sig.
  apply: (smooth_test_values_extensional (hE M (d+n)%N))=> x _.
  change (TV M (d+n)%N (Test d n (inc M d rho) alpha) x = TV M (d+n)%N (s*:sig) x).
  rewrite current_test_form_product_values // current_test_scale_value /sig
    current_test_degree_transport_values current_test_form_product_values // /alpha
    current_pushforward_cutoff_test_values //.
  case: (pselect (W x))=> hx.
  - rewrite (hOne x hx) zero_formK scale1r.
    have hSwap := @form_wedge_reindex_swap R h2 (X M) d n
      (TV M d rho x) (@current_smooth_value R h2 M (U M) (hU M) n (Pull (inc n n theta)) x).
    by rewrite (mulnC d n) in hSwap.
  - have hOff : TV M d rho x = 0.
      apply: ((smooth_function_compact_support_iff (hE M d) K (inc M d rho)).1 hK)=> hxK.
      exact: (hx (hKW x hxK)).
    pose pb := @current_smooth_value R h2 M (U M) (hU M) n (Pull (inc n n theta)) x.
    pose c := (zero_form_value (TV M 0%N gamma x) : R).
    change (form_wedge h2 (scalar_bilinear R) (TV M d rho x) (c*:pb) =
      s*:form_reindex (addnC n d) (form_wedge h2 (scalar_bilinear R) pb (TV M d rho x))).
    have eZero : form_reindex (addnC n d) (0 : A_m (X M) R^o (n+d)%N) = 0 by rewrite linear0.
    by rewrite hOff (bil0l (@form_wedge_bilinear R h2 (X M) R^o _ (scalar_bilinear R) d n))
      (bil0r (@form_wedge_bilinear R h2 (X M) R^o _ (scalar_bilinear R) n d)) eZero scaler0.
rewrite -/alpha eTest (linZ (hom_linear (Ev M (d+n)%N T))).
by [].
Qed.
End CurrentIntersectionCompactTestImage.
