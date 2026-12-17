(** Federer (1969), 4.3.14, p. 453, and 4.3.15, p. 455.
    Pointwise covariance of locally flat scalar slices under the
    similarities and scalar changes used there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanBallVolume
  CurrentSpaces CurrentPointEvaluation CurrentContraction CurrentProperSupport
  SmoothTestSpaces SmoothFormPullbackSealed CurrentPushforwardSealed CurrentPushforwardProjection
  CurrentPushforwardCongruence FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition CurrentFlatSmoothPushforward
  CurrentLipschitzPushforwardExtensional MetricLocalLipschitzComposition LipschitzUP
  MapSliceLocalFlat MapSliceLimitExtension MapSliceTopAction MapSliceBallForm
  SliceAffineSimilarity SliceAffineSimilarityTests
  SliceScalarBallAffine SliceScalarLocalLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarLocalAffine.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation U := (@setT X).
Local Notation V := (@setT Y).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hV := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation iU := (fun (_ : X) (_ : True) => Logic.I).
Local Notation iV := (fun (_ : Y) (_ : True) => Logic.I).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation eval d := (@current_value R h2 N U hU d).
Local Notation inc d := (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU d)).
Local Notation LocalFlat := (@is_locally_flat_current R h2 N (k+1) U hU).
Local Notation Flat := (@is_flat_current R h2 N 1 U hU).
Local Notation contract psi := (@current_contraction R h2 N k 1 U hU (inc k psi)).
Local Notation hContract T hT psi := (@slice_scalar_test_contraction_flat R h2 N k U hU T hT psi).
Local Notation Alpha := (@euclidean_unit_ball_volume R 1).

Variables a r : R.
Hypotheses (ha : 0 < a) (hr : 0 < r).
Variable b : Y.
Variable v : X.
Local Notation G := (@slice_affine_similarity R N r v).
Local Notation H := (@slice_affine_similarity R 1 a b).
Local Notation hG := (@slice_affine_similarity_local R N r v hr).
Local Notation hH := (@slice_affine_similarity_local R 1 a b ha).
Local Notation hGS := (@slice_affine_similarity_smooth R N r v).
Local Notation proper d T := (@slice_affine_similarity_proper R N r v h2 hr d T).
Local Notation GP d := (@slice_affine_similarity_push R N r v h2 hr d).
Local Notation GF := (@CurrentFlatLipschitzPushforward.value R h2 N N 1 U U hU hU G iU hG).
Local Notation HF := (@CurrentFlatLipschitzPushforward.value R h2 1 1 1 V V hV hV H iV hH).
Local Notation pb d := (@SmoothFormPullback.operator R h2 N N d U U hU hU G iU hGS).

Variables f f' : X -> Y.
Hypotheses (hf : @is_locally_metric_lipschitz R XT YT U f)
  (hf' : @is_locally_metric_lipschitz R XT YT U f')
  (hMap : forall x, f' (G x) = H (f x)).
Local Notation F1 := (@CurrentFlatLipschitzPushforward.value R h2 N 1 1 U V hU hV f iU hf).
Local Notation F2 := (@CurrentFlatLipschitzPushforward.value R h2 N 1 1 U V hU hV f' iU hf').
Variable T : C (k+1).
Hypothesis hT : LocalFlat T.
Variable S : C (k+1).
Hypothesis hS : LocalFlat S.
Hypothesis hGSlice : GP (k+1) T = S.

(** Source for [slice_scalar_affine_contraction_image]: the compact
    images of the contracted tests in Federer 4.3.1, p. 435, with the
    projection formula of 4.1.7, p. 359, and pushforward composition
    of 4.1.14, p. 371. The commuting maps are those of 4.3.14,
    p. 453, or 4.3.15, p. 455. *)
Local Lemma slice_scalar_affine_contraction_image (psi chi : DT k)
    (hChi : inc k chi = pb k (inc k psi)) :
  F2 (contract psi S) (hContract S hS psi) =
  HF (F1 (contract chi T) (hContract T hT chi))
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N 1 1 U V hU hV
      f iU hf (contract chi T) (hContract T hT chi))).
Proof.
pose P := contract chi T.
pose hP := hContract T hT chi.
pose Q := contract psi S.
pose hQ := hContract S hS psi.
have hProjection : GP 1 P = Q.
  pose P' := @current_contraction R h2 N k 1 U hU (pb k (inc k psi)) T.
  pose hP' := @current_pushforward_smooth_contraction_proper R h2 N N k 1 U U hU hU
    T G iU hGS (proper (k+1) T) (inc k psi).
  have eP : P = P' by rewrite /P /P' hChi.
  have hCong := @current_pushforward_current_congruence R h2 N N 1 U U hU hU
    G iU hGS P P' (proper 1 P) hP' eP.
  have h := @current_pushforward_smooth_projection R h2 N N k 1 U U hU hU
    T G iU hGS (proper (k+1) T) (inc k psi).
  have hS' := congr1 (contract psi) hGSlice.
  exact (eq_trans hCong (eq_trans h hS')).
have hFlatG : GF P hP = GP 1 P.
  exact: (@current_flat_lipschitz_pushforward_smooth R h2 N N 1 U U hU hU
    G iU hG P hP hGS (proper 1 P)).
have hEq := etrans hFlatG hProjection.
pose hGFlat := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N N 1 U U hU hU
  G iU hG P hP).
have hLeft := @current_flat_lipschitz_pushforward_congruence R h2 N 1 1 U V hU hV
  f' iU hf' (GF P hP) Q hGFlat hQ hEq.
pose hGf' := @metric_local_lipschitz_composition R XT XT YT U U G f' iU hG hf'.
pose hfH := @metric_local_lipschitz_composition R XT YT YT U V f H iU hf hH.
have hL := @current_flat_lipschitz_pushforward_composition R h2 N N 1 1 U U V hU hU hV
  G f' iU iU hG hf' P hP.
have hR := @current_flat_lipschitz_pushforward_composition R h2 N 1 1 1 U V V hU hV hV
  f H iU iV hf hH P hP.
have hC := @current_flat_lipschitz_pushforward_domain_agreement R h2 N 1 1 U V hU hV
  (fun x => f' (G x)) (fun x => H (f x)) iU iU hGf' hfH (fun x _ => hMap x) P hP.
exact (eq_trans (esym hLeft) (eq_trans (esym hL) (eq_trans hC hR))).
Qed.

Local Notation Q1 := (@slice_scalar_local_test_quotient R h2 N k U hU f hf T hT).
Local Notation Q2 := (@slice_scalar_local_test_quotient R h2 N k U hU f' hf' S hS).

(** Source for [slice_scalar_local_at_affine]: the change of radius
    and limit in Federer 4.3.14, p. 453, and the same change of centre
    in 4.3.15, p. 455. Both sides are the original locally flat slice
    predicate of 4.3.1, p. 437. *)
Theorem slice_scalar_local_at_affine y (Z : C k) :
  @is_map_slice_local_at R h2 N 1 k U hU f hf T hT y Z ->
  @is_map_slice_local_at R h2 N 1 k U hU f' hf' S hS (H y) (GP k Z).
Proof.
move=> hZ.
have hLim := (@slice_scalar_local_at_limits R h2 N k U hU f hf T hT y Z).1 hZ.
apply: (@slice_scalar_local_at_limits R h2 N k U hU f' hf' S hS (H y) (GP k Z)).2=> psi.
have [chi hChi] := @slice_affine_similarity_test R h2 N k r v hr psi.
have hVal := @slice_affine_similarity_push_value R h2 N k r v hr Z psi chi hChi.
have hImage := slice_scalar_affine_contraction_image hChi.
pose P := contract chi T.
pose hP := hContract T hT chi.
pose J := F1 P hP.
pose hJ := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N 1 1 U V hU hV f iU hf P hP).
have hQuot t : Q2 psi (H y) (a * t) = Q1 chi y t.
  rewrite /slice_scalar_local_test_quotient hImage.
  rewrite (@slice_scalar_ball_action_affine R h2 a ha b J hJ y t).
  rewrite !expr1 (mulrCA Alpha a t) invfM.
  set c := (-1 : R)^+ (1*k).
  set d := map_slice_top_action J (map_slice_ball_form h2 y t).
  transitivity ((a^-1*a) * ((Alpha*t)^-1 * (c*d))); first ring.
  by rewrite mulVf ?(gt_eqF ha) // mul1r.
move=> eps he.
have [delta [hd hD]] := hLim chi eps he.
exists (a * delta); split; first exact: mulr_gt0 ha hd.
move=> s hs hsD.
have ht : 0 < s / a := divr_gt0 hs ha.
have htD : s / a < delta by rewrite (ltr_pdivrMr _ _ ha) mulrC.
have hs' : a * (s / a) = s by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
by rewrite hVal -hs' hQuot; exact: hD (s / a) ht htD.
Qed.
End SliceScalarLocalAffine.
