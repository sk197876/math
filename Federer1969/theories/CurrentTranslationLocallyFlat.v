(** Federer (1969), 4.3.20, p. 461. Translation preserves the
    original locally flat class of 4.1.12, p. 368. Pull back each
    compact scalar test and use the smooth projection formula,
    4.1.14, p. 369. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanAdditiveGroup CurrentSpaces CurrentContraction CurrentTranslations
  CurrentPushforwardSealed CurrentPushforwardProjection CurrentPushforwardCongruence
  SmoothTestSpaces SmoothFormPullbackSealed CurrentWholeProperPullbackTest
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed CurrentFlatSmoothPushforward
  CurrentWholeTranslation LipschitzUP LipschitzBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTranslationLocallyFlat.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation Range := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation Loc d := (@is_locally_flat_current R h2 n d U hU).
Local Notation Flat d := (@is_flat_current R h2 n d U hU).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N)).
Local Notation cut d := (@current_contraction R h2 n 0 d U hU).
Variable a : X.
Local Notation f := (@euclidean_translation R n a).
Local Notation hf := (@current_translation_smooth R n a).
Local Notation hl := (@metric_lipschitz_is_local R XT XT U f (@current_whole_translation_lipschitz R n a)).
Local Notation push d P := (@current_translation_pushforward R h2 n d a P).
Local Notation hp d P := (@current_translation_proper R h2 n d a P).

(** Source for [current_translation_locally_flat]: the local flat
    factors and slices under translation in Federer 4.3.20, p. 461. *)
Lemma current_translation_locally_flat d (T : C d) :
  Loc d T -> Loc d (push d T).
Proof.
move=> hT phi.
have [psi hPsi] := @current_whole_proper_pullback_test R h2 n n 0 f hf phi
  (@current_whole_translation_proper R n a).
pose S := cut d (inc psi) T.
pose S' := cut d (@SmoothFormPullback.operator R h2 n n 0 U U hU hU f Range hf (inc phi)) T.
have eS : S = S' by rewrite /S /S' hPsi.
pose hP' := @current_pushforward_smooth_contraction_proper R h2 n n 0 d U U hU hU
  T f Range hf (hp d T) (inc phi).
have eImg := @current_pushforward_current_congruence R h2 n n d U U hU hU
  f Range hf S S' (hp d S) hP' eS.
have eCut := @current_pushforward_smooth_projection R h2 n n 0 d U U hU hU
  T f Range hf (hp d T) (inc phi).
pose hSF := hT psi.
have eSmooth := @current_flat_lipschitz_pushforward_smooth R h2 n n d U U hU hU
  f Range hl S hSF hf (hp d S).
rewrite -(eq_trans eImg eCut) -eSmooth.
exact: (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n n d U U hU hU f Range hl S hSF)).
Qed.
End CurrentTranslationLocallyFlat.
