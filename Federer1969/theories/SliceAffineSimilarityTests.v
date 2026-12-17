(** Federer (1969), 4.3.14, p. 453, and 4.3.15, p. 455.
    Compact test pullbacks under the original similarities. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormClassZeroTopology
  NormAffineDilationDifferentials InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingDual CurrentDilation CurrentCoefficientNorms CurrentSpaces
  SmoothFunctionSpaceUP SmoothFunctionSpaceLaws SmoothTestSpaces
  SmoothTestEvaluation SmoothCompactSet SmoothTestCompactRepresentation
  SmoothFormPullbackUP SmoothFormPullbackSealed CurrentPushforwardUP
  CurrentPushforwardSealed CurrentEvaluation MapSliceLocalFlat SliceAffineSimilarity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceAffineSimilarityTests.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n d : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation A := (A_m X R^o d).
Local Notation F := (@current_form_comass R h2 n d).
Local Notation hF := (@current_form_comass_real_norm R h2 n d).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation hI := (fun (_ : X) (_ : True) => Logic.I).
Local Notation C := (@current_space R h2 n Full hFull d).
Local Notation E := (@current_smooth_space R h2 n Full hFull d).
Local Notation DT := (@current_test_space R h2 n Full hFull d).
Local Notation se := (@current_smooth_value R h2 n Full hFull d).
Local Notation te := (@current_test_value R h2 n Full hFull d).
Local Notation ev := (@current_value R h2 n Full hFull d).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull d).
Local Notation inc := (smooth_test_inclusion hE).
Variables a : R.
Variable b : X.
Hypothesis ha : 0 < a.
Local Notation G := (@slice_affine_similarity R n a b).
Local Notation Gi := (fun x : X => a^-1 *: (x - b)).
Local Notation hS := (@slice_affine_similarity_smooth R n a b).
Local Notation Pb := (@SmoothFormPullback.operator R h2 n n d Full Full hFull hFull G hI hS).
Local Notation push := (@slice_affine_similarity_push R n a b h2 ha d).

(** Source for [slice_affine_similarity_test]: the full pullback
    under a positive similarity is compact because the inverse
    carries the target compact set to a compact set. This is the
    test action of Federer 4.1.7, p. 359, on the maps in 4.3.14,
    p. 453, and 4.3.15, p. 455. *)
Lemma slice_affine_similarity_test (psi : DT) :
  exists chi : DT, inc chi = Pb (inc psi).
Proof.
have [K hK] := smooth_test_support_bound hE psi.
have hGi : continuous (fun x : XT => (Gi x : XT)).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X X N N hN hN Full Gi x
    (@slice_affine_similarity_inverse_class_zero R n a b) Logic.I).
pose E0 : set XT := [set x | smooth_compact_carrier K (G x)].
have hEq : E0 = Gi @` smooth_compact_carrier K.
  apply/seteqP; split=> x.
  - move=> hx; exists (G x); first exact: hx.
    exact: (@slice_affine_similarity_cancel R n a b ha x).
  - move=> [y hy <-]; change (smooth_compact_carrier K (G (Gi y))).
    by rewrite (@slice_affine_similarity_cancel_inv R n a b ha y).
have hCompact : @compact XT E0.
  rewrite hEq; exact: continuous_compact (continuous_subspaceT hGi) (smooth_compact_is_compact K).
pose K0 := @Build_smooth_compact_set R X N hN Full E0 (fun _ _ => Logic.I) hCompact.
pose q := Pb (inc psi).
have hOff x : ~smooth_compact_carrier K0 x -> se q x = 0.
  move=> hx.
  have hZero : te psi (G x) = 0.
    apply: (@map_slice_test_value_outside R h2 n Full hFull d psi (G x) Logic.I).
    by move=> h; exact: hx (hK (G x) h).
  have hPb := @SmoothFormPullback.laws R h2 n n d Full Full hFull hFull G hI hS.
  have hDv := @norm_affine_dilation_differential R X N hN a b x.
  have h := smooth_form_pullback_values hPb (inc psi) Logic.I hDv.
  change (se q x = A_m_dual (hom_as_linear (a *: hom_of_linear (linear_id X))) (te psi (G x))) in h.
  by rewrite h hZero linear0.
have [chi [hChi _]] := @smooth_test_represents_with_support R X A N F hN hF Full
  E se hE K0 (se q) (smooth_function_evaluation_smooth hE q) hOff.
exists chi; apply: (smooth_function_extensional hE)=> x hx.
exact: (@hChi x hx).
Qed.

(** Source for [slice_affine_similarity_push_value]: the defining
    pushforward action on these exact compact pullbacks, Federer
    4.1.7, p. 359. *)
Lemma slice_affine_similarity_push_value (T : C) (psi chi : DT) :
  inc chi = Pb (inc psi) -> ev (push T) psi = ev T chi.
Proof.
move=> hChi.
apply: (@CurrentPushforward.laws R h2 n n d Full Full hFull hFull T G hI hS
  (@slice_affine_similarity_proper R n a b h2 ha d T) psi chi).
exists Full; split; first exact: openT.
split; first by move=> ? _.
split; first exact: subset_refl.
by move=> x _; change (se (inc chi) x = se (Pb (inc psi)) x); rewrite hChi.
Qed.
End SliceAffineSimilarityTests.
