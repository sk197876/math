(** Federer (1969), 4.5.9 (13), p. 489. A compact cylinder test on
    a height fibre pulls back to the base test times the cutoff's
    value at that height. This is the compact pullback in the
    signed test integral of (13). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps AlternatingForms AlternatingDual
  SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentDomain
  CurrentPointEvaluation CurrentPushforwardUP CurrentPushforwardSealed
  CurrentCartesianAffineSlice SmoothFormPullbackUP SmoothFormPullbackSealed
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient NormalTopCutoff
  NormalTopCutoffLifts SubgraphHeightSliceGeometry
  SubgraphHeightEmbedPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightEmbedCylinderTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R N setT).
Local Notation C := (@current_space R h2 n setT hV d).
Local Notation cvX := (@current_value R h2 N setT hU d).
Local Notation cvZ := (@current_value R h2 n setT hV d).
Local Notation D := (@current_test_space R h2 n setT hV d).
Local Notation tvZ := (@current_test_value R h2 n setT hV d).
Local Notation tvX := (@current_test_value R h2 N setT hU d).
Local Notation evZ := (@current_smooth_value R h2 n setT hV d).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV d).
Local Notation hEX := (@current_smooth_space_laws R h2 N setT hU d).
Local Notation p := (@normal_top_projection R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation delta s := (@subgraph_height_embed R n s).
Local Notation beta j s := (@normal_top_cutoff R j.+1 s).
Local Notation theta := (@normal_top_theta R h2 d).
Local Notation push s := (@subgraph_height_embed_pushforward R h2 n d s).
Local Notation pull s := (@SmoothFormPullback.operator R h2 n N d setT
  setT hV hU (delta s) (@subgraph_height_embed_image R n s)
    (@subgraph_height_embed_smooth R n s)).

(** Source for [subgraph_height_embed_covector_cancellation]: the
    differential of p composed with Delta_s is the identity by
    p o Delta_s = id in Federer 4.5.9(12), p. 489. The same holds for
    its exterior pullbacks by 4.1.6, p. 354. *)
Local Lemma subgraph_height_embed_covector_cancellation (a : A_m Z R^o d) :
  A_m_dual (hom_as_linear iota) (A_m_dual (hom_as_linear p) a) = a.
Proof.
apply: form_ext => t.
rewrite !A_m_dualE.
congr (a _); apply: val_inj.
change (map (hom_as_linear p) (map (hom_as_linear iota) (val t)) = val t).
rewrite -map_comp.
transitivity (map id (val t)); last exact: map_id.
apply: eq_map => x.
change (p (iota x) = x).
exact: (@euclidean_first_block_injectionK R n 1).
Qed.

(** Source for [subgraph_height_embed_cylinder_test_value]: the
    smooth pullback of beta_j(Y) p^#psi along Delta_s at a point of
    the base is beta_j(s) psi, by the coordinate maps in Federer
    4.5.9 (12), used for the test integral in (13), p. 489. *)
Lemma subgraph_height_embed_cylinder_test_value (psi : D) j s x :
  evZ (pull s (smooth_test_inclusion hEX (theta psi j))) x =
    beta j s *: tvZ psi x.
Proof.
rewrite (smooth_form_pullback_values (@SmoothFormPullback.laws R h2 n N d
  setT setT hV hU (delta s) (@subgraph_height_embed_image R n s)
  (@subgraph_height_embed_smooth R n s)) (x := x) _ I
  (@current_cartesian_affine_slice_differential R n 1 setT hV
    [ffun => s] x I)).
change (A_m_dual (hom_as_linear iota) (tvX (theta psi j) (delta s x)) =
  beta j s *: tvZ psi x).
pose y := (exist _ (delta s x) (in_setT (delta s x)) : UT).
have [hTheta _ _] := @normal_top_cutoff_test_values R h2 d psi j y.
change (tvX (theta psi j) (delta s x) =
  beta j (@normal_top_height R n (delta s x)) *:
    A_m_dual (hom_as_linear p) (tvZ psi (p (delta s x)))) in hTheta.
rewrite hTheta subgraph_height_embed_height
  subgraph_height_embed_projection linearZ.
change (beta j s *: A_m_dual (hom_as_linear iota)
  (A_m_dual (hom_as_linear p) (tvZ psi x)) = beta j s *: tvZ psi x).
by rewrite subgraph_height_embed_covector_cancellation.
Qed.

(** Source for [subgraph_height_embed_cylinder_test_action]: the
    definitional pushforward of 4.1.7, p. 359, reads the compact test
    of the cylinder through its actual compact pullback, as in the
    use of Delta_s in Federer 4.5.9 (12)–(13), p. 489. *)
Lemma subgraph_height_embed_cylinder_test_action (B : C) (psi : D) j s :
  cvX (push s B) (theta psi j) = beta j s * cvZ B psi.
Proof.
have hAct := @CurrentPushforward.laws R h2 n N d setT setT hV hU B
  (delta s) (@subgraph_height_embed_image R n s)
  (@subgraph_height_embed_smooth R n s)
  (@subgraph_height_embed_proper R h2 n d s B).
have hEq : cvX (push s B) (theta psi j) = cvZ B (beta j s *: psi).
  rewrite /subgraph_height_embed_pushforward.
  apply: hAct; exists (setT : set ZT); split; first exact: openT.
  split; first exact: subsetT.
  split; first exact: subsetT.
  move=> x _; rewrite subgraph_height_embed_cylinder_test_value.
  change (smooth_test_values_hom hEZ (beta j s *: psi) x =
    beta j s *: smooth_test_values_hom hEZ psi x).
  by rewrite linearZ.
rewrite hEq.
change (cvZ B (beta j s *: psi) = beta j s *: cvZ B psi).
exact: linearZ.
Qed.

End SubgraphHeightEmbedCylinderTest.
