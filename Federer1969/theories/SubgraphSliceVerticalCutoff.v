(** Federer (1969), 4.5.9 (13), p. 489. Smooth scalar cutoffs
    commute with the last-coordinate contraction in the mass
    identity, by the scalar product of test forms in 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentContraction CurrentTestFormProduct
  CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentEvaluation SmoothTestSpaces SmoothTestEvaluation
  AlternatingProduct ScalarCoefficients MapSliceLocalFlat NormalTopSlabForm
  NormalTopForms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSliceVerticalCutoff.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation D m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation tval m := (@current_test_value R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation tr a b := (@current_degree_transport R h2 (n + 1) setT hU a b).
Local Notation cut m beta := (@current_contraction R h2 (n + 1) 0 m setT hU
  (inc 0 beta)).
Local Notation V k := (@current_contraction R h2 (n + 1) 1 k setT hU alpha).

(** Source for [subgraph_cutoff_degree_transport]: the scalar cutoff
    in the 4.5.9 (13) use of 4.3.2(2), p. 489, commutes with the
    equality transport used to reorder the summands in the degrees. *)
Lemma subgraph_cutoff_degree_transport a b (e : a = b) (P : C a)
    (beta : D 0) :
  tr a b e (cut a beta P) = cut b beta (tr a b e P).
Proof. by case: b / e; rewrite !current_degree_transport_identity. Qed.

(** Source for [subgraph_vertical_cutoff_commute]: the scalar
    cutoff and the vertical contraction of Federer 4.5.9 (13),
    p. 489, commute because wedging with a zero form acts by
    scalar multiplication, 4.1.7, p. 355. *)
Lemma subgraph_vertical_cutoff_commute k (P : C (1 + k)) (beta : D 0) :
  V k (cut (1 + k) beta P) = cut k beta (V k P).
Proof.
apply: (@current_values_extensional R h2 (n + 1) k setT hU) => psi.
pose p0 m := @current_test_form_product R h2 (n + 1) 0 m setT hU
  (inc 0 beta).
pose p1 := @current_test_form_product R h2 (n + 1) 1 k setT hU alpha.
have e : p0 (1 + k)%N (p1 psi) = p1 (p0 k psi).
  apply: (smooth_test_values_extensional (hE (1 + k))) => x hx.
  change (tval (1 + k) (p0 (1 + k)%N (p1 psi)) x =
    tval (1 + k) (p1 (p0 k psi)) x).
  rewrite /p0 /p1.
  rewrite (@map_slice_scalar_product_values R h2 (n + 1) setT hU
    (1 + k) beta _ x hx).
  rewrite !current_test_form_product_values //.
  rewrite (@map_slice_scalar_product_values R h2 (n + 1) setT hU
    k beta psi x hx).
  symmetry; exact: (bilZr (@form_wedge_bilinear R h2 X R^o _
    (scalar_bilinear R) 1 k) _ _ _).
by rewrite !current_contraction_evaluation e.
Qed.

End SubgraphSliceVerticalCutoff.
