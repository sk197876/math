(** Federer (1969), 4.3.5, p. 442: the smooth contraction identity
    uses the ordered wedge of the two pullbacks. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingProduct ScalarCoefficients CurrentSpaces
  CurrentEvaluation
  SmoothTestSpaces SmoothTestEvaluation CurrentDegreeTransport CurrentContraction
  CurrentPointEvaluation CurrentTestFormProduct MapSliceContractionLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Section SliceIteratedSmoothAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
Local Notation X := (R_n R N).
Variable U : set X.
Hypothesis hU : forall x, U x ->
  norm_domain_interior (inner_norm (@euclidean_inner_productP R N)) U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation D d := (@current_test_space R h2 N U hU d).
Local Notation E d := (@current_smooth_space R h2 N U hU d).
Local Notation test d := (@current_test_value R h2 N U hU d).
Local Notation ev d := (@current_smooth_value R h2 N U hU d).
Local Notation laws d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation ctr a b := (@current_contraction R h2 N a b U hU).
Local Notation prod a b := (@current_test_form_product R h2 N a b U hU).
Local Notation tr a b := (@current_degree_transport R h2 N U hU a b).
Local Notation trD a b := (@current_test_degree_transport R h2 N U hU a b).
Local Notation wedge := (form_wedge h2 (@scalar_bilinear R)).

(** Source for [slice_iterated_transport_trans]: the reassociation
    of equal current degrees for the iterated contraction in Federer
    4.3.5, p. 442. Supporting identification of the original currents. *)
Lemma slice_iterated_transport_trans a b c (e : a = b) (e' : b = c)
    (T : C a) : tr b c e' (tr a b e T) = tr a c (etrans e e') T.
Proof. by case: b / e in e' *; case: c / e'. Qed.

(** Source for [slice_iterated_transport_contraction]: the degree
    identification of the first contracted current in Federer
    4.3.5, p. 442, commutes with the original contraction. *)
Lemma slice_iterated_transport_contraction d a b (e : a = b)
    (phi : E d) (T : C (d + a)) :
  tr a b e (ctr d a phi T) =
  ctr d b phi (tr (d + a) (d + b) (congr1 (addn d) e) T).
Proof. by case: b / e. Qed.

(** Source for [slice_iterated_smooth_contraction]: the smooth
    associativity of the two contractions in Federer 4.3.5, p. 442,
    is the defining product law of 4.1.7, pp. 355–356. Supporting
    calculation with the exact degree identification. *)
Lemma slice_iterated_smooth_contraction n v k
    (eta : E n) (zeta : E v) (omega : E (n + v)) (T : C (n + v + k)) :
  (forall x, U x -> ev (n + v) omega x = wedge (ev n eta x) (ev v zeta x)) ->
  ctr v k zeta (ctr n (v + k) eta
    (tr (n + v + k) (n + (v + k)) (esym (addnA n v k)) T)) =
  ctr (n + v) k omega T.
Proof.
move=> hOmega.
apply: (@current_values_extensional R h2 N k U hU)=> psi.
rewrite !current_contraction_evaluation current_degree_transport_evaluation.
congr (@current_value R h2 N U hU (n + v + k) T _).
apply: (smooth_test_values_extensional (laws (n + v + k)))=> x hx.
change (test (n + v + k)
  (trD (n + (v + k)) (n + v + k) (esym (esym (addnA n v k)))
    (prod n (v + k) eta (prod v k zeta psi))) x =
  test (n + v + k) (prod (n + v) k omega psi) x).
rewrite current_test_degree_transport_values
  !current_test_form_product_values // hOmega //.
exact: map_slice_form_wedge_assoc.
Qed.

End SliceIteratedSmoothAlgebra.
