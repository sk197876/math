(** Federer (1969), 4.1.33, p. 394: compact vector
    tests have the original actual divergence. Lift the
    preceding opaque smooth divergence by its proved
    support law, retaining the literal final test topology.
     *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading OpenFamilyTopologyUP
  SmoothFunctionSpaceUP SmoothFunctionDerivativesUP SmoothTestSpaces SmoothTestEvaluation
  SmoothTestTopology CurrentCoefficientNorms CurrentSpaces CurrentVectorSpaces CurrentDivergenceMap
  SmoothCurrentDivergence SmoothFirstOrderUP SmoothFirstOrderSealed SmoothFirstOrderSupport
  SupportedSmoothOperatorTests DivergenceDerivative CurrentComplementaryVectorTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Section CurrentVectorTestDivergence.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X := (R_n R n).
Local Notation Y := (exterior_power X p.+1).
Local Notation Z := (exterior_power X p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NY := (@current_vector_mass R h2 n p.+1).
Local Notation hNY := (@current_vector_mass_real_norm R h2 n p.+1).
Local Notation NZ := (@current_vector_mass R h2 n p).
Local Notation hNZ := (@current_vector_mass_real_norm R h2 n p).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation E := (@current_vector_smooth_space R h2 n U hU p.+1).
Local Notation F := (@current_vector_smooth_space R h2 n U hU p).
Local Notation ev := (@current_vector_smooth_value R h2 n U hU p.+1).
Local Notation fv := (@current_vector_smooth_value R h2 n U hU p).
Local Notation hE := (@current_vector_smooth_space_laws R h2 n U hU p.+1).
Local Notation hF := (@current_vector_smooth_space_laws R h2 n U hU p).
Local Notation D := (@current_vector_smooth_derivatives R h2 n U hU p.+1).
Local Notation G := (@current_vector_smooth_derivatives R h2 n U hU p).
Local Notation hD := (@current_vector_smooth_derivative_laws R h2 n U hU p.+1).
Local Notation hG := (@current_vector_smooth_derivative_laws R h2 n U hU p).
Local Notation L := (@current_divergence_map R h2 n p).
Local Notation hL := (@current_divergence_map_bounded R h2 n p).
Local Notation P := (@smooth_current_divergence R h2 n p U hU).
Local Notation hP := (@SmoothFirstOrder.laws R X Y Z NX NY NZ hNX hNY hNZ
  U E F ev fv hE hF D hD L hL).
Local Notation hSupport := (@smooth_first_order_preserves_support R X Y Z NX NY NZ hNX hNY hNZ
  U hU E F ev fv hE hF D hD L P hP).

(** Source for [current_vector_test_divergence]: div on the actual compact vector tests,
    Federer 4.1.33, p. 394, using the existing
    smooth first-order operator and its support law. *)
Definition current_vector_test_divergence:
    Hom (@current_vector_test_space R h2 n U hU p.+1) (@current_vector_test_space R h2 n U hU p):=
  @supported_smooth_test_operator R X Y Z NX NY NZ hNX hNY hNZ U E F ev fv hE hF P hSupport.

(** Source for [current_vector_test_divergence_inclusion]:
    the original test derivative has the same smooth
    representative, supporting Federer 4.1.33, p. 394. *)
Lemma current_vector_test_divergence_inclusion f:
  smooth_test_inclusion hF (current_vector_test_divergence f)= P (smooth_test_inclusion hE f).
Proof. exact:supported_smooth_test_evaluation. Qed.

(** Source for [current_vector_test_divergence_actual]:
    the actual test derivative has the original
    divergence graph at every point of U,
    supporting Federer 4.1.33, p. 394. *)
Theorem current_vector_test_divergence_actual f x:
  U x->has_field_divergence h2 NX NY U (@current_vector_test_value R h2 n U hU p.+1 f) x
    (@current_vector_test_value R h2 n U hU p (current_vector_test_divergence f) x).
Proof.
move=>hx.
change (has_field_divergence h2 NX NY U (ev (smooth_test_inclusion hE f)) x
  (fv (smooth_test_inclusion hF (current_vector_test_divergence f)) x)).
rewrite current_vector_test_divergence_inclusion.
exact:(@smooth_current_divergence_actual R h2 n p U hU (smooth_test_inclusion hE f) x hx).
Qed.

(** Source for [current_vector_test_divergence_continuous]:
    divergence is continuous for the original literal final
    topology on vector tests, supporting Federer
    4.1.33, p. 394. *)
Theorem current_vector_test_divergence_continuous:
  open_family_continuous (smooth_test_opens hE hD)
    (smooth_test_opens hF hG) current_vector_test_divergence.
Proof.
exact:(@supported_smooth_test_continuous R X Y Z NX NY NZ hNX hNY hNZ U E F ev fv hE hF
  D G hD hG P hSupport (@smooth_current_divergence_continuous R h2 n p U hU)).
Qed.
End CurrentVectorTestDivergence.
