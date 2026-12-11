(** Federer (1969), 4.2.12, printed p. 409, supporting lemmas on the
    normalised Haar measure theta_n of O(n), 2.7.16, p. 139. Since
    theta_n is a left and right Haar measure of the compact group O(n)
    and the inversion p(x) = x^{-1} carries left Haar integrals to
    right Haar integrals (2.7.2, p. 123), the image measure p_# theta_n
    is a normalised right Haar measure; by the uniqueness in 2.7.16 it
    equals theta_n. Hence theta_n[p^{-1}(S)] = theta_n(S) for every
    subset S of O(n), and theta_n is also invariant under the maps
    t |-> (c t)^{-1}. These facts let 4.2.12 be stated for the
    isometries tau_a o t and still apply 4.2.11, whose parameters act
    through t^{-1}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import TopologicalGroupUP TopologicalGroupLaws
  HomeomorphismUP ProperMapUP MeasureUP MeasurePushforward
  CompactSupportFunctionUP
  DaniellSpacePushforward EquivariantPushforward HaarIntegralUP
  HaarIntegralLaws HaarInversion RegularPushforwardBijection
  GroupMultiplicationHomogeneous InvariantMeasureTranslates
  CompactGroupHaarNormalisation GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology Hom
  LinearGroupTopology LinearGroupSealed OrthogonalGroupTopology
  IsotropyGroupTopology EuclideanOrthogonalInvariantMeasures.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactHaarInversion.
Variable R : realType.
Variable G : topologicalType.
Variables (mul : G -> G -> G) (inv : G -> G) (e : G).
Hypothesis hGc : is_locally_compact_hausdorff_group mul inv e.
Hypothesis hc : compact [set: G].
Variable theta : set G -> \bar R.
Hypothesis htheta : is_normalised_haar_measure mul theta.

(** Source for [compact_haar_inversion_preimage]: theta[p^{-1}(S)] =
    theta(S) for the inversion p(x) = x^{-1} and every subset S of a
    compact group G with normalised Haar measure theta; by 2.7.2,
    p. 123, and the uniqueness of Federer 2.7.16, p. 139, supporting
    4.2.12, p. 409. *)
Lemma compact_haar_inversion_preimage (S : set G) :
  theta (inv @^-1` S) = theta S.
Proof.
have hT := lch_group_topological hGc.
have hG := topological_group_laws hT.
have hp := inversion_homeomorphism hT.
have hcont : continuous inv := topological_group_inv_continuous hT.
have hprop : is_proper_map inv := homeomorphism_with_inverse_proper hp.
have hK : cancel inv inv := group_invK hG.
have [[L [hL hm hrep hreg]] h1] := htheta.
have hR : is_right_haar_measure mul inv (measure_pushforward inv theta).
  exists (daniell_pushforward inv L); split.
  - exact: (left_haar_inversion hT L).1 hL.
  - exact: measure_pushforward_is_measure.
  - exact: daniell_pushforward_integral.
  - apply: (bijection_pushforward_regular hK hK _ hreg)=> f hf.
    exact: compactly_supported_compose.
have hR1 : measure_pushforward inv theta [set: G] = 1%E.
  by rewrite /measure_pushforward preimage_setT.
have heq := normalised_haar_measure_unique hGc hc (or_introl htheta.1)
  (or_intror hR) h1 hR1.
by rewrite [in RHS]heq.
Qed.

(** Source for [compact_haar_reverse_preimage]: theta[F^{-1}(S)] =
    theta(S) for F(t) = (c t)^{-1}, by the left invariance of theta
    (2.7.2, p. 122) and compact_haar_inversion_preimage, supporting
    Federer 4.2.12, p. 409. *)
Lemma compact_haar_reverse_preimage (c : G) (S : set G) :
  theta ((fun t => inv (mul c t)) @^-1` S) = theta S.
Proof.
have hT := lch_group_topological hGc.
have hG := topological_group_laws hT.
have hinv := nonzero_invariant_measure_invariant htheta.1.
have := invariant_measure_preimage hG (left_multiplication_homogeneous hT)
  hinv c (inv @^-1` S).
by rewrite compact_haar_inversion_preimage.
Qed.

End CompactHaarInversion.

Section OrthogonalHaarInversion.
Variable R : realType.
Variable n : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation O := (euclidean_orthogonal_group R n).
Variables (mulO : O -> O -> O) (invO : O -> O) (eO : O).
Hypothesis hO : is_subgroup_restriction (linear_group_mul hBn hbn)
  (linear_group_inv hBn hbn) (linear_group_unit hBn hbn) O mulO invO eO.
Variable theta : set O -> \bar R.
Hypothesis htheta : is_normalised_haar_measure mulO theta.

(** Source for [orthogonal_haar_is_measure]: theta_n is a measure,
    Federer 2.7.16, p. 139, supporting 4.2.12, p. 409. *)
Lemma orthogonal_haar_is_measure : is_measure theta.
Proof. by have [[L [_ hm _ _]] _] := htheta. Qed.

(** Source for [orthogonal_haar_reverse_preimage]: theta_n[F^{-1}(S)] =
    theta_n(S) for F(t) = (c t)^{-1} on O(n), Federer 2.7.16, p. 139,
    supporting 4.2.12, p. 409. *)
Lemma orthogonal_haar_reverse_preimage (c : O) (S : set O) :
  theta ((fun t => invO (mulO c t)) @^-1` S) = theta S.
Proof.
exact: (compact_haar_reverse_preimage (orthogonal_group_lch hO)
  (@orthogonal_group_compact_space R (R_n R n) _ hBn n _ hbn) htheta).
Qed.

End OrthogonalHaarInversion.
