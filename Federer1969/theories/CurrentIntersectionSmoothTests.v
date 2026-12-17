(** Federer (1969), 4.3.20, p. 461. The two forms tested
    before and after the triangular change of variables are
    original compact tests. The right test is compact because
    the transformed test has compact support under the proper
    linear change of variables. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps AlternatingForms
  AlternatingProduct AlternatingDual AlternatingPairing ScalarCoefficients ExteriorMapScaling ExteriorHomogeneousProducts
  ComassWedgeSymmetry FormPullbackProduct CurrentSpaces CurrentTestFormProduct
  CurrentDegreeTransport CurrentTestValueLaws CurrentEuclideanLinearSmooth
  SmoothTestSpaces SmoothFormPullbackSealed CurrentWholeProperPullbackTest
  CurrentIntersectionMaps CurrentIntersectionSmoothFibreMaps CurrentIntersectionSmoothPullback
  MapSliceSmoothContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothTests.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation E i d := (@current_smooth_space R h2 i (U i) (hU i) d).
Local Notation EV i d := (@current_smooth_value R h2 i (U i) (hU i) d).
Local Notation DT i d := (@current_test_space R h2 i (U i) (hU i) d).
Local Notation TV i d := (@current_test_value R h2 i (U i) (hU i) d).
Local Notation inc i d := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) d)).
Local Notation Test i a b phi := (@current_test_form_product R h2 i a b (U i) (hU i) phi).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation gz := (@current_intersection_shifted_diagonal R n).
Local Notation J := (@euclidean_block_join R n n).
Local Notation H := (@current_intersection_substitution_map R n).
Local Notation P := (@euclidean_first_injection_map R n n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation df := (hom_as_linear f).
Local Notation dg := (hom_as_linear g).
Local Notation dH := (hom_as_linear H).
Local Notation dP := (hom_as_linear P).
Local Notation dq := (hom_as_linear q).
Local Notation CL i j L := (@current_euclidean_linear_smooth R i j L (U i) (hU i)).
Local Notation Pull i j d L := (@SmoothFormPullback.operator R h2 i j d (U i) (U j)
  (hU i) (hU j) L (Range i) (CL i j L%function)).
Local Notation TT a b e := (@current_test_degree_transport R h2 M (U M) (hU M) a b e).
Local Notation wedgeF := (form_wedge h2 (scalar_bilinear R)).

Variables j d : nat.
Local Notation k := (j+d)%N.
Variable psi : E n j.
Variable rho : DT M d.
Local Notation rhoP t := (forall w, TV M d t w = A_m_dual dH (TV M d rho (H w))).

(** Source for [current_intersection_substitution_test]: the
    test pulled back in the change of variables in Federer
    4.3.20, p. 461. The map is proper on the whole product. *)
Lemma current_intersection_substitution_test : exists tau : DT M d, rhoP tau.
Proof.
have [tau hTau] := @current_whole_proper_pullback_test R h2 M M d H (CL M M H) rho
  (@current_intersection_substitution_proper R n).
exists tau=> w.
change (EV M d (inc M d tau) w = A_m_dual dH (TV M d rho (H w))).
rewrite hTau.
exact: (@current_intersection_linear_pullback_values R h2 M M d H (inc M d rho) w).
Qed.

(** Source for [current_intersection_original_test]: the
    compact test for (S times T) restricted to f^# theta in
    the first double integral of Federer 4.3.20, p. 461. *)
Definition current_intersection_original_test l (e : (n+d=k+l)%N) (theta : DT n n) :
    DT M (k+l)%N :=
  TT (n+d)%N (k+l)%N e (Test M n d (Pull M n n f (inc n n theta)) rho).

Lemma current_intersection_original_test_values l (e : (n+d=k+l)%N) (theta : DT n n) w :
  TV M (k+l)%N (current_intersection_original_test e theta) w =
  form_reindex e (wedgeF (A_m_dual df (TV n n theta (f w))) (TV M d rho w)).
Proof.
rewrite /current_intersection_original_test current_test_degree_transport_values
  current_test_form_product_values //.
by rewrite (@current_intersection_linear_pullback_values R h2 M n n f (inc n n theta) w).
Qed.

(** Source for [current_intersection_changed_test]: the compact
    form in the second double integral of Federer 4.3.20, p. 461.
    The form from the parameter factor is placed last. *)
Definition current_intersection_changed_test (tau : DT M d) (theta : E n n) : DT M (k+n)%N :=
  (-1:R)^+(n*k)%N *: TT (n+k)%N (k+n)%N (addnC n k)
    (Test M n k (Pull M n n q theta) (Test M j d (Pull M n j f psi) tau)).

Lemma current_intersection_changed_test_values tau (hTau : rhoP tau) (theta : E n n) w :
  TV M (k+n)%N (current_intersection_changed_test tau theta) w =
  wedgeF (wedgeF (A_m_dual df (EV n j psi (f w))) (A_m_dual dH (TV M d rho (H w))))
    (A_m_dual dq (EV n n theta (q w))).
Proof.
rewrite /current_intersection_changed_test current_test_scale_value current_test_degree_transport_values
  !current_test_form_product_values //
  (@current_intersection_linear_pullback_values R h2 M n n q theta w)
  (@current_intersection_linear_pullback_values R h2 M n j f psi w) hTau.
pose a := A_m_dual dq (EV n n theta (q w)).
pose b := wedgeF (A_m_dual df (EV n j psi (f w))) (A_m_dual dH (TV M d rho (H w))).
pose s := (-1:R)^+(n*k)%N.
change (s*:form_reindex (addnC n k) (wedgeF a b) = wedgeF b a).
rewrite (@form_wedge_reindex_swap R h2 (X M) n k a b)
  (Prop_irrelevance (addnC n k) (esym (addnC k n))) map_slice_form_reindex_scale.
have hs : s*s = 1 by rewrite -expr2 sqrr_sign.
by rewrite scalerA hs scale1r.
Qed.

(** Source for [current_intersection_changed_test_horizontal]:
    its restriction to the first block is the form contracted
    with S and tested along g_z in Federer 4.3.20, p. 461. *)
Lemma current_intersection_changed_test_horizontal x z :
  A_m_dual dP (wedgeF (A_m_dual df (EV n j psi (f (J (x,z)))))
    (A_m_dual dH (TV M d rho (H (J (x,z)))))) =
  wedgeF (EV n j psi (x-z)) (A_m_dual dg (TV M d rho (gz z x))).
Proof.
have eF v : linear_comp df dP v = linear_id (X n) v.
  change (f (J (v,0)) = v).
  by rewrite current_intersection_differenceE subr0.
have eG v : linear_comp dH dP v = dg v.
  change (H (J (v,0)) = g v).
  by rewrite current_intersection_substitution_mapE current_intersection_diagonalE subr0.
rewrite form_pullback_product current_intersection_differenceE.
change (wedgeF (A_m_dual dP (A_m_dual df (EV n j psi (x-z))))
  (A_m_dual dP (A_m_dual dH (TV M d rho (H (J (x,z)))))) =
  wedgeF (EV n j psi (x-z)) (A_m_dual dg (TV M d rho (gz z x)))).
rewrite current_intersection_substitution_mapE.
congr (wedgeF _ _); apply: pairing_ext=> xi.
- by rewrite !A_m_dual_pairing exterior_power_map_composition
    (exterior_power_map_ext eF) exterior_power_map_identity.
- by rewrite !A_m_dual_pairing exterior_power_map_composition (exterior_power_map_ext eG).
Qed.
End CurrentIntersectionSmoothTests.
