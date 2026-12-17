(** Federer (1969), 4.3.9 (2), p. 446: the pointwise
    bounds for the projected test integrand. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom RealNormUP RealFunctionalNormUP InnerNorm
  ScalarCoefficients Bilinear
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockLinearMaps FiniteCoordinates
  ExteriorAlgebra ExteriorGrading GradedComponents ExteriorHomogeneousProducts ExteriorPowers
  ExteriorDegreeOneNorm AlternatingForms AlternatingExtension AlternatingPairing
  AlternatingProduct AlternatingDual HomogeneousHom
  DualityMaps DualitySimplicity SimpleVectors SimpleCovectors SimpleUnitContraction
  InteriorOneDegree InteriorAuxiliaryDecomposition CurrentCoefficientNorms
  CurrentPositiveCoefficientNorms CurrentExteriorProductMass
  CurrentExteriorOperatorMassBound CurrentMeasurableProductCoefficients
  CurrentFormBinomialWedge ComassWedgeSymmetry CurrentZeroDegreeExteriorLaws
  CurrentCovectorDual CurrentDualNorm CurrentFormPullbackDifferenceBound
  ContinuousOperatorUP NormOperatorNormUP EuclideanHomOperator SliceTimePairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [slice_time_interior_comass]: the comass of the inserted
    form in Federer 4.3.9 (2), p. 446, is at most the length of the
    inserted vector times the original comass. Supporting consequence
    of the mass exterior-product bound of 1.8.1, p. 39. *)
Lemma slice_time_interior_comass (R : realType) (h2 : (1 + 1 : R) != 0)
    n j (v : R_n R n) (phi : A_m (R_n R n) R^o j.+1) :
  @current_form_comass R h2 n j (v_interior v phi) <=
    inner_norm (@euclidean_inner_productP R n) v *
      @current_form_comass R h2 n j.+1 phi.
Proof.
pose V := R_n R n.
pose A d := @current_form_comass R h2 n d.
pose hA d := @current_form_comass_real_norm R h2 n d.
pose N d := @current_vector_mass R h2 n d.
pose L := inner_norm (@euclidean_inner_productP R n) v.
have hL : 0 <= L := inner_norm_nonnegative (@euclidean_inner_productP R n) v.
have hPhi : 0 <= A j.+1 phi := real_seminorm_nonnegative (hA j.+1).1 phi.
apply: (real_functional_norm_least
  (@current_comass_mass_dual_norm R h2 n j (v_interior v phi)) (mulr_ge0 hL hPhi)).
move=> xi.
pose v1 := exterior_first_inclusion V v.
pose y := exterior_reindex (addn1 j) (exterior_product xi v1).
have hPair : pairing xi (v_interior v phi) = pairing y phi.
  change (form_homogeneous (v_interior v phi) (component_val xi) =
    form_homogeneous phi (component_val y)).
  by rewrite v_interior_homE /y exterior_reindexE exterior_productE
    first_inclusion_val.
change (`|pairing xi (v_interior v phi)| <= L * A j.+1 phi * N j xi).
rewrite hPair.
apply: (le_trans (real_functional_norm_bound
  (@current_mass_pairing_norm R h2 n j.+1 y) phi)).
have hMass : N j.+1 y <= N j xi * L.
  rewrite /N /y current_vector_mass_reindex /L -(current_first_vector_mass h2 v).
  exact: current_exterior_product_mass_bound.
have -> : L * A j.+1 phi * N j xi = N j xi * L * A j.+1 phi by ring.
exact: (ler_wpM2r hPhi hMass).
Qed.

(** Source for [slice_time_interior_top_simple]: the nonzero time
    vector inserted into a top covector gives a simple covector,
    as used in Federer 4.3.9 (2), p. 446. This is the degree-one
    argument in duality of 1.6.3, p. 25. *)
Local Lemma slice_time_interior_top_simple (R : realType)
    (h2 : (1 + 1 : R) != 0) j (v : R_n R j.+2)
    (phi : A_m (R_n R j.+2) R^o j.+2) :
  v != 0 -> simple_covector h2 (v_interior v phi).
Proof.
move=> hv; pose Y := R_n R j.+2.
pose v1 := exterior_first_inclusion Y v.
have hv1 : v1 != 0.
  apply/eqP=> he.
  have hv0 := congr1 (exterior_first_inverse Y) he.
  move: hv0; rewrite /v1 exterior_first_inclusionK linear0=> hv0.
  by rewrite hv0 eqxx in hv.
have hs : simple v1 by exists [tuple v]; exact: exterior_first_word.
have h := @D_p_simple_nonzero R h2 Y j.+2 (@coordinate_basis R j.+2)
  (@coordinate_basisP R j.+2) phi 1 (leq0n j.+1) v1 (ltn0Sn j) hv1 hs.
rewrite /v_interior.
have hCast p q (e : p = q) (a : A_m Y R^o p) :
    simple_covector h2 a -> simple_covector h2 (form_reindex e a).
  by case: q / e.
exact: hCast h.
Qed.

(** Source for [slice_time_insert_zero]: insertion of a zero time
    velocity vanishes in the pointwise calculation of Federer
    4.3.9 (2), p. 446. Supporting identity. *)
Local Lemma slice_time_insert_zero (R : realType) (V : lmodType R) j
    (phi : A_m V R^o j.+1) : v_interior (0 : V) phi = 0.
Proof.
apply: form_hom_ext=> x.
by rewrite v_interior_homE linear0 (bil0r (wedge_bilinear V)) !linear0
  hom_m_zeroE.
Qed.

Section SliceTimeComass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R j.+1).
Local Notation A n d := (@current_form_comass R h2 n d).
Local Notation hA n d := (@current_form_comass_real_norm R h2 n d).
Local Notation B d := (@current_vector_mass R h2 N d).
Local Notation hB d := (@current_vector_mass_real_norm R h2 N d).
Local Notation E := (@euclidean_last_injection_map R 1 N).
Local Notation v := (@euclidean_first_injection_map R 1 N
  (@euclidean_one_embed R 1)).
Variable D : Hom Z Y.
Variable phi : A_m Y R^o j.+1.
Local Notation F := (hom_comp D E).
Local Notation c := (@euclidean_operator_norm R N j.+1 F).
Local Notation L := (inner_norm (@euclidean_inner_productP R j.+1) (D v)).
Local Notation beta := (@slice_time_transverse_pullback R N j D phi).

(** Source for [slice_time_transverse_wedge_bound]: the test-form
    wedge estimate in Federer 4.3.9 (2), p. 446. Pullback preserves
    the simplicity of the inserted top form, so 1.8.1, p. 39 gives
    the coefficient one. Scalar forms use the same coefficient. *)
Local Lemma slice_time_transverse_wedge_bound (psi : A_m X R^o p) :
  A N (j+p) (form_wedge h2 (scalar_bilinear R) beta psi) <=
    A N j beta * A N p psi.
Proof.
case: p psi=> [|p'] psi'.
  have hChoose : 'C(j+0,j) = 1%N by rewrite addn0 binn.
  by move: (@current_comass_binomial_wedge R h2 N j 0 beta psi');
    rewrite hChoose mul1r.
case: j D phi psi'=> [|j'] D' phi' psi'.
  by move: (@current_comass_binomial_wedge R h2 N 0 p'.+1
      (@slice_time_transverse_pullback R N 0 D' phi') psi');
    rewrite bin0 mul1r.
pose beta' := @slice_time_transverse_pullback R N j'.+1 D' phi'.
change (A N (j'.+1+p'.+1) (form_wedge h2 (scalar_bilinear R) beta' psi') <=
  A N j'.+1 beta' * A N p'.+1 psi').
case: (eqVneq (D' v) 0)=> [hv|hv].
  have hZero : beta' = 0.
    by rewrite /beta' /slice_time_transverse_pullback hv slice_time_insert_zero linear0.
  by rewrite hZero (bil0l (form_wedge_bilinear h2 X (scalar_bilinear R) _ _))
    !(real_seminorm_zero (hA N _).1) mul0r.
have hSimple : simple_covector h2 beta'.
  rewrite /beta' /slice_time_transverse_pullback.
  apply: simple_covector_pullback.
  exact: slice_time_interior_top_simple hv.
apply: (@comass_simple_wedge_bound R h2 X (@euclidean_inner_product R N)
  (@euclidean_inner_productP R N) N (@coordinate_basis R N)
  (@coordinate_basisP R N) j'.+1 p'.+1 (ltn0Sn j') (ltn0Sn p') beta' psi'
  (A N j'.+1 beta') (A N p'.+1 psi')
  (A N (j'.+1+p'.+1) (form_wedge h2 (scalar_bilinear R) beta' psi'))).
- by left.
- exact: current_positive_comass_laws.
- exact: current_positive_comass_laws.
- apply: current_positive_comass_laws.
  exact: leq_trans (ltn0Sn j') (leq_addr p'.+1 j'.+1).
Qed.

(** Source for [slice_time_transverse_contraction_mass]: the
    mass of the transverse contraction is at most the length
    of the time velocity times the form comass, the spatial
    norm to the power n-1, and the original multivector mass,
    Federer 4.3.9 (2), p. 446. *)
Lemma slice_time_transverse_contraction_mass (xi : exterior_power X (j+p)) :
  B p (@current_density_form_contraction R h2 N j p xi beta) <=
    L * A j.+1 j.+1 phi * c^+j * B (j+p) xi.
Proof.
have hC : 0 <= c.
  exact: norm_operator_nonnegative
    (continuous_operator_norm_laws (@euclidean_hom_operator_space R N j.+1) F).
have hPhi : 0 <= A j.+1 j.+1 phi :=
  real_seminorm_nonnegative (hA j.+1 j.+1).1 phi.
have hL : 0 <= L := inner_norm_nonnegative (@euclidean_inner_productP R j.+1) (D v).
have hBxi : 0 <= B (j+p) xi := real_seminorm_nonnegative (hB (j+p)%N).1 xi.
have hPull := @current_form_linear_pullback_bound R h2 N j.+1 j F c
  (v_interior (D v) phi) hC (lexx _).
have hBeta : A N j beta <= L * A j.+1 j.+1 phi * c^+j.
  apply: (le_trans hPull).
  exact: (ler_wpM2r (exprn_ge0 j hC) (@slice_time_interior_comass R h2 j.+1 j (D v) phi)).
apply: (real_functional_norm_least
  (@current_mass_pairing_norm R h2 N p
    (@current_density_form_contraction R h2 N j p xi beta))).
  exact: (mulr_ge0 (mulr_ge0 (mulr_ge0 hL hPhi) (exprn_ge0 j hC)) hBxi).
move=> psi.
change (`|pairing (@current_density_form_contraction R h2 N j p xi beta) psi|
  <= L * A j.+1 j.+1 phi * c^+j * B (j+p) xi * A N p psi).
rewrite current_density_form_contraction_pairing.
apply: (le_trans (real_functional_norm_bound
  (@current_mass_pairing_norm R h2 N (j+p) xi) _)).
apply: (le_trans (ler_wpM2l hBxi (slice_time_transverse_wedge_bound psi))).
rewrite mulrA [B (j+p) xi * A N j beta]mulrC.
exact: (ler_wpM2r (real_seminorm_nonnegative (hA N p).1 psi)
  (ler_wpM2r hBxi hBeta)).
Qed.
End SliceTimeComass.
