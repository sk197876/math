(** Federer (1969), 4.3.9 (2), p. 446: insertion of the time vector
    in the wedge of a pulled-back form with a spatial test. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockLinearMaps ExteriorAlgebra ExteriorAnticommutativity
  ExteriorGrading ExteriorHomogeneousProducts ExteriorPowers ExteriorMaps ExteriorMapScaling
  ExteriorDegreeOneNorm ExteriorDiagonal ExteriorNormNaturality RightPsiActions
  AlternatingForms AlternatingExtension AlternatingProduct AlternatingDual
  AlternatingPairing PairingLinear PairingSeparation InteriorDuality Convolution GradedTensor GradedComponents
  InteriorOneDegree InteriorAuxiliaryDecomposition RightInteriorHom FormPullbackProduct
  CurrentCartesianVectorProduct
  CurrentMeasurableProductCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceTimeWedgePairing.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable V : lmodType R.
Variables j p : nat.
Variable v : V.
Variable a : A_m V R^o j.+1.
Variable b : A_m V R^o p.
Local Notation E := (exterior_space V).
Local Notation G := (exterior_grading V).
Local Notation ev := (exterior_generator v).
Local Notation Pair := (paired_tensor (scalar_bilinear R)).
Local Notation Af := (form_homogeneous a).
Local Notation Bf := (form_homogeneous b).
Local Notation Contracted := (right_interior_hom ev Af).
Hypothesis hOff : forall x : E, Bf (wedge x ev) = 0.

(** Source for [slice_time_pairing_right_tensor]: insertion into the
    first factor in the pairing of Federer 4.3.9 (2), p. 446.
    Supporting computation using the exterior diagonal of 1.3.1,
    p. 15, with the sign from interchanging the degree-p second factor. *)
Local Lemma slice_time_pairing_right_tensor (t : tensor_space E E) :
  Pair Af Bf (Psi_right_first v t) = (-1:R)^+p * Pair Contracted Bf t.
Proof.
elim/(tensor_homogeneous_induction (GA:=G) (GB:=G)): t =>
  [|x y hx hy|c x hx|i d x y hx hy].
- by rewrite !linear0 mulr0.
- by rewrite !linearD hx hy mulrDr.
- by rewrite !linearZ hx mulrCA.
- rewrite (Psi_right_firstE v x hy) linearZ !paired_tensorE right_interior_homE.
  case hd : (d == p).
    by move/eqP: hd=> ->.
  rewrite (hom_m_degree Bf (negbT hd) hy) !mulr0.
  change (((-1:R)^+d) * (0:R) = 0).
  exact: mulr0.
Qed.

(** Source for [slice_time_pairing_right_spatial]: insertion into
    the spatial factor gives zero in Federer 4.3.9 (2), p. 446,
    since the spatial pullback annihilates the time vector.
    Supporting computation on the exterior diagonal. *)
Local Lemma slice_time_pairing_right_spatial (t : tensor_space E E) :
  Pair Af Bf (Psi_right_second v t) = 0.
Proof.
elim/(tensor_homogeneous_induction (GA:=G) (GB:=G)): t =>
  [|x y hx hy|c x hx|i d x y hx hy].
- by rewrite !linear0.
- by rewrite !linearD hx hy addr0.
- rewrite !linearZ hx.
  change (c * (0:R) = 0).
  exact: mulr0.
- by rewrite (Psi_right_secondE v x hy) paired_tensorE hOff mulr0.
Qed.

(** Source for [slice_time_wedge_pairing]: the signed pointwise
    insertion identity in the proof of Federer 4.3.9 (2), p. 446.
    The second factor annihilates the time vector, and insertion into
    the first factor leaves the sign (-1)^j in the original convention. *)
Lemma slice_time_wedge_pairing (xi : exterior_power V (j+p)) :
  pairing (exterior_product (exterior_first_inclusion V v) xi)
      (form_wedge h2 (scalar_bilinear R) a b) =
    (-1:R)^+j * pairing xi (form_wedge h2 (scalar_bilinear R)
      (v_interior v a) b).
Proof.
change (form_include (form_wedge h2 (scalar_bilinear R) a b)
    (component_val (exterior_product (exterior_first_inclusion V v) xi)) =
  (-1:R)^+j * form_include (form_wedge h2 (scalar_bilinear R)
    (v_interior v a) b) (component_val xi)).
rewrite !form_wedge_include !alternating_wedgeE exterior_productE
  first_inclusion_val.
have hSign := @exterior_anticommutative R V 1 (j+p) ev (component_val xi)
  (exterior_generator_homogeneous v) (component_homogeneous xi).
rewrite mul1n in hSign.
rewrite hSign linearZ linearZ Psi_right_product linearD
  slice_time_pairing_right_tensor slice_time_pairing_right_spatial addr0.
have hSig : (-1:R)^+(j+p) * (-1:R)^+p = (-1:R)^+j.
  by rewrite exprD -mulrA -exprMn mulrNN mulr1 expr1n mulr1.
change (((-1:R)^+(j+p)) *
    (((-1:R)^+p) * Pair Contracted Bf (Psi h2 V (component_val xi))) =
  (-1:R)^+j * Pair (form_homogeneous (v_interior v a)) Bf
    (Psi h2 V (component_val xi))).
by rewrite v_interior_hom mulrA hSig.
Qed.
End SliceTimeWedgePairing.

(** Source for [slice_time_interior_pullback]: the time insertion
    moves through the linear pullback in Federer 4.3.9 (2), p. 446.
    Supporting naturality identity of the right interior from 1.5.1,
    p. 21, using its characteristic pairing. *)
Local Lemma slice_time_interior_pullback (R : realType) (V W : lmodType R)
    (F : {linear V -> W}) j (v : V) (a : A_m W R^o j.+1) :
  v_interior v (A_m_dual F a) = A_m_dual F (v_interior (F v) a).
Proof.
apply: form_hom_ext=> x.
rewrite v_interior_homE /A_m_dual !homogeneous_formK !homogeneous_precomposeE.
by rewrite v_interior_homE (algebra_map_mul (exterior_algebra_map F))
  exterior_algebra_mapE.
Qed.

Section SliceTimeProjectedPairing.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R j.+1).
Local Notation Time := (@euclidean_one_embed R 1).
Local Notation P := (@euclidean_first_injection_map R 1 N).
Local Notation E := (@euclidean_last_injection_map R 1 N).
Local Notation Q := (@euclidean_last_block_map R 1 N).
Local Notation v := (P Time).
Local Notation time_vector := (exterior_first_inclusion (R_n R 1) Time).
Local Notation product := (@current_cartesian_vector_product R 1 N 1 (j+p)).

(** Source for [slice_time_transverse_pullback]: the inserted
    target top form pulled back by the spatial differential
    in Federer 4.3.9 (2), p. 446. *)
Definition slice_time_transverse_pullback (D : Hom Z Y) (phi : A_m Y R^o j.+1) :
    A_m X R^o j :=
  A_m_dual (hom_as_linear (hom_comp D E)) (v_interior (D v) phi).

(** Source for [slice_time_projected_pairing]: the pointwise
    integrand in Federer 4.3.9 (2), p. 446, after pulling the test
    form back under spatial projection. The derivative D of h and
    its restriction to the spatial directions are kept distinct. *)
Lemma slice_time_projected_pairing (D : Hom Z Y) (phi : A_m Y R^o j.+1)
    (xi : exterior_power X (j+p)) (psi : A_m X R^o p) :
  pairing (product time_vector xi) (form_wedge h2 (scalar_bilinear R)
      (A_m_dual (hom_as_linear D) phi) (A_m_dual (hom_as_linear Q) psi)) =
    (-1:R)^+j * pairing xi (form_wedge h2 (scalar_bilinear R)
      (slice_time_transverse_pullback D phi) psi).
Proof.
pose Ql := hom_as_linear Q.
have hQv : Ql v = 0.
  exact: euclidean_last_block_first_injection.
have hOff x : form_homogeneous (A_m_dual Ql psi)
    (wedge x (exterior_generator v)) = 0.
  rewrite /A_m_dual homogeneous_formK homogeneous_precomposeE.
  rewrite (algebra_map_mul (exterior_algebra_map Ql)) exterior_algebra_mapE hQv linear0.
  change (form_homogeneous psi (wedge (exterior_algebra_map Ql x) 0) = 0).
  by rewrite (bil0r (wedge_bilinear X)) linear0.
rewrite /current_cartesian_vector_product exterior_map_first_inclusion
  (@slice_time_wedge_pairing R h2 Z j p v (A_m_dual (hom_as_linear D) phi)
    (A_m_dual Ql psi) hOff (exterior_power_map (hom_as_linear E) (j+p) xi))
  -(A_m_dual_pairing (hom_as_linear E))
  form_pullback_product slice_time_interior_pullback.
have hQE x : linear_comp Ql (hom_as_linear E) x = linear_id X x.
  exact: euclidean_last_block_injectionK.
have hDE x : linear_comp (hom_as_linear D) (hom_as_linear E) x =
    hom_as_linear (hom_comp D E) x.
  change (D (E x) = hom_comp D E x).
  by rewrite hom_compE.
have hFirst : A_m_dual (hom_as_linear E) (A_m_dual (hom_as_linear D) (v_interior (D v) phi)) =
    slice_time_transverse_pullback D phi.
  apply: pairing_ext=> eta.
  by rewrite /slice_time_transverse_pullback (A_m_dual_pairing (hom_as_linear E))
    (A_m_dual_pairing (hom_as_linear D)) exterior_power_map_composition
    (@exterior_power_map_ext R X Y _ _ hDE) A_m_dual_pairing.
have hLast : A_m_dual (hom_as_linear E) (A_m_dual Ql psi) = psi.
  apply: pairing_ext=> eta.
  by rewrite (A_m_dual_pairing (hom_as_linear E)) (A_m_dual_pairing Ql)
    exterior_power_map_composition (@exterior_power_map_ext R X X _ _ hQE)
    exterior_power_map_identity.
by rewrite hFirst hLast.
Qed.

(** Source for [slice_time_projected_contraction_coefficient]: the
    projected contracted current has the signed spatial coefficient
    exhibited in Federer 4.3.9 (2), p. 446. This is the multivector
    version of the pointwise test identity there. *)
Lemma slice_time_projected_contraction_coefficient
    (D : Hom Z Y) (phi : A_m Y R^o j.+1) (xi : exterior_power X (j+p)) :
  exterior_power_map (hom_as_linear Q) p
    (@current_density_form_contraction R h2 N.+1 j.+1 p (product time_vector xi)
      (A_m_dual (hom_as_linear D) phi)) =
  (-1:R)^+j *: @current_density_form_contraction R h2 N j p xi
    (slice_time_transverse_pullback D phi).
Proof.
apply: pairing_vectors_separate=> psi.
rewrite -(A_m_dual_pairing (hom_as_linear Q)) current_density_form_contraction_pairing.
rewrite -pairing_leftE linearZ pairing_leftE current_density_form_contraction_pairing.
exact: slice_time_projected_pairing.
Qed.
End SliceTimeProjectedPairing.
