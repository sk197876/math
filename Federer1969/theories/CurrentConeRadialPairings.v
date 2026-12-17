(** Federer (1969), 4.3.14, pp. 453–454. The sign of the right
    vector interior is removed by placing the radial derivative first. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom HomogeneousHom BoundedHom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormalization GradedComponents ExteriorAlgebra ExteriorGrading
  ExteriorAnticommutativity ExteriorHomogeneousProducts
  AlternatingForms AlternatingExtension AlternatingPairing AlternatingSum HomogeneousSum ModuleQuotient
  InteriorOneDegree.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CurrentConeRadialPairings.
Variable R : realType.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).

(** Federer (1969), 1.5.1, pp. 21–22, the right vector interior,
    and 1.3.1, p. 12, the exterior sign. These give the radial sign
    [(-1)^(m-1)] in the displayed integral of 4.3.14, p. 453. *)
Lemma current_cone_radial_right_interior (u : X) (v : exterior_power X k)
    (phi : A_m X R^o k.+1) :
  pairing (v_wedge u v) phi = (-1)^+k * pairing v (v_interior u phi).
Proof.
have hPair j (w : exterior_power X j) (theta : A_m X R^o j) :
    pairing w theta = form_include theta (component_val w).
  by rewrite /form_include homogeneous_includeE pairing_form_homogeneous.
rewrite !hPair v_wedgeE.
have e : form_include (v_interior u phi) (component_val v) =
    form_include phi (wedge (component_val v) (exterior_generator u)).
  by rewrite /form_include !homogeneous_includeE v_interior_homE.
have h := @exterior_anticommutative R X 1 k (exterior_generator u)
  (component_val v) (exterior_generator_homogeneous u) (component_homogeneous v).
by rewrite e h mul1n linearZ.
Qed.

(** Federer (1969), 4.3.14, p. 453, the identity
    [(grad f) ∘ mu_t = grad f] on the unit sphere. *)
Lemma current_cone_radial_unit_scaling (t : R) (x : X) :
  0 < t -> N x = 1 -> inner_normalize ip (t *: x) = x.
Proof.
move=> ht hx.
by rewrite /inner_normalize inner_normZ (gtr0_norm ht) hx mulr1
  scalerA mulVf ?(gt_eqF ht) // scale1r.
Qed.
End CurrentConeRadialPairings.
