(** Federer (1969), 4.3.15, p. 455: the addition map,
    axial coordinate and projection in the cylinder
    representation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals lra.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormFiniteLinearBound InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanOneCoordinate EuclideanBlockLinearMaps
  CurrentTranslationHomotopy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderMaps.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation hDot := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hDot).
Local Notation hN := (inner_norm_real_norm hDot).
Variable u : X.

(** Source for [current_cylinder_height]: the coordinate
    f(x)=u dot x in Federer 4.3.15, p. 455. *)
Definition current_cylinder_height (x : X) : R := dot u x.

(** Source for [current_cylinder_addition]: the map
    h(t,x)=tu+x of Federer 4.3.15, p. 455. *)
Definition current_cylinder_addition (t : R) (x : X) : X := t*:u+x.

(** Source for [current_cylinder_projection]: the map g
    used on the strip in Federer 4.3.15, p. 455.
    The printed subtraction of the height times x
    is corrected to subtraction of the height times u,
    as required for the image to lie in the zero-height fibre. *)
Definition current_cylinder_projection (x : X) : X := x-current_cylinder_height x*:u.
Local Notation f := current_cylinder_height.
Local Notation h := current_cylinder_addition.
Local Notation g := current_cylinder_projection.

(** Source for [current_cylinder_height_covector]: the actual
    linear form x ↦ u · x in Federer 4.3.15, p. 455, by the
    bilinearity of the inner product in 1.7.1, p. 28. *)
Definition current_cylinder_height_covector : Hom X R^o.
Proof.
refine (@HomMap R X R^o f (introT (asboolP _) _)).
by move=> a x y; rewrite /current_cylinder_height
  (bilDr (inner_bilinear hDot)) (bilZr (inner_bilinear hDot)).
Defined.

(** Source for [current_cylinder_height_map]: present the height
    of Federer 4.3.15, p. 455, in the Euclidean scalar target
    of the slice definition in 4.3.1, p. 437. *)
Definition current_cylinder_height_map : Hom X (R_n R 1).
Proof.
refine (@HomMap R X (R_n R 1)
  (fun x => @euclidean_one_embed R (f x)) (introT (asboolP _) _)).
move=> a x y; apply/ffunP=> i.
rewrite /euclidean_one_embed !ffunE.
exact: (linearP current_cylinder_height_covector a x y).
Defined.

(** Source for [current_cylinder_height_smooth]: the map f in
    Federer 4.3.15, p. 455, is smooth by the linear case of
    3.1.11, p. 221. *)
Lemma current_cylinder_height_smooth :
  norm_class_all_orders hN (inner_norm_real_norm (@euclidean_inner_productP R 1))
    (@setT X) current_cylinder_height_map.
Proof.
move=> k; apply: norm_class_linear.
- by move=> x _; apply: norm_full_domain_interior.
exact: (norm_finite_linear_bounded hN
  (inner_norm_real_norm (@euclidean_inner_productP R 1)) (@coordinate_basisP R n)
  current_cylinder_height_map).
Qed.

(** Source for [current_cylinder_addition_coordinates]: the
    same time-space map as 4.3.15, p. 455, acting in the
    Cartesian coordinates of the translation homotopy in
    4.1.18, p. 374. *)
Lemma current_cylinder_addition_coordinates (z : R_n R n.+1) :
  @current_translation_homotopy R n u z =
  h (@euclidean_one_project R (@euclidean_first_block_map R 1 n z))
    (@euclidean_last_block_map R 1 n z).
Proof. by rewrite current_translation_homotopy_coordinates /h addrC. Qed.

Local Definition axis_line : Hom R^o X.
Proof.
refine (@HomMap R R^o X (fun t => t *: u) (introT (asboolP _) _)).
by move=> a x y; rewrite scalerDl scalerA.
Defined.

(** Source for [current_cylinder_projection_hom]: the
    orthogonal projection used in Federer 4.3.15, p. 455,
    is the identity minus the axial projection. *)
Definition current_cylinder_projection_hom : Hom X X :=
  hom_of_linear (@linear_id R X) - hom_comp axis_line current_cylinder_height_covector.

(** Source for [current_cylinder_projection_hom_value]:
    the linear map is exactly the corrected g of Federer
    4.3.15, p. 455. *)
Lemma current_cylinder_projection_hom_value (x : X) :
  current_cylinder_projection_hom x = g x.
Proof. by []. Qed.

(** Source for [current_cylinder_projection_smooth]: the
    corrected g of Federer 4.3.15, p. 455, satisfies the
    linear smoothness assertion of 3.1.11, p. 221. *)
Lemma current_cylinder_projection_smooth :
  norm_class_all_orders hN hN (@setT X) g.
Proof.
move=> k.
have hClass : norm_class hN hN (@setT X) current_cylinder_projection_hom k.
  apply: norm_class_linear.
  - by move=> x _; apply: norm_full_domain_interior.
  exact: (norm_finite_linear_bounded hN hN (@coordinate_basisP R n)
    current_cylinder_projection_hom).
apply: (norm_class_domain_agreement _ hClass)=> x _.
exact: current_cylinder_projection_hom_value.
Qed.

Hypothesis hu : N u = 1.

(** Source for [current_cylinder_height_addition]: the
    axial coordinate of h in Federer 4.3.15, p. 455.
    The direction has unit norm by the definition. *)
Lemma current_cylinder_height_addition t x : f (h t x) = t+f x.
Proof.
have hu2 : dot u u = 1 by rewrite -(@inner_norm_sqr R X dot hDot u) hu expr1n.
rewrite /f /h (bilDr (inner_bilinear hDot)) (bilZr (inner_bilinear hDot)) hu2.
by change (t*1+f x = t+f x); rewrite mulr1.
Qed.

(** Source for [current_cylinder_projection_fibre]: in
    Federer 4.3.15, p. 455, g sends x to the section
    at height zero and is constant on each axial line. *)
Lemma current_cylinder_projection_fibre t x : f (g x) = 0 /\ g (h t x) = g x.
Proof.
split.
- have he : g x = h (-f x) x by rewrite /g /h scaleNr addrC.
  by rewrite he current_cylinder_height_addition addNr.
by rewrite /g current_cylinder_height_addition /h scalerDl opprD addrACA addrN add0r.
Qed.

(** Source for [current_cylinder_projection_recompose]: split a
    point into the section and its axial coordinate in Federer
    4.3.15, p. 455. *)
Lemma current_cylinder_projection_recompose x : h (f x) (g x) = x.
Proof. by rewrite /h /g addrC subrK. Qed.

(** Source for [current_cylinder_addition_bounds]: the
    properness on the strip of the image in Federer
    4.3.15, p. 455. The two bounds follow from the
    height computation and the inner-product inequality
    of 1.7.1, p. 28. *)
Lemma current_cylinder_addition_bounds t x a b :
  N (h t x) <= a -> `|f x| <= b ->
  `|t| <= a+b /\ N x <= a+(a+b).
Proof.
move=> ha hb.
have hHeight : `|f (h t x)| <= N (h t x).
  rewrite -[N (h t x)]mul1r -hu.
  exact: (@inner_cauchy R X dot hDot u (h t x)).
have ht : `|t| <= a+b.
  have -> : t = f (h t x)-f x by rewrite current_cylinder_height_addition addrK.
  apply: le_trans (ler_normB _ _) _.
  exact: lerD (le_trans hHeight ha) hb.
split=> //.
have -> : x = h t x-t*:u by rewrite /h (addrC (t*:u) x) addrK.
apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
rewrite -(scaleNr t u) (real_seminorm_scale hN.1) normrN hu mulr1.
exact: lerD ha ht.
Qed.
End CurrentCylinderMaps.
