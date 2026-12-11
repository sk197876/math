(** Federer (1969), 5.2.8(1), p. 544.  The Hodge star of the
    outward radial unit vector specifies the oriented sphere element
    used in the Gauss--Green computation from 4.1.31, p. 391. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier
  GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerNorm GradedComponents ExteriorAlgebra
  ExteriorGrading ExteriorHomogeneousProducts FiniteExteriorPowers
  ExteriorPowers InteriorOneDegree AssociatedSubspace SimpleElementary
  InnerExterior InnerExteriorPositivity InnerExteriorLowDegrees ExteriorNorm ExteriorNormNaturality
  ExteriorDegreeOneNorm ExteriorFrameUnitNorm HodgeMaps HodgeIsometry
  HodgeUnitSimpleFactor HodgeWedge HodgeSquare Bilinear CoordinateProjection
  AlternatingPairing CurrentDualityCoefficients CurrentHodgeDualityPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BallRadialOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation ip := (@euclidean_inner_product R j.+1).
Local Notation hip := (@euclidean_inner_productP R j.+1).
Local Notation b := (@coordinate_basis R j.+1).
Local Notation hb := (@coordinate_basisP R j.+1).
Local Notation vol := (e_lambda b (ord_tuple j.+1)).
Local Notation hv := (@euclidean_top_product_unit_norm R h2 j.+1).
Local Notation first := (exterior_first_inclusion X).

(** Source for [ball_radial_orientation]: 4.1.31, p. 391, and
    5.2.8(1), p. 544.  With the outward normal first, its Hodge star
    is the tangent volume vector. *)
Definition ball_radial_orientation (x : X) : exterior_power X j :=
  exterior_reindex (subn1 j.+1)
    (hodge_vector h2 hip vol (ltn0Sn j) (first x)).

(** Source for [ball_radial_orientation_linear]: 1.7.8, p. 34,
    linearity of the star used for the sphere field in 5.2.8(1). *)
Lemma ball_radial_orientation_linear : linear ball_radial_orientation.
Proof. by move=> c x y; rewrite /ball_radial_orientation !linearP. Qed.

(** Source for [ball_radial_orientation_norm]: 1.7.8, p. 34,
    the radial orientation has the length of its normal. *)
Lemma ball_radial_orientation_norm x :
  exterior_norm h2 hip (ball_radial_orientation x) = inner_norm hip x.
Proof.
rewrite /ball_radial_orientation exterior_norm_reindex.
by rewrite (@hodge_vector_norm R h2 X ip hip j.+1 b hb vol hv) exterior_first_norm.
Qed.

(** Source for [ball_radial_orientation_simple]: 1.7.8, p. 34,
    the unit normal of a positive-dimensional sphere has simple star. *)
Lemma ball_radial_orientation_simple x :
  (0 < j)%N -> inner_norm hip x = 1 -> simple (ball_radial_orientation x).
Proof.
move=> hj hx.
have hs : simple (first x) by exists [tuple x]; exact: exterior_first_word.
have hu : exterior_norm h2 hip (first x) = 1 by rewrite exterior_first_norm.
have [z [c [hz [_ [_ hzE]]]]] := @hodge_unit_simple_factor R h2 X ip hip
  j.+1 b hb vol hv 1%N (ltn0Sn j) (first x) hs hu.
have ht p q (h : p = q) (y : exterior_power X p) :
    simple y -> simple (exterior_reindex h y) by case: q / h.
apply: ht; rewrite hzE; apply: simple_scale hz.
by rewrite subn1.
Qed.

(** Source for [ball_radial_orientation_plane]: 1.6.1, p. 23,
    and 1.7.8, p. 34.  Its associated space is the hyperplane
    perpendicular to its normal. *)
Lemma ball_radial_orientation_plane x v :
  FedererSimple.T (ball_radial_orientation x) v <-> ip v x = 0.
Proof.
have hw := congr1 (fun y : exterior_power X j.+1 => component_val y)
  (@hodge_vector_wedge R h2 X ip hip j.+1 b hb vol 1%N (ltn0Sn j)
    (first v) (first x)).
rewrite exterior_reindexE exterior_productE first_inclusion_val
  exterior_inner_first linearZ in hw.
have hv0 : component_val vol != 0.
  apply/eqP=> h0.
  have hvol : vol = 0 by apply: val_inj; exact h0.
  move: hv; by rewrite hvol exterior_norm_zero => /eqP; rewrite eq_sym oner_eq0.
rewrite FedererSimple.associated_left /ball_radial_orientation exterior_reindexE hw.
split.
- move=> /eqP; rewrite scaler_eq0 (negPf hv0) orbF => /eqP; exact.
- move=> he; apply/eqP; rewrite scaler_eq0 (negPf hv0) orbF; exact/eqP.
Qed.

(** Source for [ball_radial_orientation_star]: 1.7.8, p. 34,
    the reverse star contributes the parity of the sphere dimension. *)
Lemma ball_radial_orientation_star x :
  exterior_reindex (subSnn j)
    (hodge_vector h2 hip vol (leqnSn j) (ball_radial_orientation x)) =
  (-1 : R)^+j *: first x.
Proof.
have ht p q (h : p = q) (hp : (p <= j.+1)%N) (hq : (q <= j.+1)%N)
    (y : exterior_power X p) :
    component_val (hodge_vector h2 hip vol hq (exterior_reindex h y)) =
    component_val (hodge_vector h2 hip vol hp y).
  case: q / h hq => hq; by rewrite (bool_irrelevance hq hp).
have hs := congr1 (fun y : exterior_power X 1 => component_val y)
  (@hodge_vector_square R h2 X ip hip j.+1 b hb vol hv 1%N (ltn0Sn j) (first x)).
rewrite exterior_reindexE in hs.
apply: val_inj; change (component_val (exterior_reindex (subSnn j)
    (hodge_vector h2 hip vol (leqnSn j) (ball_radial_orientation x))) =
  component_val ((-1 : R)^+j *: first x)).
rewrite exterior_reindexE /ball_radial_orientation
  (@ht _ _ (subn1 j.+1) (leq_subr 1 j.+1) (leqnSn j)).
apply: eq_trans hs _; by rewrite mul1n subn1.
Qed.

(** Source for [ball_radial_orientation_coordinate_pairing]: the actual
    complementary test pairing of 4.1.33, p. 394, against a coordinate
    vector of scalar amplitude c.  This displays the parity sign prior
    to the second sign coming from divergence in 5.2.8(1), p. 544. *)
Lemma ball_radial_orientation_coordinate_pairing (i : 'I_j.+1) c x :
  pairing (ball_radial_orientation x)
    (form_reindex (subn1 j.+1) (@current_duality_lower_coefficient R h2
      j.+1 1 (ltn0Sn j) (c *: first (b i)))) =
  (-1 : R)^+j * (c * x i).
Proof.
rewrite (@current_hodge_complementary_pairing R h2 j.+1 j 1
  (leqnSn j) (ltn0Sn j) (subn1 j.+1) (subSnn j)).
rewrite ball_radial_orientation_star (bilZl (exterior_inner_form_bilinear h2 hip 1))
  (bilZr (exterior_inner_form_bilinear h2 hip 1)) exterior_inner_first.
change (c * ((-1 : R)^+j * ip (b i) x) = (-1 : R)^+j * (c * x i)).
by rewrite euclidean_inner_symmetric euclidean_inner_basis mulrCA.
Qed.
End BallRadialOrientation.
