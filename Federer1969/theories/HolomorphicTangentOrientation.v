(** Federer (1969), 4.2.29, p. 434. Of the two unit
    orientations of a holomorphic tangent, exactly one
    is positive complex in the sense of 1.6.6. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness HolomorphicCoordinateNorm ComplexNormUP
  StandardHermitianCoordinates ComplexEuclideanCoordinates
  HolomorphicSubmanifoldUP HolomorphicTangentStability
  TangentConeUP ExteriorGrading ExteriorSealed ExteriorMaps ExteriorNorm
  ExteriorNormNaturality AlternatingPairing PairingLinear Bilinear
  SimpleVectors ComplexSimpleVectors ComplexPairedVectors ComplexOrientation
  HolomorphicWirtingerCalibration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicTangentOrientation.
Variable R : realType.
Variables n m : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation B := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm B).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation f := (hom_as_linear unpair).
Local Notation g := (hom_as_linear pair).
Local Notation p := (m+m)%N.
Local Notation EV := (exterior_power X p).
Local Notation image := (exterior_power_map f p).
Local Notation Positive x := (@positive_complex_vector R CX p (image x)).
Local Notation Vol := (@exterior_norm R h2 X _ B p).
Local Notation associated := (@FedererSimple.T R X p).
Variable S : set CX.
Hypothesis hS : @is_holomorphic_submanifold R CX NC hNC m S.
Variable a : CX.
Hypothesis ha : S a.
Local Notation Tan :=
  (@norm_tangent_cone R X NX (unpair @^-1` S) (pair a)).

(** Source for [holomorphic_tangent_associated_coordinates]:
    the associated planes in the positive complex
    orientation of Federer 4.2.29, p. 434 are carried by
    the actual paired linear coordinate maps. *)
Lemma holomorphic_tangent_associated_coordinates (x : EV) (u : CX) :
  FedererSimple.T (image x) u <-> associated x (pair u).
Proof.
have hgf : cancel f g := @complex_from_real_coordinatesK R n.
have hfg : cancel g f := @complex_real_coordinatesK R n.
change (wedge (exterior_algebra_map f (component_val x))
    (@exterior_generator R XR u) = 0 <->
  wedge (component_val x) (exterior_generator (pair u)) = 0).
have e : exterior_algebra_map f
    (wedge (component_val x) (exterior_generator (pair u))) =
    wedge (exterior_algebra_map f (component_val x))
      (@exterior_generator R XR u).
  rewrite algebra_map_mul exterior_algebra_mapE.
  change (wedge (exterior_algebra_map f (component_val x))
    (@exterior_generator R XR (f (g u))) =
    wedge (exterior_algebra_map f (component_val x))
      (@exterior_generator R XR u)).
  by rewrite hfg.
split.
- move=> hz; apply: (can_inj (@exterior_algebra_mapK R X XR f g hgf)).
  by rewrite e hz linear0.
by move=> hz; rewrite -e hz linear0.
Qed.

(** Source for [holomorphic_tangent_orientation_complex]:
    every nonzero simple orientation of the tangent in
    Federer 4.2.29, p. 434 represents a complex vector,
    since the original associated plane is complex stable. *)
Lemma holomorphic_tangent_orientation_complex (x : EV) :
  x != 0 -> simple x -> (forall v, Tan v <-> associated x v) ->
  @complex_simple_vector R CX p (image x).
Proof.
move=> hx hs hTan.
have hgf : cancel f g := @complex_from_real_coordinatesK R n.
have hInj := can_inj (@exterior_power_mapK R X XR f g hgf p).
split.
- apply/eqP=> hz; apply: (negP hx); apply/eqP; apply: hInj.
  by rewrite hz linear0.
split; first exact: exterior_power_map_simple hs.
move=> v hv; apply/holomorphic_tangent_associated_coordinates.
apply/(hTan _).
apply: (@holomorphic_paired_tangent_complex_stable R n m S hS a ha v).
apply/(hTan _); exact: (holomorphic_tangent_associated_coordinates x v).1 hv.
Qed.

(** Source for [holomorphic_tangent_positive_choice]:
    select the positive direction of the unit orienting
    vector of Federer 4.2.29, p. 434 in real degree 2m. *)
Lemma holomorphic_tangent_positive_choice (x : EV) :
  (0 < m)%N -> x != 0 -> simple x -> (forall v, Tan v <-> associated x v) ->
  Positive x \/ Positive (-x).
Proof.
move=> hm hx hs hTan.
have hC := holomorphic_tangent_orientation_complex hx hs hTan.
have [k [v [c [hp [hc e]]]]] := @complex_simple_representation R CX p
  (image x) hC.
have hk : m = k := @complex_pair_count_unique p m k (erefl p) hp.
subst k.
case: (ltrP 0 c)=> hcPos.
- left; split; first exact hC.
  by exists m, v, c; split=> //; split.
right; rewrite linearN.
have hNeg : 0 < -c by rewrite oppr_gt0 lt_neqAle hc hcPos.
have hp0 : (0 < p)%N := ltn_addl m hm.
have hSimpleNeg : simple (- image x).
  rewrite -scaleN1r; exact: simple_scale hp0 hC.2.1.
have hNeg0 : - image x != 0 by rewrite oppr_eq0; exact: hC.1.
have eNeg : component_val (- image x) =
    (-c) *: component_val (paired_complex_vector v).
  change (- component_val (image x) =
    (-c) *: component_val (paired_complex_vector v)).
  by rewrite e scaleNr.
split.
- exact: (@paired_representation_complex R CX p (- image x) hNeg0 hSimpleNeg
    m v (-c) (erefl p) (lt0r_neq0 hNeg) eNeg).
by exists m, v, (-c); split=> //; split.
Qed.

(** Source for [holomorphic_positive_tangent_unique]:
    the original unit positive orientation in Federer
    4.2.29, p. 434 is unique on each tangent plane. *)
Lemma holomorphic_positive_tangent_unique (x y : EV) :
  simple x -> simple y -> Vol x = 1 -> Vol y = 1 ->
  (forall v, associated x v <-> associated y v) ->
  Positive x -> Positive y -> x = y.
Proof.
move=> hx hy hx1 hy1 hAssoc hxP hyP.
have hx0 : x != 0 by rewrite -(@exterior_norm_eq0 R h2 X _ B p) hx1 oner_eq0.
have hy0 : y != 0 by rewrite -(@exterior_norm_eq0 R h2 X _ B p) hy1 oner_eq0.
have [c [_ e]] := (@simple_associated_equal R h2 X p x y hx0 hy0 hy).1
  hAssoc.
have hCalX := (@holomorphic_chain_wirtinger_positive R h2 n m x hx0 hx).1 hxP.
have hCalY := (@holomorphic_chain_wirtinger_positive R h2 n m y hy0 hy).1 hyP.
have ec : c = 1.
  move: hCalX; rewrite hx1 e
    (bilZl (@pairing_bilinear R X R^o p)) hCalY hy1.
  by change (c * 1 = 1 -> c = 1); rewrite mulr1.
by rewrite e ec scale1r.
Qed.
End HolomorphicTangentOrientation.
