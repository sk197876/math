(** do Carmo, Riemannian Geometry (1992), Chapter 3, 2.11 and
    Chapter 7, 2.8. The angle in the plane of a great-circle arc
    is the scalar comparison for the unit-sphere distance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals topology.
From Federer Require Import TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities InnerMetric UnitSphereSpace
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed CircularChordLengths.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereAngles.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bil := (inner_bilinear hP).
Local Notation N := (inner_norm hP).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation ht := (@CircularTrigonometry.laws R).

(** Source for [carmo_sphere_angle]: the shorter central angle
    of the unit-sphere great-circle arcs in Chapter 3, 2.11. *)
Definition carmo_sphere_angle (x y : E) := @CircularTrigonometry.arccosine R (B x y).

(** Source for [carmo_sphere_angle_cosine]: the central angle is
    in the semicircle and its cosine is the endpoint dot product,
    for the great-circle arcs in Chapter 3, 2.11. *)
Lemma carmo_sphere_angle_cosine (x y : E) :
  Sph x -> Sph y ->
  0 <= carmo_sphere_angle x y /\ carmo_sphere_angle x y <= pi /\
  c (carmo_sphere_angle x y) = B x y.
Proof.
move=> hx hy.
change (N x= 1) in hx; change (N y= 1) in hy.
have hBy := inner_cauchy hP x y.
rewrite hx hy mulr1 ler_norml in hBy.
have /andP [hl hu] := hBy.
have [hr hR] := @circular_trig_acos_range R s c (@CircularTrigonometry.arcsine R)
  (@CircularTrigonometry.arccosine R) pi ht (B x y) hl hu.
split; first exact hr.
split; first exact hR.
exact (@circular_trig_acos_cosine R s c (@CircularTrigonometry.arcsine R)
  (@CircularTrigonometry.arccosine R) pi ht (B x y) hl hu).
Qed.

(** Source for [carmo_sphere_angle_le]: ordering the central angles
    of the shorter arcs uses strict cosine decrease on the semicircle. *)
Lemma carmo_sphere_angle_le (x y : E) t :
  Sph x -> Sph y -> 0 <= t -> t <= pi -> c t <= B x y ->
  carmo_sphere_angle x y <= t.
Proof.
move=> hx hy ht0 htP hCos.
have [h0 [hPi hVal]] := carmo_sphere_angle_cosine hx hy.
case: (leP (carmo_sphere_angle x y) t)=> // hGt.
have hBad := @circular_trig_cosine_decreases R s c (@CircularTrigonometry.arcsine R)
  (@CircularTrigonometry.arccosine R) pi ht t (carmo_sphere_angle x y) ht0 htP h0 hPi hGt.
by rewrite hVal ltNge hCos in hBad.
Qed.

(** Source for [carmo_sphere_orthogonal_residual]: the component
    transverse to a unit endpoint in the great-circle plane of
    Chapter 3, 2.11. *)
Definition carmo_sphere_orthogonal_residual (x y : E) := x-B x y *: y.

(** Source for [carmo_sphere_orthogonal_residual_dot]: transverse
    components lie in the orthogonal hyperplane at y. This is the
    Euclidean decomposition underlying the great-circle formula. *)
Lemma carmo_sphere_orthogonal_residual_dot (x y : E) : Sph y ->
  B (carmo_sphere_orthogonal_residual x y) y = 0.
Proof.
move=> hy; change (N y= 1) in hy.
have hyy : B y y= 1 by rewrite -(inner_norm_sqr hP y) hy expr1n.
rewrite /carmo_sphere_orthogonal_residual (bilBl bil) (bilZl bil).
change (B x y-B x y*B y y= 0).
by rewrite hyy mulr1 subrr.
Qed.

(** Source for [carmo_sphere_orthogonal_residual_pair]: the inner
    product of the transverse components is the original inner
    product with the product of the axial components removed. *)
Lemma carmo_sphere_orthogonal_residual_pair (x y z : E) : Sph y ->
  B (carmo_sphere_orthogonal_residual x y) (carmo_sphere_orthogonal_residual z y) =
  B x z - B x y*B z y.
Proof.
move=> hy.
pose w := carmo_sphere_orthogonal_residual x y.
change (B w (z-B z y*:y)= B x z-B x y*B z y).
rewrite (bilBr bil) (bilZr bil).
change (B w z-B z y*B w y = B x z-B x y*B z y).
rewrite /w (carmo_sphere_orthogonal_residual_dot x hy) mulr0 subr0.
rewrite /carmo_sphere_orthogonal_residual (bilBl bil) (bilZl bil).
change (B x z-B x y*B y z = B x z-B x y*B z y).
by rewrite [B y z]euclidean_inner_symmetric.
Qed.

(** Source for [carmo_sphere_orthogonal_residual_norm]: the sine
    of the central angle gives the length of the transverse
    component for the shorter great-circle arc. *)
Lemma carmo_sphere_orthogonal_residual_norm (x y : E) : Sph x -> Sph y ->
  N (carmo_sphere_orthogonal_residual x y) = s (carmo_sphere_angle x y).
Proof.
move=> hx hy.
have [h0 [hp hVal]] := carmo_sphere_angle_cosine hx hy.
apply: inner_norm_value; first exact: circular_sine_nonnegative_semicircle h0 hp.
rewrite (carmo_sphere_orthogonal_residual_pair x x hy).
change (N x= 1) in hx.
rewrite -(inner_norm_sqr hP x) hx expr1n -hVal -expr2.
have hUnit := circular_trig_unit ht (carmo_sphere_angle x y).
by lra.
Qed.

(** Source for [carmo_sphere_angle_triangle]: compare two successive
    shorter arcs by resolving the endpoints along their common unit
    direction. Cauchy's inequality bounds the transverse pairing. *)
Theorem carmo_sphere_angle_triangle (x y z : E) : Sph x -> Sph y -> Sph z ->
  carmo_sphere_angle x z <= carmo_sphere_angle x y + carmo_sphere_angle y z.
Proof.
move=> hx hy hz.
have [hxy0 [hxyP hxy]] := carmo_sphere_angle_cosine hx hy.
have [hyz0 [hyzP hyz]] := carmo_sphere_angle_cosine hy hz.
have [_ [hxzP _]] := carmo_sphere_angle_cosine hx hz.
have hSym : carmo_sphere_angle z y=carmo_sphere_angle y z.
  by rewrite /carmo_sphere_angle euclidean_inner_symmetric.
case: (leP (carmo_sphere_angle x y+carmo_sphere_angle y z) pi)=> hp.
  apply (@carmo_sphere_angle_le x z (carmo_sphere_angle x y+carmo_sphere_angle y z)
    hx hz (addr_ge0 hxy0 hyz0) hp).
  have hCauchy := inner_cauchy hP (carmo_sphere_orthogonal_residual x y)
    (carmo_sphere_orthogonal_residual z y).
  rewrite (carmo_sphere_orthogonal_residual_norm hx hy)
    (carmo_sphere_orthogonal_residual_norm hz hy) hSym
    (carmo_sphere_orthogonal_residual_pair x z hy) [B z y]euclidean_inner_symmetric
    -hxy -hyz ler_norml in hCauchy.
  have /andP [hLower _] := hCauchy.
  rewrite (circular_trig_cosine_add ht).
  lra.
exact: le_trans hxzP (ltW hp).
Qed.

(** Source for [carmo_sphere_chord_length]: the chord between two
    unit points is twice the sine of half their great-circle angle. *)
Lemma carmo_sphere_chord_length (x y : E) : Sph x -> Sph y ->
  N (x-y)= 2*s (carmo_sphere_angle x y/2).
Proof.
move=> hx hy.
have [h0 [hP0 hVal]] := carmo_sphere_angle_cosine hx hy.
change (N x= 1) in hx; change (N y= 1) in hy.
pose t := carmo_sphere_angle x y/2.
have hp : 0 < pi := real_trigonometry_pi_positive (circular_trig_basic ht).
have ht0 : 0 <= t by rewrite /t; lra.
have htP : t <= pi by rewrite /t; lra.
have hs := @circular_sine_nonnegative_semicircle R t ht0 htP.
have hTwo : (0 <= 2 :> R) by lra.
apply: inner_norm_value; first exact: mulr_ge0 hTwo hs.
change ((2*s t)^+2 = B (x-y) (x-y)).
have hθ : t+t=carmo_sphere_angle x y by rewrite /t; lra.
have hXX : B x x= 1 by rewrite -(inner_norm_sqr hP x) hx expr1n.
have hYY : B y y= 1 by rewrite -(inner_norm_sqr hP y) hy expr1n.
rewrite (bilBl bil) !(bilBr bil) [B y x]euclidean_inner_symmetric hXX hYY -hVal -hθ.
rewrite (circular_trig_cosine_add ht).
have hUnit := circular_trig_unit ht t.
clear -hUnit; nra.
Qed.
End SphereAngles.
