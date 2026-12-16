(** do Carmo, Riemannian Geometry (1992), Chapter 3, 2.11.
    A shorter great-circle arc is the planar unit circle
    parametrised in an orthonormal two-plane. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals topology.
From Federer Require Import TensorUP Bilinear Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities InnerMetric
  HilbertFormCompactness RealMetricBackground NormDifferentialUP
  OrthonormalFamilies InnerNormalization SphericalBasePointBasis UnitSphereSpace
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  CircularUnitVectors CircularUnitCurve CircularChordLengths CircularSineOrder PlanarCircleCapCoordinates
  NormedCurveDerivativeUP NormedCurveLinearMap NormedCurveParameterTranslation.
From Carmo1992 Require Import SphereAngles.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [carmo_unit_perpendicular]: when the endpoints are
    antipodal, a two-plane for a great circle in Chapter 3, 2.11
    is obtained by completing either unit endpoint to a basis. *)
Lemma carmo_unit_perpendicular (R : realType) n (x : R_n R n) :
  (2 <= n)%N -> @euclidean_unit_sphere_set R n x ->
  exists e : R_n R n, @euclidean_unit_sphere_set R n e /\ euclidean_inner_product x e = 0.
Proof.
case: n x=> [|[|k]] x // _ hx.
have [f [_ [hF hFirst]]] := @spherical_base_point_basis_exists R k.+1 x hx.
pose i : 'I_k.+2 := lift ord0 (ord0 : 'I_k.+1).
have hi : ord0 != i by [].
exists (f i); split.
- change (inner_norm (@euclidean_inner_productP R k.+2) (f i)= 1).
  apply: inner_norm_value; first exact: ler01.
  by rewrite expr1n hF eqxx.
- by rewrite -hFirst hF (negbTE hi).
Qed.

Section GreatCircleArcs.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation U := (R_n R 2).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bil := (inner_bilinear hP).
Local Notation N := (inner_norm hP).
Local Notation N2 := (inner_norm (@euclidean_inner_productP R 2)).
Local Notation hN2 := (inner_norm_real_norm (@euclidean_inner_productP R 2)).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation i1 := (@Ordinal 2 1 (erefl true)).

(** Source for [carmo_sphere_arc_frame]: the shorter arc lies in
    a plane whose first axis is the initial unit point, as in
    Chapter 3, 2.11. Its terminal point is expressed at its
    central angle. Coincident and antipodal endpoints are included. *)
Lemma carmo_sphere_arc_frame (x y : E) :
  (2 <= n)%N -> Sph x -> Sph y -> exists e : E, Sph e /\ B x e = 0 /\
    y = c (carmo_sphere_angle x y)*:x+s (carmo_sphere_angle x y)*:e.
Proof.
move=> hn hx hy.
pose theta := carmo_sphere_angle x y.
have [h0 [hPi hCos]] := carmo_sphere_angle_cosine hx hy.
have hPos := circular_sine_nonnegative_semicircle h0 hPi.
have hEqAng : carmo_sphere_angle y x = theta.
  by rewrite /theta /carmo_sphere_angle euclidean_inner_symmetric.
pose w := carmo_sphere_orthogonal_residual y x.
have hW : N w = s theta by rewrite /w carmo_sphere_orthogonal_residual_norm // hEqAng.
have hWOr : B x w= 0.
  rewrite euclidean_inner_symmetric.
  exact (@carmo_sphere_orthogonal_residual_dot R n y x hx).
have hExpand : y=c theta *: x+w.
  by rewrite /theta hCos [B x y]euclidean_inner_symmetric /w addrC subrK.
case: (eqVneq (s theta) 0)=> hZero.
- have [e [he hOr]] := @carmo_unit_perpendicular R n x hn hx.
  exists e; split=> //; split=> //.
  have hw0 : w = 0.
    apply/eqP; by rewrite -(inner_norm_eq0 hP) hW hZero.
  by rewrite -/theta hZero scale0r hExpand hw0.
- pose e := (s theta)^-1 *: w.
  exists e; split.
  + change (N e= 1).
    by rewrite /e inner_normZ ger0_norm ?invr_ge0 // hW mulVf.
  + split.
    * rewrite /e (bilZr bil).
      change ((s theta)^-1 * B x w=0).
      by rewrite hWOr mulr0.
    * by rewrite -/theta /e scalerA mulfV // scale1r -hExpand.
Qed.

(** Source for [carmo_great_circle_plane]: the parameter plane
    of Chapter 3, 2.11 uses the two given orthonormal axes. *)
Definition carmo_great_circle_plane (x e : E) : Hom U E.
Proof.
apply: (@HomMap R U E (fun z => z ord0*:x+z i1*:e)).
apply/asboolP=> k a b.
by rewrite !ffunE !scalerDl !scalerDr !scalerA addrACA.
Defined.

(** Source for [carmo_great_circle_planeE]: coordinate evaluation
    of the two-plane in Chapter 3, 2.11. *)
Lemma carmo_great_circle_planeE (x e : E) (u : U) :
  carmo_great_circle_plane x e u = u ord0*:x+u i1*:e.
Proof. by []. Qed.

(** Source for [carmo_great_circle_plane_norm]: the orthonormal
    parametrisation in Chapter 3, 2.11 preserves the length of
    every vector in its parameter plane. *)
Lemma carmo_great_circle_plane_norm (x e : E) (u : U) : Sph x -> Sph e -> B x e= 0 ->
  N (carmo_great_circle_plane x e u)=N2 u.
Proof.
move=> hx he hOr.
change (N x= 1) in hx; change (N e= 1) in he.
have hx' : B x x= 1 by rewrite -(inner_norm_sqr hP x) hx expr1n.
have he' : B e e= 1 by rewrite -(inner_norm_sqr hP e) he expr1n.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite inner_norm_sqr planar_euclidean_inner_coordinates carmo_great_circle_planeE.
rewrite (inner_sum_square hP) (inner_scale_square hP (u ord0) x)
  (inner_scale_square hP (u i1) e) !(bilZl bil) !(bilZr bil).
change (u ord0*u ord0+u i1*u i1 = u ord0^+2*B x x+
  (u ord0*(u i1*B x e)+u ord0*(u i1*B x e))+u i1^+2*B e e).
by rewrite hx' he' hOr; ring.
Qed.

(** Source for [carmo_great_circle_curve]: the great-circle
    parametrisation by cosine and sine in Chapter 3, 2.11. *)
Definition carmo_great_circle_curve (x e : E) (t : R) :=
  carmo_great_circle_plane x e (circular_unit_vector t).

(** Source for [carmo_great_circle_curveE]: the printed original
    planar circle expression in the ambient two-plane. *)
Lemma carmo_great_circle_curveE (x e : E) t :
  carmo_great_circle_curve x e t = c t*:x+s t*:e.
Proof.
by rewrite /carmo_great_circle_curve carmo_great_circle_planeE
  circular_unit_vector_first circular_unit_vector_second.
Qed.

(** Source for [carmo_great_circle_velocity]: the actual velocity
    is the planar circular velocity transported by the isometry.
    Its length is one, as in Chapter 3, 2.11. *)
Lemma carmo_great_circle_velocity (x e : E) t : Sph x -> Sph e -> B x e= 0 ->
  exists v : E, N v= 1 /\ has_normed_curve_derivative N (carmo_great_circle_curve x e) t v.
Proof.
move=> hx he hOr.
pose L := carmo_great_circle_plane x e.
pose v := L (@circular_unit_vector_velocity R t).
have hL : norm_bounded_linear N2 N L.
  exists 1; split; first exact: ler01.
  by move=> u; rewrite /L (carmo_great_circle_plane_norm u hx he hOr) mul1r.
exists v; split.
- by rewrite /v /L (carmo_great_circle_plane_norm _ hx he hOr) circular_unit_vector_velocity_norm.
- exact (@normed_curve_derivative_linear_image R U E N2 N hN2 L
    (@circular_unit_vector R) t (@circular_unit_vector_velocity R t) hL
    (@circular_unit_vector_derivative R t)).
Qed.
(** Source for [carmo_great_circle_radial_acceleration]: the
    acceleration of an arclength great circle is the negative of
    its position. This is the normal acceleration computation for
    geodesics on the sphere in Chapter 3, 2.11. *)
Lemma carmo_great_circle_radial_acceleration (x e : E) t :
  Sph x -> Sph e -> B x e=0 ->
  has_normed_curve_derivative N
    (fun u => carmo_great_circle_plane x e (circular_unit_vector_velocity u))
    t (-carmo_great_circle_curve x e t).
Proof.
move=> hx he hOr.
pose L := carmo_great_circle_plane x e.
pose q := pi/2.
have hShift u : @circular_unit_vector_velocity R u = circular_unit_vector (u+q).
  apply/ffunP=> i; rewrite /circular_unit_vector_velocity /circular_unit_vector !ffunE.
  rewrite (circular_trig_sine_add ht) (circular_trig_cosine_add ht).
  rewrite /q circular_cosine_quarter_turn (real_sine_peak (circular_trig_basic ht)).
  by rewrite !mulr1 !mulr0 !add0r.
have hHalf u : @circular_unit_vector R (u+pi) = -circular_unit_vector u.
  apply/ffunP=> i; rewrite /circular_unit_vector !ffunE.
  rewrite (real_cosine_half_period (circular_trig_basic ht))
    (real_sine_half_period (circular_trig_basic ht)).
  by case: (i == ord0).
have hShiftD : (fun u => @circular_unit_vector R (u+q)) = @circular_unit_vector_velocity R.
  apply: funext=> u; exact: esym (hShift u).
have hAcc : circular_unit_vector_velocity (t+q) = -circular_unit_vector t.
  rewrite hShift -addrA (_ : q+q=pi); last by rewrite /q; lra.
  exact: hHalf.
have hD := (@normed_curve_parameter_translation_iff R U N2 (@circular_unit_vector R) q t _).2
  (@circular_unit_vector_derivative R (t+q)).
rewrite hShiftD hAcc in hD.
have hL : norm_bounded_linear N2 N L.
  exists 1; split; first exact: ler01.
  by move=> u; rewrite /L (carmo_great_circle_plane_norm u hx he hOr) mul1r.
have hImage := @normed_curve_derivative_linear_image R U E N2 N hN2 L
  (@circular_unit_vector_velocity R) t _ hL hD.
have hNeg (z : U) : L (-z) = -L z.
  rewrite -[(-z)]sub0r (linB (hom_linear L)).
  by rewrite (lin0 (hom_linear L)) sub0r.
rewrite hNeg in hImage.
exact hImage.
Qed.
End GreatCircleArcs.
