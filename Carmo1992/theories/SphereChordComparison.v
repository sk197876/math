(** do Carmo, Chapter 3, 2.11 and Chapter 7, 2.8. The sharp local
    comparison of the central angle and the Euclidean chord
    gives the lower bound for shorter great-circle arcs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric UnitSphereSpace
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  CircularChordLengths CircularSineOrder CircularSmallSineSecant
  CurveVariationUP FineVariationPartitionUP.
From Carmo1992 Require Import SphereAngles.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereChordComparison.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation N := (inner_norm hP).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation ang := (@carmo_sphere_angle R n).

(** Source for [carmo_sphere_angle_diagonal]: a repeated endpoint
    contributes a zero arc angle in Chapter 3, 2.11. *)
Lemma carmo_sphere_angle_diagonal (x : EM) : Sph x -> ang x x = 0.
Proof.
move=> hx.
have [h0 _] := carmo_sphere_angle_cosine hx hx.
have hp := real_trigonometry_pi_positive (circular_trig_basic ht).
have hEq : @euclidean_inner_product R n x x= 1.
  change (N x= 1) in hx.
  by rewrite -(inner_norm_sqr hP x) hx expr1n.
apply/eqP; rewrite eq_le h0 andbT.
apply (@carmo_sphere_angle_le R n x x 0 hx hx (lexx 0) (ltW hp)).
by rewrite hEq (real_cosine_zero (circular_trig_basic ht)).
Qed.

(** Source for [carmo_spherical_angle_short_chord]: the local
    length comparison for shorter arcs of Chapter 3, 2.11.
    The exact chord formula and the proved unit slope of sine
    at zero allow any comparison constant below one. *)
Lemma carmo_spherical_angle_short_chord (k : R) : 0 < k -> k < 1 ->
  exists d : R, 0 < d /\ forall x y : EM, Sph x -> Sph y -> mdist x y < d ->
    k*ang x y <= mdist x y.
Proof.
move=> hk hk1.
have [e [he hNear]] := @circular_small_sine_secant R k hk hk1.
have hp : 0 < pi := real_trigonometry_pi_positive (circular_trig_basic ht).
pose r := Num.min e (pi/2).
have hR0 : 0 < r by rewrite /r lt_min he divr_gt0 // ltr0n.
have hRP : r <= pi/2 by rewrite /r ge_min lexx orbT.
have hRe : r <= e by rewrite /r ge_min lexx.
have hRpi : r < pi by apply: le_lt_trans hRP _; lra.
pose d := 2*s r.
have hSineR := @circular_trig_sine_positive R s c (@CircularTrigonometry.arcsine R)
  (@CircularTrigonometry.arccosine R) pi ht r hR0 hRpi.
have hTwo : (0 < 2 :> R) by lra.
exists d; split; first exact (mulr_gt0 hTwo hSineR).
move=> x y hx hy hSmall.
have [h0 [hPi _]] := carmo_sphere_angle_cosine hx hy.
pose q := ang x y/2.
have hQ0 : 0 <= q by rewrite /q; lra.
have hQP : q <= pi/2 by rewrite /q; lra.
have hChord : mdist x y= 2*s q := carmo_sphere_chord_length hx hy.
have hQr : q <= r.
  case: (leP q r)=> // hRq.
  have hSin := @circular_sine_weak_increase R r q (ltW hR0) (ltW hRq) hQP.
  rewrite hChord /d in hSmall.
  clear -hSmall hSin; lra.
have hSec := hNear 0 q (ltac:(by rewrite normr0 (ltW he)))
  (ltac:(by rewrite ger0_norm //; exact: le_trans hQr hRe)) hQ0.
rewrite (real_sine_zero (circular_trig_basic ht)) !subr0 in hSec.
rewrite hChord; have hAngle : ang x y = 2*q by rewrite /q; lra.
rewrite hAngle; clear -hSec; nra.
Qed.

(** Source for [carmo_spherical_chain_bound]: summing the local
    shorter-arc comparison gives a bound for the angle between
    the two ends of a finite chain along the sphere. *)
Lemma carmo_spherical_chain_bound (C : R -> EM) k d :
  0 <= k -> (forall t, Sph (C t)) ->
  (forall t u, t <= u -> u-t < d -> k*ang (C t) (C u) <= mdist (C t) (C u)) ->
  forall l : seq R, l <> [::] -> sorted <=%O l -> variation_partition_mesh_lt d l ->
  forall z, k*ang (C (head z l)) (C (last z l)) <= chain_sum C l.
Proof.
move=> hk hSphere hEdge.
elim=> [|t [|u rest] ih]; first by move=> h; exfalso; exact: h erefl.
- by move=> _ _ _ z; rewrite /= (carmo_sphere_angle_diagonal (hSphere t)) mulr0.
- move=> _ /andP [htu hSorted] /andP [hd hMesh] z.
  have hRest := ih (ltac:(by [])) hSorted hMesh z.
  have hTri := carmo_sphere_angle_triangle (hSphere t) (hSphere u) (hSphere (last u rest)).
  change (k*ang (C t) (C (last u rest)) <= chain_sum C (t::u::rest)).
  rewrite chain_sum_cons.
  have hProduct := ler_wpM2l hk hTri.
  rewrite mulrDr in hProduct.
  exact (le_trans hProduct (lerD (hEdge t u htu hd) hRest)).
Qed.
End SphereChordComparison.
