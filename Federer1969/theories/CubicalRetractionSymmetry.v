(** Federer (1969), 4.2.6, p. 403: the sets
      B = R^n /\ {x : 0 <= x_1 <= x_2 <= ... <= x_n <= 1},
      A = R^n /\ {x : |x_i| <= 1 for i = 1, ..., n},
    and the group Xi of all isometries xi of R^n such that
      u_m o xi = u_m  and  sigma_m o xi = xi o sigma_m  for m = 0, ..., n.
    Representation: sigma_m is total with a junk value on W''_(n-m-1)
    = {u_m = 0}; the commutation is required on the domain {u_m > 0},
    which xi preserves.  An isometry of R^n is a bijection preserving
    the euclidean distance; such maps are affine by the isometric
    injection theorem behind Federer 3.2.36, p. 273.
    The group laws of Xi are proved here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric MetricIsometricInjectionAffine
  AffineMaps
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSymmetry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y : X) (m : nat) (xi eta : X -> X).

(** Source for [cubical_chamber]: the set B of Federer 4.2.6, p. 403,
    B = {x : 0 <= x_1 <= ... <= x_n <= 1}, written with the bounds
    0 <= x_i <= 1 for every i and the monotonicity of the coordinates. *)
Definition cubical_chamber : set X :=
  [set x | (forall i, 0 <= x i <= 1) /\
    forall i j : 'I_n, (i <= j)%N -> x i <= x j].

(** Source for [cubical_unit_cube]: the set A of Federer 4.2.6,
    p. 403. *)
Definition cubical_unit_cube : set X := [set x | forall i, `|x i| <= 1].

(** Source for [cubical_symmetry]: membership in the group Xi of Federer
    4.2.6, p. 403: an isometry xi of R^n (a distance preserving
    bijection) with u_m o xi = u_m and sigma_m o xi = xi o sigma_m for
    m = 0, ..., n; the second identity is required on the domain
    R^n ~ W''_(n-m-1) = {u_m > 0} of sigma_m. *)
Definition cubical_symmetry xi : Prop :=
  [/\ bijective xi, forall x y, NX (xi x - xi y) = NX (x - y),
    forall m x, (m <= n)%N -> u m (xi x) = u m x &
    forall m x, (m <= n)%N -> 0 < u m x -> sigma m (xi x) = xi (sigma m x)].

(** Source for [cubical_symmetry_group]: the group Xi, Federer 4.2.6,
    p. 403. *)
Definition cubical_symmetry_group : set (X -> X) :=
  [set xi | cubical_symmetry xi].

Local Notation Xi := cubical_symmetry_group.

(** Source for [federer_4_2_6_symmetry_id]: the identity belongs to Xi,
    Federer 4.2.6, p. 403 ("the group Xi"). *)
Theorem federer_4_2_6_symmetry_id : Xi id.
Proof. by split=> //; exists id. Qed.

(** Source for [federer_4_2_6_symmetry_comp]: Xi is closed under
    composition, Federer 4.2.6, p. 403 ("the group Xi"). *)
Theorem federer_4_2_6_symmetry_comp xi eta :
  Xi xi -> Xi eta -> Xi (xi \o eta).
Proof.
move=> [bx dx ux sx] [be de ue se]; split.
- exact: bij_comp.
- by move=> x y /=; rewrite dx de.
- by move=> m x hm /=; rewrite ux // ue.
- move=> m x hm hu /=; rewrite sx ?se //.
  by rewrite ue.
Qed.

(** Source for [federer_4_2_6_symmetry_inverse]: Xi is closed under
    inversion, Federer 4.2.6, p. 403 ("the group Xi"). *)
Theorem federer_4_2_6_symmetry_inverse xi eta :
  Xi xi -> cancel xi eta -> cancel eta xi -> Xi eta.
Proof.
move=> [bx dx ux sx] hxe hex; split.
- by exists xi.
- by move=> x y; rewrite -dx !hex.
- by move=> m x hm; rewrite -[in RHS](hex x) ux.
- move=> m x hm hu.
  have hu' : 0 < u m (eta x) by rewrite -(ux _ _ hm) hex.
  by apply: (can_inj hxe); rewrite -(sx _ _ hm hu') !hex.
Qed.

(** Source for [federer_4_2_6_symmetry_affine]: every xi in Xi is an
    affine map; supporting the projectivity of sigma_m on xi(B ~ W''),
    Federer 4.2.6, p. 404 (an isometry of R^n is affine). *)
Theorem federer_4_2_6_symmetry_affine xi : Xi xi -> is_affine_map xi.
Proof.
move=> [_ dx _ _].
have hd : forall x y,
    @mdist R (inner_metric_space (@euclidean_inner_productP R n))
      (xi x) (xi y) =
    @mdist R (inner_metric_space (@euclidean_inner_productP R n)) x y.
  by move=> x y; rewrite !inner_metric_distanceE dx.
have [hl _] := metric_isometric_injection_linear_part hd.
pose g x := xi x - xi 0.
have hg0 : g 0 = 0 by rewrite /g subrr.
have hadd x y : g (x + y) = g x + g y.
  by have := hl 1 x y; rewrite !scale1r.
have hscl c x : g (c *: x) = c *: g x.
  by have := hl c x 0; rewrite !addr0 subrr addr0.
move=> v w a b hab.
have e x : xi x = g x + xi 0 by rewrite /g subrK.
rewrite (e (a *: v + b *: w)) hadd !hscl /g.
by rewrite !scalerBr addrACA -opprD -scalerDl hab scale1r subrK.
Qed.

End CubicalSymmetry.
