(** Federer (1969), 5.2.2, p. 533. Identify the limiting
    derivative on small convex neighbourhoods in the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom RealNormUP InnerConvex
  NormDifferentialUP NormDifferentialLocal NormUniformDifferentialLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_differential_extend_neighbourhood]: Federer
    5.2.2, p. 533 after the segment identity. An interior neighbourhood
    determines the differential on the original domain. *)
Lemma elliptic_differential_extend_neighbourhood (R : realType)
    (X Y : lmodType R) (NX : X -> R) (NY : Y -> R)
    (U V : set X) (f : X -> Y) (a : X) (L : Hom X Y) :
  V `<=` U -> has_norm_differential NX NY V f a L ->
  has_norm_differential NX NY U f a L.
Proof.
move=> hVU hD.
have [r [hr hV]] := norm_differential_interior hD.
constructor.
- exists r; split=> // h hh; exact: hVU _ (hV h hh).
- exact: norm_differential_bounded hD.
- move=> e he.
  have [s [hs hS]] := norm_differential_remainder hD he.
  exists (Num.min r s); split; first by rewrite lt_min hr hs.
  move=> h _; rewrite lt_min=> /andP [hhr hhs].
  exact: hS h (hV h hhr) hhs.
Qed.

(** Source for [elliptic_locally_uniform_differential_limit]: Federer
    5.2.2, p. 533. The derivative is the limit on every compact
    neighbourhood because it determines increments along each segment
    in that neighbourhood. The supporting estimate is the
    differential-limit argument of 3.1.24, pp. 238–239. *)
Theorem elliptic_locally_uniform_differential_limit (R : realType)
    (X Y : lmodType R) (NX : X -> R) (NY : Y -> R)
    (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    (U : set X) (F : nat -> X -> Y) (D : nat -> X -> Hom X Y)
    (f : X -> Y) (L : X -> Hom X Y) :
  (forall i x, U x -> has_norm_differential NX NY U (F i) x (D i x)) ->
  (forall x, U x -> norm_bounded_linear NX NY (L x)) ->
  (forall x, U x -> forall e : R, 0 < e -> exists k : nat,
    forall i, (k<=i)%N -> NY (F i x-f x)<e) ->
  (forall a, U a -> exists V : set X, V a /\ V `<=` U /\ is_inner_convex V /\
    (forall x, V x -> norm_domain_interior NX V x) /\
    forall e : R, 0 < e -> exists k : nat, forall i, (k<=i)%N ->
      forall x, V x -> forall v, NY ((D i x-L x) v)<=e*NX v) ->
  forall a, U a -> has_norm_differential NX NY U f a (L a).
Proof.
move=> hD hL hF hcover a ha.
have [V [hVa [hVU [hConvex [hV hUniform]]]]] := hcover a ha.
apply: (@elliptic_differential_extend_neighbourhood R X Y NX NY U V f a (L a) hVU).
apply: (@norm_uniform_differential_limit R X Y NX NY hNX hNY
  V F D f L hConvex _ _ _ hUniform a hVa).
- move=> i x hx.
  exact: (norm_differential_restrict hVU (hV x hx) (hD i x (hVU x hx))).
- by move=> x hx; apply: hL; apply: hVU.
- by move=> x hx; apply: hF; apply: hVU.
Qed.
