(** Hytönen–Kairema (2012), p. 2, the Euclidean adjacent grids.
    The covering is at a prescribed side length. The two parities of
    the generation give the two signs of the shift. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals intdiv topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanCoordinateMetric RealMetricBackground
  DyadicScaleBounds GeometricPowerBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjacentGridCover.
Variable R : realType.

(** Source for [hk_interval_with_margin]: the existence of an interval
    with the margin in blueprint lem:onedim. Select the interval whose
    middle third contains the centre and divide its integer endpoint
    index by three to identify the shift and translation. *)
Lemma hk_interval_with_margin (s r y : R) (positive_shift : bool) :
  0 < s -> 60 * r < 7 * s ->
  exists j t : int,
    let e : R := if positive_shift then 1 else -1 in
    let a := s * (j%:~R + e * t%:~R / 3) in
    (0 <= t < 3)%Z /\ a + s / 20 < y - r /\ y + r < a + s - s / 20.
Proof.
move=> s0 bound.
pose e : int := if positive_shift then 1 else -1.
have e2 : (e * e = 1)%Z by destruct positive_shift.
pose z := (Num.floor (3 * (y / s)) - 1)%Z.
pose j := (e * divz (e * z) 3)%Z.
pose t := modz (e * z)%Z 3.
have three_neq : (3 : int) != 0 by [].
have t0 : (0 <= t)%Z := modz_ge0 _ three_neq.
have t3 : (t < 3)%Z := ltz_mod _ three_neq.
have divide : (z = j * 3 + e * t)%Z.
  have := congr1 (fun k : int => (e * k)%Z) (divz_eq (e * z) 3).
  by rewrite mulrA e2 mul1r mulrDr mulrA.
have eR : (e%:~R : R) = if positive_shift then 1 else -1.
  by destruct positive_shift.
have cast_divide : (z%:~R : R) = j%:~R * 3 + e%:~R * t%:~R.
  by rewrite {1}divide intrD !intrM.
have floor_lower : (z%:~R : R) + 1 <= 3 * (y / s).
  rewrite /z intrB /= subrK -RfloorE.
  exact: Rfloor_le.
have floor_upper : 3 * (y / s) < (z%:~R : R) + 2.
  have := lt_succ_Rfloor (3 * (y / s)).
  rewrite RfloorE /z intrB /=.
  lra.
pose a := s * (z%:~R / 3).
have scale_y : 3 * (y / s) * s = 3 * y.
  by rewrite -mulrA divfK ?gt_eqF.
have lo : a + s / 3 <= y.
  have := ler_wpM2r (ltW s0) floor_lower.
  rewrite scale_y mulrDl mul1r /a.
  lra.
have hi : y < a + 2 * (s / 3).
  have scaled : 3 * (y / s) * s < ((z%:~R : R) + 2) * s by rewrite (ltr_pM2r s0).
  move: scaled.
  rewrite scale_y mulrDl /a.
  lra.
have a_shift : a = s * (j%:~R + e%:~R * t%:~R / 3).
  by rewrite /a cast_divide mulrDl mulfK ?pnatr_eq0.
exists j, t; cbn beta iota zeta; rewrite -eR -a_shift; split; first by rewrite t0 t3.
split; lra.
Qed.

(** Source for [hk_ball_in_shifted_cube]: the containment at the chosen
    scale in blueprint thm:cover, before the choice of the side length.
    The closed ball lies in the interior of the concentric cube of side
    nine tenths of the chosen side. *)
Theorem hk_ball_in_shifted_cube (n : nat)
    (x : inner_metric_space (@euclidean_inner_productP R n))
    (s r : R) (positive_shift : bool) :
  0 < s -> 60 * r < 7 * s ->
  exists j t : 'I_n -> int,
    (forall i, (0 <= t i < 3)%Z) /\
    forall y, metric_closed_ball x r y ->
      forall i : 'I_n,
        let e : R := if positive_shift then 1 else -1 in
        let a := s * ((j i)%:~R + e * (t i)%:~R / 3) in
        a + s / 20 < y i < a + s - s / 20.
Proof.
move=> s0 bound.
have /choice [j shift] i : exists (ji : int),
    exists (ti : int),
      let e : R := if positive_shift then 1 else -1 in
      let a := s * (ji%:~R + e * ti%:~R / 3) in
      (0 <= ti < 3)%Z /\ a + s / 20 < x i - r /\ x i + r < a + s - s / 20.
  exact: hk_interval_with_margin (x i) positive_shift s0 bound.
have /choice [t ht] := shift.
exists j, t; split; first by move=> i; exact: (ht i).1.
move=> y in_ball i /=.
have coordinate_bound := @euclidean_coordinate_nonexpanding R n i x y.
rewrite real_line_metric_distanceE in coordinate_bound.
have dist_xy : `|x i - y i| <= r := le_trans coordinate_bound in_ball.
have lower : x i - r <= y i.
  have := ler_norm (x i - y i).
  lra.
have upper : y i <= x i + r.
  have := ler_norm (y i - x i).
  rewrite -normrN opprB in dist_xy.
  lra.
have [_ [left_margin right_margin]] := ht i.
apply/andP; split.
- exact: lt_le_trans left_margin lower.
- exact: le_lt_trans upper right_margin.
Qed.

(** Source for [hk_dyadic_side_bracket]: blueprint thm:cover,
    the choice of a generation with d < 2^(-k) <= 2d. *)
Lemma hk_dyadic_side_bracket (d : R) :
  0 < d -> exists k : int, d < 2 ^ (-k) <= 2 * d.
Proof.
move=> d0.
case: (ltP d 1)=> d1.
- have [i hi] := dyadic_sides_arbitrarily_small d0.
  have [j below minimal] :=
    ex_minnP (ex_intro (fun j => (((2^j)%N)%:R^-1 : R) <= d) i (ltW hi)).
  have j0 : (0 < j)%N.
    rewrite lt0n; apply/eqP=> jz.
    by move: below; rewrite jz expn0 invr1 leNgt d1.
  have last : (j.-1 < j)%N by rewrite -{2}(prednK j0) ltnSn.
  have above : d < (((2^j.-1)%N)%:R^-1 : R).
    rewrite ltNge; apply/negP=> before.
    by move: (leq_ltn_trans (minimal j.-1 before) last); rewrite ltnn.
  have half := @dyadic_side_successor R j.-1.
  rewrite (prednK j0) in half.
  rewrite half in below.
  exists j.-1%:Z; rewrite -exprnN -natrX above /=.
  by move: below; rewrite ler_pdivrMr ?ltr0n // mulrC.
- have two1 : (1 : R) < 2 by rewrite ltr1n.
  have [j above minimal] :=
    ex_minnP (@geometric_powers_unbounded R 2 d two1).
  have j0 : (0 < j)%N.
    rewrite lt0n; apply/eqP=> jz.
    by move: above; rewrite jz expr0 ltNge d1.
  have last : (j.-1 < j)%N by rewrite -{2}(prednK j0) ltnSn.
  have below : (2 : R)^+j.-1 <= d.
    rewrite leNgt; apply/negP=> before.
    by move: (leq_ltn_trans (minimal j.-1 before) last); rewrite ltnn.
  exists (-j%:Z)%Z; rewrite opprK -exprnP above /=.
  rewrite -{1}(prednK j0) exprS.
  lra.
Qed.

(** Source for [hk_adjacent_grids_cover]: Hytönen–Kairema (2012), p. 2,
    the Euclidean covering with the margin and side bounds of blueprint
    thm:cover. In coordinate i the shift is t(i)/3. *)
Theorem hk_adjacent_grids_cover (n : nat)
    (x : inner_metric_space (@euclidean_inner_productP R n)) (r : R) :
  0 < r ->
  exists (k : int) (j t : 'I_n -> int),
    let s : R := 2 ^ (-k) in
    let e : R := if odd `|k|%N then -1 else 1 in
    [ /\ (60 / 7) * r < s <= (120 / 7) * r,
      (forall i, (0 <= t i < 3)%Z) &
      forall y, metric_closed_ball x r y ->
        forall i : 'I_n,
          let a := s * ((j i)%:~R + e * (t i)%:~R / 3) in
          a + s / 20 < y i < a + s - s / 20 ].
Proof.
move=> r0.
have d0 : 0 < (60 / 7) * r by rewrite mulr_gt0 // divr_gt0 ?ltr0n.
have [k /andP [small large]] := hk_dyadic_side_bracket d0.
have s0 := lt_trans d0 small.
have size : 60 * r < 7 * (2 ^ (-k)).
  move: small; lra.
have [j [t [range_t cover]]] :=
  hk_ball_in_shifted_cube x (~~ odd `|k|%N) s0 size.
exists k, j, t; split=> //.
- apply/andP; split=> //; lra.
by move=> y hy i; have := cover y hy i; case: odd.
Qed.
(** Source for [hk_grid_cube]: Hytönen–Kairema (2012), p. 2,
    the half-open Euclidean cube of side s, with shift of sign
    determined by the generation. *)
Definition hk_grid_cube (n : nat) (s : R) (positive_shift : bool)
    (j t : 'I_n -> int) : set (R_n R n) :=
  [set x | forall i : 'I_n,
    let e : R := if positive_shift then 1 else -1 in
    let a := s * ((j i)%:~R + e * (t i)%:~R / 3) in
    a <= x i < a + s].

(** Source for [hk_grid_split]: Hytönen–Kairema (2012), p. 2.
    The subdivision of a shifted cube at the next generation,
    blueprint thm:nested with one generation of subdivision.
    The signed shift changes sign as the side is halved. *)
Lemma hk_grid_split (n : nat) (s : R) (positive_shift : bool)
    (j t : 'I_n -> int) :
  0 < s ->
  let e : int := if positive_shift then 1 else -1 in
  let child (b : 'I_n -> bool) i := (2 * j i + e * t i + (b i)%:Z)%Z in
  forall x, hk_grid_cube s positive_shift j t x <->
    exists b, hk_grid_cube (s / 2) (~~ positive_shift) (child b) t x.
Proof.
move=> s0 e child x.
pose er : R := e%:~R.
pose a i := s * ((j i)%:~R + er * (t i)%:~R / 3).
have parentE : hk_grid_cube s positive_shift j t x =
    (forall i, a i <= x i < a i + s).
  by destruct positive_shift.
have shiftE :
    (if ~~ positive_shift then (1 : R) else -1) = -er.
  by destruct positive_shift; rewrite /er /e /= ?opprK.
have child_corner b i :
    (s / 2) * ((child b i)%:~R + (if ~~ positive_shift then 1 else -1) * (t i)%:~R / 3)
    = a i + (s / 2) * (b i)%:R.
  rewrite shiftE /child /a !intrD !intrM.
  field; by rewrite ?pnatr_eq0.
have childE b :
    hk_grid_cube (s / 2) (~~ positive_shift) (child b) t x =
    (forall i, let c := a i + (s / 2) * (b i)%:R in c <= x i < c + s / 2).
  apply: boolp.propositional_extensionality; split=> h i.
  - by have := h i; cbn beta zeta; rewrite child_corner.
  by cbn beta zeta; rewrite child_corner; exact: h.
rewrite parentE; split.
- move=> h; pose b i := a i + s / 2 <= x i.
  exists b; rewrite childE=> i /=.
  have /andP [left right] := h i.
  case: (boolP (a i + s / 2 <= x i))=> middle.
  - rewrite /b middle mulr1; apply/andP; split=> //; lra.
  rewrite /b (negbTE middle) mulr0 addr0; apply/andP; split=> //.
  by rewrite ltNge (negbTE middle).
move=> [b hb]; move: hb; rewrite childE=> hb i.
have := hb i; case: (b i)=> /=.
- rewrite ?mulr1=> /andP [lo hi]; apply/andP; split; lra.
rewrite ?mulr0 ?addr0=> /andP [lo hi]; apply/andP; split; lra.
Qed.
End AdjacentGridCover.
