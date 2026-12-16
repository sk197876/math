(** Menne (2010), proof of Lemma 3.12(1), p. 388. The volume
    of the parallel disk in the shifted ball, less the volume
    of the cone hole, bounds the volume available to an
    additional affine layer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal
  topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MeasureUP MeasureBasic MeasureSplit EuclideanBallVolume HausdorffMeasure HausdorffCountableNull
  RealPower RealPowerContinuity RealPowerNaturalHausdorff MetricClosedBalls MetricDensities CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement.
From Menne2010 Require Import MultilayerStatements MultilayerParallelDisks MultilayerConeHoles
  MultilayerConeRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerAdditionalDisk.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation L y := [set z : X | P (z-y) = z-y].
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).
Local Notation C s x z t := (@menne_cone_part R k l T s x z t).
Local Notation p := (k%:R/2).

Lemma menne_3_12_parallel_disk_at_centre (y c : X) (r : R) :
  (0 < k)%N -> L y c -> 0 <= r -> H (L y `&` K c r) = (omega*r^+k)%:E.
Proof.
move=> k0 in_plane r0.
have measure_H := @hausdorff_measure_is_measure R X k.
case: (eqVneq r 0)=> [->|r_nonzero].
- have inside : (L y `&` K c 0) `<=` [set c].
    move=> z [_ near]; change (is_true (mdist c z <= 0)) in near.
    have same : mdist c z = 0 by apply/eqP; rewrite eq_le near (mdist_ge0 c z).
    by apply/eqP; move: same; rewrite inner_metric_distanceE=> /eqP; rewrite inner_norm_eq0 subr_eq0 eq_sym.
  have zero := @hausdorff_positive_degree_singleton_zero R X k c k0.
  have zero_power : (0:R)^+k = 0 by case: k k0=> [//|j _]; rewrite exprS mul0r.
  rewrite zero_power mulr0; apply/eqP; rewrite eq_le; apply/andP; split.
  + by move: (measure_mono measure_H inside); rewrite zero.
  + exact: (measure_nonnegative measure_H _).
- have positive : 0 < r by rewrite lt_neqAle eq_sym r_nonzero.
  have on_plane := (@menne_3_12_parallel_plane_normal_coordinate R n k T y c).1 in_plane.
  have height : Q (y-c) = 0 by rewrite -(hom_as_linearE Q) linearB !hom_as_linearE on_plane subrr.
  have volume := (@menne_3_12_parallel_disk_volume R n k T c y r k0 positive).1.
  have kR0 : 0 < (k%:R : R) by rewrite ltr0n.
  by move: volume; rewrite height inner_norm0 r0 expr0n subr0
    (@real_power_square_half R r k%:R r0 kR0) (@real_power_natural_exponent R r k r0).
Qed.

Theorem menne_3_12_additional_disk_height (x z y : X) (s delta lambda t : R) :
  (0 < k)%N -> 0 <= s < 1 -> @menne_3_12_lambda R k delta s lambda -> P (z-x) = z-x ->
  let h := N (Q (y-x)) in
  0 < h < t -> (H (L y `&` C s x z t) <= ((1-delta)*omega*t^+k)%:E)%E -> lambda*t <= h.
Proof.
move=> k0 /andP[s0 s1] lambda_condition displacement h /andP[h0 ht] upper.
have t0 := lt_trans h0 ht.
have t_ne0 := lt0r_neq0 t0.
have half0 : 0 < (p : R) by rewrite divr_gt0 ?ltr0n.
pose a := s^+2/(1-s^+2).
have a0 : 0 <= a.
  have sq : s^+2 < 1 by rewrite -(@expr1n R 2) (ltr_sqr s0 ler01).
  by rewrite /a divr_ge0 ?sqr_ge0 ?subr_ge0 ?ltW.
pose hole := Num.sqrt a*h.
pose c := (x+Q (y-x) : X).
pose u := h/t.
have u0 : 0 <= u := divr_ge0 (ltW h0) (ltW t0).
have u1 : u < 1 by rewrite /u ltr_pdivrMr // mul1r.
have base0 : 0 <= 1-u^+2 by rewrite subr_ge0 -[1 in leRHS](@expr1n R 2) (ler_sqr u0 ler01) ltW.
have scale : u*t = h by rewrite /u divfK.
have tsquare : t^+2-h^+2 = t^+2*(1-u^+2).
  rewrite -{1}scale; ring.
have shift : Q (y-z) = Q (y-x).
  have difference : y-z = (y-x)-(z-x) by rewrite [in RHS]opprB addrA subrK.
  by rewrite difference -(hom_as_linearE Q) linearB !hom_as_linearE
     [Q (z-x)]orthogonal_projector_perpE displacement subrr subr0.
have full_disk : H (L y `&` B z t) = (omega*t^+k*real_power (1-u^+2) p)%:E.
  have vol := (@menne_3_12_parallel_disk_volume R n k T z y t k0 t0).2.
  have kR0 : 0 < (k%:R : R) by rewrite ltr0n.
  by move: vol; rewrite shift -/h ht tsquare (@real_power_product R _ _ p (sqr_ge0 t) base0)
    (@real_power_square_half R t k%:R (ltW t0) kR0) (@real_power_natural_exponent R t k (ltW t0)) mulrA.
have centre : L y c.
  apply/(@menne_3_12_parallel_plane_normal_coordinate R n k T y c).
  rewrite /c -(hom_as_linearE Q) linearD !hom_as_linearE
    (orthogonal_projector_perp_idempotent (projection_grassmannP T))
    -(hom_as_linearE Q) linearB !hom_as_linearE.
  by rewrite addrC subrK.
have hole0 : 0 <= hole by rewrite /hole mulr_ge0 ?sqrtr_ge0 ?ltW.
have hole_power : hole^+k = real_power a p*h^+k.
  rewrite /hole exprMn; congr (_ * _).
  have kR0 : 0 < (k%:R : R) by rewrite ltr0n.
  rewrite -(@real_power_natural_exponent R (Num.sqrt a) k (sqrtr_ge0 a)).
  by rewrite -(@real_power_square_half R (Num.sqrt a) k%:R (sqrtr_ge0 a) kR0) sqr_sqrtr.
have bad_disk : H (L y `&` K c hole) = (omega*t^+k*(real_power a p*u^+k))%:E.
  rewrite (menne_3_12_parallel_disk_at_centre k0 centre hole0) hole_power -{1}scale exprMn.
  by congr (_%:E); ring.
have cover : L y `&` B z t `<=` (L y `&` C s x z t) `|` (L y `&` K c hole).
  move=> w [plane near].
  case: (ltP (s*N (w-x)) (N (P (w-x))))=> cone.
  - by left; split; [exact: plane | split].
  - right; rewrite -(@menne_3_12_cone_hole_disk R k l T x y s (andb_true_intro (conj s0 s1))).
    by split.
have comparison := measure_binary_cover (@hausdorff_measure_is_measure R X k) cover.
have estimate := le_trans comparison (leeD upper (lexx _)).
rewrite full_disk bad_disk -EFinD lee_fin in estimate.
have norm_pos : 0 < omega*t^+k := @metric_ball_density_denominator_positive R k t t0.
have reduced : real_power (1-u^+2) p - real_power a p*u^+k <= 1-delta.
  rewrite -(ler_pM2l norm_pos) mulrBr; lra.
have result := @menne_3_12_additional_layer_minimum_height R k delta s lambda u k0
  lambda_condition (andb_true_intro (conj u0 (ltW u1))) reduced.
by rewrite /u ler_pdivlMr in result.
Qed.

End MultilayerAdditionalDisk.
