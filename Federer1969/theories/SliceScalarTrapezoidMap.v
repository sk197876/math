(** Federer (1969), 4.3.4, p. 441: the trapezoid on the scalar target
    and its degree-one differential between the two endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  LinearGroupTopology
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanScalarLength EuclideanLebesgueDimensions
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  LipschitzUP LipschitzBasic MetricClosedBalls CurrentSliceMass CurrentSliceRadiusMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarTrapezoidMap.
Variable R : realType.
Local Notation Y := (R_n R 1).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).

(** Source for [slice_scalar_line_distance]: the scalar identification
    in the one-dimensional case of 4.3.4, p. 440, preserves distances. *)
Lemma slice_scalar_line_distance (y z : Y) : NY (y-z) = `|p y-p z|.
Proof. by rewrite euclidean_one_norm_coordinate /euclidean_one_project !ffunE. Qed.

(** Source for [slice_scalar_line_ball]: the closed ball of 4.3.1,
    p. 437, in the scalar target of 4.3.4. *)
Lemma slice_scalar_line_ball r h y :
  @metric_closed_ball R [the metricType R of YT] (e r) h y <->
  (r-h <= p y <= r+h)%R.
Proof.
change (NY (e r-y) <= h <-> (r-h <= p y <= r+h)%R).
rewrite slice_scalar_line_distance euclidean_one_embedK ler_norml.
split=> /andP [hL hU]; apply/andP; split; lra.
Qed.

(** Source for [slice_scalar_line_atom_null]: a single endpoint of a
    band in Federer 4.3.4, p. 441, is Lebesgue null. *)
Lemma slice_scalar_line_atom_null r :
  @euclidean_lebesgue_measure R 1 [set y : Y | p y = r] = 0%E.
Proof.
rewrite euclidean_one_measure_scalar_image.
have hSet : [set y : Y | p y = r] = [set e r].
  apply/seteqP; split=> y /= hy.
    by rewrite -{1}(euclidean_one_projectK y) hy.
  by rewrite hy euclidean_one_embedK.
by rewrite hSet image_set1 euclidean_one_embedK lebesgue_scalar_singleton.
Qed.

(** Source for [slice_scalar_trapezoid_map]: the scalar function
    gamma_h of 4.3.4, p. 441, identified with a map of R^1. *)
Definition slice_scalar_trapezoid_map a h (y : Y) : Y :=
  e (current_slice_trapezoid h a (p y)).

(** Source for [slice_scalar_trapezoid_map_lipschitz]: the trapezoid map
    of 4.3.4, p. 441, is Lipschitz by the bound in 4.2.1, p. 395. *)
Lemma slice_scalar_trapezoid_map_lipschitz a h :
  0 < h -> @is_metric_lipschitz R YT YT setT (slice_scalar_trapezoid_map a h).
Proof.
move=> hh; apply: (@metric_lipschitz_of_bound R YT YT _ _ h^-1).
split; first by rewrite invr_ge0; exact: ltW hh.
move=> y z _ _.
change (NY (slice_scalar_trapezoid_map a h y - slice_scalar_trapezoid_map a h z) <=
  h^-1 * NY (y-z)).
rewrite !slice_scalar_line_distance /slice_scalar_trapezoid_map
  !euclidean_one_embedK mulrC.
exact: (@current_slice_radius_trapezoid_lipschitz R a h (p y) (p z) hh).
Qed.

(** Source for [slice_scalar_trapezoid_map_range]: gamma_h takes values
    in [0,1] in 4.2.1, p. 395, as used in 4.3.4, p. 441. *)
Lemma slice_scalar_trapezoid_map_range a h (hh : 0 < h) y :
  0 <= p (slice_scalar_trapezoid_map a h y) <= 1.
Proof.
rewrite /slice_scalar_trapezoid_map euclidean_one_embedK.
case: (leP (p y) a)=> hL.
  by rewrite current_slice_trapezoid_below // lexx ler01.
case: (leP (a+h) (p y))=> hU.
  by rewrite current_slice_trapezoid_above // ler01 lexx.
have hBand : a <= p y <= a+h by apply/andP; split; exact: ltW.
rewrite current_slice_trapezoid_middle //; apply/andP; split.
  by apply: divr_ge0; [lra|exact: ltW hh].
by rewrite ler_pdivrMr //; lra.
Qed.

(** Source for [slice_scalar_trapezoid_map_differential]: the derivative
    of gamma_h in 4.3.4, p. 441, equals h^(-1) on the open band and zero
    beyond its closure. The two endpoints are excluded. *)
Lemma slice_scalar_trapezoid_map_differential a h y (hh : 0 < h) :
  p y <> a -> p y <> a+h ->
  has_norm_differential NY NY setT (slice_scalar_trapezoid_map a h) y
    ((if pselect ((a<p y<a+h)%R) then h^-1 else 0) *:
      (@hom_identity R Y)).
Proof.
move=> hNeA hNeB.
pose c := if pselect ((a<p y<a+h)%R) then h^-1 else 0.
pose d := Num.min `|p y-a| `|p y-(a+h)|.
have hd : 0 < d.
  by rewrite /d lt_min !normr_gt0 !subr_eq0; apply/andP; split; apply/eqP.
have hBound : norm_bounded_linear NY NY (c *: (@hom_identity R Y)).
  exists `|c|; split; first exact: normr_ge0.
  by move=> v; rewrite hom_scaleE hom_identityE (real_seminorm_scale hNY.1).
constructor; first exact: norm_full_domain_interior.
  exact: hBound.
move=> eps he; exists d; split=> // v _ hv.
have hClose : `|p (y+v)-p y| < d.
  move: hv; rewrite euclidean_one_norm_coordinate.
  by rewrite /euclidean_one_project ffunE addrAC subrr add0r.
have hPos : d <= `|p y-a| by rewrite /d ge_min lexx.
have hEnd : d <= `|p y-(a+h)| by rewrite /d ge_min lexx orbT.
have hInc : slice_scalar_trapezoid_map a h (y+v) -
    slice_scalar_trapezoid_map a h y = c *: v.
  apply: (can_inj (@euclidean_one_projectK R)).
  have hPSub x z : p (x-z) = p x-p z by rewrite /euclidean_one_project !ffunE.
  have hPScale : p (c *: v) = c * p v by rewrite /euclidean_one_project !ffunE.
  rewrite hPSub /slice_scalar_trapezoid_map !euclidean_one_embedK hPScale.
  have hSum : p (y+v) = p y+p v by rewrite /euclidean_one_project ffunE.
  have hLeft : `|p (y+v)-p y| < `|p y-a| := lt_le_trans hClose hPos.
  have hRight : `|p (y+v)-p y| < `|p y-(a+h)| := lt_le_trans hClose hEnd.
  case: (leP (p y) a)=> hYLow.
    have hNot : ~ (a<p y<a+h)%R by rewrite ltNge hYLow.
    have hLow : p (y+v) <= a.
      rewrite (ler0_norm (_ : p y-a<=0)) in hLeft; last lra.
      have hUpper := le_lt_trans (ler_norm _) hLeft.
      lra.
    rewrite /c; case: (pselect ((a<p y<a+h)%R))=> hc.
      exact: False_rect _ (hNot hc).
    by rewrite !current_slice_trapezoid_below // subrr mul0r.
  case: (leP (a+h) (p y))=> hYHigh.
    have hNot : ~ (a<p y<a+h)%R by rewrite [p y<a+h]ltNge hYHigh andbF.
    have hHigh : a+h <= p (y+v).
      rewrite (ger0_norm (_ : 0<=p y-(a+h))) in hRight; last lra.
      have hNeg := ler_norm (-(p (y+v)-p y)); rewrite normrN in hNeg.
      have hlt := le_lt_trans hNeg hRight.
      lra.
    rewrite /c; case: (pselect ((a<p y<a+h)%R))=> hc.
      exact: False_rect _ (hNot hc).
    by rewrite !current_slice_trapezoid_above // subrr mul0r.
  have hYBand : (a<=p y<=a+h)%R by apply/andP; split; exact: ltW.
  have hBand : (a <= p (y+v) <= a+h)%R.
    rewrite (ger0_norm (_ : 0<=p y-a)) in hLeft; last lra.
    rewrite (ler0_norm (_ : p y-(a+h)<=0)) in hRight; last lra.
    have hNeg := ler_norm (-(p (y+v)-p y)); rewrite normrN in hNeg.
    have hl := le_lt_trans hNeg hLeft.
    have hr := le_lt_trans (ler_norm _) hRight.
    apply/andP; split; lra.
  have hb : (a<p y<a+h)%R by apply/andP; split.
  rewrite /c; case: (pselect ((a<p y<a+h)%R))=> hc; last exact: False_rect _ (hc hb).
  rewrite (current_slice_trapezoid_middle hh hBand)
    (current_slice_trapezoid_middle hh hYBand) hSum.
  change (((p y + p v - a) / h - (p y - a) / h)%R =
    ((h^-1) * p v)%R).
  ring.
rewrite hom_scaleE hom_identityE hInc subrr (real_seminorm_zero hNY.1).
exact: mulr_ge0 (ltW he) (real_seminorm_nonnegative hNY.1 v).
Qed.
End SliceScalarTrapezoidMap.
