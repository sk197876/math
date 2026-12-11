(** Federer (1969), 4.1.31, p. 391, applied to the radial sphere in
    5.2.8(1), p. 544.  At the positive first pole the squared-distance
    coordinate points towards the outside of the ball; the remaining
    coordinates retain their usual order. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates CoordinateProjection EuclideanCoordinateMetric InnerProductUP
  InnerProductLaws InnerNorm InnerNormInequalities Bilinear NormDifferentialUP
  NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PoleChart.
Variable R : realType.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation hip := (@euclidean_inner_productP R j.+1).
Local Notation N := (inner_norm hip).
Local Notation axis := (@coordinate_basis R j.+1 ord0).
Variable r : R.
Local Notation pole := (r *: axis).
Local Notation d := (2 * r).

(** Source for [ball_radial_pole_chart]: the negative half-space chart
    of 4.1.31, p. 391, with first coordinate (|x|²-r²)/(2r). *)
Definition ball_radial_pole_chart (x : X) : X :=
  [ffun i => if i == ord0 then (N x ^+ 2 - r ^+ 2) / d else x i].

(** Source for [ball_radial_pole_chart_side]: inside the ball is the
    negative side of the actual flattened coordinate in 4.1.31. *)
Lemma ball_radial_pole_chart_side x : 0 < r ->
  (ball_radial_pole_chart x ord0 < 0) = (N x < r).
Proof.
move=> hr; have hd : 0 < d by rewrite mulr_gt0 // ltr0n.
rewrite /ball_radial_pole_chart ffunE eqxx ltr_pdivrMr // mul0r subr_lt0.
exact: ltr_sqr (inner_norm_nonnegative hip x) (ltW hr).
Qed.

(** Source for [ball_radial_pole_increment]: the pole coordinate has
    the identity increment and an explicit quadratic remainder. *)
Lemma ball_radial_pole_increment h : 0 < r ->
  ball_radial_pole_chart (pole+h) - ball_radial_pole_chart pole - h =
  (N h ^+ 2 / d) *: axis.
Proof.
move=> hr.
have hd : 0 < d by rewrite mulr_gt0 // ltr0n.
have hp : N pole = r by rewrite inner_normZ (ger0_norm (ltW hr)) euclidean_coordinate_unit_norm mulr1.
have hExpansion : N (pole+h) ^+ 2 = r ^+ 2 + d * h ord0 + N h ^+ 2.
  rewrite (inner_norm_sqr hip (pole+h)) (@inner_sum_square R X _ hip pole h) -(inner_norm_sqr hip pole) hp
    -(inner_norm_sqr hip h) (bilZl (inner_bilinear hip)) (inner_symmetric hip axis h)
    euclidean_inner_basis.
  change (r ^+ 2 + (r * h ord0 + r * h ord0) + N h ^+ 2 =
    r ^+ 2 + d * h ord0 + N h ^+ 2); ring.
apply/ffunP=> i; rewrite /ball_radial_pole_chart /coordinate_basis !ffunE.
case hi : (i == ord0).
- move/eqP: hi => ->; rewrite hExpansion hp subrr mul0r.
  change ((r ^+ 2 + d * h ord0 + N h ^+ 2 - r ^+ 2) / d - 0 - h ord0 =
    (N h ^+ 2 / d) * 1).
  rewrite subr0 mulr1; apply: (mulIf (lt0r_neq0 hd)); rewrite mulrBl !(divfK (lt0r_neq0 hd)).
  ring.
- change (r * 0 + h i - r * 0 - h i = (N h ^+ 2 / d) * 0).
  by rewrite !mulr0 add0r subr0 subrr.
Qed.

(** Source for [ball_radial_pole_differential]: the pole chart preserves
    the standard orientation since its actual norm differential is the
    identity at r e0, as required in the half-box argument of 4.1.31. *)
Lemma ball_radial_pole_differential : 0 < r ->
  has_norm_differential N N setT ball_radial_pole_chart pole
    (hom_of_linear (linear_id X)).
Proof.
move=> hr; have hd : 0 < d by rewrite mulr_gt0 // ltr0n.
constructor.
- exact: norm_full_domain_interior.
- exists 1; split; first exact: ler01.
  move=> h; by change (N h <= 1 * N h); rewrite mul1r.
- move=> e he; exists (e*d); split; first exact: mulr_gt0.
  move=> h _ hh; change (N (ball_radial_pole_chart (pole+h) - ball_radial_pole_chart pole - h) <= e * N h).
  rewrite ball_radial_pole_increment // inner_normZ euclidean_coordinate_unit_norm mulr1.
  have hq : 0 <= N h ^+ 2 / d by rewrite divr_ge0 ?sqr_ge0 //; exact: ltW hd.
  rewrite (ger0_norm hq) ler_pdivrMr // expr2 [e * N h * d]mulrAC.
  exact (ler_wpM2r (inner_norm_nonnegative hip h) (ltW hh)).
Qed.
End PoleChart.
