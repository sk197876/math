(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    proof of Lemma 1, p. 232, first sentence: an [H^1] null set meets
    the spheres centred at [a] for [L^1] almost no radii. Blueprint
    lemma [lem:radii] of [blueprint/gms_blueprint.tex]; the proof uses
    Federer (1969), 2.10.11, p. 176, and 2.10.7, p. 175. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealMetricBackground LipschitzUP MeasureUP
  HausdorffMeasure HausdorffLipschitzImages HausdorffLengthCompatibility
  HausdorffLengthReal LebesgueScalarMeasure InnerNormDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Radii.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation S := (real_line_metric R).

(** Source for [gms_radius]: the distance [[x ↦ |x - a|]] whose level
    sets are the spheres [Bdry U(a,r)] of Giaquinta, Modica and Souček
    (1998), vol. II, p. 232. *)
Definition gms_radius (a : T) (x : T) : S := NX (x - a).

(** Source for [gms_radius_lipschitz]: the map [[x ↦ |x - a|]] is
    Lipschitzian with constant one, as used with Federer (1969),
    2.10.11, p. 176, in blueprint lemma [lem:radii]. *)
Lemma gms_radius_lipschitz (a : T) :
  is_metric_lipschitz_bound setT (gms_radius a) 1.
Proof.
split=> [|x y _ _]; first exact: ler01.
rewrite real_line_metric_distanceE inner_metric_distanceE mul1r /gms_radius.
have e : x - y = (x - a) - (y - a) by rewrite opprB addrA subrK.
rewrite e; exact: inner_norm_reverse_triangle.
Qed.

(** Source for [gms_hausdorff_null_radii]: blueprint lemma [lem:radii]:
    if [H^1(E) = 0], then [L^1 {|x - a| : x ∈ E} = 0]; Federer (1969),
    2.10.11, p. 176, and 2.10.7, p. 175 ([H^1 = L^1] on [R]). *)
Theorem gms_hausdorff_null_radii (a : T) (E : set T) :
  @hausdorff_measure R T 1 E = 0%E ->
  @lebesgue_scalar_measure R (gms_radius a @` E) = 0%E.
Proof.
move=> hE.
have hb := hausdorff_lipschitz_image_bound 1 (gms_radius_lipschitz a) E.
rewrite hE expr1n mul1e hausdorff_measure_one_length
  hausdorff_length_real_eq_lebesgue in hb.
apply/eqP; rewrite eq_le hb /=.
exact: (measure_nonnegative (lebesgue_scalar_is_measure R)).
Qed.

End Radii.
