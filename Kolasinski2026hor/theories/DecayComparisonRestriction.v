(** Kolasiński, Lemma 9.23. Restrict the large comparison
    solution to the ball on which the negative norm is taken.
    Its ordinary differential still represents the weak
    gradient, and its equation stays homogeneous. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLocal
  NormRegularity CurrentMapDifferential.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators
  DecayNegativeNormRestriction DecayMeanComparisonAction DecayComparisonSobolevRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation T := (inner_metric_space IP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Variables (w : X -> Y) (dG : H -> Hom H R^o) (r b : R).
Local Notation D t := (@current_map_differential R m k (U t) w).

Theorem mk2_9_23_restrict_smooth_comparison :
  b <= r -> norm_class_all_orders GX GY (U r) w -> W r w (D r) -> Act r dG (D r) 0 ->
  W b w (D r) /\ Act b dG (D r) 0 /\
  forall x, U b x -> has_norm_differential NX NY (U b) w x (D r x).
Proof.
move=> nested smooth sobolev homogeneous.
have inside : U b `<=` U r by move=> x Bx; exact: lt_le_trans Bx nested.
split.
- exact: (@mk2_9_23_comparison_sobolev_restriction R m k b r nested 2 w (D r) (ler1n R 2) sobolev).
split.
- have h := @mk2_9_23_area_action_restriction R m k (U b) (U r) (hU b) (hU r)
    inside dG (D r) 0 homogeneous.
  pose restrict := @mk2_9_23_restrict_distribution R m k (U b) (U r) (hU b) (hU r) inside.
  have zero : restrict 0 = 0 := linear0 (hom_as_linear restrict).
  change (Act b dG (D r) (restrict 0)) in h.
  by rewrite zero in h.
move=> x Bx.
have actual := @current_map_differential_actual R m k (U r) w smooth x (inside x Bx).
exact: (@norm_differential_restrict R X Y NX NY (U r) (U b) w x (D r x)
  inside (@gt_ball_norm_domain_interior R m 0 b x Bx) actual).
Qed.

End DecayComparisonRestriction.
