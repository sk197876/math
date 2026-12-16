(** MK2, proof of Lemma 8.2(s). Each atom of the
    approximating graph has height bounded by the
    matching distance from the repeated zero. The
    two sets in (s) lie in Menne's defect regions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities Hom TensorUP Bilinear MetricClosedBalls MetricSubsetBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation.
From Menne2012 Require Import BadFibreRegions.
From MK2 Require Import HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphHeight.
Variables (R : realType) (m k Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (@euclidean_inner_productP R k).
Local Notation Y := (inner_metric_space N).

Theorem mk2_8_2_s_graph_height (D : set X) (f : X -> menne_qpoint Y Q) (L delta s : R) :
  D 0 -> f 0 = menne_repeated_point Q (0 : Y) ->
  0 <= L -> L <= delta/2 -> 0 <= s ->
  (forall x y, D x -> D y -> menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  forall x y, D x -> @metric_closed_ball R X 0 s x -> menne_qpoint_support (f x) y ->
    inner_norm N y <= delta*s/2.
Proof.
move=> domain_zero f_zero nonnegative_L bound_L nonnegative_s lipschitz x y in_D in_ball atom_y.
have [z atom_z match_y] := menne_qpoint_support_match (f 0) atom_y.
have z_zero : z = 0.
  move: atom_z; rewrite f_zero /menne_repeated_point=> /menne_qpoint_supportE /tnthP [i ->].
  by rewrite tnth_mktuple.
have atom_bound : inner_norm N y <= menne_matching_distance (f 0) (f x).
  by move: match_y; rewrite z_zero inner_metric_distanceE sub0r inner_normN.
have h := le_trans atom_bound (lipschitz 0 x domain_zero in_D).
have h_ball : mdist (0 : X) x <= s := in_ball.
have hs := ler_wpM2l nonnegative_L h_ball.
have hL := ler_wpM2r nonnegative_s bound_L.
have scale : delta/2*s = delta*s/2 by ring.
rewrite -scale.
exact: (le_trans h (le_trans hs hL)).
Qed.
End GraphHeight.

Section HoleRegions.
Variables (R : realType) (n m : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).

Theorem mk2_8_2_s_cylinder_in_ball (T : projection_grassmann R n m) (delta s : R) :
  delta <= 1 -> 0 <= s ->
  mk2_closed_cylinder T 0 s (delta*s) `<=` @metric_closed_ball R X 0 (2*s).
Proof.
move=> delta1 nonnegative_s z [hp hq].
pose S := (set_val T : Hom E E).
pose identity := hom_of_linear (linear_id E).
have eq_z : z = S z + (identity-S) z.
  by rewrite (linB (hom_eval_linear _)) hom_of_linearE addrC subrK.
have norm_bound := inner_norm_triangle P (S z) ((identity-S) z).
change (is_true (N (S (z-0)) <= s)) in hp.
change (is_true (N ((identity-S) (z-0)) <= delta*s)) in hq.
rewrite !subr0 in hp hq.
have size_bound := lerD hp hq.
have h := le_trans norm_bound size_bound.
have hs : delta*s <= s.
  by have hscale := ler_wpM2r nonnegative_s delta1; rewrite mul1r in hscale.
change (N (0-z) <= 2*s); rewrite sub0r inner_normN {1}eq_z.
apply: le_trans h _; lra.
Qed.

Theorem mk2_8_2_s_defect_regions (Y : Type) (p : X -> Y)
    (A B W : set X) (base X1 : set Y) :
  base `\` X1 `<=` menne_base_defect_set p B W base X1 /\
  A `&` W `&` (p @^-1` (base `\` X1)) `<=` menne_cylinder_defect_set p B W base X1.
Proof.
have base_inclusion : base `\` X1 `<=` menne_base_defect_set p B W base X1.
  by move=> x [inside outside]; split=> // -[in_X1 _]; exact: outside in_X1.
split; first exact: base_inclusion.
by move=> z [[_ inside] hole]; split=> //; exact: base_inclusion hole.
Qed.

End HoleRegions.
