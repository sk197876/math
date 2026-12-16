(** Allard and Almgren (1976), proof of 3(1), p. 89. The two
    boundary points split their line into an interval and two
    rays. Each is the intersection of the line with an open
    convex region disjoint from the boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology
  lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  InnerConvex InnerNormInequalities Bilinear Hom NormMetricScaleContinuity RealMetricBackground CoveringFamilyUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonSupport MeasureSupport HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import TwoBoundaryPointsLocalConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsIntervals.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Y := (real_line_metric R).
Local Notation H := (@hausdorff_measure R X 1).
Local Notation GB := (grassmann_bundle R n 1).
Variables (T : projection_grassmann R n 1) (V : set GB -> \bar R) (b c : X) (e : E).
Local Notation P := (set_val T : Hom E E).
Local Notation L := [set x : X | P (x-b) = x-b].
Local Notation q := (fun x : X => (dot (x-b) e : Y)).
Local Notation f := (fun t : Y => (b+t*:e : X)).
Local Notation h := (q c).
Hypothesis unit_e : N e = 1.
Hypothesis projector : forall y, P y = dot y e *: e.

Lemma allard_almgren_3_1_line_parameter : cancel f q /\ forall x, L x <-> f (q x) = x.
Proof.
have unit_pair : dot e e = 1 by move: (inner_norm_sqr IP e); rewrite unit_e expr1n=> ->.
split.
- move=> t; rewrite (addrC b (t*:e)) addrK (bilZl (inner_bilinear IP)) unit_pair.
  change (t*(1:R) = t); exact: mulr1.
- move=> x; change (P (x-b) = x-b <-> b+dot (x-b) e*:e = x).
  rewrite projector; split=> eq.
  + by rewrite eq addrC subrK.
  + by move: (congr1 (fun y : E => y-b) eq); rewrite [b+_]addrC addrK.
Qed.

Lemma allard_almgren_3_1_line_coordinate_continuous : continuous q.
Proof.
apply: (@metric_fixed_lipschitz_continuous R X Y q 1 ler01)=> u v.
rewrite real_line_metric_distanceE inner_metric_distanceE mul1r -(bilBl (inner_bilinear IP)) opprB addrA subrK.
by move: (inner_cauchy IP (u-v) e); rewrite unit_e mulr1.
Qed.

Lemma allard_almgren_3_1_line_coordinate_affine (x y : X) (t : R) :
  q ((1-t)*:x+t*:y) = (1-t)*q x+t*q y.
Proof.
have split : (1-t)*:x+t*:y-b = (1-t)*:(x-b)+t*:(y-b).
  symmetry; rewrite !scalerBr addrACA -opprD -scalerDl subrK scale1r.
  by [].
by rewrite split (bilDl (inner_bilinear IP)) !(bilZl (inner_bilinear IP)).
Qed.

Theorem allard_almgren_3_1_line_interval_constancy (I : set Y) (t : Y) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  measure_support (total_first_variation V) `<=` [set b; c] ->
  measure_almost_everywhere V [set z : GB | L z.1 /\ z.2 = T] ->
  open I -> I t -> ~ I 0 -> ~ I h ->
  (forall x y, I x -> I y -> forall a : R, 0 <= a <= 1 -> I ((1-a)*x+a*y)) ->
  exists d : R, 0 <= d /\ forall A : set X, A `<=` q @^-1` I ->
    varifold_weight V A = (d%:E * H (L `&` A))%E.
Proof.
move=> is_V radon_var boundary concentrated open_I It not_zero not_h convex_I.
pose G := q @^-1` I.
have open_G : open G := (continuousP _).1 allard_almgren_3_1_line_coordinate_continuous _ open_I.
have convex_G : is_inner_convex G.
  move=> x y Gx Gy a a0 a1.
  have value : q ((1-a)*:x+a*:y) = (1-a)*q x+a*q y := allard_almgren_3_1_line_coordinate_affine x y a.
  exact: (@eq_rect Y _ I (convex_I _ _ Gx Gy a (andb_true_intro (conj a0 a1))) _ (esym value)).
have [inverse_l on_line] := allard_almgren_3_1_line_parameter.
have in_G : G (f t) by rewrite /G /preimage /mkset inverse_l.
have tangent : P (f t-b) = f t-b.
  apply: (on_line (f t)).2; by rewrite inverse_l.
have line_eq x : P (x-f t) = x-f t <-> L x.
  have split : x-b = (x-f t)+(f t-b) by rewrite addrA subrK.
  have linear_split : P (x-b) = P (x-f t)+(f t-b).
    rewrite split.
    have add_P := linearD (hom_as_linear P) (x-f t) (f t-b).
    by move: add_P; rewrite !hom_as_linearE tangent.
  change (P (x-f t) = x-f t <-> P (x-b) = x-b).
  rewrite linear_split split.
  split=> equal; first by rewrite equal.
  by move: (congr1 (fun v : E => v-(f t-b)) equal); rewrite !addrK.
have stationary : is_stationary_in V G.
  have measure_var := total_first_variation_is_measure is_V.
  apply: (measure_null_subset measure_var _ (radon_support_complement_null measure_var radon_var)).
  move=> x near supported; have [at_b|at_c] := boundary x supported.
  - apply: not_zero; move: near; by rewrite /G /preimage /mkset at_b subrr (bil0l (inner_bilinear IP)).
  - apply: not_h; by move: near; rewrite at_c.
have at_t : measure_almost_everywhere V [set z : GB | P (z.1-f t) = z.1-f t /\ z.2 = T].
  by apply: (measure_almost_everywhere_mono (varifold_measure is_V) _ concentrated)=> z [on_L plane]; split;
    [apply/line_eq | exact: plane].
have [d [d0 constant]] := @allard_almgren_3_1_constancy_on_convex_patch R n T V (f t) G
  is_V open_G convex_G in_G stationary at_t.
exists d; split=> // A A_G.
have equal : L = [set z : X | P (z-f t) = z-f t].
  apply/seteqP; split=> z; exact: (line_eq z).2 || exact: (line_eq z).1.
by rewrite equal; exact: constant.
Qed.

End TwoBoundaryPointsIntervals.
