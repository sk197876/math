(** Allard and Almgren (1976), proof of Lemma 3(1)(b), p. 89,
    on a Euclidean supporting line. Constancy on the three
    open intervals gives a single positive segment multiplicity.
    The unbounded components and the two boundary points have
    zero weight. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  CovariantMeasureOpenMeasurability
  Bilinear Hom MetricClosedBalls RealMetricBackground HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostSubsetBound RadonMeasureUP RadonSupport MeasureSupport FatouNullRestriction.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import TwoBoundaryPointsIntervals TwoBoundaryPointsIntervalLength TwoBoundaryPointsNoAtom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsSegmentWeight.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_line_metric R).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation H := (@hausdorff_measure R X 1).
Variables (T : projection_grassmann R n 1) (V : set GB -> \bar R) (b c : X) (e : E).
Local Notation P := (set_val T : Hom E E).
Local Notation L := [set x : X | P (x-b) = x-b].
Local Notation q := (fun x : X => (dot (x-b) e : Y)).
Local Notation f := (fun t : Y => (b+t*:e : X)).
Local Notation h := (q c).
Local Notation mu := (varifold_weight V).
Local Notation nu := (total_first_variation V).
Local Notation K x s := (@metric_closed_ball R X x s).
Local Notation I := [set t : Y | 0 < t < h].
Local Notation segment := (L `&` (q @^-1` I)).

Theorem allard_almgren_3_1_segment_weight (r : R) :
  is_varifold V -> is_radon_measure nu -> V setT <> 0%E ->
  0 <= r -> (forall x, measure_support mu x -> N (x-b) <= r) ->
  measure_support nu `<=` [set b; c] ->
  measure_almost_everywhere V [set z : GB | L z.1 /\ z.2 = T] ->
  N e = 1 -> (forall y, P y = dot y e *: e) -> L c -> 0 < h ->
  exists d : R, 0 < d /\ forall A : set GB,
    V A = (d%:E * H (segment `&` (fun x : X => ((x,T) : GB)) @^-1` A))%E.
Proof.
move=> is_V radon_nu nonzero r0 support_bound boundary concentrated unit_e projector Lc h0.
have measure_V := varifold_measure is_V.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_nu := total_first_variation_is_measure is_V.
have [inverse_l on_line] := @allard_almgren_3_1_line_parameter R n T b e unit_e projector.
have same_b : f 0 = b by rewrite scale0r addr0.
have same_c : f h = c := (on_line c).1 Lc.
have q_b : q b = 0 by rewrite subrr (bil0l (inner_bilinear IP)).
have distinct : b != c by apply/eqP=> eq; move: h0; rewrite -eq q_b ltxx.
have distance0 : 0 < mdist b c.
  by rewrite inner_metric_distanceE inner_norm_gt0 subr_eq0.
pose radius := mdist b c/2.
have radius0 : 0 < radius by rewrite /radius divr_gt0 ?ltr0n.
have radius_lt : radius < mdist b c by rewrite /radius ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have variation_left : nu (K b radius `\` [set b]) = 0%E.
  apply: (measure_null_subset measure_nu _ (radon_support_complement_null measure_nu radon_nu)).
  move=> x [near different] supported; have [at_b|at_c] := boundary x supported.
  - exact: different at_b.
  - by rewrite at_c in near; move: (lt_le_trans radius_lt near); rewrite ltxx.
have variation_right : nu (K c radius `\` [set c]) = 0%E.
  apply: (measure_null_subset measure_nu _ (radon_support_complement_null measure_nu radon_nu)).
  move=> x [near different] supported; have [at_b|at_c] := boundary x supported.
  - change (is_true (mdist c x <= radius)) in near.
    by rewrite at_b (metric_sym c b) in near; move: (lt_le_trans radius_lt near); rewrite ltxx.
  - exact: different at_c.
have atom_b := @allard_almgren_3_1_no_weight_atom R n V b radius is_V radon_nu radius0 variation_left.
have atom_c := @allard_almgren_3_1_no_weight_atom R n V c radius is_V radon_nu radius0 variation_right.
have affine_upper (u v w a : R) : u < w -> v < w -> 0 <= a <= 1 -> (1-a)*u+a*v < w.
  move=> uw vw /andP[a0 a1].
  have remaining : 0 <= 1-a by rewrite subr_ge0.
  have left_le : u <= Num.max u v by rewrite le_max lexx.
  have right_le : v <= Num.max u v by rewrite le_max lexx orbT.
  have upper := lerD (@ler_wpM2l R (1-a) remaining _ _ left_le)
    (@ler_wpM2l R a a0 _ _ right_le).
  by rewrite -mulrDl subrK mul1r in upper; apply: le_lt_trans upper _; rewrite gt_max uw vw.
have affine_lower (u v w a : R) : w < u -> w < v -> 0 <= a <= 1 -> w < (1-a)*u+a*v.
  move=> wu wv /andP[a0 a1].
  have remaining : 0 <= 1-a by rewrite subr_ge0.
  have left_le : Num.min u v <= u by rewrite ge_min lexx.
  have right_le : Num.min u v <= v by rewrite ge_min lexx orbT.
  have lower := lerD (@ler_wpM2l R (1-a) remaining _ _ left_le)
    (@ler_wpM2l R a a0 _ _ right_le).
  by rewrite -mulrDl subrK mul1r in lower; apply: lt_le_trans _ lower; rewrite lt_min wu wv.
pose Ileft := [set t : Y | t < 0].
pose Iright := [set t : Y | h < t].
have open_left : open Ileft.
  apply: (@real_strict_lower_level_open R Y (fun t => t) 0).
  by move=> t; exact: cvg_id.
have open_right : open Iright.
  apply: (@real_strict_upper_level_open R Y (fun t => t) h).
  by move=> t; exact: cvg_id.
have open_inside : open I.
  have equal : I = [set t : Y | 0 < t] `&` [set t : Y | t < h].
    apply/seteqP; split=> t.
    - change (is_true (0 < t < h) -> 0 < t /\ t < h).
      by move/andP.
    change (0 < t /\ t < h -> is_true (0 < t < h)).
    by move=> bnd; apply/andP.
  have above0 : open [set t : Y | 0 < t].
    apply: (@real_strict_upper_level_open R Y (fun t => t) 0).
    by move=> t; exact: cvg_id.
  have below_h : open [set t : Y | t < h].
    apply: (@real_strict_lower_level_open R Y (fun t => t) h).
    by move=> t; exact: cvg_id.
  by rewrite equal; exact: openI above0 below_h.
have [dl [dl0 left_weight]] := @allard_almgren_3_1_line_interval_constancy R n T V b c e unit_e projector Ileft (-1)
  is_V radon_nu boundary concentrated open_left (ltac:(by change (is_true ((-1:R) < 0)); rewrite ltrN10))
  (ltac:(by rewrite /Ileft /mkset ltxx)) (ltac:(by rewrite /Ileft /mkset ltNge ltW))
  (fun x y Hx Hy a ar => @affine_upper x y 0 a Hx Hy ar).
have [dr [dr0 right_weight]] := @allard_almgren_3_1_line_interval_constancy R n T V b c e unit_e projector Iright (h+1)
  is_V radon_nu boundary concentrated open_right (ltac:(by rewrite /Iright /mkset ltrDl ltr01))
  (ltac:(by rewrite /Iright /mkset ltNge ltW)) (ltac:(by rewrite /Iright /mkset ltxx))
  (fun x y Hx Hy a ar => @affine_lower x y h a Hx Hy ar).
have middle : I (h/2).
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have not_left : ~ I 0 by change (~ is_true (0 < (0:R) < h)); rewrite ltxx.
have not_right : ~ I h by change (~ is_true (0 < h < h)); rewrite ltxx andbF.
have convex_middle u v : I u -> I v -> forall a : R, 0 <= a <= 1 -> I ((1-a)*u+a*v).
  change (is_true (0 < u < h) -> is_true (0 < v < h) -> forall a : R, 0 <= a <= 1 ->
    is_true (0 < (1-a)*u+a*v < h)).
  move=> /andP[u0 uh] /andP[v0 vh] a ar; apply/andP; split.
  - exact: (@affine_lower u v 0 a u0 v0 ar).
  - exact: (@affine_upper u v h a uh vh ar).
have [d [d0 middle_weight]] := @allard_almgren_3_1_line_interval_constancy R n T V b c e unit_e projector I (h/2)
  is_V radon_nu boundary concentrated open_inside middle not_left not_right convex_middle.
have dl_zero : dl = 0.
  apply: (@allard_almgren_3_1_outer_interval_zero R n T b e unit_e projector V Ileft r dl (-r-2) (-r-1)
    is_V support_bound dl0 _ _ left_weight); first by lra.
  move=> x /andP[_ upper]; split.
  - by rewrite /Ileft /mkset; lra.
  - have negative : x <= 0 by lra.
    by rewrite ler0_norm //; lra.
have dr_zero : dr = 0.
  apply: (@allard_almgren_3_1_outer_interval_zero R n T b e unit_e projector V Iright r dr (r+h+1) (r+h+2)
    is_V support_bound dr0 _ _ right_weight); first by lra.
  move=> x /andP[lower _]; split.
  - by rewrite /Iright /mkset; lra.
  - have above_r : r < r+h+1 by rewrite -addrA ltrDl; exact: addr_gt0 h0 ltr01.
    have x_r := lt_trans above_r lower.
    by rewrite (ger0_norm (le_trans r0 (ltW x_r))).
have null_left : mu (q @^-1` Ileft) = 0%E.
  rewrite left_weight.
  - by rewrite dl_zero mul0e.
  exact: subset_refl.
have null_right : mu (q @^-1` Iright) = 0%E.
  rewrite right_weight.
  - by rewrite dr_zero mul0e.
  exact: subset_refl.
have null_off_line : mu (~` L) = 0%E.
  change (measure_almost_everywhere V [set z : GB | L z.1]).
  by apply: (measure_almost_everywhere_mono measure_V _ concentrated)=> z [].
have complement : (~` (q @^-1` I)) `<=` (~` L) `|` ((q @^-1` Ileft) `|` ((q @^-1` Iright) `|` ([set b] `|` [set c]))).
  move=> x outside; case: (pselect (L x))=> line; last by left.
  right; case: (ltP (q x) 0)=> x0; first by left.
  right; case: (ltP h (q x))=> hx; first by left.
  right; case: (eqVneq (q x) 0)=> [eq0|neq0].
  - by left; rewrite -(on_line x).1 // eq0 same_b.
  - have eqh : q x = h.
      apply/le_anti/andP; split; first exact: hx.
      rewrite leNgt; apply/negP=> smaller; apply: outside.
      have positive : 0 < q x by rewrite lt_neqAle eq_sym neq0 x0.
      exact: andb_true_intro (conj positive smaller).
    by right; rewrite -(on_line x).1 // eqh same_c.
have null_complement : mu (~` (q @^-1` I)) = 0%E.
  apply: (measure_null_subset measure_mu complement _).
  exact: (measure_null_union measure_mu null_off_line (measure_null_union measure_mu null_left
    (measure_null_union measure_mu null_right (measure_null_union measure_mu atom_b atom_c)))).
have weight A : mu A = (d%:E * H (segment `&` A))%E.
  rewrite -(@measure_conull_intersection_value R X mu measure_mu (q @^-1` I) A null_complement).
  have subset_middle : A `&` (q @^-1` I) `<=` q @^-1` I by move=> x [].
  rewrite (middle_weight _ subset_middle).
  have equal : L `&` (A `&` (q @^-1` I)) = segment `&` A.
    apply/seteqP; split=> x.
    - by move=> [Lx [Ax Ix]]; split; first split.
    - by move=> [[Lx Ix] Ax]; split; last split.
  by rewrite equal.
have lift (A : set GB) : V A = mu ((fun x : X => ((x,T) : GB)) @^-1` A).
  apply/le_anti/andP; split; apply: (measure_almost_subset_bound measure_V);
    apply: (measure_almost_everywhere_mono measure_V _ concentrated)=> z [_ tangent];
    by case: z tangent=> x S /= ->.
exists d; split; last by move=> A; rewrite lift weight.
rewrite lt_neqAle eq_sym d0 andbT; apply/negP=> /eqP d_zero; apply: nonzero.
by rewrite lift weight d_zero mul0e.
Qed.

End TwoBoundaryPointsSegmentWeight.
